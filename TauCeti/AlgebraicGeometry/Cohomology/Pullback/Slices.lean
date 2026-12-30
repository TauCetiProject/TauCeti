/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FieldProduct.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Detection
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# Degree-one cohomology of a product over a field is detected on two slices

Let `K` be a field and `P = X ×_K B` a product of schemes over `K`, with projections
`pX : P ⟶ X` and `π : P ⟶ B`. Suppose that `X` is quasi-compact and quasi-separated over `K` and
that `X` and `B` have only constant global functions, `Γ(X, 𝒪) = K = Γ(B, 𝒪)`. Consider two
slices of `P`:

* a section `sX : X ⟶ P` of `pX` lying over a `K`-point `b₀` of `B`, that is, `X × {b₀}`;
* a section `sB : B ⟶ P` of `π`, for instance `{x₀} × B` for a `K`-point `x₀` of `X`.

Then a class in `H¹(P, 𝒪_P)` whose pullbacks along `sX` and `sB` both vanish is zero
(`CategoryTheory.IsPullback.eq_zero_of_cohomologyPullback_eq_zero`). Equivalently, the map
`H¹(X ×_K B, 𝒪) ⟶ H¹(X, sX^* 𝒪) × H¹(B, sB^* 𝒪)` is injective
(`CategoryTheory.IsPullback.cohomologyPullback_prod_cohomologyPullback_injective`). Both
hypotheses on global functions hold for proper, geometrically reduced and geometrically connected
schemes over `K`
(`eq_zero_of_cohomologyPullback_eq_zero_of_geometricallyReduced_of_geometricallyConnected`,
in the namespace `CategoryTheory.IsPullback`).

This is the injectivity half of the Künneth decomposition
`H¹(X ×_K B, 𝒪) ≅ H¹(X, 𝒪) ⊕ H¹(B, 𝒪)`. It is an input of the theorem of the cube: it implies
that the ideal sheaf of the union of the slices through two base points has no first cohomology
(`CategoryTheory.IsPullback.subsingleton_cohomology_one_ker_inf_ker` in
`TauCeti.AlgebraicGeometry.Cohomology.Pullback.UnionOfSlices`). For a line bundle on a family of
such products over a local base that is trivial on the closed fibre, this vanishing allows one to
lift a trivialization on the union of the two slices to a section over the whole family.

The proof combines two facts. By flat base change, a class which is trivial on the slice `sX`
restricts to zero over `π⁻¹ V` for every affine open `V` of `B`
(`CategoryTheory.IsPullback.cohomologyOnRes_eq_zero_of_cohomologyOnPullback_eq_zero`). Since
`Γ(X, 𝒪) = K`, every function on `π⁻¹ W` is pulled back from `W`
(`TauCeti.AlgebraicGeometry.isIso_app_of_isPullback_of_isIso_appTop`), so a class trivial over
the affine opens of `B` and along the section `sB` is zero
(`Scheme.Hom.eq_zero_of_cohomologyOnRes_eq_zero_of_section_of_cohomologyPullback_eq_zero`, in
the namespace `AlgebraicGeometry`).

## References

* D. Mumford, *Abelian Varieties*, §5, the Künneth formula for `H¹(X × Y, 𝒪)` and its use in the
  theorem of the cube.
* [The Stacks Project, Tag 0BF1](https://stacks.math.columbia.edu/tag/0BF1) and
  [Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {K : Type u} [Field K] {X B P : Scheme.{u}} {f : X ⟶ Spec (.of K)}
  {b : B ⟶ Spec (.of K)} {pX : P ⟶ X} {π : P ⟶ B}

/-- **`H¹` of a product over a field is detected on two slices.** Let `P = X ×_K B`, where `X` is
quasi-compact and quasi-separated over the field `K` and `X` and `B` have only constant global
functions. Let `sX : X ⟶ P` be a section of the first projection lying over a `K`-point `b₀` of
`B`, and `sB : B ⟶ P` a section of the second projection. A class in `H¹(P, 𝒪_P)` whose pullbacks
along `sX` and `sB` vanish is zero. -/
theorem eq_zero_of_cohomologyPullback_eq_zero
    (H : IsPullback pX π f b) [QuasiCompact f] [QuasiSeparated f]
    (hf : Function.Surjective f.appTop) (hb : Function.Surjective b.appTop) {sX : X ⟶ P}
    (hsX : sX ≫ pX = 𝟙 X) {b₀ : Spec (.of K) ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P}
    (hsB : sB ≫ π = 𝟙 B) {c : Cohomology (𝟙_ P.Modules) 1}
    (hcX : sX.cohomologyPullback _ 1 c = 0) (hcB : sB.cohomologyPullback _ 1 c = 0) : c = 0 := by
  -- If `X` is empty so is `P`, and there is nothing to prove. Otherwise `Γ(X, 𝒪)` is a nonzero
  -- ring, so `K ⟶ Γ(X, 𝒪)` is injective and hence an isomorphism.
  obtain _ | _ := isEmpty_or_nonempty X
  · have : IsEmpty P := ⟨fun x ↦ isEmptyElim (pX x)⟩
    exact (subsingleton_cohomology_of_isEmpty _ 1).elim _ _
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  have hinj : Function.Injective f.appTop :=
    .of_comp_right ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.injective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2
  have : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hf⟩
  -- Transport `c` to the pullback of `𝒪_X` along `pX`, where the slice lemma applies.
  let e := pullbackObjUnitIso pX
  let c₀ := (cohomologyOnTopIso (𝟙_ P.Modules) 1).inv c
  let c' := cohomologyOnMap e.inv 1 ⊤ c₀
  have hc' : sX.cohomologyOnPullback _ 1 ⊤ c' = 0 := by
    have h₁ : sX.cohomologyOnPullback (𝟙_ P.Modules) 1 ⊤ c₀ = 0 :=
      (sX.cohomologyOnPullback_cohomologyOnTopIso_inv_eq_zero_iff _ 1 c).2 hcX
    have h₂ := ConcreteCategory.congr_hom
      (sX.cohomologyOnMap_comp_cohomologyOnPullback e.inv 1 ⊤) c₀
    simp only [ConcreteCategory.comp_apply] at h₂
    rw [h₂, h₁, map_zero]
  -- The class vanishes over `π⁻¹ V` for every affine open `V` of `B`, by flat base change.
  have hV (V : B.affineOpens) : cohomologyOnRes (𝟙_ P.Modules) 1 (le_top : π ⁻¹ᵁ V ≤ ⊤) c₀ = 0 := by
    have h := H.cohomologyOnRes_eq_zero_of_cohomologyOnPullback_eq_zero (𝟙_ X.Modules) 1 hb hsX
      hsXb hc' V.property
    have h' := congrArg (cohomologyOnMap e.hom 1 (π ⁻¹ᵁ (V : B.Opens))) h
    rw [map_zero, cohomologyOnMap_cohomologyOnRes] at h'
    rw [← h']
    simp only [c', ← ConcreteCategory.comp_apply, ← cohomologyOnMap_comp, Iso.inv_hom_id,
      cohomologyOnMap_id, ConcreteCategory.id_apply]
  -- Every function on `π⁻¹ W` comes from `W`, so the section `sB` detects the remaining class.
  have (W : B.Opens) := TauCeti.AlgebraicGeometry.isIso_app_of_isPullback_of_isIso_appTop H W
  exact sB.eq_zero_of_cohomologyOnRes_eq_zero_of_section_of_cohomologyPullback_eq_zero hsB
    (fun V : B.affineOpens ↦ (V : B.Opens)) (iSup_affineOpens_eq_top B)
    (fun _ _ ↦ (ConcreteCategory.bijective_of_isIso (π.app _)).2) c hV hcB

/-- **`H¹` of a product over a field injects into the cohomology of two slices.** With `P`, `sX`
and `sB` as in `CategoryTheory.IsPullback.eq_zero_of_cohomologyPullback_eq_zero`, the pair of
pullbacks `H¹(P, 𝒪_P) ⟶ H¹(X, sX^* 𝒪_P) × H¹(B, sB^* 𝒪_P)` is injective. -/
theorem cohomologyPullback_prod_cohomologyPullback_injective
    (H : IsPullback pX π f b) [QuasiCompact f] [QuasiSeparated f]
    (hf : Function.Surjective f.appTop) (hb : Function.Surjective b.appTop) {sX : X ⟶ P}
    (hsX : sX ≫ pX = 𝟙 X) {b₀ : Spec (.of K) ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P}
    (hsB : sB ≫ π = 𝟙 B) :
    Function.Injective ((sX.cohomologyPullback (𝟙_ P.Modules) 1).prod
      (sB.cohomologyPullback (𝟙_ P.Modules) 1)) :=
  (injective_iff_map_eq_zero _).2 fun _ hc ↦
    H.eq_zero_of_cohomologyPullback_eq_zero hf hb hsX hsXb hsB (congrArg (·.1) hc)
      (congrArg (·.2) hc)

/-- **`H¹` of a product of proper, geometrically reduced and connected schemes is detected on two
slices.** Let `P = X ×_K B` with `X` and `B` universally closed, geometrically reduced and
geometrically connected over the field `K` and `X` quasi-separated, for instance both proper and
geometrically integral. Let `sX : X ⟶ P` be a section of the first projection lying over a
`K`-point of `B`, and `sB : B ⟶ P` a section of the second projection. A class in `H¹(P, 𝒪_P)`
whose pullbacks along `sX` and `sB` vanish is zero. -/
theorem eq_zero_of_cohomologyPullback_eq_zero_of_geometricallyReduced_of_geometricallyConnected
    (H : IsPullback pX π f b) [UniversallyClosed f] [QuasiSeparated f] [GeometricallyReduced f]
    [GeometricallyConnected f] [UniversallyClosed b] [GeometricallyReduced b]
    [GeometricallyConnected b] {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X)
    {b₀ : Spec (.of K) ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B)
    {c : Cohomology (𝟙_ P.Modules) 1} (hcX : sX.cohomologyPullback _ 1 c = 0)
    (hcB : sB.cohomologyPullback _ 1 c = 0) : c = 0 := by
  have : IsIso f.appTop := f.isIso_appTop_of_geometricallyReduced_of_geometricallyConnected
  have : IsIso b.appTop := b.isIso_appTop_of_geometricallyReduced_of_geometricallyConnected
  exact H.eq_zero_of_cohomologyPullback_eq_zero (ConcreteCategory.bijective_of_isIso f.appTop).2
    (ConcreteCategory.bijective_of_isIso b.appTop).2 hsX hsXb hsB hcX hcB

end CategoryTheory.IsPullback
