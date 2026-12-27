/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-!
# Cohomology of a product over a field, twisted from the second factor

Let `K` be a field, `f : X ⟶ Spec K` proper, `b : B ⟶ Spec K` any scheme over `K`, and
`P = X ×_K B` with projections `pX : P ⟶ X` and `π : P ⟶ B`. For a coherent module `M` on `X` and
a finite locally free sheaf `E` on `B`, flat base change and the projection formula give
`Rⁿ π_* (pX^* M ⊗ π^* E) ≅ Hⁿ(X, M) ⊗_K E`, a finite direct sum of copies of `E`. So if `E` has no
nonzero global section, neither has this higher direct image, and every class in
`Hⁿ(P, pX^* M ⊗ π^* E)` vanishes over the inverse image of every affine open of `B`:

* `CategoryTheory.IsPullback.eq_zero_of_hom_higherDirectImage_tensor`: `Rⁿ π_* (pX^* M ⊗ π^* E)`
  has no nonzero global section;
* `AlgebraicGeometry.Scheme.Hom.cohomologyOnRes_eq_zero_of_forall_hom_eq_zero`:
  if `Rⁿ g_* N` has no nonzero global section, every class of `Hⁿ(P, N)` restricts to zero over the
  inverse image of an affine open of the target;
* `AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback_eq_zero_of_comp_apply_eq`:
  such a class is killed by pullback along a morphism contained in one fibre.

These statements prove the vanishing of the cohomology of a nontrivial translation-invariant line
bundle on an abelian variety.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3.
* D. Mumford, *Abelian Varieties*, §8.
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules Scheme.Hom

section LocalToGlobal

variable {P B X : Scheme.{u}}

/-- If `Rⁿ g_* N` has no nonzero global section, then every class of `Hⁿ(P, N)` restricts to zero
over the inverse image of every affine open of the target. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.cohomologyOnRes_eq_zero_of_forall_hom_eq_zero
    (g : P ⟶ B) [QuasiCompact g] [QuasiSeparated g] (N : P.Modules) [N.IsQuasicoherent] (n : ℕ)
    (h : ∀ φ : 𝟙_ B.Modules ⟶ (g.higherDirectImage n).obj N, φ = 0) (c : cohomologyOn N n ⊤)
    {V : B.Opens} (hV : IsAffineOpen V) :
    cohomologyOnRes N n (le_top : g ⁻¹ᵁ V ≤ ⊤) c = 0 := by
  let S := ((g.higherDirectImagePresheafToSheaf n).app N).app (op ⊤)
    ((g.higherDirectImagePresheafToPresheafIso N n).inv.app (op ⊤) c)
  have hS : S = 0 := by
    exact ((Equiv.symm_apply_eq _).mp
      (h (((g.higherDirectImage n).obj N).unitHomEquivTop.symm S))).trans (unitHomEquivTop_zero _)
  apply (g.higherDirectImageSectionsAddEquiv N n hV).injective
  have h₁ := PresheafOfModules.naturality_apply
    ((g.higherDirectImagePresheafToSheaf n).app N) (homOfLE (le_top : V ≤ ⊤)).op
  have h₂ := NatTrans.naturality_apply
    (g.higherDirectImagePresheafToPresheafIso N n).inv (homOfLE (le_top : V ≤ ⊤)).op
  rw [higherDirectImageSectionsAddEquiv_eq_presheafToSheaf, map_zero]
  refine ((congrArg _ (h₂ c)).trans (h₁ _)).trans ?_
  exact (congrArg _ hS).trans (map_zero _)

/-- A class of `Hⁿ(P, N)` which vanishes over the inverse image of every affine open of `B` is
killed by pullback along every morphism `s : X ⟶ P` such that `s ≫ g` is constant. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.cohomologyOnPullback_eq_zero_of_comp_apply_eq
    (g : P ⟶ B) (N : P.Modules) (n : ℕ) {c : cohomologyOn N n ⊤}
    (hc : ∀ V : B.Opens, IsAffineOpen V → cohomologyOnRes N n (le_top : g ⁻¹ᵁ V ≤ ⊤) c = 0)
    (s : X ⟶ P) (b₀ : B) (hs : ∀ x, g (s x) = b₀) :
    s.cohomologyOnPullback N n ⊤ c = 0 := by
  obtain ⟨V₀, hV₀, hmem, -⟩ := exists_isAffineOpen_mem_and_subset (x := b₀) (U := ⊤) trivial
  have htop : s ⁻¹ᵁ g ⁻¹ᵁ V₀ = ⊤ := by
    refine top_le_iff.1 fun x _ ↦ ?_
    rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_preimage, hs]
    exact hmem
  have e := ConcreteCategory.congr_hom
    (cohomologyOnRes_comp_cohomologyOnPullback s N n (le_top : g ⁻¹ᵁ V₀ ≤ ⊤)) c
  simp only [ConcreteCategory.comp_apply] at e
  rw [hc V₀ hV₀, map_zero] at e
  -- Both opens are all of `X`, so the restriction between them is invertible.
  have e₃ := congrArg (cohomologyOnRes ((pullback s).obj N) n
    (U := s ⁻¹ᵁ ⊤) (le_top.trans htop.ge)) e
  rw [map_zero, ← ConcreteCategory.comp_apply, cohomologyOnRes_comp, cohomologyOnRes_refl] at e₃
  exact e₃.symm

end LocalToGlobal

/-- An additive functor `F` on `K`-modules sends every finite-dimensional space to an object without
nonzero morphisms from `T`, as soon as this holds for `F(K)`. -/
private theorem eq_zero_of_hom_obj_of_finite {K : Type u} [Field K] {C : Type*} [Category* C]
    [Preadditive C] (F : ModuleCat.{u} K ⥤ C) [F.Additive] {T : C}
    (h : ∀ φ : T ⟶ F.obj (ModuleCat.of K K), φ = 0) (W : ModuleCat.{u} K) [Module.Finite K W]
    (φ : T ⟶ F.obj W) : φ = 0 := by
  let e := Module.finBasis K W
  have hid : 𝟙 W = ∑ i, ModuleCat.ofHom (e.coord i) ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton K W (e i)) := by
    ext x
    simp [ModuleCat.hom_sum, LinearMap.sum_apply, e.sum_repr]
  rw [← Category.comp_id φ, ← F.map_id, hid, F.map_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [F.map_comp, ← Category.assoc, h (φ ≫ F.map (ModuleCat.ofHom (e.coord i))), Limits.zero_comp]

variable {K : Type u} [Field K] {X B P : Scheme.{u}} {f : X ⟶ Spec (.of K)}
  {b : B ⟶ Spec (.of K)} {pX : P ⟶ X} {π : P ⟶ B} (H : IsPullback pX π f b)

include H in
/-- **Global sections of a twisted higher direct image.** Let `P = X ×_K B` with `X` proper over
the field `K`, `M` a coherent module on `X` and `E` a finite locally free sheaf on `B` without
nonzero global sections. Then `Rⁿ π_* (pX^* M ⊗ π^* E)`, a finite direct sum of copies of `E`, has
no nonzero global section. -/
theorem _root_.CategoryTheory.IsPullback.eq_zero_of_hom_higherDirectImage_tensor [IsProper f]
    (M : X.Modules) [M.IsFinitePresentation] (E : FiniteLocallyFreeSheaf B)
    (hE : ∀ s : 𝟙_ B.Modules ⟶ E.obj, s = 0) (n : ℕ)
    (φ : 𝟙_ B.Modules ⟶ (π.higherDirectImage n).obj
      ((pullback pX).obj M ⊗ (pullback π).obj E.obj)) : φ = 0 := by
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let : MonoidalPreadditive B.Modules := TauCeti.SheafOfModules.monoidalPreadditive B.sheaf
  have : IsProper (X ↘ Spec (.of K)) := ‹IsProper f›
  have := finite_cohomology_of_isProper K M n
  have hβ := H.isIso_higherDirectImageBaseChange_app n M
  have : (Scheme.Modules.pullback b).Additive :=
    (Scheme.Modules.pullback b).additive_of_preserves_binary_products
  have : (tilde.functor (.of K)).Additive := tilde.adjunction.left_adjoint_additive
  let F : ModuleCat.{u} K ⥤ B.Modules :=
    tilde.functor (.of K) ⋙ Scheme.Modules.pullback b ⋙ tensorLeft E.obj
  have : F.Additive := inferInstance
  -- The value of `F` at the one-dimensional space is `E`.
  let e₁ : F.obj (ModuleCat.of K K) ≅ E.obj :=
    (tensorLeft E.obj).mapIso ((Scheme.Modules.pullback b).mapIso (tildeSelf (R := .of K)) ≪≫
      Scheme.Modules.pullbackObjUnitIso b) ≪≫ ρ_ _
  -- The value of `F` at `Hⁿ(X, M)` is the twisted higher direct image.
  let e₂ : F.obj (ModuleCat.of K (Cohomology M n)) ≅ (π.higherDirectImage n).obj
      ((Scheme.Modules.pullback pX).obj M ⊗ (Scheme.Modules.pullback π).obj E.obj) :=
    (tensorLeft E.obj).mapIso ((Scheme.Modules.pullback b).mapIso
      (M.tildeCohomologyIsoHigherDirectImage K n) ≪≫
        @asIso _ _ _ _ ((higherDirectImageBaseChange H.w n).app M) hβ) ≪≫
    (FiniteLocallyFreeSheaf.higherDirectImageTensorLeftIso π E n).app _ ≪≫
    (π.higherDirectImage n).mapIso
      (eqToIso (congrArg (· ⊗ _) (FiniteLocallyFreeSheaf.pullback_obj_obj π E)) ≪≫ β_ _ _)
  have h := eq_zero_of_hom_obj_of_finite F (T := 𝟙_ B.Modules)
    (fun ψ ↦ by simpa using hE (ψ ≫ e₁.hom)) (ModuleCat.of K (Cohomology M n)) (φ ≫ e₂.inv)
  simpa using h

end TauCeti.AlgebraicGeometry
