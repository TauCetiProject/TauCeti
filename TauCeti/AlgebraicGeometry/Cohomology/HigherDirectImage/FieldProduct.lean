/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Flat
import TauCeti.AlgebraicGeometry.Modules.Pullback.FieldBase

/-!
# Cohomology of a product with a scheme over a field, over affine opens

Let `K` be a field, `f : X ⟶ Spec K` quasi-compact and quasi-separated, `b : B ⟶ Spec K` any
scheme over `K`, and `P = X ×_K B` with projections `pX : P ⟶ X` and `π : P ⟶ B`. For a
quasi-coherent module `M` on `X`, flat base change identifies `Rⁿ π_* pX^* M` with the pullback
along `b` of the `K`-vector space `Hⁿ(X, M)`. When `b` is surjective on global functions (for
instance when `B` is geometrically reduced, geometrically connected and proper over `K`), every
global section of such a pullback comes from `Hⁿ(X, M)`, so every class on `P` is, over each
affine open `V` of `B`, the pullback of one class on `X`:

* `CategoryTheory.IsPullback.exists_cohomologyOnRes_eq_cohomologyOnPullback`: for every
  `c ∈ Hⁿ(P, pX^* M)` there is `w ∈ Hⁿ(X, M)` with `c|_{π⁻¹ V} = (pX^* w)|_{π⁻¹ V}` for every
  affine open `V` of `B`.
* `CategoryTheory.IsPullback.cohomologyOnRes_eq_zero_of_cohomologyOnPullback_eq_zero`: if moreover
  `c` vanishes along a section `X ⟶ P` of `pX` lying over a `K`-point of `B`, then `c` vanishes on
  `π⁻¹ V` for every affine open `V` of `B`.

The second statement supplies part of the Künneth input of the openness step in the theorem of the
cube, the vanishing over each affine open of the base: a class which is trivial on one slice
`X × {b₀}` is trivial over every affine open of the base.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3.
* D. Mumford, *Abelian Varieties*, §5 and §10.
* [The Stacks Project, Tag 0BED](https://stacks.math.columbia.edu/tag/0BED).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules Scheme.Hom

variable {K : Type u} [Field K] {X B P : Scheme.{u}} {f : X ⟶ Spec (.of K)}
  {b : B ⟶ Spec (.of K)} {pX : P ⟶ X} {π : P ⟶ B} (H : IsPullback pX π f b)
  [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)

include H in
/-- **Cohomology of a product over a field, over affine opens.** Let `P = X ×_K B` with
projections `pX` and `π`, where `X` is quasi-compact and quasi-separated over the field `K` and
`B ⟶ Spec K` is surjective on global functions. Every class `c ∈ Hⁿ(P, pX^* M)` agrees, over the
inverse image of every affine open `V` of `B`, with the pullback of one class `w ∈ Hⁿ(X, M)`. -/
theorem _root_.CategoryTheory.IsPullback.exists_cohomologyOnRes_eq_cohomologyOnPullback
    (hb : Function.Surjective b.appTop) (c : cohomologyOn ((pullback pX).obj M) n ⊤) :
    ∃ w : cohomologyOn M n ⊤, ∀ V : B.Opens, IsAffineOpen V →
      cohomologyOnRes _ n (le_top : π ⁻¹ᵁ V ≤ ⊤) c =
        cohomologyOnRes _ n (U := π ⁻¹ᵁ V) (V := pX ⁻¹ᵁ ⊤) le_top
          (pX.cohomologyOnPullback M n ⊤ w) := by
  -- Read `c` as a global section `S` of `Rⁿ π_* pX^* M`, transport it back along the flat base
  -- change isomorphism `β`, and write the result as the pullback of a section of `Rⁿ f_* M`, that
  -- is, of a class `w`.
  have : QuasiCompact π := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated π := MorphismProperty.of_isPullback H inferInstance
  have := H.isIso_higherDirectImageBaseChange_app n M
  let β := (higherDirectImageBaseChange H.w n).app M
  let S := ((π.higherDirectImagePresheafToSheaf n).app _).app (op ⊤)
    ((π.higherDirectImagePresheafToPresheafIso ((pullback pX).obj M) n).inv.app (op ⊤) c)
  have hβ : Function.Bijective (β.app ⊤) := (ConcreteCategory.isIso_iff_bijective _).1
    (Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤)
  obtain ⟨s, hs⟩ := hβ.2 S
  obtain ⟨t, rfl⟩ := b.pullbackSections_surjective_of_appTop_surjective _ hb s
  obtain ⟨w, rfl⟩ := (f.higherDirectImageSectionsAddEquiv M n (isAffineOpen_top _)).surjective t
  refine ⟨w, fun V hV ↦ (π.higherDirectImageSectionsAddEquiv _ n hV).injective ?_⟩
  have hVU : V ≤ b ⁻¹ᵁ ⊤ := le_top
  refine Eq.trans ?_
    (higherDirectImageBaseChange_app_app_pullbackSectionsLE_sectionsAddEquiv H.w n M
      (isAffineOpen_top _) hV hVU w)
  -- Restriction from `π⁻¹ ⊤` to `π⁻¹ V` commutes with the passage from cohomology to sections of
  -- the sheafification.
  have h₁ := PresheafOfModules.naturality_apply
    ((π.higherDirectImagePresheafToSheaf n).app ((pullback pX).obj M)) (homOfLE hVU).op
  have h₂ := NatTrans.naturality_apply
    (π.higherDirectImagePresheafToPresheafIso ((pullback pX).obj M) n).inv (homOfLE hVU).op
  rw [higherDirectImageSectionsAddEquiv_eq_presheafToSheaf, pullbackSectionsLE_apply]
  refine ((congrArg _ (h₂ c)).trans (h₁ _)).trans ?_
  exact (congrArg _ hs.symm).trans
    (PresheafOfModules.naturality_apply β.val (homOfLE hVU).op _).symm

include H in
/-- **Vanishing on a slice forces vanishing over affine opens.** Let `P = X ×_K B` as in
`CategoryTheory.IsPullback.exists_cohomologyOnRes_eq_cohomologyOnPullback`, and let `s : X ⟶ P` be
a section of `pX` lying over a `K`-point `b₀` of `B`, that is, the slice `X × {b₀}`. A class
`c ∈ Hⁿ(P, pX^* M)` whose pullback along `s` vanishes restricts to zero over the inverse image of
every affine open of `B`. -/
theorem _root_.CategoryTheory.IsPullback.cohomologyOnRes_eq_zero_of_cohomologyOnPullback_eq_zero
    (hb : Function.Surjective b.appTop) {s : X ⟶ P} (hs : s ≫ pX = 𝟙 X)
    {b₀ : Spec (.of K) ⟶ B} (hsb : s ≫ π = f ≫ b₀) {c : cohomologyOn ((pullback pX).obj M) n ⊤}
    (hc : s.cohomologyOnPullback _ n ⊤ c = 0) {V : B.Opens} (hV : IsAffineOpen V) :
    cohomologyOnRes _ n (le_top : π ⁻¹ᵁ V ≤ ⊤) c = 0 := by
  obtain ⟨w, hw⟩ := H.exists_cohomologyOnRes_eq_cohomologyOnPullback M n hb c
  suffices w = 0 by rw [hw V hV, this, map_zero, map_zero]
  -- Restrict to `π⁻¹ V₀` for an affine open `V₀` containing the point `b₀`; the slice lies in it.
  obtain ⟨V₀, hV₀, hmem, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := b₀ default) (U := ⊤) trivial
  have htop : s ⁻¹ᵁ π ⁻¹ᵁ V₀ = ⊤ := by
    refine top_le_iff.1 fun x _ ↦ ?_
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.mem_preimage, hsb,
      Scheme.Hom.comp_apply, Subsingleton.elim (f x) default]
    exact hmem
  have e₁ := ConcreteCategory.congr_hom
    (cohomologyOnRes_comp_cohomologyOnPullback s _ n (le_top : π ⁻¹ᵁ V₀ ≤ ⊤)) c
  have e₂ := ConcreteCategory.congr_hom
    (cohomologyOnRes_comp_cohomologyOnPullback s ((pullback pX).obj M) n (U := π ⁻¹ᵁ V₀)
      (V := pX ⁻¹ᵁ ⊤) le_top)
    (pX.cohomologyOnPullback M n ⊤ w)
  simp only [ConcreteCategory.comp_apply] at e₁ e₂
  rw [hc, map_zero, hw V₀ hV₀, e₂] at e₁
  -- Both opens are all of `X`, so the restriction between them is invertible.
  have e₃ := congrArg (cohomologyOnRes ((pullback s).obj ((pullback pX).obj M)) n
    (U := s ⁻¹ᵁ pX ⁻¹ᵁ ⊤) (le_top.trans htop.ge)) e₁
  rw [map_zero, ← ConcreteCategory.comp_apply, cohomologyOnRes_comp, cohomologyOnRes_refl] at e₃
  refine cohomologyOnPullback_comp_cohomologyOnPullback_injective hs M n ⊤ ?_
  rw [ConcreteCategory.comp_apply, map_zero]
  exact e₃

end TauCeti.AlgebraicGeometry
