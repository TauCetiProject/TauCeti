/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.ClosedImmersion
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.Thickening.Affine

/-!
# Exact lifts of vector bundles along a square-zero thickening

Let `i : X ⟶ S` be a closed immersion with ideal sheaf `J`. An `𝒪_S`-module `M` for
which `M ⊗ J ⟶ M` is a monomorphism is an exact lift of `i_* i^* M`, in the sense of
`CategoryTheory.NatTrans.IsExactLift`; see `AlgebraicGeometry.Scheme.Modules.isExactLift_iff`.

Let `J ^ 2 = 0`. If `i^* M` is a vector bundle, then `M` is a vector bundle as soon as `M ⊗ J ⟶ M`
is a monomorphism. Indeed `M` is quasi-coherent, being an extension of `i_* i^* M` by
`M ⊗ J ≅ i_* i^* M ⊗ J`. On an affine open, `i^* M` has a lift `F` to a vector bundle, the
isomorphism `i^* F ≅ i^* M` lifts to a morphism `F ⟶ M`, and a morphism of exact lifts along a
square-zero thickening is an isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_mono_tensorSheafι`: local freeness of
  exact lifts.

## References

* [Stacks Project, Section 08KY](https://stacks.math.columbia.edu/tag/08KY), deformations of
  modules along first-order thickenings.
* R. Hartshorne, *Deformation Theory*, Graduate Texts in Mathematics 257, Sections 2 and 7.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Scheme.Modules
  TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

namespace Modules

variable {X S : Scheme.{u}} {i : X ⟶ S} [IsClosedImmersion i]

/-- `isFiniteLocallyFree_of_mono_tensorSheafι` over an affine base. -/
private theorem isFiniteLocallyFree_of_mono_tensorSheafι_of_isAffine [IsAffine S]
    (hi : i.ker ^ 2 = ⊥) (M : S.Modules) [M.IsQuasicoherent] [Mono (i.ker.tensorSheafι M)]
    (hM : isFiniteLocallyFree X ((pullback i).obj M)) : isFiniteLocallyFree S M := by
  obtain ⟨F, ⟨e⟩⟩ := FiniteLocallyFreeSheaf.exists_lift_of_isNilpotent_ker i ⟨2, hi⟩ ⟨_, hM⟩
  obtain ⟨f, hf⟩ := pullback_map_surjective_of_isClosedImmersion i F.property (M := M) e.hom
  have := F.obj.isQuasicoherent_of_isFiniteLocallyFree F.property
  have := F.property.1
  have := F.property.2
  have h₁ := isExactLift_of_isIso (i := i) F.obj e.hom
  have h₂ := isExactLift_of_isIso (i := i) M (𝟙 _)
  have : IsIso f := h₁.isIso_of_comp_eq h₂
    (IdealSheafData.isSquareZero_tensorSheafιNatTrans hi) (by
      rw [← Adjunction.homEquiv_naturality_left, hf, Category.comp_id])
  exact (isFiniteLocallyFree S).prop_of_iso (asIso f) F.property

/-- **Local freeness of exact lifts.** Let `i : X ⟶ S` be a closed immersion whose ideal sheaf `J`
satisfies `J ^ 2 = ⊥`, and `M` an `𝒪_S`-module for which `M ⊗ J ⟶ M` is a monomorphism. If `i^* M`
is finite locally free, then so is `M`. -/
theorem isFiniteLocallyFree_of_mono_tensorSheafι (hi : i.ker ^ 2 = ⊥) (M : S.Modules)
    [Mono (i.ker.tensorSheafι M)]
    (hM : isFiniteLocallyFree X ((pullback i).obj M)) : isFiniteLocallyFree S M := by
  -- `M` is quasi-coherent, being an extension of `i_* i^* M` by `M ⊗ J ≅ i_* i^* M ⊗ J`
  have : M.IsQuasicoherent := by
    have := ((pullback i).obj M).isQuasicoherent_of_isFiniteLocallyFree hM
    have h := isExactLift_of_isIso (i := i) M (𝟙 _)
    exact (isQuasicoherent S).prop_X₂_of_shortExact h.shortExact
      ((isQuasicoherent S).prop_of_iso
        (@asIso _ _ _ _ _ (h.isIso_map (IdealSheafData.isSquareZero_tensorSheafιNatTrans hi))).symm
        (inferInstanceAs
          ((pushforward i).obj ((pullback i).obj M) ⊗ i.ker.sheaf).IsQuasicoherent))
      (inferInstanceAs ((pushforward i).obj ((pullback i).obj M)).IsQuasicoherent)
  refine (isFiniteLocallyFree_iff_forall_pullback S.affineCover M).2 fun k ↦ ?_
  let j := S.affineCover.f k
  let K := i.ker.comap j
  -- the closed subscheme of the chart cut out by `K` maps to `X`
  let l : K.subscheme ⟶ X := IsClosedImmersion.lift i (K.subschemeι ≫ j)
    (IdealSheafData.le_map_iff_comap_le.2 le_rfl)
  have hl : l ≫ i = K.subschemeι ≫ j := IsClosedImmersion.lift_fac _ _ _
  have hK : K.subschemeι.ker = K := K.ker_subschemeι
  have : Mono (K.subschemeι.ker.tensorSheafι ((pullback j).obj M)) := by
    rw [hK]
    exact i.ker.mono_tensorSheafι_pullback_of_flat j M
  refine isFiniteLocallyFree_of_mono_tensorSheafι_of_isAffine (i := K.subschemeι)
    (by rw [hK, ← IdealSheafData.comap_pow, hi, IdealSheafData.comap_bot]) _ ?_
  exact (isFiniteLocallyFree _).prop_of_iso ((pullbackCompIsoOfCommSq ⟨hl⟩).app M)
    (isFiniteLocallyFree_pullback l hM)

end Modules
end AlgebraicGeometry.Scheme
