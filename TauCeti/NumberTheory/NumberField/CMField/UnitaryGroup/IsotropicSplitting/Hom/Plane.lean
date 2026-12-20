/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker.Plane
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Target

/-!
# The splitting of a space of maps over a hyperbolic plane space

Let `A` split a framed hermitian space `S′` over `S` along `p` and `X` split `T′` over `T` along
`q`. The maps `k_X ξ kCoord_A` and `l_X ξ lCoord_A`, for `q × p` matrices `ξ`, span `q × p`
hyperbolic planes in `Hom(S′, T′)`, and `Hom(S′, T′)` splits over the orthogonal sum
`H_{q × p} ⊕ Hom(S, T)` of these planes and `Hom(S, T)`.

## Main definitions

* `TauCeti.IsotropicSplitting.homPlane`: the splitting of `Hom(S′, T′)` over
  `H_{q × p} ⊕ Hom(S, T)`, built from `TauCeti.IsotropicSplitting.kroneckerPlane`.

## Main results

* `TauCeti.IsotropicSplitting.homPlane_ι_mul_removeHyperbolic_l`,
  `TauCeti.IsotropicSplitting.homPlane_ι_mul_removeHyperbolic_k`,
  `TauCeti.IsotropicSplitting.homPlane_ι_mul_removeHyperbolic_ι`: followed by the splitting that
  removes the planes, the frames of `homPlane` are `k_X ⊗ kCoord_Aᵀ` and `l_X ⊗ lCoord_Aᵀ` and its
  core embedding is `ι_X ⊗ ιCoord_Aᵀ`.
* `TauCeti.IsotropicSplitting.homSource_comp_homTarget_ι`,
  `TauCeti.IsotropicSplitting.homTarget_comp_homSource_ι`: the splittings of `Hom(S′, T′)` induced
  by `A` and then `X`, or by `X` and then `A`, have the same core embedding `ι_X ⊗ ιCoord_Aᵀ`.
* `homSource_comp_homTarget_k_gram_homPlane_comp_removeHyperbolic_k_eq_zero`,
  `homTarget_comp_homSource_k_gram_homPlane_comp_swap_removeHyperbolic_k_eq_zero`:
  with the planes removed with `k` the second copy of `q × p`, the frame `k` is orthogonal to the
  frame `k` of the splittings induced by `A` and then `X`; with `k` the first copy, to the frame `k`
  of the splittings induced by `X` and then `A`.
* `TauCeti.IsotropicSplitting.homPlane_coreVec_removeHyperbolic_lVec`,
  `TauCeti.IsotropicSplitting.homPlane_coreVec_removeHyperbolic_kVec`: the vectors of the planes,
  carried into `Hom(S′, T′)`, are the vectors `k_X α kCoord_A` and `l_X α lCoord_A` of the
  splittings induced by `A` and by `X`.

## References

Ported from `New.Exchange.planeSplitting` and the frame computations of
`New.Exchange.lineTerm_eq_comp_zeroTerm` in `src/Lib/SiegelWeil/Tower/LineTerms.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), where they are stated for one line in each
space (`p = q = Unit`); here the frames have any rank.
-/

public section
noncomputable section

open Matrix NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram p)
  (X : IsotropicSplitting T'.gram T.gram q)

/-! ### The splitting of `Hom(S′, T′)` over a hyperbolic plane space -/

section Plane

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)

/-- The splitting of `Hom(S′, T′)` over the orthogonal sum `H_{q × p} ⊕ Hom(S, T)` of the
hyperbolic space spanned by the maps `k_X ξ kCoord_A` and `l_X ξ lCoord_A` and of `Hom(S, T)`,
whose frames are given in `TauCeti.IsotropicSplitting.kroneckerPlane`. -/
def homPlane :
    IsotropicSplitting (S'.hom T').gram
      ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum (S.hom T)).gram
      ((q × n ⊕ q × p) ⊕ m × p) :=
  (A.kroneckerPlane X).copy (gram_hom S' T') (by rw [gram_sum, gram_hyperbolic, gram_hom])

/-- The frame `k` of `homPlane` is that of `TauCeti.IsotropicSplitting.kroneckerPlane`. -/
@[simp] theorem homPlane_k : (A.homPlane X hc hε).k = (A.kroneckerPlane X).k := by
  rw [homPlane, copy_k]

/-- The frame `l` of `homPlane` is that of `TauCeti.IsotropicSplitting.kroneckerPlane`. -/
@[simp] theorem homPlane_l : (A.homPlane X hc hε).l = (A.kroneckerPlane X).l := by
  rw [homPlane, copy_l]

/-- The core embedding of `homPlane` is that of `TauCeti.IsotropicSplitting.kroneckerPlane`. -/
@[simp] theorem homPlane_ι : (A.homPlane X hc hε).ι = (A.kroneckerPlane X).ι := by
  rw [homPlane, copy_ι]

/-- The frame `l` of the splitting that removes the planes, carried into `Hom(S′, T′)` by
`homPlane`, is `k_X ⊗ kCoord_Aᵀ`: the first copy of `q × p` spans the maps `k_X ξ kCoord_A`. -/
theorem homPlane_ι_mul_removeHyperbolic_l :
    (A.homPlane X hc hε).ι * (removeHyperbolic hc hε (S.hom T) (q × p)).l = X.k ⊗ₖ A.kCoordᵀ := by
  rw [homPlane_ι, removeHyperbolic_l, ← removePlanes_l (q × p)
    (gram_hom S T ▸ (S.hom T).isHermitian_gram) (gram_hom S T ▸ (S.hom T).isUnit_gram)]
  exact A.kroneckerPlane_ι_mul_removePlanes_l X _ _

/-- The frame `k` of the splitting that removes the planes, carried into `Hom(S′, T′)` by
`homPlane`, is `l_X ⊗ lCoord_Aᵀ`: the second copy of `q × p` spans the maps `l_X ξ lCoord_A`. -/
theorem homPlane_ι_mul_removeHyperbolic_k :
    (A.homPlane X hc hε).ι * (removeHyperbolic hc hε (S.hom T) (q × p)).k = X.l ⊗ₖ A.lCoordᵀ := by
  rw [homPlane_ι, removeHyperbolic_k, ← removePlanes_k (q × p)
    (gram_hom S T ▸ (S.hom T).isHermitian_gram) (gram_hom S T ▸ (S.hom T).isUnit_gram)]
  exact A.kroneckerPlane_ι_mul_removePlanes_k X _ _

/-- The core embedding of the splitting that removes the planes, carried into `Hom(S′, T′)` by
`homPlane`, is `ι_X ⊗ ιCoord_Aᵀ`: the inclusion of `Hom(S, T)` into `Hom(S′, T′)`. -/
theorem homPlane_ι_mul_removeHyperbolic_ι :
    (A.homPlane X hc hε).ι * (removeHyperbolic hc hε (S.hom T) (q × p)).ι = X.ι ⊗ₖ A.ιCoordᵀ := by
  rw [homPlane_ι, removeHyperbolic_ι, ← removePlanes_ι (q × p)
    (gram_hom S T ▸ (S.hom T).isHermitian_gram) (gram_hom S T ▸ (S.hom T).isUnit_gram)]
  exact A.kroneckerPlane_ι_mul_removePlanes_ι X _ _

/-- The splitting of `Hom(S′, T′)` induced by `A` followed by the splitting of `Hom(S, T′)` induced
by `X` has core embedding `ι_X ⊗ ιCoord_Aᵀ`. -/
theorem homSource_comp_homTarget_ι :
    ((A.homSource T').comp (X.homTarget S)).ι = X.ι ⊗ₖ A.ιCoordᵀ := by
  simpa only [comp_ι, homSource_ι, homTarget_ι, kroneckerSource_ι, kroneckerTarget_ι] using
    A.kroneckerSource_comp_kroneckerTarget_ι X T'.isHermitian_gram T'.isUnit_gram

/-- The splitting of `Hom(S′, T′)` induced by `X` followed by the splitting of `Hom(S′, T)` induced
by `A` has core embedding `ι_X ⊗ ιCoord_Aᵀ`. -/
theorem homTarget_comp_homSource_ι :
    ((X.homTarget S').comp (A.homSource T)).ι = X.ι ⊗ₖ A.ιCoordᵀ := by
  simpa only [comp_ι, homSource_ι, homTarget_ι, kroneckerSource_ι, kroneckerTarget_ι] using
    A.kroneckerTarget_comp_kroneckerSource_ι X

/-- The frame `k` of `homPlane` followed by the splitting that removes the planes is orthogonal to
the frame `k` of the splitting induced by `A` followed by the splitting induced by `X`. -/
theorem homSource_comp_homTarget_k_gram_homPlane_comp_removeHyperbolic_k_eq_zero :
    ((A.homSource T').comp (X.homTarget S)).kᴴ * (S'.hom T').gram *
      ((A.homPlane X hc hε).comp (removeHyperbolic hc hε (S.hom T) (q × p))).k = 0 := by
  simpa only [comp_k, homSource_k, homSource_ι, homTarget_k, kroneckerSource_k, kroneckerSource_ι,
    kroneckerTarget_k, homPlane_k, homPlane_ι, removeHyperbolic_k, removePlanes_k, gram_hom] using
    A.kroneckerSource_comp_kroneckerTarget_k_gram_kroneckerPlane_comp_removePlanes_k_eq_zero X
      (gram_hom S T ▸ (S.hom T).isHermitian_gram) (gram_hom S T ▸ (S.hom T).isUnit_gram)
      T'.isHermitian_gram T'.isUnit_gram

/-- The frame `k` of `homPlane` followed by the splitting that removes the planes with its frames
exchanged is orthogonal to the frame `k` of the splitting induced by `X` followed by the splitting
induced by `A`. -/
theorem homTarget_comp_homSource_k_gram_homPlane_comp_swap_removeHyperbolic_k_eq_zero :
    ((X.homTarget S').comp (A.homSource T)).kᴴ * (S'.hom T').gram *
      ((A.homPlane X hc hε).comp (removeHyperbolic hc hε (S.hom T) (q × p)).swap).k = 0 := by
  simpa only [comp_k, homSource_k, homTarget_k, homTarget_ι, kroneckerSource_k, kroneckerTarget_k,
    kroneckerTarget_ι, homPlane_k, homPlane_ι, swap_k, removeHyperbolic_l, removePlanes_l,
    gram_hom] using
    kroneckerTarget_comp_kroneckerSource_k_gram_kroneckerPlane_comp_swap_removePlanes_k_eq_zero A X
      (gram_hom S T ▸ (S.hom T).isHermitian_gram) (gram_hom S T ▸ (S.hom T).isUnit_gram)

end Plane

/-! ### The vectors of the plane -/

section PlaneVectors

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)

/-- The vector of the core of `homPlane` at the vector `x⁻¹ l α` of the plane, with the planes
removed with `l` the first copy of `q × p`, is the vector of the splitting of `Hom(S′, T′)` induced
by `A` along its frame `l` at `k_X α`: both are the map `k_X α kCoord_A` in adelic coordinates. -/
theorem homPlane_coreVec_removeHyperbolic_lVec
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    (A.homPlane X hc hε).coreVec
        ((removeHyperbolic hc hε (S.hom T) (q × p)).lVec (adelicUncurry E q p α)) =
      (A.homSource T').lVec
        (adelicUncurry E m' p
          (X.k.map (algebraMap E _) * α.1, X.k.map (algebraMap E _) * α.2)) := by
  simp only [lVec_apply, coreVec_apply, infiniteSplitting_ι, finiteSplitting_ι, infiniteSplitting_l,
    finiteSplitting_l, mulVec_mulVec, homSource_l, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _), ← Matrix.map_mul,
    homPlane_ι_mul_removeHyperbolic_l, mulVec_inv_frame_hom_mul_map_kronecker]
  simp [Matrix.mul_assoc]

/-- The vector of the core of `homPlane` at the vector `x⁻¹ k α` of the plane, with the planes
removed with `k` the second copy of `q × p`, is the vector of the splitting of `Hom(S′, T′)`
induced by `X` along its frame `l` at `α lCoord_A`: both are the map `l_X α lCoord_A` in adelic
coordinates. -/
theorem homPlane_coreVec_removeHyperbolic_kVec
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    (A.homPlane X hc hε).coreVec
        ((removeHyperbolic hc hε (S.hom T) (q × p)).kVec (adelicUncurry E q p α)) =
      (X.homTarget S').lVec (adelicUncurry E q n' (α.1 * A.lCoord.map (algebraMap E _),
        α.2 * A.lCoord.map (algebraMap E _))) := by
  -- Write `homTarget_l = X.l ⊗ 1` as `X.l ⊗ 1ᵀ`, the shape `P ⊗ Qᵀ` of
  -- `mulVec_inv_frame_hom_mul_map_kronecker`.
  have h₁ : X.l ⊗ₖ (1 : Matrix n' n' E) = X.l ⊗ₖ (1 : Matrix n' n' E)ᵀ := by rw [transpose_one]
  simp only [lVec_apply, coreVec_apply, kVec_apply, infiniteSplitting_ι, finiteSplitting_ι,
    infiniteSplitting_k, finiteSplitting_k, infiniteSplitting_l, finiteSplitting_l, mulVec_mulVec,
    homTarget_l, h₁, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _),
    ← Matrix.map_mul, homPlane_ι_mul_removeHyperbolic_k, mulVec_inv_frame_hom_mul_map_kronecker]
  simp [Matrix.mul_assoc]

end PlaneVectors

end IsotropicSplitting

end TauCeti
