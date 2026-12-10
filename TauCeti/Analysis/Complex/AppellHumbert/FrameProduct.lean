/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.RiemannRelation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.Analysis.Complex.Circle.BigOperators

/-!
# Theta products along a tight frame

Let the rows `r i` of a matrix `A : Matrix ι n ℂ` form a scaled tight frame with weights `m i`:
`c • (Aᴴ * diagonal m * A) = 1`. Then the standard Hermitian form `u* z` on `ℂⁿ` is the sum of the
pull-backs along the rows of the one-variable forms `c * m i * (conj x * y)`. So the rows are a
Riemann tuple, and a product of one-variable theta functions of degrees `m i` along the rows is a
theta function for the standard form. When both sides use canonical semicharacters, defined by a
common scalar endomorphism, the semicharacters match automatically.

## Main results

* `Matrix.star_dotProduct_eq_sum_of_tightFrame`: the weighted frame identity.
* `TauCeti.IsRiemannTuple.riemannForm_eq_sum`: along a Riemann tuple, the Riemann form of the
  target is the sum of the pulled-back Riemann forms.
* `TauCeti.IsRiemannTuple.prod_mem_thetaSpace_of_canonical`: a product of theta functions along a
  Riemann tuple is a theta function when all semicharacters are canonical.
* `TauCeti.AppellHumbertData.prod_mulVec_mem_thetaSpace_of_tightFrame`: theta products along a
  scaled tight frame.

The frame identity and the product statement correspond to
`New.Parameters.sum_pullForm_resolutionLinearForm_apply` and
`New.Parameters.normalizedShift_prod_comp_of_mem_lattice` in [lsernau/grh-lean][tight-frames]
(Apache 2.0, Copyright 2026 Anthropic, PBC). Adapted from TauCetiProject/TauCeti#50680 by
sqrt-of-2.

[tight-frames]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Vacuum/TightFrames.lean
-/

public section

open Complex Finset Matrix
open scoped Real

/-- **The weighted frame identity.** If `c • (Aᴴ * diagonal m * A) = 1`, then
`star x ⬝ᵥ y = ∑ i, c * (m i * (star ((A *ᵥ x) i) * (A *ᵥ y) i))`. -/
theorem Matrix.star_dotProduct_eq_sum_of_tightFrame {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq ι] [DecidableEq n] {A : Matrix ι n ℂ} {m : ι → ℂ} {c : ℂ}
    (hA : c • (Aᴴ * diagonal m * A) = 1) (x y : n → ℂ) :
    star x ⬝ᵥ y = ∑ i, c * (m i * (star ((A *ᵥ x) i) * (A *ᵥ y) i)) := by
  have h : star x ⬝ᵥ y = c * (star (A *ᵥ x) ⬝ᵥ (diagonal m *ᵥ (A *ᵥ y))) := by
    conv_lhs => rw [← one_mulVec y, ← hA]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec,
      star_mulVec]
  rw [h, dotProduct, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, mulVec_diagonal]
  ring

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {K : Type*} [Fintype K]

namespace IsRiemannTuple

variable {M : K → Submodule ℤ V} {L : Submodule ℤ W} {D : ∀ k, AppellHumbertData (M k)}
  {D' : AppellHumbertData L} {A : K → W →L[ℂ] V} {c : K → V}

/-- Along a Riemann tuple, the Riemann form of the target is the sum of the pulled-back Riemann
forms. -/
theorem riemannForm_eq_sum (h : IsRiemannTuple (fun k ↦ (D k).form) D'.form A c) (u v : W) :
    D'.riemannForm u v = ∑ k, (D k).riemannForm (A k u) (A k v) := by
  simp only [AppellHumbertData.riemannForm_apply, ← h.sum_apply_map_map, ← sum_sub_distrib,
    Complex.im_sum, Finset.sum_div]

/-- **Theta products along a Riemann tuple, canonical semicharacters.** Let `(A, c)` be a Riemann
tuple with each `A k` mapping the lattice of `D'` into that of `D k` and intertwining `b` with
`b' k` on the lattice. If the semicharacters of `D'` and of the `D k` are the canonical ones
`l ↦ exp (π i E (l, b l))`, a product of theta functions along the tuple is a theta function
of `D'`. -/
theorem prod_mem_thetaSpace_of_canonical (h : IsRiemannTuple (fun k ↦ (D k).form) D'.form A c)
    (hA : ∀ k, ∀ l ∈ L, A k l ∈ M k) (b : W →L[ℂ] W) (b' : K → V →L[ℂ] V)
    (hb : ∀ k, ∀ l ∈ L, A k (b l) = b' k (A k l))
    (hD' : ∀ l : L, D'.semichar l = Circle.exp (π * D'.riemannForm l (b l)))
    (hD : ∀ k (l : L), (D k).semichar ⟨A k l, hA k l l.property⟩ =
      Circle.exp (π * (D k).riemannForm (A k l) (b' k (A k l))))
    {f : K → V → ℂ} (hf : ∀ k, f k ∈ (D k).thetaSpace) :
    (fun z ↦ ∏ k, f k (A k z + c k)) ∈ D'.thetaSpace := by
  refine h.prod_mem_thetaSpace hA (fun l ↦ Subtype.ext ?_) hf
  rw [hD', h.riemannForm_eq_sum, mul_sum]
  simp only [Circle.coe_prod, hD, fun k ↦ hb k l l.property, Circle.coe_exp, ofReal_sum, sum_mul,
    exp_sum]

end IsRiemannTuple

namespace AppellHumbertData

/-- **Theta products along a scaled tight frame.** Pull back one-variable theta functions of
degrees `m i` along the rows of `A`, where `c • (Aᴴ * diagonal m * A) = 1` and the one-variable
form is `c * (conj x * y)`. If the rows carry the periods into the one-variable period subgroup,
and both sides use the canonical semicharacters for multiplication by `a`, the product is a theta
function for the standard form `u* z`. -/
theorem prod_mulVec_mem_thetaSpace_of_tightFrame {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq ι] [DecidableEq n] {L : Submodule ℤ (n → ℂ)} {M : Submodule ℤ ℂ}
    (D : AppellHumbertData L) (E : AppellHumbertData M) (A : Matrix ι n ℂ)
    (m : ι → ℕ) (c a : ℂ) {f : ι → ℂ → ℂ} (hf : ∀ i, f i ∈ (m i • E).thetaSpace)
    (hL : ∀ i, ∀ l ∈ L, (A *ᵥ l) i ∈ M)
    (hA : c • (Aᴴ * diagonal (fun i ↦ (m i : ℂ)) * A) = 1)
    (hD : ∀ x y, D.form x y = star x ⬝ᵥ y)
    (hE : ∀ x y, E.form x y = c * (star x * y))
    (hχD : ∀ l : L, D.semichar l = Circle.exp (π * D.riemannForm l (a • (l : n → ℂ))))
    (hχE : ∀ l : M, E.semichar l = Circle.exp (π * E.riemannForm l (a * (l : ℂ)))) :
    (fun z ↦ ∏ i, f i ((A *ᵥ z) i)) ∈ D.thetaSpace := by
  -- The rows of `A` as continuous linear functionals.
  let r (i : ι) : (n → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp A.mulVecLin.toContinuousLinearMap
  have hr (i : ι) (z : n → ℂ) : r i z = (A *ᵥ z) i := by
    simp [r]
  have htuple : IsRiemannTuple (fun i ↦ (m i • E).form) D.form r 0 := by
    refine ⟨fun x y ↦ ?_, fun _ ↦ by simp⟩
    simp only [form_nsmul, _root_.smul_apply, hE, hr, hD,
      star_dotProduct_eq_sum_of_tightFrame hA x y]
    exact sum_congr rfl fun i _ ↦ by rw [nsmul_eq_mul]; ring
  have h := htuple.prod_mem_thetaSpace_of_canonical (fun i l hl ↦ (hr i l).symm ▸ hL i l hl)
    (a • ContinuousLinearMap.id ℂ _) (fun _ ↦ a • ContinuousLinearMap.id ℂ _)
    (fun i l _ ↦ by simp) (by simpa using hχD) (fun i l ↦ ?_) hf
  · simpa only [hr, Pi.zero_apply, add_zero] using h
  rw [semichar_nsmul, Pi.pow_apply, hχE, ← Circle.exp_nsmul]
  simp [smul_eq_mul, nsmul_eq_mul, mul_left_comm]

end AppellHumbertData

end TauCeti
