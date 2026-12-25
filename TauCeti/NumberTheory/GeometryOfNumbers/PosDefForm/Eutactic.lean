/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Perfect
import TauCeti.Analysis.Matrix.Hermitian.Dual
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Eutactic forms

A positive definite real form `A` is *eutactic* when its inverse is a combination
`A⁻¹ = ∑ cₓ xxᵀ` of the rank-one matrices of its minimal vectors `x ∈ S(A)` with strictly positive
coefficients `cₓ`. The coefficients satisfy `min A · ∑ cₓ = n`, and evaluating the identity shows
that `vᵀA⁻¹v = ∑ cₓ (v ⬝ x)²` for every vector `v`, so eutactic forms are well-rounded.

Together with perfection, eutaxy has a dual description. The form `A` is perfect and eutactic if and
only if `tr(A⁻¹H) > 0` for every symmetric matrix `H ≠ 0` with `xᵀHx ≥ 0` for all `x ∈ S(A)`. This
is the shape in which the two conditions enter Voronoi's theorem: the directions `H` in question
are those along which the minimum of `A` does not decrease, and `tr(A⁻¹H)` is the derivative of
`log det` at `A` in the direction `H`.

## Main definitions

* `TauCeti.PosDefForm.IsEutactic`: eutactic forms.

## Main results

* `TauCeti.PosDefForm.minimum_mul_sum_eq`: `min A · ∑ cₓ = n` for the coefficients of a eutaxy
  relation.
* `TauCeti.PosDefForm.IsEutactic.isWellRounded`: eutactic forms are well-rounded.
* `TauCeti.PosDefForm.isPerfect_and_isEutactic_iff`: the dual description of forms that are both
  perfect and eutactic.
* `TauCeti.PosDefForm.Similar.isEutactic_iff`: eutaxy is a similarity invariant.
* `TauCeti.PosDefForm.isEutactic_one`: the form `xᵀx` is eutactic.

## References

* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Grundlehren 327, Springer, 2003, Ch. 3.
-/

public section

open Matrix Module Submodule

namespace TauCeti

namespace PosDefForm

variable {n : ℕ}

/-! ### Eutaxy -/

/-- A form `A` is *eutactic* when `A⁻¹ = ∑ cₓ xxᵀ`, summed over the minimal vectors `x` of `A`,
with strictly positive coefficients `cₓ`. -/
def IsEutactic (A : PosDefForm n) : Prop :=
  ∃ c : (Fin n → ℤ) → ℝ, (∀ x ∈ A.minimalVectors, 0 < c x) ∧
    A.val⁻¹ = ∑ x ∈ A.finite_minimalVectors.toFinset, c x • rankOneMatrix x

theorem isEutactic_iff (A : PosDefForm n) :
    A.IsEutactic ↔ ∃ c : (Fin n → ℤ) → ℝ, (∀ x ∈ A.minimalVectors, 0 < c x) ∧
      A.val⁻¹ = ∑ x ∈ A.finite_minimalVectors.toFinset, c x • rankOneMatrix x :=
  Iff.rfl

/-- **The trace identity.** If `A⁻¹ = ∑ cₓ xxᵀ` over the minimal vectors of a form `A` of rank `n`,
then `min A · ∑ cₓ = n`. The signs of the coefficients play no role. -/
theorem minimum_mul_sum_eq (A : PosDefForm n) {c : (Fin n → ℤ) → ℝ}
    (hc : A.val⁻¹ = ∑ x ∈ A.finite_minimalVectors.toFinset, c x • rankOneMatrix x) :
    A.minimum * ∑ x ∈ A.finite_minimalVectors.toFinset, c x = n := by
  have h : (A.val * A.val⁻¹).trace = n := by
    rw [mul_nonsing_inv _ A.prop.det_pos.ne'.isUnit, trace_one, Fintype.card_fin]
  rw [← h, hc, Matrix.mul_sum, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Matrix.mul_smul, trace_smul, trace_mul_rankOneMatrix, ← eval_apply,
    ((A.mem_minimalVectors_iff x).1 (A.finite_minimalVectors.mem_toFinset.1 hx)).2,
    smul_eq_mul, mul_comm]

/-- **Eutactic forms are well-rounded.** If `u` is orthogonal to all minimal vectors, then
`uᵀA⁻¹u = ∑ cₓ (u ⬝ x)² = 0`, so `u = 0`. -/
theorem IsEutactic.isWellRounded {A : PosDefForm n} (hA : A.IsEutactic) : A.IsWellRounded := by
  obtain ⟨c, -, hc⟩ := hA
  refine A.isWellRounded_iff_forall_dotProduct.2 fun u hu ↦ ?_
  by_contra hu0
  have hpos := A.prop.inv.dotProduct_mulVec_pos hu0
  refine hpos.ne' ?_
  rw [hc, sum_mulVec, dotProduct_sum]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  simp [rankOneMatrix_def, smul_mulVec, vecMulVec_mulVec, dotProduct_comm (intCast x),
    hu x (A.finite_minimalVectors.mem_toFinset.1 hx)]

/-! ### The dual description -/

/-- **The dual description of perfect eutactic forms.** A form `A` is perfect and eutactic if and
only if `tr(A⁻¹H) > 0` for every symmetric matrix `H ≠ 0` with `xᵀHx ≥ 0` for all minimal vectors
`x` of `A`. -/
theorem isPerfect_and_isEutactic_iff (A : PosDefForm n) :
    A.IsPerfect ∧ A.IsEutactic ↔ ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm → H ≠ 0 →
      (∀ x ∈ A.minimalVectors, 0 ≤ intCast x ⬝ᵥ (H *ᵥ intCast x)) → 0 < (A.val⁻¹ * H).trace := by
  classical
  constructor
  · rintro ⟨hperf, c, hc, hA⟩ H hH hH0 hx
    -- `tr(A⁻¹H) = ∑ cₓ xᵀHx` is a sum of nonnegative terms, not all zero by perfection.
    have htr : (A.val⁻¹ * H).trace =
        ∑ x ∈ A.finite_minimalVectors.toFinset, c x * (intCast x ⬝ᵥ (H *ᵥ intCast x)) := by
      rw [trace_mul_comm, hA, Matrix.mul_sum, trace_sum]
      simp only [Matrix.mul_smul, trace_smul, trace_mul_rankOneMatrix, smul_eq_mul]
    obtain ⟨x, hxA, hx0⟩ : ∃ x ∈ A.minimalVectors, intCast x ⬝ᵥ (H *ᵥ intCast x) ≠ 0 := by
      by_contra! h
      exact hH0 (A.isPerfect_iff_forall_isSymm.1 hperf H hH h)
    rw [htr]
    refine Finset.sum_pos' (fun y hy ↦ ?_) ⟨x, by simpa using hxA, ?_⟩
    · have hy := A.finite_minimalVectors.mem_toFinset.1 hy
      exact mul_nonneg (hc y hy).le (hx y hy)
    · exact mul_pos (hc x hxA) ((hx x hxA).lt_of_ne' hx0)
  · intro h
    refine ⟨A.isPerfect_iff_forall_isSymm.2 fun H hH hx ↦ ?_, ?_⟩
    · -- If `H ≠ 0` vanishes on the minimal vectors, then both `tr(A⁻¹H)` and its negative are
      -- positive.
      by_contra hH0
      have h₁ := h H hH hH0 fun x hxA ↦ (hx x hxA).ge
      have h₂ := h (-H) hH.neg (neg_ne_zero.2 hH0) fun x hxA ↦ by simp [neg_mulVec, hx x hxA]
      rw [Matrix.mul_neg, trace_neg] at h₂
      linarith
    · -- Every functional on symmetric matrices is a trace pairing, so `A⁻¹` is a positive
      -- combination of the matrices `xxᵀ` by the theorem of the alternative.
      let S := A.finite_minimalVectors.toFinset
      let a : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
        ⟨A.val⁻¹, A.prop.inv.isHermitian⟩
      let v : S → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
        fun x ↦ ⟨rankOneMatrix x.val, isHermitian_iff_isSymm.2 (isSymm_rankOneMatrix x.val)⟩
      obtain ⟨-, c, hc, hsum⟩ :=
          (span_eq_top_and_exists_pos_sum_smul_eq_iff v a).2 fun f hf hfv ↦ by
        obtain ⟨H, hH, hfH⟩ := exists_isHermitian_forall_apply_eq_re_trace_mul f
        rw [hfH, RCLike.re_to_real, trace_mul_comm]
        have hH0 : H ≠ 0 := fun hH0 ↦ hf (LinearMap.ext fun X ↦ by simp [hfH, hH0])
        refine h H (isHermitian_iff_isSymm.1 hH) hH0 fun x hx ↦ ?_
        rw [← trace_mul_rankOneMatrix]
        exact (hfv ⟨x, A.finite_minimalVectors.mem_toFinset.2 hx⟩).trans_eq (hfH _)
      refine ⟨fun x ↦ if hx : x ∈ S then c ⟨x, hx⟩ else 0, fun x hx ↦ ?_, ?_⟩
      · simpa only [S, dite_eq_left (A.finite_minimalVectors.mem_toFinset.2 hx)] using hc _
      · have hsum' := congrArg Subtype.val hsum
        rw [← Finset.sum_attach]
        simpa [v, a, S] using hsum'.symm

/-! ### Similarity invariance -/

variable {A B : PosDefForm n}

/-- Eutaxy is preserved by the action of `GL_n(ℤ)`. -/
theorem IsEutactic.actGL (hA : A.IsEutactic) (U : GL (Fin n) ℤ) :
    (PosDefForm.actGL U A).IsEutactic := by
  classical
  obtain ⟨c, hc, hsum⟩ := hA
  refine ⟨fun x ↦ c ((U : Matrix (Fin n) (Fin n) ℤ) *ᵥ x),
    fun x hx ↦ hc _ ((mem_minimalVectors_actGL U).1 hx), ?_⟩
  set V := ((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ).map ((↑) : ℤ → ℝ)
  set W := (U : Matrix (Fin n) (Fin n) ℤ).map ((↑) : ℤ → ℝ)
  have hWV : W * V = 1 := by
    simp [V, W, ← Int.coe_castRingHom, ← Matrix.map_mul]
  -- `(WᵀAW)⁻¹ = VA⁻¹Vᵀ`, and `V(xxᵀ)Vᵀ` is the rank-one matrix of `U⁻¹x`.
  have hinv : (PosDefForm.actGL U A).val⁻¹ = V * A.val⁻¹ * Vᵀ := by
    refine inv_eq_right_inv ?_
    have hdet := A.prop.det_pos.ne'.isUnit
    calc (PosDefForm.actGL U A).val * (V * A.val⁻¹ * Vᵀ)
        = Wᵀ * (A.val * ((W * V) * A.val⁻¹)) * Vᵀ := by
          rw [coe_actGL]
          simp only [Matrix.mul_assoc, W]
      _ = (V * W)ᵀ := by rw [hWV, one_mul, mul_nonsing_inv _ hdet, mul_one, transpose_mul]
      _ = 1 := by rw [mul_eq_one_comm.1 hWV, transpose_one]
  rw [hinv, hsum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_bij' (fun x _ ↦ ((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *ᵥ x)
    (fun x _ ↦ (U : Matrix (Fin n) (Fin n) ℤ) *ᵥ x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa [mem_minimalVectors_actGL, mulVec_mulVec] using hx
  · intro x hx
    simpa [mem_minimalVectors_actGL] using hx
  · intro x _
    simp [mulVec_mulVec]
  · intro x _
    simp [mulVec_mulVec]
  · intro x _
    simp [mulVec_mulVec, rankOneMatrix_mulVec, V]

@[simp]
theorem isEutactic_actGL_iff (U : GL (Fin n) ℤ) : (actGL U A).IsEutactic ↔ A.IsEutactic :=
  ⟨fun h ↦ by simpa only [← actGL_mul, mul_inv_cancel, actGL_one] using h.actGL U⁻¹,
    fun h ↦ h.actGL U⟩

/-- Eutaxy is preserved by positive scaling: the coefficients are divided by the factor. -/
theorem IsEutactic.smulPos (hA : A.IsEutactic) (c : ℝ) (hc : 0 < c) :
    (PosDefForm.smulPos c hc A).IsEutactic := by
  obtain ⟨d, hd, hsum⟩ := hA
  refine ⟨fun x ↦ c⁻¹ * d x, fun x hx ↦ mul_pos (inv_pos.2 hc) (hd x (by simpa using hx)), ?_⟩
  have hinv : (PosDefForm.smulPos c hc A).val⁻¹ = c⁻¹ • A.val⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [coe_smulPos, smul_mul_smul_comm, mul_inv_cancel₀ hc.ne',
      mul_nonsing_inv _ A.prop.det_pos.ne'.isUnit, one_smul]
  simp only [hinv, hsum, minimalVectors_smulPos, Finset.smul_sum, smul_smul]

@[simp]
theorem isEutactic_smulPos_iff (c : ℝ) (hc : 0 < c) :
    (smulPos c hc A).IsEutactic ↔ A.IsEutactic :=
  ⟨fun h ↦ by simpa [inv_mul_cancel₀ hc.ne'] using h.smulPos c⁻¹ (inv_pos.2 hc),
    fun h ↦ h.smulPos c hc⟩

/-- Eutaxy is a similarity invariant. -/
theorem Similar.isEutactic_iff (h : Similar A B) : A.IsEutactic ↔ B.IsEutactic := by
  obtain ⟨c, hc, U, rfl⟩ := similar_def.1 h
  simp

/-! ### The standard form -/

/-- The standard form `xᵀx` is eutactic: its minimal vectors are `±eᵢ`, and
`1 = ∑ (1/2) (eᵢeᵢᵀ + (-eᵢ)(-eᵢ)ᵀ)`. -/
theorem isEutactic_one : IsEutactic (⟨1, .one⟩ : PosDefForm n) := by
  classical
  set E : PosDefForm n := ⟨1, .one⟩
  have hS (x : Fin n → ℤ) : x ∈ E.finite_minimalVectors.toFinset ↔ x ∈ E.minimalVectors :=
    E.finite_minimalVectors.mem_toFinset
  refine ⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num, ?_⟩
  ext i j
  have hentry (x : Fin n → ℤ) : ((1 / 2 : ℝ) • rankOneMatrix x) i j = 1 / 2 * (x i * x j) := by
    simp [rankOneMatrix_def, vecMulVec_apply]
  simp only [Matrix.sum_apply, hentry]
  rcases eq_or_ne i j with rfl | hij
  · -- Only `eᵢ` and `-eᵢ` contribute to the `i`-th diagonal entry.
    set e : Fin n → ℤ := Pi.single i 1
    have hne : e ≠ -e := fun h ↦ by simpa [e] using self_eq_neg.1 h
    have hsub : ({e, -e} : Finset (Fin n → ℤ)) ⊆ E.finite_minimalVectors.toFinset := by
      have he : e ∈ E.minimalVectors := single_mem_minimalVectors_one i
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact (hS _).2 he
      · rw [Finset.mem_singleton.1 hx]
        exact (hS _).2 (E.neg_mem_minimalVectors.2 he)
    rw [← Finset.sum_subset hsub fun x hx hxe ↦ ?_, Finset.sum_pair hne]
    · simp [E, e]
      norm_num
    · by_contra h0
      refine hxe ?_
      have := eq_single_or_eq_neg_single_of_mem_minimalVectors_one ((hS x).1 hx)
        (i := i) (by rintro h; simp [h] at h0)
      simpa [e] using this
  · rw [Finset.sum_eq_zero fun x hx ↦ ?_]
    · simp [E, hij]
    · have h : (x i : ℝ) * x j = 0 := by
        exact_mod_cast mul_eq_zero_of_mem_minimalVectors_one ((hS x).1 hx) hij
      simp [h]

end PosDefForm

end TauCeti
