/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Perfect
import TauCeti.Analysis.Matrix.Hermitian.Dual
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Dual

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
* `TauCeti.PosDefForm.dotProduct_inv_mulVec_eq_sum`: `vᵀA⁻¹v = ∑ cₓ (v ⬝ x)²` for the coefficients
  of a eutaxy relation.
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

/-- **Eutaxy in terms of inner products.** If `A⁻¹ = ∑ cₓ xxᵀ` over the minimal vectors of `A`, then
`vᵀA⁻¹v = ∑ cₓ (v ⬝ x)²` for every vector `v`. The signs of the coefficients play no role. -/
theorem dotProduct_inv_mulVec_eq_sum (A : PosDefForm n) {c : (Fin n → ℤ) → ℝ}
    (hc : A.val⁻¹ = ∑ x ∈ A.finite_minimalVectors.toFinset, c x • rankOneMatrix x)
    (v : Fin n → ℝ) :
    v ⬝ᵥ (A.val⁻¹ *ᵥ v) =
      ∑ x ∈ A.finite_minimalVectors.toFinset, c x * (v ⬝ᵥ intCast x) ^ 2 := by
  rw [hc, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_mulVec, rankOneMatrix_mulVec, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (intCast x), smul_eq_mul, smul_eq_mul, sq]

/-- **Eutactic forms are well-rounded**: the minimal vectors of a eutactic form span `ℝⁿ`. -/
theorem IsEutactic.isWellRounded {A : PosDefForm n} (hA : A.IsEutactic) : A.IsWellRounded := by
  -- If `u` is orthogonal to all minimal vectors, then `uᵀA⁻¹u = ∑ cₓ (u ⬝ x)² = 0`, so `u = 0`.
  obtain ⟨c, -, hc⟩ := A.isEutactic_iff.1 hA
  refine A.isWellRounded_iff_forall_dotProduct.2 fun u hu ↦ ?_
  by_contra hu0
  have hpos := A.prop.inv.dotProduct_mulVec_pos hu0
  refine hpos.ne' ?_
  rw [star_trivial, A.dotProduct_inv_mulVec_eq_sum hc]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [hu x (A.finite_minimalVectors.mem_toFinset.1 hx), zero_pow two_ne_zero, mul_zero]

/-! ### The dual description -/

/-- The matrix `xxᵀ` as an element of the space of symmetric matrices. -/
private noncomputable def symmRankOne (x : Fin n → ℤ) :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨rankOneMatrix x, isHermitian_iff_isSymm.2 (isSymm_rankOneMatrix x)⟩

/-- Perfection as a spanning condition inside the space of symmetric matrices. -/
private theorem isPerfect_iff_span_symmRankOne (A : PosDefForm n) :
    A.IsPerfect ↔ span ℝ (Set.range fun x : A.finite_minimalVectors.toFinset ↦
      symmRankOne x.val) = ⊤ := by
  have himage : Submodule.subtype _ '' (Set.range fun x : A.finite_minimalVectors.toFinset ↦
      symmRankOne x.val) = rankOneMatrix '' A.minimalVectors := by
    rw [← Set.range_comp]
    ext M
    simp [symmRankOne]
  rw [isPerfect_iff, ← himage, span_image, ← (map_injective_of_injective
    (injective_subtype (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))).eq_iff,
    map_subtype_top]

/-- Eutaxy as a relation inside the space of symmetric matrices, with coefficients indexed by the
minimal vectors. -/
private theorem isEutactic_iff_exists_sum_symmRankOne (A : PosDefForm n) :
    A.IsEutactic ↔ ∃ c : A.finite_minimalVectors.toFinset → ℝ, (∀ x, 0 < c x) ∧
      ∑ x, c x • symmRankOne x.val = ⟨A.val⁻¹, A.prop.inv.isHermitian⟩ := by
  classical
  have hmem (x : Fin n → ℤ) := A.finite_minimalVectors.mem_toFinset (a := x)
  simp only [Subtype.ext_iff, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, symmRankOne]
  rw [isEutactic_iff]
  constructor
  · rintro ⟨c, hc, hA⟩
    refine ⟨fun x ↦ c x, fun x ↦ hc x ((hmem x).1 x.prop), ?_⟩
    rw [hA, Finset.sum_coe_sort _ fun x ↦ c x • rankOneMatrix x]
  · rintro ⟨c, hc, hA⟩
    have hext := Subtype.val_injective.extend_apply c 0
    refine ⟨Function.extend Subtype.val c 0, fun x hx ↦ ?_, ?_⟩
    · exact (hc _).trans_eq (hext ⟨x, (hmem x).2 hx⟩).symm
    · rw [← hA, ← Finset.sum_coe_sort _ fun x ↦ Function.extend Subtype.val c 0 x • rankOneMatrix x]
      simp only [hext]

/-- Every nonzero functional on symmetric matrices that is nonnegative on the matrices `xxᵀ` of the
minimal vectors `x` of `A` is positive at `A⁻¹` if and only if `tr(A⁻¹H) > 0` for every symmetric
matrix `H ≠ 0` with `xᵀHx ≥ 0` for all minimal vectors `x` of `A`. -/
private theorem forall_dual_pos_iff_forall_trace_pos (A : PosDefForm n) :
    (∀ f : Module.Dual ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)), f ≠ 0 →
      (∀ x : A.finite_minimalVectors.toFinset, 0 ≤ f (symmRankOne x.val)) →
        0 < f ⟨A.val⁻¹, A.prop.inv.isHermitian⟩) ↔
    ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm → H ≠ 0 →
      (∀ x ∈ A.minimalVectors, 0 ≤ intCast x ⬝ᵥ (H *ᵥ intCast x)) → 0 < (A.val⁻¹ * H).trace := by
  -- Every functional on symmetric matrices is the trace pairing with a symmetric matrix `H`.
  constructor
  · intro h H hH hH0 hx
    let f : Module.Dual ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :=
      traceLinearMap (Fin n) ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ H ∘ₗ Submodule.subtype _
    have hf (X) : f X = (H * X.val).trace := by simp [f]
    rw [trace_mul_comm]
    refine h f (fun hf0 ↦ hH0 ?_) fun x ↦ ?_
    · -- The functional is `tr(HᵀH) ≠ 0` at `H` itself.
      refine trace_conjTranspose_mul_self_eq_zero_iff.1 ?_
      rw [(isHermitian_iff_isSymm.2 hH).eq, ← hf ⟨H, isHermitian_iff_isSymm.2 hH⟩, hf0,
        LinearMap.zero_apply]
    · rw [hf, symmRankOne, trace_mul_rankOneMatrix]
      exact hx x (A.finite_minimalVectors.mem_toFinset.1 x.prop)
  · intro h f hf hfv
    obtain ⟨H, hH, hfH⟩ := f.exists_isHermitian_forall_apply_eq_re_trace_mul
    simp only [RCLike.re_to_real] at hfH
    rw [hfH, trace_mul_comm]
    have hH0 : H ≠ 0 := fun hH0 ↦ hf (LinearMap.ext fun X ↦ by simp [hfH, hH0])
    refine h H (isHermitian_iff_isSymm.1 hH) hH0 fun x hx ↦ ?_
    rw [← trace_mul_rankOneMatrix]
    simpa only [symmRankOne] using
      (hfv ⟨x, A.finite_minimalVectors.mem_toFinset.2 hx⟩).trans_eq (hfH _)

/-- **The dual description of perfect eutactic forms.** A form `A` is perfect and eutactic if and
only if `tr(A⁻¹H) > 0` for every symmetric matrix `H ≠ 0` with `xᵀHx ≥ 0` for all minimal vectors
`x` of `A`. -/
theorem isPerfect_and_isEutactic_iff (A : PosDefForm n) :
    A.IsPerfect ∧ A.IsEutactic ↔ ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm → H ≠ 0 →
      (∀ x ∈ A.minimalVectors, 0 ≤ intCast x ⬝ᵥ (H *ᵥ intCast x)) → 0 < (A.val⁻¹ * H).trace := by
  rw [isPerfect_iff_span_symmRankOne, isEutactic_iff_exists_sum_symmRankOne,
    span_eq_top_and_exists_pos_sum_smul_eq_iff, forall_dual_pos_iff_forall_trace_pos]

/-! ### Similarity invariance -/

variable {A B : PosDefForm n}

/-- Eutaxy is preserved by the action of `GL_n(ℤ)`. -/
theorem IsEutactic.actGL (hA : A.IsEutactic) (U : GL (Fin n) ℤ) :
    (PosDefForm.actGL U A).IsEutactic := by
  classical
  obtain ⟨c, hc, hsum⟩ := A.isEutactic_iff.1 hA
  refine (isEutactic_iff _).2 ⟨fun x ↦ c ((U : Matrix (Fin n) (Fin n) ℤ) *ᵥ x),
    fun x hx ↦ hc _ ((mem_minimalVectors_actGL U).1 hx), ?_⟩
  set V := ((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ).map ((↑) : ℤ → ℝ)
  -- `(UᵀAU)⁻¹ = VA⁻¹Vᵀ`, and `V(xxᵀ)Vᵀ` is the rank-one matrix of `U⁻¹x`.
  have hinv : (PosDefForm.actGL U A).val⁻¹ = V * A.val⁻¹ * Vᵀ := by
    simpa only [coe_dual, coe_actGL, GeneralLinearGroup.coe_unop_transposeMulEquiv, transpose_map,
      transpose_transpose] using congrArg Subtype.val (dual_actGL U A)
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
    simp [mulVec_mulVec, rankOneMatrix_mulVec_eq_mul_mul_transpose, V]

@[simp]
theorem isEutactic_actGL_iff (U : GL (Fin n) ℤ) : (actGL U A).IsEutactic ↔ A.IsEutactic :=
  ⟨fun h ↦ by simpa only [← actGL_mul, mul_inv_cancel, actGL_one] using h.actGL U⁻¹,
    fun h ↦ h.actGL U⟩

/-- Eutaxy is preserved by scaling with a factor `c > 0`. -/
theorem IsEutactic.smulPos (hA : A.IsEutactic) (c : ℝ) (hc : 0 < c) :
    (PosDefForm.smulPos c hc A).IsEutactic := by
  -- The coefficients are divided by `c`.
  obtain ⟨d, hd, hsum⟩ := A.isEutactic_iff.1 hA
  refine (isEutactic_iff _).2
    ⟨fun x ↦ c⁻¹ * d x, fun x hx ↦ mul_pos (inv_pos.2 hc) (hd x (by simpa using hx)), ?_⟩
  have hinv : (PosDefForm.smulPos c hc A).val⁻¹ = c⁻¹ • A.val⁻¹ := by
    simpa only [coe_dual, coe_smulPos] using congrArg Subtype.val (dual_smulPos c hc A)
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

/-- The standard form `xᵀx` is eutactic. -/
theorem isEutactic_one : IsEutactic (⟨1, .one⟩ : PosDefForm n) := by
  classical
  set E : PosDefForm n := ⟨1, .one⟩
  have hS (x : Fin n → ℤ) : x ∈ E.finite_minimalVectors.toFinset ↔ x ∈ E.minimalVectors :=
    E.finite_minimalVectors.mem_toFinset
  -- The minimal vectors are `±eᵢ`, and `1 = ∑ (1/2) (eᵢeᵢᵀ + (-eᵢ)(-eᵢ)ᵀ)`.
  refine E.isEutactic_iff.2 ⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num, ?_⟩
  ext i j
  have hentry (x : Fin n → ℤ) : ((1 / 2 : ℝ) • rankOneMatrix x) i j = 1 / 2 * (x i * x j) := by
    simp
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
