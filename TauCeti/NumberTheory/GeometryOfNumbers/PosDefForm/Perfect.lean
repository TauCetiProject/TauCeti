/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Minimum
import TauCeti.Analysis.Matrix.Hermitian.Dual
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

/-!
# Perfect forms

A positive definite real form `A` of rank `n` is *perfect* when the rank-one matrices `xxᵀ` of its
minimal vectors `x ∈ S(A)` span the space of symmetric `n × n` real matrices. Since
`xᵀHx = tr(H · xxᵀ)`, this says that a symmetric matrix `H` with `xᵀHx = 0` for all `x ∈ S(A)`
vanishes. Equivalently, `A` is the only solution of the linear system `xᵀBx = min A`, `x ∈ S(A)`,
in symmetric matrices `B`: a perfect form is determined by its minimum and its minimal vectors.

Perfection is a similarity invariant and implies that `A` is well-rounded. The symmetric matrices
have dimension `n(n+1)/2`, and `x` and `-x` give the same matrix, so a perfect form has at least
`n(n+1)` minimal vectors.

## Main definitions

* `TauCeti.PosDefForm.rankOneMatrix`: the matrix `xxᵀ` of an integer vector `x`.
* `TauCeti.PosDefForm.IsPerfect`: perfect forms.

## Main results

* `TauCeti.PosDefForm.isPerfect_iff_forall_isSymm`: `A` is perfect exactly when `0` is the only
  symmetric matrix `H` with `xᵀHx = 0` for all minimal vectors `x`.
* `TauCeti.PosDefForm.isPerfect_iff_finrank_eq`: `A` is perfect exactly when the matrices `xxᵀ` span
  a space of dimension `n(n+1)/2`.
* `TauCeti.PosDefForm.IsPerfect.eq_of_minimalVectors_subset`: a perfect form is determined by its
  minimum and its minimal vectors.
* `TauCeti.PosDefForm.IsPerfect.isWellRounded`: perfect forms are well-rounded.
* `TauCeti.PosDefForm.IsPerfect.le_kissingNumber`: a perfect form has at least `n(n+1)` minimal
  vectors.
* `TauCeti.PosDefForm.Similar.isPerfect_iff`: perfection is a similarity invariant.
* `TauCeti.PosDefForm.isPerfect_one_iff`: the form `xᵀx` is perfect exactly in rank at most one.

## References

* A. Korkine, G. Zolotareff, *Sur les formes quadratiques positives*, Math. Ann. 11 (1877),
  242–292.
* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Grundlehren 327, Springer, 2003, Ch. 3.
-/

public section

open Matrix Module Submodule

namespace TauCeti

namespace PosDefForm

variable {n : ℕ}

/-! ### Rank-one matrices of integer vectors -/

/-- The symmetric rank-one matrix `xxᵀ` of an integer vector `x`. -/
noncomputable def rankOneMatrix (x : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  vecMulVec (intCast x) (intCast x)

theorem rankOneMatrix_def (x : Fin n → ℤ) :
    rankOneMatrix x = vecMulVec (intCast x) (intCast x) :=
  (rfl)

@[simp]
theorem rankOneMatrix_apply (x : Fin n → ℤ) (i j : Fin n) :
    rankOneMatrix x i j = (x i : ℝ) * x j := by
  simp [rankOneMatrix_def, vecMulVec_apply]

/-- The matrix `xxᵀ` sends `v` to `(x ⬝ v) x`. -/
theorem rankOneMatrix_mulVec (x : Fin n → ℤ) (v : Fin n → ℝ) :
    rankOneMatrix x *ᵥ v = (intCast x ⬝ᵥ v) • intCast x := by
  rw [rankOneMatrix_def, vecMulVec_mulVec, op_smul_eq_smul]

theorem isSymm_rankOneMatrix (x : Fin n → ℤ) : (rankOneMatrix x).IsSymm := by
  rw [IsSymm, rankOneMatrix_def, transpose_vecMulVec]

@[simp]
theorem rankOneMatrix_neg (x : Fin n → ℤ) : rankOneMatrix (-x) = rankOneMatrix x := by
  simp [rankOneMatrix_def]

/-- The trace pairing with `xxᵀ` is evaluation at `x`: `tr(H · xxᵀ) = xᵀHx`. -/
theorem trace_mul_rankOneMatrix (H : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℤ) :
    (H * rankOneMatrix x).trace = intCast x ⬝ᵥ (H *ᵥ intCast x) := by
  rw [rankOneMatrix_def, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- The rank-one matrix of `Mx` is `M(xxᵀ)Mᵀ`. -/
theorem rankOneMatrix_mulVec_eq_mul_mul_transpose (M : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℤ) :
    rankOneMatrix (M *ᵥ x) =
      M.map ((↑) : ℤ → ℝ) * rankOneMatrix x * (M.map ((↑) : ℤ → ℝ))ᵀ := by
  rw [rankOneMatrix_def, rankOneMatrix_def, ← map_intCast_mulVec_intCast, mul_vecMulVec,
    vecMulVec_mul, vecMul_transpose]

/-! ### Perfection -/

/-- A form `A` is *perfect* when the matrices `xxᵀ` of its minimal vectors `x` span the space of
symmetric matrices. -/
def IsPerfect (A : PosDefForm n) : Prop :=
  span ℝ (rankOneMatrix '' A.minimalVectors) = selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

theorem isPerfect_iff (A : PosDefForm n) :
    A.IsPerfect ↔ span ℝ (rankOneMatrix '' A.minimalVectors) =
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Iff.rfl

/-- The matrices `xxᵀ` of the minimal vectors span a space of symmetric matrices. -/
theorem span_rankOneMatrix_le (A : PosDefForm n) :
    span ℝ (rankOneMatrix '' A.minimalVectors) ≤
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) := by
  rw [span_le]
  rintro _ ⟨x, -, rfl⟩
  exact isHermitian_iff_isSymm.2 (isSymm_rankOneMatrix x)

/-- A form of rank `n` is perfect if and only if the matrices `xxᵀ` of its minimal vectors span a
space of dimension `n(n+1)/2`, the dimension of the space of symmetric matrices. -/
theorem isPerfect_iff_finrank_eq (A : PosDefForm n) :
    A.IsPerfect ↔ finrank ℝ (span ℝ (rankOneMatrix '' A.minimalVectors)) = n * (n + 1) / 2 := by
  rw [← finrank_symmetricMatrix n, isPerfect_iff]
  exact ⟨fun h ↦ by rw [h], fun h ↦ eq_of_le_of_finrank_eq A.span_rankOneMatrix_le h⟩

/-- **Perfection as uniqueness.** A form `A` is perfect if and only if `0` is the only symmetric
matrix `H` with `xᵀHx = 0` for all minimal vectors `x` of `A`. -/
theorem isPerfect_iff_forall_isSymm (A : PosDefForm n) :
    A.IsPerfect ↔ ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm →
      (∀ x ∈ A.minimalVectors, intCast x ⬝ᵥ (H *ᵥ intCast x) = 0) → H = 0 := by
  refine ⟨fun h H hH hx ↦ ?_, fun h ↦ ?_⟩
  · -- `H` is orthogonal to all symmetric matrices, in particular to itself.
    have hle : span ℝ (rankOneMatrix '' A.minimalVectors) ≤
        LinearMap.ker (traceLinearMap (Fin n) ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ H) := by
      rw [span_le]
      rintro _ ⟨x, hxA, rfl⟩
      simpa [trace_mul_rankOneMatrix] using hx x hxA
    have hself : H ∈ span ℝ (rankOneMatrix '' A.minimalVectors) :=
      (A.isPerfect_iff.1 h) ▸ isHermitian_iff_isSymm.2 hH
    have h0 : (Hᵀ * H).trace = 0 := by simpa [hH.eq] using hle hself
    exact trace_conjTranspose_mul_self_eq_zero_iff.1 (by simpa using h0)
  · by_contra hne
    -- Otherwise some nonzero functional on symmetric matrices kills all the matrices `xxᵀ`.
    obtain ⟨X, hX, hXs⟩ := exists_mem_notMem_of_lt
      (A.span_rankOneMatrix_le.lt_of_ne (A.isPerfect_iff.not.1 hne))
    obtain ⟨g, hg, hgX⟩ := Submodule.exists_le_ker_of_notMem hXs
    obtain ⟨H, hH, hfH⟩ :=
      Module.Dual.exists_isHermitian_forall_apply_eq_re_trace_mul (g ∘ₗ Submodule.subtype _)
    simp only [RCLike.re_to_real, LinearMap.comp_apply, Submodule.subtype_apply] at hfH
    refine hg ?_
    have hH0 : H = 0 := h H (isHermitian_iff_isSymm.1 hH) fun x hx ↦ by
      rw [← trace_mul_rankOneMatrix]
      have hx' : rankOneMatrix x ∈ span ℝ (rankOneMatrix '' A.minimalVectors) :=
        subset_span ⟨x, hx, rfl⟩
      exact (hfH ⟨_, A.span_rankOneMatrix_le hx'⟩).symm.trans
        (LinearMap.mem_ker.1 (hgX hx'))
    simpa [hH0] using hfH ⟨X, hX⟩

variable {A B : PosDefForm n}

/-- **A perfect form is determined by its minimum and its minimal vectors.** If `A` is
perfect, `B` has the same minimum as `A` and every minimal vector of `A` is minimal for `B`, then
`A = B`. -/
theorem IsPerfect.eq_of_minimalVectors_subset (hA : A.IsPerfect) (hmin : A.minimum = B.minimum)
    (hS : A.minimalVectors ⊆ B.minimalVectors) : A = B := by
  refine Subtype.ext (sub_eq_zero.1 ((A.isPerfect_iff_forall_isSymm.1 hA) _ ?_ fun x hx ↦ ?_))
  · exact isHermitian_iff_isSymm.1 (A.prop.isHermitian.sub B.prop.isHermitian)
  · rw [sub_mulVec, dotProduct_sub, ← eval_apply, ← eval_apply,
      ((A.mem_minimalVectors_iff x).1 hx).2, ((B.mem_minimalVectors_iff x).1 (hS hx)).2, hmin,
      sub_self]

/-- **Perfect forms are well-rounded**: the minimal vectors of a perfect form span `ℝⁿ`. -/
theorem IsPerfect.isWellRounded (hA : A.IsPerfect) : A.IsWellRounded := by
  -- If `u` is orthogonal to all minimal vectors, then `xᵀ(uuᵀ)x = (u ⬝ x)²` vanishes on them, so
  -- `uuᵀ = 0`.
  refine A.isWellRounded_iff_forall_dotProduct.2 fun u hu ↦ ?_
  have h := (A.isPerfect_iff_forall_isSymm.1 hA) (vecMulVec u u)
    (by rw [IsSymm, transpose_vecMulVec]) fun x hx ↦ by simp [vecMulVec_mulVec, hu x hx]
  simpa using h

/-- **The Korkine–Zolotareff bound.** A perfect form of rank `n` has at least `n(n+1)` minimal
vectors, that is, at least `n(n+1)/2` pairs `±x`. -/
theorem IsPerfect.le_kissingNumber (hA : A.IsPerfect) : n * (n + 1) ≤ A.kissingNumber := by
  classical
  rw [kissingNumber_def, Set.ncard_eq_toFinset_card _ A.finite_minimalVectors]
  set S := A.finite_minimalVectors.toFinset
  have hS (x : Fin n → ℤ) : x ∈ S ↔ x ∈ A.minimalVectors := A.finite_minimalVectors.mem_toFinset
  -- `x` and `-x` give the same matrix, so there are at most `#S(A) / 2` matrices `xxᵀ`.
  have hfiber : 2 * (S.image rankOneMatrix).card ≤ S.card := by
    refine Finset.mul_card_image_le_card S 2 fun a ha ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    have hne : x ≠ -x := fun h ↦
      ((A.mem_minimalVectors_iff x).1 ((hS x).1 hx)).1 (self_eq_neg.1 h)
    rw [← Finset.card_pair hne]
    refine Finset.card_le_card fun y hy ↦ ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · simp [hx]
    · rw [Finset.mem_singleton.1 hy]
      simpa [hS] using hx
  have hrank : n * (n + 1) / 2 ≤ (S.image rankOneMatrix).card := by
    rw [← A.isPerfect_iff_finrank_eq.1 hA]
    have h := finrank_span_finset_le_card (R := ℝ) (S.image rankOneMatrix)
    rwa [Finset.coe_image, Set.Finite.coe_toFinset] at h
  have heven := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
  omega

/-! ### Similarity invariance -/

/-- Perfection is preserved by the action of `GL_n(ℤ)`. -/
theorem IsPerfect.actGL (hA : A.IsPerfect) (U : GL (Fin n) ℤ) :
    (PosDefForm.actGL U A).IsPerfect := by
  refine (isPerfect_iff_forall_isSymm _).2 fun H hH hx ↦ ?_
  -- `H' = VᵀHV` with `V = U⁻¹` vanishes on the minimal vectors of `A`.
  set V := ((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ).map ((↑) : ℤ → ℝ)
  set W := (U : Matrix (Fin n) (Fin n) ℤ).map ((↑) : ℤ → ℝ)
  have hVW : V * W = 1 := by
    simp [V, W, ← Int.coe_castRingHom, ← Matrix.map_mul]
  have h0 : Vᵀ * H * V = 0 := by
    refine A.isPerfect_iff_forall_isSymm.1 hA _ ?_ fun x hxA ↦ ?_
    · simp [IsSymm, Matrix.mul_assoc, hH.eq]
    · have := hx (((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *ᵥ x)
        ((mem_minimalVectors_actGL U).2 (by simpa [mulVec_mulVec] using hxA))
      rw [← map_intCast_mulVec_intCast] at this
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Vᵀ, vecMul_transpose]
      simpa only [V] using this
  calc H = (V * W)ᵀ * H * (V * W) := by simp [hVW]
    _ = Wᵀ * (Vᵀ * H * V) * W := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = 0 := by simp [h0]

@[simp]
theorem isPerfect_actGL_iff (U : GL (Fin n) ℤ) : (actGL U A).IsPerfect ↔ A.IsPerfect :=
  ⟨fun h ↦ by simpa only [← actGL_mul, mul_inv_cancel, actGL_one] using h.actGL U⁻¹,
    fun h ↦ h.actGL U⟩

@[simp]
theorem isPerfect_smulPos_iff (c : ℝ) (hc : 0 < c) :
    (smulPos c hc A).IsPerfect ↔ A.IsPerfect := by
  simp only [isPerfect_iff, minimalVectors_smulPos]

/-- Perfection is a similarity invariant. -/
theorem Similar.isPerfect_iff (h : Similar A B) : A.IsPerfect ↔ B.IsPerfect := by
  obtain ⟨c, hc, U, rfl⟩ := similar_def.1 h
  simp

/-! ### The standard form -/

/-- The standard form `xᵀx` is perfect exactly in rank at most one. -/
theorem isPerfect_one_iff : IsPerfect (⟨1, .one⟩ : PosDefForm n) ↔ n ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ (isPerfect_iff_forall_isSymm _).2 fun H _ hx ↦ ?_⟩
  · by_contra! hn
    -- The nonzero symmetric matrix of the form `2 x₀ x₁` vanishes on the minimal vectors `±eᵢ`.
    set i : Fin n := ⟨0, by omega⟩
    set j : Fin n := ⟨1, hn⟩
    have hij : i ≠ j := by simp [i, j]
    have h0 := (isPerfect_iff_forall_isSymm _).1 h (single i j 1 + single j i 1)
      (by simp [IsSymm, add_comm]) fun x hx ↦ by
        have h' : (x i : ℝ) * x j = 0 := by
          exact_mod_cast mul_eq_zero_of_mem_minimalVectors_one hx hij
        have hupdate (k : Fin n) (c : ℝ) : intCast x ⬝ᵥ Function.update 0 k c = x k * c := by
          simp [dotProduct, Function.update_apply]
        simp [add_mulVec, dotProduct_add, single_mulVec, hupdate, h', mul_comm (x j : ℝ)]
    have := congrFun₂ h0 i j
    simp [hij.symm] at this
  · ext i j
    have : NeZero n := ⟨fun hn ↦ (hn ▸ i).elim0⟩
    obtain rfl : i = j := Fin.ext (by omega)
    have hi : (Pi.single i 1 : Fin n → ℤ) ∈ minimalVectors (⟨1, .one⟩ : PosDefForm n) :=
      single_mem_minimalVectors_one i
    simpa using hx _ hi

end PosDefForm

end TauCeti
