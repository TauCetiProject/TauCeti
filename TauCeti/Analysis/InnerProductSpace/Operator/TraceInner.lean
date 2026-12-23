/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace

/-!
# The real trace pairing on linear maps

For finite-dimensional inner product spaces over an `RCLike` field, `LinearMap.traceInner A B`
is the real part of the trace of `A.adjoint ∘ₗ B`. It is symmetric and real bilinear, and its
diagonal is the square of `TauCeti.UnitarilyInvariantSeminorm.frobenius`, so it is the real inner
product whose norm is the Frobenius seminorm `‖·‖_F`. It is the pairing in which the gradient of a
function of a linear map is taken, and in which the operator norm, the nuclear seminorm and the
Frobenius seminorm are compared by duality.
Over `ℝ`, `LinearMap.traceInner_eq_hilbertSchmidtInner` identifies this pairing with
`ContinuousLinearMap.hilbertSchmidtInner`.

## Main statements

* `LinearMap.abs_traceInner_le_frobenius_mul_frobenius`: Cauchy–Schwarz,
  `|⟪A, B⟫| ≤ ‖A‖_F ‖B‖_F`.
* `LinearMap.traceInner_adjoint_adjoint`: `⟪A†, B†⟫ = ⟪A, B⟫`.
* `LinearMap.traceInner_linearIsometry_comp`, `LinearMap.traceInner_comp_adjoint_linearIsometry`:
  invariance under `A, B ↦ W A` and `A, B ↦ A W'†` for linear isometries `W`, `W'`.
* `LinearMap.traceInner_linearIsometryEquiv_comp`, `LinearMap.traceInner_comp_linearIsometryEquiv`:
  invariance under `A, B ↦ U A` and `A, B ↦ A V` for isometric isomorphisms `U`, `V`.
* `LinearMap.traceInner_rankOne_left`, `LinearMap.traceInner_rankOne_right`: pairing with the
  rank-one map `x ↦ ⟪v, x⟫ u` gives `re ⟪u, A v⟫`.
* `LinearMap.isGreatest_traceInner_frobenius_le_one`, `LinearMap.traceInner_eq_frobenius_iff`:
  **Frobenius self-duality**. `‖A‖_F` is the greatest value of `⟪D, A⟫` over `‖D‖_F ≤ 1`, and
  for `A ≠ 0` it is attained only at `‖A‖_F⁻¹ A` (`LinearMap.traceInner_frobenius_inv_smul`).
* `LinearMap.traceInner_eq_trace`: over `ℝ`, `⟪A, B⟫ = tr (A† B)`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Section IV.2.
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The real trace pairing of `A` and `B` is the real part of the trace of `A.adjoint ∘ₗ B`. -/
noncomputable def traceInner (A B : E →ₗ[𝕜] F) : ℝ :=
  RCLike.re (trace 𝕜 E (A.adjoint ∘ₗ B))

/-- The value of `traceInner` is the real part of the trace of the adjoint composition. -/
theorem traceInner_def (A B : E →ₗ[𝕜] F) :
    traceInner A B = RCLike.re (trace 𝕜 E (A.adjoint ∘ₗ B)) := by
  rw [traceInner]

/-- The real trace pairing `traceInner` is commutative. -/
theorem traceInner_comm (A B : E →ₗ[𝕜] F) : traceInner A B = traceInner B A := by
  have hadj : (B.adjoint ∘ₗ A).adjoint = A.adjoint ∘ₗ B := by
    rw [adjoint_comp, adjoint_adjoint]
  rw [traceInner_def, traceInner_def, ← hadj, trace_adjoint, RCLike.conj_re]

/-- The real trace pairing `traceInner` is additive in its first argument. -/
@[simp] theorem traceInner_add_left (A B C : E →ₗ[𝕜] F) :
    traceInner (A + B) C = traceInner A C + traceInner B C := by
  simp only [traceInner_def, map_add, add_comp]

/-- The real trace pairing `traceInner` respects real scaling in its first argument,
where the scalar acts through the inclusion `ℝ → 𝕜`. -/
@[simp] theorem traceInner_smul_left (A B : E →ₗ[𝕜] F) (r : ℝ) :
    traceInner ((r : 𝕜) • A) B = r * traceInner A B := by
  simp only [traceInner_def, map_smulₛₗ, RCLike.conj_ofReal, smul_comp, RingHom.id_apply,
    smul_eq_mul, RCLike.re_ofReal_mul]

/-- The real trace pairing is additive in its second argument. -/
@[simp] theorem traceInner_add_right (A B C : E →ₗ[𝕜] F) :
    traceInner A (B + C) = traceInner A B + traceInner A C := by
  rw [traceInner_comm A (B + C), traceInner_add_left, traceInner_comm B A,
    traceInner_comm C A]

/-- The real trace pairing respects real scaling in its second argument. -/
@[simp] theorem traceInner_smul_right (A B : E →ₗ[𝕜] F) (r : ℝ) :
    traceInner A ((r : 𝕜) • B) = r * traceInner A B := by
  rw [traceInner_comm A ((r : 𝕜) • B), traceInner_smul_left, traceInner_comm B A]

/-- The real trace pairing with zero in its first argument vanishes. -/
@[simp] theorem traceInner_zero_left (A : E →ₗ[𝕜] F) : traceInner 0 A = 0 := by
  simp only [traceInner_def, map_zero, zero_comp]

/-- The real trace pairing with zero in its second argument vanishes. -/
@[simp] theorem traceInner_zero_right (A : E →ₗ[𝕜] F) : traceInner A 0 = 0 := by
  rw [traceInner_comm, traceInner_zero_left]

/-- Negating the first argument negates the real trace pairing. -/
@[simp] theorem traceInner_neg_left (A B : E →ₗ[𝕜] F) : traceInner (-A) B = -traceInner A B := by
  simp only [traceInner_def, map_neg, neg_comp]

/-- Negating the second argument negates the real trace pairing. -/
@[simp] theorem traceInner_neg_right (A B : E →ₗ[𝕜] F) : traceInner A (-B) = -traceInner A B := by
  rw [traceInner_comm A (-B), traceInner_neg_left, traceInner_comm B A]

/-- The real trace pairing distributes over subtraction in its first argument. -/
@[simp] theorem traceInner_sub_left (A B C : E →ₗ[𝕜] F) :
    traceInner (A - B) C = traceInner A C - traceInner B C := by
  simp only [sub_eq_add_neg, traceInner_add_left, traceInner_neg_left]

/-- The real trace pairing distributes over subtraction in its second argument. -/
@[simp] theorem traceInner_sub_right (A B C : E →ₗ[𝕜] F) :
    traceInner A (B - C) = traceInner A B - traceInner A C := by
  simp only [sub_eq_add_neg, traceInner_add_right, traceInner_neg_right]

/-- Pairing `A` with itself gives the square of its Frobenius seminorm. -/
@[simp] theorem traceInner_self_eq_sq_frobenius (A : E →ₗ[𝕜] F) :
    traceInner A A = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A ^ 2 := by
  rw [traceInner_def, ← TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_eq_re_trace]

/-- **Cauchy–Schwarz for the real trace pairing**: `|⟪A, B⟫| ≤ ‖A‖_F ‖B‖_F`. -/
theorem abs_traceInner_le_frobenius_mul_frobenius (A B : E →ₗ[𝕜] F) :
    |traceInner A B| ≤ TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A *
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F B := by
  rw [traceInner_def]
  exact (RCLike.abs_re_le_norm _).trans
    (TauCeti.UnitarilyInvariantSeminorm.norm_trace_adjoint_comp_le A B)

/-- The real trace pairing is invariant under taking adjoints: `⟪A†, B†⟫ = ⟪A, B⟫`. -/
@[simp] theorem traceInner_adjoint_adjoint (A B : E →ₗ[𝕜] F) :
    traceInner A.adjoint B.adjoint = traceInner A B := by
  rw [traceInner_def, adjoint_adjoint, trace_comp_comm', ← traceInner_def, traceInner_comm]

section Isometry

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- Composing both arguments on the left with the same linear isometry leaves the real trace
pairing unchanged: `⟪W A, W B⟫ = ⟪A, B⟫`. -/
@[simp] theorem traceInner_linearIsometry_comp (A B : E →ₗ[𝕜] F) (W : F →ₗᵢ[𝕜] G) :
    traceInner (W.toLinearMap ∘ₗ A) (W.toLinearMap ∘ₗ B) = traceInner A B := by
  rw [traceInner_def, traceInner_def, adjoint_comp, comp_assoc, ← comp_assoc B,
    LinearIsometry.adjoint_comp_self', id_comp]

/-- Composing both arguments on the left with the same isometric isomorphism leaves the real
trace pairing unchanged: `⟪U A, U B⟫ = ⟪A, B⟫`. -/
@[simp] theorem traceInner_linearIsometryEquiv_comp (A B : E →ₗ[𝕜] F) (U : F ≃ₗᵢ[𝕜] G) :
    traceInner (U.toLinearMap ∘ₗ A) (U.toLinearMap ∘ₗ B) = traceInner A B :=
  traceInner_linearIsometry_comp A B U.toLinearIsometry

/-- Composing both arguments on the right with the adjoint of the same linear isometry (a
coisometry) leaves the real trace pairing unchanged: `⟪A W†, B W†⟫ = ⟪A, B⟫`. -/
@[simp] theorem traceInner_comp_adjoint_linearIsometry (A B : E →ₗ[𝕜] F) (W : E →ₗᵢ[𝕜] G) :
    traceInner (A ∘ₗ W.toLinearMap.adjoint) (B ∘ₗ W.toLinearMap.adjoint) = traceInner A B := by
  rw [← traceInner_adjoint_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint,
    traceInner_linearIsometry_comp, traceInner_adjoint_adjoint]

/-- Composing both arguments on the right with the same isometric isomorphism leaves the real
trace pairing unchanged: `⟪A V, B V⟫ = ⟪A, B⟫`. -/
@[simp] theorem traceInner_comp_linearIsometryEquiv (A B : E →ₗ[𝕜] F) (V : G ≃ₗᵢ[𝕜] E) :
    traceInner (A ∘ₗ V.toLinearMap) (B ∘ₗ V.toLinearMap) = traceInner A B := by
  have hV : V.toLinearMap = V.symm.toLinearIsometry.toLinearMap.adjoint :=
    V.symm.adjoint_toLinearMap_eq_symm.symm
  rw [hV, traceInner_comp_adjoint_linearIsometry]

end Isometry

/-- The real trace pairing with a rank-one map `x ↦ ⟪v, x⟫ u` on the left:
`⟪u ⊗ v, A⟫ = re ⟪u, A v⟫`. -/
@[simp] theorem traceInner_rankOne_left (u : F) (v : E) (A : E →ₗ[𝕜] F) :
    traceInner (InnerProductSpace.rankOne 𝕜 u v).toLinearMap A = RCLike.re ⟪u, A v⟫_𝕜 := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  have h : A ∘ₗ (InnerProductSpace.rankOne 𝕜 u v).toLinearMap.adjoint =
      (InnerProductSpace.rankOne 𝕜 (A v) u).toLinearMap := by
    rw [ContinuousLinearMap.adjoint_toLinearMap, InnerProductSpace.adjoint_rankOne]
    exact congrArg ContinuousLinearMap.toLinearMap
      (InnerProductSpace.comp_rankOne v u A.toContinuousLinearMap)
  rw [traceInner_def, trace_comp_comm', h, InnerProductSpace.trace_rankOne]

/-- The real trace pairing with a rank-one map `x ↦ ⟪v, x⟫ u` on the right:
`⟪A, u ⊗ v⟫ = re ⟪A v, u⟫`. -/
@[simp] theorem traceInner_rankOne_right (A : E →ₗ[𝕜] F) (u : F) (v : E) :
    traceInner A (InnerProductSpace.rankOne 𝕜 u v).toLinearMap = RCLike.re ⟪A v, u⟫_𝕜 := by
  rw [traceInner_comm, traceInner_rankOne_left, ← inner_conj_symm, RCLike.conj_re]

/-! ### Frobenius self-duality -/

/-- The Frobenius normalization `‖A‖_F⁻¹ A` pairs with `A` to `‖A‖_F`; for `A = 0` both sides
vanish. -/
theorem traceInner_frobenius_inv_smul (A : E →ₗ[𝕜] F) :
    traceInner ((((TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A) A =
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A := by
  rw [traceInner_smul_left, traceInner_self_eq_sq_frobenius, sq, ← mul_assoc, inv_mul_mul_self]

/-- **Frobenius self-duality**: `‖A‖_F` is the greatest value of the real trace pairing
`⟪D, A⟫` over the Frobenius unit ball `‖D‖_F ≤ 1`. It is attained at `‖A‖_F⁻¹ A`, and only there
when `A ≠ 0` (`LinearMap.traceInner_eq_frobenius_iff`). -/
theorem isGreatest_traceInner_frobenius_le_one (A : E →ₗ[𝕜] F) :
    IsGreatest {r : ℝ | ∃ D : E →ₗ[𝕜] F,
        TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F D ≤ 1 ∧ traceInner D A = r}
      (TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A) := by
  set N := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F
  refine ⟨⟨(((N A)⁻¹ : ℝ) : 𝕜) • A, ?_, traceInner_frobenius_inv_smul A⟩, ?_⟩
  · rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_inv, abs_of_nonneg (apply_nonneg N A)]
    exact inv_mul_le_one_of_le₀ le_rfl (apply_nonneg N A)
  · rintro r ⟨D, hD, rfl⟩
    calc traceInner D A ≤ |traceInner D A| := le_abs_self _
      _ ≤ N D * N A := abs_traceInner_le_frobenius_mul_frobenius D A
      _ ≤ 1 * N A := mul_le_mul_of_nonneg_right hD (apply_nonneg N A)
      _ = N A := one_mul _

/-- **Uniqueness in Frobenius self-duality**: for `A ≠ 0`, a map `D` in the Frobenius unit ball
attains `⟪D, A⟫ = ‖A‖_F` exactly when `D = ‖A‖_F⁻¹ A`. -/
theorem traceInner_eq_frobenius_iff {D A : E →ₗ[𝕜] F}
    (hD : TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F D ≤ 1) (hA : A ≠ 0) :
    traceInner D A = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A ↔
      D = (((TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A := by
  set N := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ traceInner_frobenius_inv_smul A⟩
  have ha : N A ≠ 0 :=
    (TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_zero_iff).not.mpr hA
  set B := (((N A)⁻¹ : ℝ) : 𝕜) • A
  -- `‖D - B‖_F² = ‖D‖_F² - 2 ⟪D, B⟫ + ‖B‖_F² = ‖D‖_F² - 1 ≤ 0`.
  have hDB : traceInner D B = 1 := by
    rw [traceInner_smul_right, h, inv_mul_cancel₀ ha]
  have hBB : traceInner B B = 1 := by
    rw [traceInner_smul_right, traceInner_frobenius_inv_smul, inv_mul_cancel₀ ha]
  have hDD : traceInner D D ≤ 1 := by
    rw [traceInner_self_eq_sq_frobenius]
    exact pow_le_one₀ (apply_nonneg N D) hD
  have hsq : N (D - B) ^ 2 ≤ 0 := by
    rw [← traceInner_self_eq_sq_frobenius, traceInner_sub_left, traceInner_sub_right,
      traceInner_sub_right, traceInner_comm B D]
    linarith
  rw [← sub_eq_zero, ← TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_zero_iff]
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))

/-- Over `ℝ`, the real trace pairing is the trace of `A† B` itself. -/
theorem traceInner_eq_trace {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A B : E →ₗ[ℝ] F) : traceInner A B = trace ℝ E (A.adjoint ∘ₗ B) := by
  rw [traceInner_def, RCLike.re_to_real]

/-- The real trace pairing agrees with the Hilbert–Schmidt inner product. -/
theorem traceInner_eq_hilbertSchmidtInner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A B : E →ₗ[ℝ] F) :
    traceInner A B = A.toContinuousLinearMap.hilbertSchmidtInner B.toContinuousLinearMap := by
  let b := stdOrthonormalBasis ℝ E
  rw [traceInner_def, trace_adjoint_comp_eq_sum_inner b A B, RCLike.re_to_real,
    ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b]
  simp only [LinearMap.coe_toContinuousLinearMap']

end LinearMap
