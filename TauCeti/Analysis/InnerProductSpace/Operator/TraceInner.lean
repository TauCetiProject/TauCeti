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
diagonal is the square of `TauCeti.UnitarilyInvariantSeminorm.frobenius`.
Over `ℝ`, `LinearMap.traceInner_eq_hilbertSchmidtInner` identifies this pairing with
`ContinuousLinearMap.hilbertSchmidtInner`.

The pairing is a real inner product on the space of linear maps whose norm is the Frobenius
norm `‖·‖_F`. This file records the facts that make it usable as one: the Cauchy–Schwarz
inequality, invariance under linear isometries on the left, under linear isometric equivalences
on the right and under passing to adjoints, and the self-duality of the Frobenius norm. The last
is the Frobenius counterpart of the duality between the operator norm and the nuclear seminorm,
where the canonical polar factor attains the nuclear seminorm over the operator-norm unit ball.

## Main results

* `LinearMap.abs_traceInner_le_frobenius_mul_frobenius`: Cauchy–Schwarz,
  `|⟪A, B⟫| ≤ ‖A‖_F ‖B‖_F`.
* `LinearMap.traceInner_self_eq_zero_iff`: definiteness, `⟪A, A⟫ = 0 ↔ A = 0`.
* `LinearMap.traceInner_linearIsometry_comp`, `LinearMap.traceInner_linearIsometryEquiv_comp`:
  `⟪W A, W B⟫ = ⟪A, B⟫` for a linear isometry, or a linear isometric equivalence, `W`.
* `LinearMap.traceInner_comp_linearIsometryEquiv`: `⟪A V, B V⟫ = ⟪A, B⟫` for a linear isometric
  equivalence `V`, and `LinearMap.traceInner_comp_adjoint_linearIsometry`: `⟪A W†, B W†⟫ = ⟪A, B⟫`
  for a linear isometry `W`.
* `LinearMap.traceInner_rankOne_left`, `LinearMap.traceInner_rankOne_right`: pairing with the
  rank-one map `x ↦ ⟪v, x⟫ u` gives `re ⟪u, A v⟫`.
* `LinearMap.traceInner_adjoint`: `⟪A†, B†⟫ = ⟪A, B⟫`.
* `LinearMap.traceInner_eq_trace`: over `ℝ`, `⟪A, B⟫ = tr (A† B)`.
* `LinearMap.isGreatest_traceInner_frobenius`: `‖A‖_F` is the greatest value of `⟪D, A⟫` over
  `‖D‖_F ≤ 1`, and `LinearMap.frobenius_le_one_and_traceInner_eq_frobenius_iff`: for `A ≠ 0`
  it is attained only at the Frobenius normalization `‖A‖_F⁻¹ • A`, which pairs with `A` to
  `‖A‖_F` (`LinearMap.traceInner_frobenius_inv_smul`).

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

/-- The real trace pairing is definite: `⟪A, A⟫ = 0` only for `A = 0`. This is a pre-order simp
lemma so that it fires before `traceInner_self_eq_sq_frobenius` rewrites the diagonal. -/
@[simp↓] theorem traceInner_self_eq_zero_iff {A : E →ₗ[𝕜] F} : traceInner A A = 0 ↔ A = 0 := by
  rw [traceInner_self_eq_sq_frobenius, sq_eq_zero_iff,
    TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_zero_iff]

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

/-- **Cauchy–Schwarz for the real trace pairing**: `|⟪A, B⟫| ≤ ‖A‖_F ‖B‖_F`. -/
theorem abs_traceInner_le_frobenius_mul_frobenius (A B : E →ₗ[𝕜] F) :
    |traceInner A B| ≤ TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A *
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F B :=
  (RCLike.abs_re_le_norm _).trans
    (TauCeti.UnitarilyInvariantSeminorm.norm_trace_adjoint_comp_le A B)

/-- The real trace pairing is unchanged by passing to adjoints: `⟪A†, B†⟫ = ⟪A, B⟫`. -/
@[simp] theorem traceInner_adjoint (A B : E →ₗ[𝕜] F) :
    traceInner A.adjoint B.adjoint = traceInner A B := by
  rw [traceInner_def, adjoint_adjoint, trace_comp_comm', ← traceInner_def, traceInner_comm]

/-- Over `ℝ`, the real trace pairing is the trace of `A† B` itself. -/
theorem traceInner_eq_trace {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A B : E →ₗ[ℝ] F) :
    traceInner A B = trace ℝ E (A.adjoint ∘ₗ B) := by
  rw [traceInner_def, RCLike.re_to_real]

section Isometry

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- Composing both arguments on the left with a linear isometry leaves the real trace pairing
unchanged: `⟪W A, W B⟫ = ⟪A, B⟫`. -/
@[simp] theorem traceInner_linearIsometry_comp (A B : E →ₗ[𝕜] F) (W : F →ₗᵢ[𝕜] G) :
    traceInner (W.toLinearMap ∘ₗ A) (W.toLinearMap ∘ₗ B) = traceInner A B := by
  rw [traceInner_def, traceInner_def, adjoint_comp, comp_assoc, ← comp_assoc B,
    W.adjoint_comp_self', id_comp]

/-- Composing both arguments on the left with a linear isometric equivalence leaves the real
trace pairing unchanged: `⟪U A, U B⟫ = ⟪A, B⟫`. This is `traceInner_linearIsometry_comp` for the
coercion of an equivalence to a linear map. -/
@[simp] theorem traceInner_linearIsometryEquiv_comp (A B : E →ₗ[𝕜] F) (U : F ≃ₗᵢ[𝕜] G) :
    traceInner ((U : F →ₗ[𝕜] G) ∘ₗ A) ((U : F →ₗ[𝕜] G) ∘ₗ B) = traceInner A B := by
  have hU : (U : F →ₗ[𝕜] G) = U.toLinearIsometry.toLinearMap := LinearMap.ext fun _ ↦ by simp
  rw [hU, traceInner_linearIsometry_comp]

/-- Composing both arguments on the right with a linear isometric equivalence leaves the real
trace pairing unchanged: `⟪A V, B V⟫ = ⟪A, B⟫`. -/
@[simp] theorem traceInner_comp_linearIsometryEquiv (A B : E →ₗ[𝕜] F) (V : G ≃ₗᵢ[𝕜] E) :
    traceInner (A ∘ₗ (V : G →ₗ[𝕜] E)) (B ∘ₗ (V : G →ₗ[𝕜] E)) = traceInner A B := by
  rw [← traceInner_adjoint, adjoint_comp, adjoint_comp, V.adjoint_coe_eq_symm,
    traceInner_linearIsometryEquiv_comp, traceInner_adjoint]

/-- Composing both arguments on the right with the adjoint of the same linear isometry (a
coisometry) leaves the real trace pairing unchanged: `⟪A W†, B W†⟫ = ⟪A, B⟫`. -/
@[simp] theorem traceInner_comp_adjoint_linearIsometry (A B : E →ₗ[𝕜] F) (W : E →ₗᵢ[𝕜] G) :
    traceInner (A ∘ₗ W.toLinearMap.adjoint) (B ∘ₗ W.toLinearMap.adjoint) = traceInner A B := by
  rw [← traceInner_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint,
    traceInner_linearIsometry_comp, traceInner_adjoint]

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
  rw [traceInner_comm, traceInner_rankOne_left, inner_re_symm]

/-! ### Self-duality of the Frobenius norm -/

/-- The Frobenius normalization `‖A‖_F⁻¹ A` pairs with `A` to `‖A‖_F`; for `A = 0` both sides
vanish. -/
theorem traceInner_frobenius_inv_smul (A : E →ₗ[𝕜] F) :
    traceInner ((((TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A) A =
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A := by
  rw [traceInner_smul_left, traceInner_self_eq_sq_frobenius, sq, ← mul_assoc, inv_mul_mul_self]

/-- The Frobenius normalization `‖A‖_F⁻¹ • A` lies in the Frobenius unit ball and pairs with `A`
to `‖A‖_F`. -/
private theorem frobenius_inv_smul_le_one_and_traceInner (A : E →ₗ[𝕜] F) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F
        ((((TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A) ≤ 1 ∧
      traceInner ((((TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A) A =
        TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A := by
  have ha : 0 ≤ TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A := apply_nonneg _ A
  refine ⟨?_, traceInner_frobenius_inv_smul A⟩
  rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 ha)]
  exact inv_mul_le_one_of_le₀ le_rfl ha

/-- **Self-duality of the Frobenius norm**: `‖A‖_F` is the greatest value of the real trace
pairing `⟪D, A⟫` over `‖D‖_F ≤ 1`. The Frobenius normalization `‖A‖_F⁻¹ • A` attains it. -/
theorem isGreatest_traceInner_frobenius (A : E →ₗ[𝕜] F) :
    IsGreatest {r : ℝ | ∃ D : E →ₗ[𝕜] F,
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F D ≤ 1 ∧ traceInner D A = r}
      (TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A) := by
  refine ⟨⟨_, frobenius_inv_smul_le_one_and_traceInner A⟩, ?_⟩
  rintro r ⟨D, hD, rfl⟩
  rw [traceInner_def]
  exact (TauCeti.UnitarilyInvariantSeminorm.re_trace_adjoint_comp_le D A).trans
    (mul_le_of_le_one_left (apply_nonneg _ A) hD)

/-- **The maximizer of Frobenius self-duality is unique**: for `A ≠ 0`, a map `D` with
`‖D‖_F ≤ 1` has `⟪D, A⟫ = ‖A‖_F` exactly when it is the Frobenius normalization
`‖A‖_F⁻¹ • A`. -/
theorem frobenius_le_one_and_traceInner_eq_frobenius_iff {A : E →ₗ[𝕜] F} (hA : A ≠ 0)
    (D : E →ₗ[𝕜] F) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F D ≤ 1 ∧
        traceInner D A = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A ↔
      D = (((TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A := by
  refine ⟨fun ⟨hD, hDA⟩ ↦ ?_, fun h ↦ h ▸ frobenius_inv_smul_le_one_and_traceInner A⟩
  have ha : 0 < TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A :=
    (apply_nonneg _ A).lt_of_ne
      (Ne.symm (mt TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_zero_iff.1 hA))
  -- With `⟪D, A⟫ = ‖A‖_F`, the square `‖D - ‖A‖_F⁻¹ • A‖_F²` expands to `‖D‖_F² - 1 ≤ 0`.
  have hsq :
      traceInner (D - (((TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A)
        (D - (((TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A)⁻¹ : ℝ) : 𝕜) • A) =
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F D ^ 2 - 1 := by
    simp only [traceInner_sub_left, traceInner_sub_right, traceInner_smul_left,
      traceInner_smul_right, traceInner_comm A D, hDA]
    rw [traceInner_self_eq_sq_frobenius D, traceInner_self_eq_sq_frobenius A]
    field_simp
    ring
  have hd := apply_nonneg (TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F) D
  refine sub_eq_zero.1 <| traceInner_self_eq_zero_iff.1 <|
    le_antisymm (hsq.trans_le (by nlinarith [hD, hd])) ?_
  rw [traceInner_self_eq_sq_frobenius]
  positivity

end LinearMap
