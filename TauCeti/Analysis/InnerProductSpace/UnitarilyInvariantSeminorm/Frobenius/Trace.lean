/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Trace

/-!
# The Frobenius seminorm through traces

For linear maps `A B : E →ₗ[𝕜] F` between finite-dimensional inner product spaces, the
Hilbert–Schmidt inner product of `A` and `B` is the trace `tr (A† B)`, and the Frobenius seminorm
`‖A‖_F` of `TauCeti.UnitarilyInvariantSeminorm.frobenius` is its square root on the diagonal. This
file records that identity, the Cauchy–Schwarz inequality `‖tr (A† B)‖ ≤ ‖A‖_F ‖B‖_F`, and the
behaviour of `‖·‖_F` under orthogonal projections, the tools for second-moment arguments with
linear maps.

## Main results

* `TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_eq_trace`: `‖A‖_F² = tr (A† A)`.
* `TauCeti.UnitarilyInvariantSeminorm.trace_comp_adjoint_comp_comp_adjoint`:
  `tr (A A† B B†) = ‖A† B‖_F²`.
* `TauCeti.UnitarilyInvariantSeminorm.re_trace_sum_comp_adjoint_eq_sum_sq_frobenius` and
  `TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_sum_comp_adjoint`: for `Q = ∑ A_i A_i†`,
  `re (tr Q) = ∑ ‖A_i‖_F²` and `‖Q‖_F² = ∑_i ∑_j ‖A_i† A_j‖_F²`.
* `TauCeti.UnitarilyInvariantSeminorm.norm_trace_adjoint_comp_le`: Cauchy–Schwarz,
  `‖tr (A† B)‖ ≤ ‖A‖_F ‖B‖_F`.
* `TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_starProjection`: the orthogonal projection onto
  `U` has `‖pr_U‖_F² = dim U`.
* `TauCeti.UnitarilyInvariantSeminorm.frobenius_id`,
  `TauCeti.UnitarilyInvariantSeminorm.frobenius_one` and
  `TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_one`: the identity of `E` has `‖1‖_F² = dim E`.
* `Submodule.norm_trace_starProjection_comp_le`: `‖tr (pr_U Q)‖ ≤ √(dim U) ‖Q‖_F`.
* `TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_comp_starProjection` and
  `TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_starProjection_comp`: `‖A pr_U‖_F²` and
  `‖pr_U Y‖_F²` as the Hilbert–Schmidt inner products `tr (pr_U† (A† A))` and `tr (pr_U† (Y Y†))`.
* `TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_eq_sq_frobenius_add_sq_frobenius`: an
  orthogonal projection `p` splits `‖A‖_F² = ‖p A‖_F² + ‖(1 - p) A‖_F²`.
* `TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_one_sub_mul_comp_le`: for an orthogonal
  projection `p` and any endomorphism `q`, `‖(1 - p q) A‖_F² ≤ ‖(1 - p) A‖_F² + ‖(1 - q) A‖_F²`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Section IV.2.
* `sq_frobenius_one_sub_mul_comp_le` is adapted from grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), file
  `src/New/Spanning/SecondMoment/FewTranslates.lean`,
  `New.hilbertSchmidtNorm_one_sub_mul_comp_sq_le`.
-/

public section

open Module LinearMap

open scoped InnerProductSpace

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The Frobenius seminorm through the trace**: `‖A‖_F² = tr (A† A)`. -/
theorem sq_frobenius_eq_trace (A : E →ₗ[𝕜] F) :
    ((frobenius 𝕜 E F A ^ 2 : ℝ) : 𝕜) = trace 𝕜 E (A.adjoint ∘ₗ A) := by
  rw [A.trace_adjoint_comp_self_eq_sum_norm_apply_sq (stdOrthonormalBasis 𝕜 E),
    sq_frobenius_apply (stdOrthonormalBasis 𝕜 E)]

/-- The real part of `tr (A† A)` is `‖A‖_F²`. -/
theorem sq_frobenius_eq_re_trace (A : E →ₗ[𝕜] F) :
    frobenius 𝕜 E F A ^ 2 = RCLike.re (trace 𝕜 E (A.adjoint ∘ₗ A)) := by
  rw [← sq_frobenius_eq_trace, RCLike.ofReal_re]

/-- **Gram entries of frame operators.** For linear maps `A` and `B` into the same space, the trace
of `A A† B B†` is `‖A† B‖_F²`. -/
theorem trace_comp_adjoint_comp_comp_adjoint {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G] (A : E →ₗ[𝕜] F) (B : G →ₗ[𝕜] F) :
    trace 𝕜 F ((A ∘ₗ A.adjoint) ∘ₗ (B ∘ₗ B.adjoint)) =
      ((frobenius 𝕜 G E (A.adjoint ∘ₗ B) ^ 2 : ℝ) : 𝕜) := by
  rw [sq_frobenius_eq_trace, adjoint_comp, adjoint_adjoint, ← comp_assoc, trace_comp_comm']
  simp only [comp_assoc]

section Family

variable {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace 𝕜 (V i)] [∀ i, FiniteDimensional 𝕜 (V i)]

/-- For `Q = ∑ i ∈ s, A i ∘ₗ (A i)†`, the real part of the trace of `Q` is `∑ i ∈ s, ‖A i‖_F²`. -/
theorem re_trace_sum_comp_adjoint_eq_sum_sq_frobenius (A : ∀ i, V i →ₗ[𝕜] F) (s : Finset ι) :
    RCLike.re (trace 𝕜 F (∑ i ∈ s, A i ∘ₗ (A i).adjoint)) =
      ∑ i ∈ s, frobenius 𝕜 (V i) F (A i) ^ 2 := by
  simp only [map_sum, sq_frobenius_eq_re_trace, trace_comp_comm' (A _) (adjoint (A _))]

/-- For `Q = ∑ i ∈ s, A i ∘ₗ (A i)†`, the squared Frobenius seminorm of `Q` is the sum of the
squared Frobenius seminorms of all `(A i)† ∘ₗ A j` with `i, j ∈ s`. -/
theorem sq_frobenius_sum_comp_adjoint (A : ∀ i, V i →ₗ[𝕜] F) (s : Finset ι) :
    frobenius 𝕜 F F (∑ i ∈ s, A i ∘ₗ (A i).adjoint) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, frobenius 𝕜 (V j) (V i) ((A i).adjoint ∘ₗ A j) ^ 2 := by
  have hQ : (∑ i ∈ s, A i ∘ₗ (A i).adjoint).adjoint = ∑ i ∈ s, A i ∘ₗ (A i).adjoint := by
    simp only [map_sum, adjoint_comp, adjoint_adjoint]
  rw [sq_frobenius_eq_re_trace, hQ, ← Module.End.mul_eq_comp, Finset.sum_mul_sum]
  simp only [map_sum, Module.End.mul_eq_comp, trace_comp_adjoint_comp_comp_adjoint,
    RCLike.ofReal_re]

end Family

/-- **Cauchy–Schwarz for the Hilbert–Schmidt inner product**: `‖tr (A† B)‖ ≤ ‖A‖_F ‖B‖_F`. -/
theorem norm_trace_adjoint_comp_le (A B : E →ₗ[𝕜] F) :
    ‖trace 𝕜 E (A.adjoint ∘ₗ B)‖ ≤ frobenius 𝕜 E F A * frobenius 𝕜 E F B := by
  set b := stdOrthonormalBasis 𝕜 E
  rw [A.trace_adjoint_comp_eq_sum_inner b, frobenius_apply b, frobenius_apply b]
  calc ‖∑ i, ⟪A (b i), B (b i)⟫_𝕜‖ ≤ ∑ i, ‖A (b i)‖ * ‖B (b i)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _)
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

-- The priority puts this rule before `frobenius_apply_eq_sqrt_sum_sq_singularValues`, a simp lemma
-- that rewrites every `frobenius` as a sum over singular values.
variable (𝕜 E) in
/-- The Frobenius seminorm of the identity map of `E` is `√(dim E)`. -/
@[simp high]
theorem frobenius_id : frobenius 𝕜 E E .id = √(finrank 𝕜 E : ℝ) := by
  rw [frobenius_apply (stdOrthonormalBasis 𝕜 E)]
  simp

/-- The absolute trace of an endomorphism is bounded by its Frobenius seminorm times the
square root of the dimension. -/
theorem _root_.LinearMap.norm_trace_le_sqrt_finrank_mul_frobenius (A : End 𝕜 E) :
    ‖trace 𝕜 E A‖ ≤ √(finrank 𝕜 E : ℝ) * frobenius 𝕜 E E A := by
  simpa only [adjoint_id, id_comp, frobenius_id] using norm_trace_adjoint_comp_le (.id : End 𝕜 E) A

/-- The real part of the Hilbert–Schmidt inner product is at most `‖A‖_F ‖B‖_F`. -/
theorem re_trace_adjoint_comp_le (A B : E →ₗ[𝕜] F) :
    RCLike.re (trace 𝕜 E (A.adjoint ∘ₗ B)) ≤ frobenius 𝕜 E F A * frobenius 𝕜 E F B :=
  (RCLike.re_le_norm _).trans (norm_trace_adjoint_comp_le A B)

omit [FiniteDimensional 𝕜 F] in
/-- The squared Frobenius seminorm of the orthogonal projection onto `U` is `dim U`. -/
theorem sq_frobenius_starProjection (U : Submodule 𝕜 E) :
    frobenius 𝕜 E E (U.starProjection : E →ₗ[𝕜] E) ^ 2 = finrank 𝕜 U := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [sq_frobenius_eq_trace, U.isSymmetricProjection_starProjection.isSymmetric.adjoint_eq,
    U.starProjection_toLinearMap_comp_self, U.trace_starProjection, RCLike.ofReal_natCast]

-- The priority puts this rule before `frobenius_apply_eq_sqrt_sum_sq_singularValues`, a simp lemma
-- that rewrites every `frobenius` as a sum over singular values.
omit [FiniteDimensional 𝕜 F] in
/-- The Frobenius seminorm of the orthogonal projection onto `U` is `√(dim U)`. -/
@[simp high]
theorem frobenius_starProjection (U : Submodule 𝕜 E) :
    frobenius 𝕜 E E (U.starProjection : E →ₗ[𝕜] E) = √(finrank 𝕜 U : ℝ) := by
  rw [← sq_frobenius_starProjection U, Real.sqrt_sq (apply_nonneg ..)]

variable (𝕜 E) in
/-- The Frobenius seminorm of the identity of `E`, as the unit `1` of its endomorphism ring, is
`√(dim E)`. -/
@[simp high]
theorem frobenius_one : frobenius 𝕜 E E 1 = √(finrank 𝕜 E : ℝ) := by
  rw [Module.End.one_eq_id, frobenius_id]

variable (𝕜 E) in
/-- The squared Frobenius seminorm of the identity of `E` is `dim E`. -/
theorem sq_frobenius_one : frobenius 𝕜 E E 1 ^ 2 = finrank 𝕜 E := by
  rw [frobenius_one, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The trace pairing with the orthogonal projection onto `U` has norm at most
`√(dim U)` times the Frobenius seminorm of the paired operator. -/
theorem _root_.Submodule.norm_trace_starProjection_comp_le (U : Submodule 𝕜 E) (Q : E →ₗ[𝕜] E) :
    ‖trace 𝕜 E (U.starProjection.toLinearMap ∘ₗ Q)‖ ≤
      √(finrank 𝕜 U : ℝ) * frobenius 𝕜 E E Q := by
  simpa only [U.starProjection_isSymmetric.adjoint_eq, frobenius_starProjection] using
    norm_trace_adjoint_comp_le U.starProjection.toLinearMap Q

/-- The squared Frobenius seminorm of `A pr_U` is the Hilbert–Schmidt inner product of `pr_U` with
`A† A`: `‖A pr_U‖_F² = tr (pr_U† (A† A))`. -/
theorem sq_frobenius_comp_starProjection (A : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) :
    ((frobenius 𝕜 E F (A ∘ₗ (U.starProjection : E →ₗ[𝕜] E)) ^ 2 : ℝ) : 𝕜) =
      trace 𝕜 E ((U.starProjection : E →ₗ[𝕜] E).adjoint ∘ₗ (A.adjoint ∘ₗ A)) := by
  have hU := U.isSymmetricProjection_starProjection
  rw [sq_frobenius_eq_trace, adjoint_comp, hU.isSymmetric.adjoint_eq, comp_assoc,
    trace_comp_comm', comp_assoc, comp_assoc, U.starProjection_toLinearMap_comp_self,
    ← comp_assoc, trace_comp_comm']

/-- The squared Frobenius seminorm of `pr_U Y` is the Hilbert–Schmidt inner product of `pr_U` with
`Y Y†`: `‖pr_U Y‖_F² = tr (pr_U† (Y Y†))`. -/
theorem sq_frobenius_starProjection_comp (U : Submodule 𝕜 F) (Y : E →ₗ[𝕜] F) :
    ((frobenius 𝕜 E F ((U.starProjection : F →ₗ[𝕜] F) ∘ₗ Y) ^ 2 : ℝ) : 𝕜) =
      trace 𝕜 F ((U.starProjection : F →ₗ[𝕜] F).adjoint ∘ₗ (Y ∘ₗ Y.adjoint)) := by
  have hU := U.isSymmetricProjection_starProjection
  rw [sq_frobenius_eq_trace, adjoint_comp, hU.isSymmetric.adjoint_eq, comp_assoc,
    ← comp_assoc Y, U.starProjection_toLinearMap_comp_self, trace_comp_comm',
    comp_assoc]

omit [FiniteDimensional 𝕜 F] in
/-- Restricting to a subspace does not increase the Frobenius seminorm:
`‖A pr_U‖_F ≤ ‖A‖_F`. -/
theorem frobenius_comp_starProjection_le [FiniteDimensional 𝕜 F] (A : E →ₗ[𝕜] F)
    (U : Submodule 𝕜 E) :
    frobenius 𝕜 E F (A ∘ₗ (U.starProjection : E →ₗ[𝕜] E)) ≤ frobenius 𝕜 E F A := by
  rw [← frobenius_adjoint, ← frobenius_adjoint A, adjoint_comp,
    (U.isSymmetricProjection_starProjection).isSymmetric.adjoint_eq]
  exact frobenius_le_frobenius_of_norm_le fun x ↦ U.norm_starProjection_apply_le (A.adjoint x)

omit [FiniteDimensional 𝕜 F] in
/-- **Pythagoras for the Frobenius seminorm.** An orthogonal projection `p` of the target splits
`‖A‖_F² = ‖p A‖_F² + ‖(1 - p) A‖_F²`. -/
theorem sq_frobenius_eq_sq_frobenius_add_sq_frobenius {p : F →ₗ[𝕜] F}
    (hp : p.IsSymmetricProjection) (A : E →ₗ[𝕜] F) :
    frobenius 𝕜 E F A ^ 2 = frobenius 𝕜 E F (p ∘ₗ A) ^ 2 + frobenius 𝕜 E F ((1 - p) ∘ₗ A) ^ 2 := by
  simp only [sq_frobenius_apply (stdOrthonormalBasis 𝕜 E), ← Finset.sum_add_distrib, comp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hp.norm_sq_eq_add_norm_sq _

omit [FiniteDimensional 𝕜 F] in
/-- For an orthogonal projection `p` and any endomorphism `q` of the target: in squared Frobenius
seminorm, the part `(1 - p q) A` that `p q` misses is at most the sum of the parts that `p` and `q`
miss. -/
theorem sq_frobenius_one_sub_mul_comp_le {p : F →ₗ[𝕜] F} (hp : p.IsSymmetricProjection)
    (q : F →ₗ[𝕜] F) (A : E →ₗ[𝕜] F) :
    frobenius 𝕜 E F ((1 - p * q) ∘ₗ A) ^ 2 ≤
      frobenius 𝕜 E F ((1 - p) ∘ₗ A) ^ 2 +
        frobenius 𝕜 E F ((1 - q) ∘ₗ A) ^ 2 := by
  simp only [sq_frobenius_apply (stdOrthonormalBasis 𝕜 E), ← Finset.sum_add_distrib, comp_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  generalize A (stdOrthonormalBasis 𝕜 E i) = y
  -- Split `1 - p q` into the orthogonal parts `p (1 - q)` and `1 - p`.
  have h_range : p * (1 - p * q) = p * (1 - q) := by
    simp [mul_sub, ← mul_assoc, hp.isIdempotentElem.eq]
  have h_ker : (1 - p) * (1 - p * q) = 1 - p := by
    simp [mul_sub, ← mul_assoc, hp.isIdempotentElem.one_sub_mul_self]
  have h_split : ‖(1 - p * q) y‖ ^ 2 = ‖p ((1 - q) y)‖ ^ 2 + ‖(1 - p) y‖ ^ 2 := by
    rw [hp.norm_sq_eq_add_norm_sq, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp (1 - p), h_range, h_ker, mul_apply_eq_comp]
  have h_contract : ‖p ((1 - q) y)‖ ^ 2 ≤ ‖(1 - q) y‖ ^ 2 := by
    linarith [hp.norm_sq_eq_add_norm_sq ((1 - q) y),
      sq_nonneg ‖(1 - p) ((1 - q) y)‖]
  linarith

end TauCeti.UnitarilyInvariantSeminorm
