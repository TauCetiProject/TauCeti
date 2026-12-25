/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.MeanInequalities
import TauCeti.Data.ENNReal.Holder
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Horn
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance

/-!
# Hölder's inequality for Schatten gauges

For extended exponents `1 ≤ p, q, r ≤ ∞` with `1/r = 1/p + 1/q` (`ENNReal.HolderTriple p q r`) and
bounded operators `T : E → F` and `S : F → G` between Hilbert spaces,

  `‖S T‖_r ≤ ‖S‖_p ‖T‖_q`

for the extended Schatten gauges, with constant one
(`TauCeti.schattenGauge_comp_le_schattenGauge_mul_schattenGauge`). Both sides may be infinite. In
particular the product of an operator of `S_p` with one of `S_q` lies in `S_r`; for instance,
combined with `TauCeti.schattenGauge_adjoint`, it gives `‖A† B‖_r ≤ ‖A‖_{2r} ‖B‖_{2r}` for every
`r ≥ 1`. On the Schatten classes this is the contractive sesquilinear map
`(A, B) ↦ A† B : S_p(E, F) × S_q(G, F) → S_r(G, E)` (`TauCeti.SchattenClass.adjointCompL`,
`TauCeti.SchattenClass.norm_adjointCompL_apply_le`); for `q = 2r` its value at `(A, A)` controls the
square of the norm, `‖A‖_q² ≤ ‖A† A‖_r` (`TauCeti.SchattenClass.sq_norm_le_norm_adjointCompL_self`).

For finite `p` and `q` the inequality combines Horn's inequality for approximation numbers,
`∑_{n < k} aₙ(S T)^r ≤ ∑_{n < k} (aₙ(S) aₙ(T))^r`
(`ContinuousLinearMap.sum_rpow_singularValue_comp_le`), with Hölder's inequality for the
sequences `(aₙ(S)^r)` and `(aₙ(T)^r)` at the conjugate exponents `p/r` and `q/r`. If `p = ∞` then
`q = r`, and the inequality is the ideal bound `‖S T‖_r ≤ ‖S‖ ‖T‖_r` together with `‖S‖ ≤ ‖S‖_∞`;
the case `q = ∞` is symmetric.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  Theorem 3.3.14.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal InnerProduct NNReal

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Hölder's inequality for finite exponents: Horn's inequality for the approximation numbers and
Hölder's inequality for sequences. -/
private theorem schattenGauge_comp_le_schattenGauge_mul_schattenGauge_of_ne_top
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [p.HolderTriple q r]
    (hp : p ≠ ∞) (hq : q ≠ ∞) (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    schattenGauge r (S ∘L T) ≤ schattenGauge p S * schattenGauge q T := by
  have hr : r ≠ ∞ := ne_top_of_le_ne_top hp (ENNReal.HolderTriple.le p q r)
  have hpos (s : ℝ≥0∞) [Fact (1 ≤ s)] (hs : s ≠ ∞) : 0 < s.toReal :=
    ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hs
  have hpqr : Real.HolderTriple p.toReal q.toReal r.toReal :=
    ENNReal.HolderTriple.toReal r (hpos p hp) (hpos q hq)
  have hr0 := hpos r hr
  set a : ℕ → ℝ≥0∞ := fun n ↦ S.singularValue n
  set b : ℕ → ℝ≥0∞ := fun n ↦ T.singularValue n
  -- Horn's inequality on every partial sum.
  have hHorn : ∑' n, ((S ∘L T).singularValue n : ℝ≥0∞) ^ r.toReal ≤
      ∑' n, a n ^ r.toReal * b n ^ r.toReal := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
    refine iSup_mono fun k ↦ ?_
    simpa only [a, b, ENNReal.mul_rpow_of_nonneg _ _ hr0.le] using
      sum_rpow_singularValue_comp_le S T hr0.le k
  -- Hölder's inequality for the sequences `aₙ^r` and `bₙ^r` at the exponents `p/r` and `q/r`.
  have hHolder := ENNReal.inner_le_Lp_mul_Lq_tsum (fun n ↦ a n ^ r.toReal)
    (fun n ↦ b n ^ r.toReal) hpqr.holderConjugate_div_div
  simp only [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr0.ne', one_div_div] at hHolder
  rw [schattenGauge_eq_tsum_of_ne_top r hr, schattenGauge_eq_tsum_of_ne_top p hp,
    schattenGauge_eq_tsum_of_ne_top q hq]
  calc (∑' n, ((S ∘L T).singularValue n : ℝ≥0∞) ^ r.toReal) ^ (1 / r.toReal)
      ≤ ((∑' n, a n ^ p.toReal) ^ (r.toReal / p.toReal) *
          (∑' n, b n ^ q.toReal) ^ (r.toReal / q.toReal)) ^ (1 / r.toReal) :=
        ENNReal.rpow_le_rpow (hHorn.trans hHolder) (by positivity)
    _ = (∑' n, a n ^ p.toReal) ^ (1 / p.toReal) * (∑' n, b n ^ q.toReal) ^ (1 / q.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        congr 2 <;> field_simp

/-- **Hölder's inequality for Schatten gauges.** For `1 ≤ p, q, r ≤ ∞` with `1/r = 1/p + 1/q` and
bounded operators `T : E → F`, `S : F → G` between Hilbert spaces, `‖S T‖_r ≤ ‖S‖_p ‖T‖_q`. -/
theorem schattenGauge_comp_le_schattenGauge_mul_schattenGauge (p q r : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [Fact (1 ≤ r)] [p.HolderTriple q r] (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    schattenGauge r (S ∘L T) ≤ schattenGauge p S * schattenGauge q T := by
  by_cases hp : p = ∞
  · -- Then `q = r`, and `S` acts as a bounded left factor.
    subst hp
    obtain rfl : r = q := ENNReal.HolderTriple.unique ∞ q r q
    exact (schattenGauge_comp_le_left r S T).trans
      (mul_le_mul_left (enorm_le_schattenGauge ∞ S) _)
  by_cases hq : q = ∞
  · -- Then `p = r`, and `T` acts as a bounded right factor.
    subst hq
    obtain rfl : r = p := ENNReal.HolderTriple.unique p ∞ r p
    exact (schattenGauge_comp_le_right r S T).trans
      (mul_le_mul_right (enorm_le_schattenGauge ∞ T) _)
  exact schattenGauge_comp_le_schattenGauge_mul_schattenGauge_of_ne_top hp hq S T

section AdjointComp

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [p.HolderTriple q r]

variable (𝕜 p q r) in
/-- The sesquilinear map `(A, B) ↦ A† B`, before the norm bound. -/
private def SchattenClass.adjointCompₛₗ :
    SchattenClass 𝕜 p E F →ₗ⋆[𝕜] SchattenClass 𝕜 q G F →ₗ[𝕜] SchattenClass 𝕜 r G E :=
  LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (RingHom.id 𝕜)
    (fun A B ↦ ⟨A.toContinuousLinearMap† ∘L B.toContinuousLinearMap, by
      rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]
      refine (schattenGauge_comp_le_schattenGauge_mul_schattenGauge p q r _ _).trans_lt ?_
      rw [schattenGauge_adjoint, ← SchattenClass.enorm_eq_schattenGauge,
        ← SchattenClass.enorm_eq_schattenGauge]
      exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top⟩)
    (fun A A' B ↦ OperatorGauge.Carrier.ext (by simp [add_comp]))
    (fun c A B ↦ OperatorGauge.Carrier.ext (by simp [map_smulₛₗ]))
    (fun A B B' ↦ OperatorGauge.Carrier.ext (by simp [comp_add]))
    (fun c A B ↦ OperatorGauge.Carrier.ext (by simp))

private theorem SchattenClass.toContinuousLinearMap_adjointCompₛₗ (A : SchattenClass 𝕜 p E F)
    (B : SchattenClass 𝕜 q G F) :
    (adjointCompₛₗ 𝕜 p q r A B).toContinuousLinearMap =
      A.toContinuousLinearMap† ∘L B.toContinuousLinearMap := by
  rw [adjointCompₛₗ, LinearMap.mk₂'ₛₗ_apply]

private theorem SchattenClass.norm_adjointCompₛₗ_apply_le (A : SchattenClass 𝕜 p E F)
    (B : SchattenClass 𝕜 q G F) : ‖adjointCompₛₗ 𝕜 p q r A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def,
    OperatorGauge.Carrier.norm_def, ← ENNReal.toReal_mul, toContinuousLinearMap_adjointCompₛₗ]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top A.gauge_lt_top.ne B.gauge_lt_top.ne) ?_
  simpa only [schattenOperatorGauge_apply, schattenGauge_adjoint] using
    schattenGauge_comp_le_schattenGauge_mul_schattenGauge p q r
      (A.toContinuousLinearMap†) B.toContinuousLinearMap

variable (𝕜 p q r) in
/-- The continuous sesquilinear map `(A, B) ↦ A† B` from `S_p(E, F) × S_q(G, F)` to `S_r(G, E)`,
for `1/r = 1/p + 1/q`. By Hölder's inequality `‖A† B‖_r ≤ ‖A‖_p ‖B‖_q`
(`TauCeti.SchattenClass.norm_adjointCompL_apply_le`), so it has norm at most one. -/
def SchattenClass.adjointCompL :
    SchattenClass 𝕜 p E F →L⋆[𝕜] SchattenClass 𝕜 q G F →L[𝕜] SchattenClass 𝕜 r G E :=
  (adjointCompₛₗ 𝕜 p q r).mkContinuous₂ 1 fun A B ↦ by
    rw [one_mul]
    exact norm_adjointCompₛₗ_apply_le A B

@[simp]
theorem SchattenClass.toContinuousLinearMap_adjointCompL (A : SchattenClass 𝕜 p E F)
    (B : SchattenClass 𝕜 q G F) :
    (adjointCompL 𝕜 p q r A B).toContinuousLinearMap =
      A.toContinuousLinearMap† ∘L B.toContinuousLinearMap := by
  rw [adjointCompL, LinearMap.mkContinuous₂_apply, toContinuousLinearMap_adjointCompₛₗ]

/-- **Hölder's inequality** for the pairing `(A, B) ↦ A† B`: `‖A† B‖_r ≤ ‖A‖_p ‖B‖_q`. -/
theorem SchattenClass.norm_adjointCompL_apply_le (A : SchattenClass 𝕜 p E F)
    (B : SchattenClass 𝕜 q G F) : ‖adjointCompL 𝕜 p q r A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [adjointCompL, LinearMap.mkContinuous₂_apply]
  exact norm_adjointCompₛₗ_apply_le A B

/-- The Gram operator controls the square of the norm: `‖A‖_q² ≤ ‖A† A‖_p` when
`1/p = 1/q + 1/q`. -/
theorem SchattenClass.sq_norm_le_norm_adjointCompL_self [q.HolderTriple q p]
    (A : SchattenClass 𝕜 q E F) : ‖A‖ ^ 2 ≤ ‖adjointCompL 𝕜 q q p A A‖ := by
  have hpq : 2 * p = q := by
    have := ENNReal.HolderTriple.div_two q
    rw [ENNReal.HolderTriple.unique q q p (q / 2),
      ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def,
    toContinuousLinearMap_adjointCompL, schattenOperatorGauge_apply,
    schattenOperatorGauge_apply, ← ENNReal.toReal_pow]
  refine ENNReal.toReal_mono ?_
    (A.toContinuousLinearMap.sq_schattenGauge_le_schattenGauge_adjoint_comp_self p hpq.le)
  exact ((adjointCompL 𝕜 q q p A A).gauge_lt_top.trans_eq' (by
    rw [toContinuousLinearMap_adjointCompL, schattenOperatorGauge_apply])).ne

end AdjointComp

end TauCeti
