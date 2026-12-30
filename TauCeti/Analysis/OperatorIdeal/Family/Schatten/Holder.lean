/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.MeanInequalities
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
`r ≥ 1`. By induction, a product `X₀ X₁ ⋯ Xₙ₋₁` of `n ≥ 1` operators on one Hilbert space satisfies
`‖X₀ X₁ ⋯ Xₙ₋₁‖_r ≤ ∏ᵢ ‖Xᵢ‖_{pᵢ}` when `1/r = ∑ᵢ 1/pᵢ` (`TauCeti.schattenGauge_prod_ofFn_le`).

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
open scoped ENNReal NNReal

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

/-- **Hölder's inequality for products of several operators.** For `1 ≤ p₀, …, pₙ₋₁, r ≤ ∞` with
`∑ᵢ 1/pᵢ = 1/r` and `n ≠ 0`, bounded operators on a Hilbert space satisfy
`‖X₀ X₁ ⋯ Xₙ₋₁‖_r ≤ ∏ᵢ ‖Xᵢ‖_{pᵢ}`. -/
theorem schattenGauge_prod_ofFn_le {n : ℕ} (hn : n ≠ 0) (p : Fin n → ℝ≥0∞)
    [∀ i, Fact (1 ≤ p i)] (r : ℝ≥0∞) [hr : Fact (1 ≤ r)] (hpr : ∑ i, (p i)⁻¹ = r⁻¹)
    (X : Fin n → E →L[𝕜] E) :
    schattenGauge r (List.ofFn X).prod ≤ ∏ i, schattenGauge (p i) (X i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction n generalizing r with
  | zero =>
    obtain rfl : p 0 = r := by simpa using hpr
    simp
  | succ n ih =>
    -- Split off the first factor; the others have the combined exponent `q`.
    set q : ℝ≥0∞ := (∑ i : Fin (n + 1), (p i.succ)⁻¹)⁻¹
    have hq : ∑ i : Fin (n + 1), (p i.succ)⁻¹ = q⁻¹ := (inv_inv _).symm
    rw [Fin.sum_univ_succ, hq] at hpr
    have : Fact (1 ≤ q) := ⟨hr.out.trans (ENNReal.inv_le_inv.1 (hpr ▸ le_add_self))⟩
    have : (p 0).HolderTriple q r := ⟨hpr⟩
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, mul_def]
    exact (schattenGauge_comp_le_schattenGauge_mul_schattenGauge (p 0) q r _ _).trans
      (mul_le_mul_right (ih q (p := fun i ↦ p i.succ) hq fun i ↦ X i.succ) _)

end TauCeti
