/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Ihara.Regular
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.WeilNumber.Basic

/-!
# The Riemann hypothesis for the Ihara zeta function

The Ihara zeta function `det (1 - u B)⁻¹` of a graph with Hashimoto matrix `B` satisfies the
Riemann hypothesis for `q` (`SimpleGraph.SatisfiesRiemannHypothesis`) when every `s` with
`0 < Re s < 1` and `det (1 - q ^ (-s) B) = 0` has `Re s = 1 / 2`; for `q ≥ 2`, `u = q ^ (-s)`
turns this into a condition on zeros in the annulus `q⁻¹ < ‖u‖ < 1`. For a `(q + 1)`-regular
graph, these zeros are inverse roots of `X² - λ_v X + q` for the adjacency eigenvalues `λ_v`. This
gives **Ihara's theorem** `SimpleGraph.isRamanujan_iff_satisfiesRiemannHypothesis`: for `q ≠ 1`, a
`(q + 1)`-regular graph is Ramanujan iff its Ihara zeta function satisfies the Riemann hypothesis.

## References

* A. Terras, *A Stroll Through the Garden of Graph Zeta Functions*, draft of 29 December 2009:
  Definition 16 and Theorem 3 (§7, pp. 27–28).
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- **The Riemann hypothesis for the Ihara zeta function** at the parameter `q`: every complex `s`
in the critical strip `0 < Re s < 1` with `det (1 - q ^ (-s) B) = 0` has `Re s = 1 / 2`. -/
def SatisfiesRiemannHypothesis (G : SimpleGraph V) [Fintype G.Dart] (q : ℕ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → (1 - (q : ℂ) ^ (-s) • G.hashimotoMatrix ℂ).det = 0 → s.re = 1 / 2

/-- Unfolding lemma for `SimpleGraph.SatisfiesRiemannHypothesis`. -/
theorem satisfiesRiemannHypothesis_def (G : SimpleGraph V) [Fintype G.Dart] (q : ℕ) :
    G.SatisfiesRiemannHypothesis q ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 →
      (1 - (q : ℂ) ^ (-s) • G.hashimotoMatrix ℂ).det = 0 → s.re = 1 / 2 := (Iff.rfl)

/-- **Annulus form of the Riemann hypothesis.** For `2 ≤ q`, `G.SatisfiesRiemannHypothesis q`
holds iff every zero `u` of `det (1 - u B)` with `q⁻¹ < ‖u‖ < 1` has `‖u‖ = (√q)⁻¹`. -/
theorem satisfiesRiemannHypothesis_iff_forall_norm_eq_inv_sqrt {G : SimpleGraph V}
    [Fintype G.Dart] {q : ℕ} (hq : 2 ≤ q) :
    G.SatisfiesRiemannHypothesis q ↔ ∀ u : ℂ, (q : ℝ)⁻¹ < ‖u‖ → ‖u‖ < 1 →
      (1 - u • G.hashimotoMatrix ℂ).det = 0 → ‖u‖ = (√q)⁻¹ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
  -- `‖q ^ (-s)‖ = q ^ (-Re s)`, and `x ↦ q ^ x` is strictly increasing
  have hnorm (s : ℂ) : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
    simpa only [Complex.ofReal_natCast, Complex.neg_re] using
      Complex.norm_cpow_eq_rpow_re_of_pos hq0 (-s)
  refine ⟨fun hRH u hlo hhi hdet ↦ ?_, fun hU s hs0 hs1 hdet ↦ ?_⟩
  · have hpos : 0 < ‖u‖ := (inv_pos.2 hq0).trans hlo
    obtain ⟨s, rfl, hsre⟩ := TauCeti.exists_cpow_neg_eq_of_ne_zero hq1 (norm_pos_iff.1 hpos)
    have hs0 : 0 < s.re := by
      rw [hsre]
      exact div_pos (neg_pos.2 (Real.log_neg hpos hhi)) (Real.log_pos hq1)
    have hs1 : s.re < 1 := by
      rw [hsre, div_lt_one (Real.log_pos hq1)]
      linarith [Real.log_inv (q : ℝ), Real.log_lt_log (inv_pos.2 hq0) hlo]
    have hRe := hRH s hs0 hs1 (by simpa only [Complex.ofReal_natCast] using hdet)
    rw [Complex.ofReal_natCast, hnorm, hRe, Real.rpow_neg hq0.le, Real.sqrt_eq_rpow]
  · have h := hU _ (by rw [hnorm, ← Real.rpow_neg_one, Real.rpow_lt_rpow_left_iff hq1]; linarith)
      (by rw [hnorm, ← Real.rpow_zero (q : ℝ), Real.rpow_lt_rpow_left_iff hq1]; linarith) hdet
    rw [hnorm, Real.sqrt_eq_rpow, ← Real.rpow_neg hq0.le] at h
    linarith [(Real.rpow_right_inj hq0 hq1.ne').1 h]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Annulus characterization of Ramanujan regular graphs.** A `(q + 1)`-regular graph is
Ramanujan iff every zero `u` of `det (1 - u B)` with `q⁻¹ < ‖u‖ < 1` has `‖u‖ = (√q)⁻¹`. -/
theorem isRamanujan_iff_forall_norm_eq_inv_sqrt {q : ℕ} (hG : G.IsRegularOfDegree (q + 1)) :
    G.IsRamanujan q ↔ ∀ u : ℂ, (q : ℝ)⁻¹ < ‖u‖ → ‖u‖ < 1 →
      (1 - u • G.hashimotoMatrix ℂ).det = 0 → ‖u‖ = (√q)⁻¹ := by
  rw [isRamanujan_def]
  rcases Nat.lt_or_ge q 2 with hq | hq
  · -- `q = 0`: `|λ_v| = 1` and `B = 0`; `q = 1`: the annulus is empty and `|λ_v| ≤ 2 = 2 √1`
    interval_cases q
    · exact iff_of_true (fun v hv ↦ absurd (abs_eigenvalues_eq_one_of_isRegularOfDegree_one hG v)
        (by simpa using hv)) fun u _ _ h ↦ by
          simp [hashimotoMatrix_eq_zero_of_isRegularOfDegree_one hG] at h
    · refine iff_of_true (fun v _ ↦ ?_) fun u hlo hhi _ ↦ absurd (hlo.trans hhi) (by norm_num)
      simpa [one_add_one_eq_two] using abs_eigenvalues_le_of_isRegularOfDegree hG v
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q := zero_lt_one.trans hq'
  have hdet :=
    det_one_sub_smul_hashimotoMatrix_eq_prod_of_isRegularOfDegree (R := ℂ) hG (by omega)
  simp only [Complex.coe_algebraMap] at hdet
  -- `u ≠ 0` is a zero of `1 - t u + q u²` exactly when `u⁻¹` is a root of `X² - t X + q`
  have hrev {t : ℝ} {u : ℂ} (hu : u ≠ 0) :
      1 - t * u + q * u ^ 2 = 0 ↔ u⁻¹ ^ 2 - t * u⁻¹ + q = 0 := by
    rw [← mul_eq_zero_iff_left (pow_ne_zero 2 (inv_ne_zero hu))]
    exact Eq.congr_left (by linear_combination (-t * u⁻¹ + q * (u⁻¹ * u + 1)) * inv_mul_cancel₀ hu)
  refine ⟨fun hRam u hlo hhi h ↦ ?_, fun hU v hne ↦ ?_⟩
  · -- `1 - u² ≠ 0` as `‖u‖ < 1`, so a factor `1 - λ_v u + q u²` vanishes
    have h1u : 1 - u ^ 2 ≠ 0 := fun h ↦
      hhi.ne (Complex.norm_eq_one_of_pow_eq_one (sub_eq_zero.mp h).symm (by decide))
    rw [hdet] at h
    obtain ⟨v, -, hv⟩ := prod_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_left (pow_ne_zero _ h1u))
    have hz := (hrev (norm_pos_iff.1 ((inv_pos.2 hq0').trans hlo))).1 hv
    by_cases hv1 : |(G.isHermitian_adjMatrix ℝ).eigenvalues v| = q + 1
    · rcases TauCeti.norm_eq_one_or_eq_of_sq_sub_mul_add_eq_zero hq0'.le hv1 hz with h | h <;>
        rw [norm_inv] at h
      exacts [(hhi.ne (inv_eq_one.1 h)).elim, (hlo.ne' (inv_eq_iff_eq_inv.1 h)).elim]
    rw [← _root_.inv_inj, ← norm_inv, inv_inv]
    exact TauCeti.norm_eq_sqrt_of_sq_sub_mul_add_eq_zero
      ((Real.abs_le_two_mul_sqrt_iff hq0'.le).1 (hRam v hv1)) hz
  · -- otherwise `X² - λ_v X + q` has a real root `z` with `√q < |z| < q`; `z⁻¹` is a bad zero
    by_contra! hgt
    obtain ⟨z, hz, hlo, hhi⟩ := TauCeti.exists_sq_sub_mul_add_eq_zero_of_two_mul_sqrt_lt hq' hgt
      (lt_of_le_of_ne (by exact_mod_cast abs_eigenvalues_le_of_isRegularOfDegree hG v) hne)
    have h1 : 1 < |z| := (Real.lt_sqrt zero_le_one |>.2 (by simpa using hq')).trans hlo
    have hnorm : ‖(z : ℂ)⁻¹‖ = |z|⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hlt : (q : ℝ)⁻¹ < |z|⁻¹ := (inv_lt_inv₀ hq0' (zero_lt_one.trans h1)).2 hhi
    refine hnorm.trans_ne (inv_injective.ne hlo.ne') (hU _ (by rwa [hnorm])
      (by rw [hnorm]; exact inv_lt_one_of_one_lt₀ h1) ?_)
    refine (hdet _).trans (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v) ?_))
    exact (hrev (inv_ne_zero (by exact_mod_cast abs_pos.1 (zero_lt_one.trans h1)))).2
      (by rw [inv_inv]; exact_mod_cast hz)

/-- **Ihara's theorem (Ramanujan property iff Riemann hypothesis).** For `q ≠ 1`, a
`(q + 1)`-regular finite simple graph is Ramanujan iff its Ihara zeta function satisfies the
Riemann hypothesis. No connectivity assumption is needed. -/
theorem isRamanujan_iff_satisfiesRiemannHypothesis {q : ℕ} (hq : q ≠ 1)
    (hG : G.IsRegularOfDegree (q + 1)) : G.IsRamanujan q ↔ G.SatisfiesRiemannHypothesis q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · -- every `|λ_v| = 1`, and `B = 0`, so `det (1 - u B) = 1` never vanishes
    refine iff_of_true ((G.isRamanujan_def 0).2 fun v hv ↦ absurd
      (abs_eigenvalues_eq_one_of_isRegularOfDegree_one hG v) (by simpa using hv)) fun s _ _ h ↦ ?_
    simp [hashimotoMatrix_eq_zero_of_isRegularOfDegree_one hG] at h
  exact (isRamanujan_iff_forall_norm_eq_inv_sqrt hG).trans
    (satisfiesRiemannHypothesis_iff_forall_norm_eq_inv_sqrt (by omega)).symm

end SimpleGraph
