/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Basic
public import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Wkp.Embedding

/-!
# Uniqueness for the `W^{2,p}` Dirichlet problem with coefficients of vanishing mean oscillation

Let `Ω` be a bounded Lipschitz domain of dimension `n` in a finite-dimensional real inner product
space (`Set.IsLipschitzDomain`), and let

`L u = tr (A ∘ D²u) + c u`

have a principal coefficient `A` of vanishing mean oscillation, uniformly elliptic and bounded,
neither symmetric nor continuous in general, and a bounded measurable `c ≤ 0`. This file proves
that for `1 < p < ∞` with `n < 2p` a strong solution `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` of `L u = 0`
vanishes (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_memVMO`). This is
the uniqueness half of the `W^{2,p}` theory of the Dirichlet problem for coefficients of vanishing
mean oscillation (Chiarenza–Frasca–Longo, Theorem 4.4) in the range `n / 2 < p`, where `W^{2,p}(Ω)`
functions are continuous up to the boundary. For `p ≥ n` uniqueness needs no regularity of `A`
(`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero`); below `n` the solution need
not lie in `W^{2,n}(Ω)`, which the Aleksandrov–Bakelman–Pucci maximum principle asks for.

## The argument

By Morrey's embedding `u` has a representative continuous on `closure Ω` and zero on `∂Ω`, and the
weak maximum principle needs `u ∈ W^{2,n}` only near each compact subset of `Ω`
(`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_wkpLoc`). The Sobolev
embedding `W^{2,p}(Ω) → W^{1,2p}(Ω)` on the Lipschitz domain `Ω` puts the value of `u` and its weak
gradient in `L^q(Ω)` for `q = max n 2 ≤ 2p`, and so `c u` as well. The interior `W^{2,q}`
regularity for coefficients of vanishing mean oscillation (in the `TauCeti.PDE` namespace,
`exists_wkp_value_ae_eq_of_traceCLM_comp_iteratedGradient_eq_of_memVMO_of_closure_subset`),
applied to `tr (A ∘ D²u) = -c u`, then places `u` in `W^{2,q}` near each compact subset of `Ω`.

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. 336 (1993),
  841–853, Theorem 4.4.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 9.1 and Lemma 9.16.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Filter Module
open scoped ENNReal NNReal

namespace TauCeti

open Wkp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **Uniqueness for the Dirichlet problem with coefficients of vanishing mean oscillation.** Let
`Ω` be a bounded Lipschitz domain in a nontrivial finite-dimensional real inner product space `F` of
dimension `n`, modelled on `E` (`Set.IsLipschitzDomain`), and let `1 < p < ∞` with `n < 2p`. Let
`A` have vanishing mean oscillation, with `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` and `‖A(x)‖ ≤ Λ` for all `x` and
`ξ`, `0 < λ`; `A(x)` need not be symmetric. Let `c` be measurable and bounded on `Ω`, with `c ≤ 0`.
If `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `tr (A ∘ D²u) + c u = 0` almost everywhere on `Ω`, then
`u = 0`. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hpn : (finrank ℝ F : ℝ≥0∞) < 2 * p) {Omega : Opens F}
    (hΩ : (Omega : Set F).IsLipschitzDomain E) (hb : Bornology.IsBounded (Omega : Set F))
    {A : F → F →L[ℝ] F} (hvmo : MemVMO A volume) {lam Lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ) (hbdd : ∀ x, ‖A x‖ ≤ Lam) {c : F → ℝ} {γ : ℝ}
    (hcm : AEStronglyMeasurable c (volume.restrict (Omega : Set F)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set F), |c x| ≤ γ)
    (hc : ∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0)
    {u : Wkp (volume : Measure F) Omega p 2} (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) + c x * value 2 u x = 0) :
    u = 0 := by
  -- The exponent `q = max n 2` of the interior regularity, at most `2p`.
  set q : ℝ≥0∞ := max (finrank ℝ F : ℝ≥0∞) 2
  have : Fact (1 ≤ q) := ⟨le_max_of_le_right one_le_two⟩
  have hq2p : q ≤ 2 * p := max_le hpn.le (le_mul_of_one_le_right' Fact.out)
  have : IsFiniteMeasure (volume.restrict (Omega : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  -- The value and the weak gradient of `u` lie in `L^{2p}(Ω)`, by the Sobolev embedding
  -- `W^{2,p}(Ω) → W^{1,2p}(Ω)`, a subcritical gain since `1/p - 1/(2p) < 1/n`, and so in `L^q(Ω)`.
  obtain ⟨huq, hgq⟩ : MemLp (value 2 u) q (volume.restrict (Omega : Set F)) ∧
      MemLp (iteratedGradient 0 (lowerOrder 1 u)) q (volume.restrict (Omega : Set F)) := by
    lift p to ℝ≥0 using hp_top
    have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have h2p : ((2 * p : ℝ≥0) : ℝ≥0∞) = 2 * p := by rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
    have hps : (p : ℝ≥0∞)⁻¹ < ((2 * p : ℝ≥0) : ℝ≥0∞)⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ := by
      have hhalf : ((2 * p : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 * p : ℝ≥0) : ℝ≥0∞)⁻¹ = (p : ℝ≥0∞)⁻¹ := by
        simp [ENNReal.mul_inv, ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel]
      rw [← hhalf]
      exact ENNReal.add_lt_add_left (ENNReal.inv_ne_top.2 (by simpa using hp0))
        (ENNReal.inv_lt_inv.2 (by rwa [h2p]))
    have : Fact (1 ≤ ((2 * p : ℝ≥0) : ℝ≥0∞)) := ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans
      (by rw [h2p]; exact le_mul_of_one_le_left zero_le one_le_two)⟩
    obtain ⟨S, hS⟩ := W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl
      (W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain (mu := volume)
        ENNReal.coe_ne_top hps hΩ hb)
    obtain ⟨T, hT⟩ := Wkp.exists_sobolevEmbeddingL_succ_of_ae_eq le_rfl S hS 0
    have hq : q ≤ ((2 * p : ℝ≥0) : ℝ≥0∞) := h2p ▸ hq2p
    exact ⟨((Lp.memLp _).ae_eq (hT u).1).mono_exponent hq,
      ((Lp.memLp _).ae_eq (hT u).2).mono_exponent hq⟩
  -- The datum `-c u` of `tr (A ∘ D²u) = -c u` lies in `L^q(Ω)`.
  have hf : MemLp (fun x => -(c x * value 2 u x)) q (volume.restrict (Omega : Set F)) :=
    huq.of_le_mul (hcm.mul (Lp.aestronglyMeasurable _)).neg (by
      filter_upwards [hcγ] with x hx
      rw [norm_neg, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  refine eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_wkpLoc hp_top hpn (q := q)
    (le_max_left _ _) hΩ hb
    (ae_of_all _ fun x ξ hξ =>
      (mul_pos hlam (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hell x ξ)) hc hu0 heq
    fun K hK hKc => ?_
  -- Near each compact `K ⊆ Ω`, interior regularity puts `u` in `W^{2,q}`.
  obtain ⟨U, hU, hKU, hUΩ, hUc⟩ := exists_open_between_and_isCompact_closure hKc Omega.isOpen hK
  obtain ⟨v, hv, -⟩ :=
    PDE.exists_wkp_value_ae_eq_of_traceCLM_comp_iteratedGradient_eq_of_memVMO_of_closure_subset
      hp hp_top (lt_max_of_lt_right ENNReal.one_lt_two)
      (max_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofNat_ne_top) hvmo hlam hell hbdd u hf huq hgq
      (heq.mono fun x hx => eq_neg_of_add_eq_zero_left hx) (U := ⟨U, hU⟩) hUc hUΩ
  exact ⟨⟨U, hU⟩, hKU, fun x hx => hUΩ (subset_closure hx), v, hv⟩

end TauCeti
