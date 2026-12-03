/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Basic
public import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Embedding
import TauCeti.Data.ENNReal.Inv

/-!
# Uniqueness for the `W^{2,p}` Dirichlet problem with coefficients of vanishing mean oscillation

Let `Ω ⊆ ℝ × E` be a bounded Lipschitz domain of dimension `n`, and let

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

The same holds with a bounded measurable drift `b`, for `L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`
(`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_memVMO`), in the
same range `n < 2p`. For `p > n` this needs no regularity of `A`
(`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero`).

## The argument

By Morrey's embedding `u` has a representative continuous on `closure Ω` and zero on `∂Ω`, and the
weak maximum principle needs `u ∈ W^{2,n}` only near each compact subset of `Ω`
(`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_wkpLoc`). The Sobolev
embedding `W^{2,p}(Ω) → W^{1,2p}(Ω)` on the Lipschitz domain `Ω` puts the value of `u` and its weak
gradient in `L^q(Ω)` for `q = max n 2 ≤ 2p`, and so `c u` as well. The interior `W^{2,q}`
regularity for coefficients of vanishing mean oscillation (in the `TauCeti.PDE` namespace,
`exists_wkp_value_ae_eq_of_traceCLM_comp_iteratedGradient_eq_of_memVMO_of_closure_subset`),
applied to `tr (A ∘ D²u) = -c u`, then places `u` in `W^{2,q}` near each compact subset of `Ω`.

With a drift, the weak maximum principle also asks that the continuous representative be `C¹` in
`Ω` (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_wkpLoc`). The
datum `-(⟪b, ∇u⟫ + c u)` lies in `L^{2p}(Ω)`, and `2p > n`, so interior regularity with `q = 2p`
places `u` in `W^{2,2p}` near each compact subset of `Ω`, where Morrey's embedding makes it `C¹`.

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Sobolev embedding `W^{2,p}(Ω) → W^{1,2p}(Ω)` on a bounded Lipschitz domain `Ω ⊆ ℝ × E` of
dimension `n < 2p`: the value and the weak gradient of `u ∈ W^{2,p}(Ω)` lie in `L^{2p}(Ω)`. This is
the integrability of the lower-order terms of the equation with which interior regularity starts. -/
private theorem memLp_two_mul_value_and_gradient (hp_top : p ≠ ⊤)
    (hpn : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) < 2 * p) {Omega : Opens (WithLp 2 (ℝ × E))}
    {L : ℝ≥0} (hΩ : (Omega : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2) :
    MemLp (value 2 u) (2 * p) (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) ∧
      MemLp (iteratedGradient 0 (lowerOrder 1 u)) (2 * p)
        (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) := by
  rw [← gradient_firstOrder_one]
  lift p to ℝ≥0 using hp_top
  have h2 : ((1 + 1 : ℕ) : ℝ≥0) = 2 := by norm_num
  obtain ⟨hq₁, hq₂⟩ := ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv
    (n := finrank ℝ (WithLp 2 (ℝ × E))) (j := 1) (p := p) (by rw [h2]; exact_mod_cast hpn.le)
  have hq : ((((1 + 1 : ℕ) : ℝ≥0) * p : ℝ≥0) : ℝ≥0∞) = 2 * p := by
    rw [h2, ENNReal.coe_mul, ENNReal.coe_ofNat]
  exact hq ▸ memLp_value_and_memLp_gradient_firstOrder_of_isLipschitzDomainWith 1
    ENNReal.coe_ne_top hq₁ hq₂ hΩ hb u

/-- **Uniqueness for the Dirichlet problem with coefficients of vanishing mean oscillation.** Let
`Ω ⊆ ℝ × E` be a bounded Lipschitz domain of dimension `n`, and let `1 < p < ∞` with `n < 2p`. Let
`A` have vanishing mean oscillation, with `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` and `‖A(x)‖ ≤ Λ` for all `x` and
`ξ`, `0 < λ`; `A(x)` need not be symmetric. Let `c` be measurable and bounded on `Ω`, with `c ≤ 0`.
If `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `tr (A ∘ D²u) + c u = 0` almost everywhere on `Ω`, then
`u = 0`. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hpn : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) < 2 * p)
    {Omega : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Omega : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)} (hvmo : MemVMO A volume)
    {lam Lam : ℝ} (hlam : 0 < lam) (hell : ∀ x ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hbdd : ∀ x, ‖A x‖ ≤ Lam) {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hcm : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (hc : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), c x ≤ 0)
    {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2}
    (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) + c x * value 2 u x = 0) :
    u = 0 := by
  -- The exponent `q = max n 2` of the interior regularity, at most `2p`.
  set q : ℝ≥0∞ := max (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) 2
  have : Fact (1 ≤ q) := ⟨le_max_of_le_right one_le_two⟩
  have hq2p : q ≤ 2 * p := max_le hpn.le (le_mul_of_one_le_right' Fact.out)
  have : IsFiniteMeasure (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  -- The value and the weak gradient of `u` lie in `L^{2p}(Ω)`, and so in `L^q(Ω)`.
  obtain ⟨huq, hgq⟩ := (memLp_two_mul_value_and_gradient hp_top hpn hΩ hb u).imp
    (·.mono_exponent hq2p) (·.mono_exponent hq2p)
  -- The datum `-c u` of `tr (A ∘ D²u) = -c u` lies in `L^q(Ω)`.
  have hf : MemLp (fun x => -(c x * value 2 u x)) q
      (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
    huq.of_le_mul (hcm.mul (Lp.aestronglyMeasurable _)).neg (by
      filter_upwards [hcγ] with x hx
      rw [norm_neg, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  refine eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_wkpLoc hp_top hpn (q := q)
    (le_max_left _ _) (LinearIsometryEquiv.refl ℝ _) (by simpa using hΩ) hb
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

/-- **Uniqueness for the Dirichlet problem with coefficients of vanishing mean oscillation and a
drift.** Let `Ω ⊆ ℝ × E` be a bounded Lipschitz domain of dimension `n`, and let `1 < p < ∞` with
`n < 2p`. Let `A` have vanishing mean oscillation, with `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` and `‖A(x)‖ ≤ Λ` for
all `x` and `ξ`, `0 < λ`; `A(x)` need not be symmetric. Let `b` and `c` be measurable and bounded on
`Ω`, with `c ≤ 0`. If `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = 0`
almost everywhere on `Ω`, then `u = 0`. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hpn : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) < 2 * p)
    {Omega : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Omega : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)} (hvmo : MemVMO A volume)
    {lam Lam : ℝ} (hlam : 0 < lam) (hell : ∀ x ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hbdd : ∀ x, ‖A x‖ ≤ Lam) {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hbm : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hcm : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (hc : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), c x ≤ 0)
    {u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2}
    (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = 0) :
    u = 0 := by
  -- The exponent `2p > n` of the interior regularity, which makes the solution `C¹` inside.
  have h2p : (1 : ℝ≥0∞) < 2 * p := ENNReal.one_lt_two.trans_le (le_mul_of_one_le_right' hp.le)
  have : Fact (1 ≤ 2 * p) := ⟨h2p.le⟩
  have : IsFiniteMeasure (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨huq, hgq⟩ := memLp_two_mul_value_and_gradient hp_top hpn hΩ hb u
  -- The datum `-(⟪b, ∇u⟫ + c u)` of `tr (A ∘ D²u) = -(⟪b, ∇u⟫ + c u)` lies in `L^{2p}(Ω)`.
  have hf : MemLp (fun x => -(⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x))
      (2 * p) (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) := by
    refine MemLp.neg (MemLp.add ?_ ?_)
    · refine hgq.of_le_mul (c := β) (hbm.inner (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [hbβ] with x hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    · refine huq.of_le_mul (c := γ) (hcm.mul (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [hcγ] with x hx
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_wkpLoc hp_top hpn
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp_top) hpn (LinearIsometryEquiv.refl ℝ _)
    (by simpa using hΩ) hb (ae_of_all _ fun x ξ hξ =>
      (mul_pos hlam (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hell x ξ))
    (PDE.setLIntegral_ofReal_norm_pow_div_det_ne_top hb.measure_lt_top.ne hlam
      (ae_of_all _ hell) hbβ) hc hu0 heq fun K hK hKc => ?_
  -- Near each compact `K ⊆ Ω`, interior regularity puts `u` in `W^{2,2p}`.
  obtain ⟨U, hU, hKU, hUΩ, hUc⟩ := exists_open_between_and_isCompact_closure hKc Omega.isOpen hK
  obtain ⟨v, hv, -⟩ :=
    PDE.exists_wkp_value_ae_eq_of_traceCLM_comp_iteratedGradient_eq_of_memVMO_of_closure_subset
      hp hp_top h2p (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp_top) hvmo hlam hell hbdd u hf huq
      hgq (heq.mono fun x hx => by linarith) (U := ⟨U, hU⟩) hUc hUΩ
  exact ⟨⟨U, hU⟩, hKU, fun x hx => hUΩ (subset_closure hx), v, hv⟩

end TauCeti
