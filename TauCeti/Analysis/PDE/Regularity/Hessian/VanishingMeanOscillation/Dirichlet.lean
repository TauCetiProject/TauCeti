/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Basic
public import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Bootstrap

/-!
# Uniqueness for the `W^{2,p}` Dirichlet problem with coefficients of vanishing mean oscillation

Let `Ω` be a bounded Lipschitz domain of dimension `n` in a finite-dimensional real inner product
space (`Set.IsLipschitzDomain`), and let

`L u = tr (A ∘ D²u) + c u`

have a principal coefficient `A` of vanishing mean oscillation, uniformly elliptic and bounded
almost everywhere on `Ω`, neither symmetric nor continuous in general, and a bounded measurable
`c ≤ 0`. This file proves that for `1 < p < ∞` with `n < 2p` a strong solution
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` of `L u = 0` vanishes
(`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_memVMO`). This is the
uniqueness half of the `W^{2,p}` theory of the Dirichlet problem for coefficients of vanishing mean
oscillation (Chiarenza–Frasca–Longo, Theorem 4.4) in the range `n / 2 < p`, where `W^{2,p}(Ω)`
functions are continuous up to the boundary. For `p ≥ n` uniqueness needs no regularity of `A`
(`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero`); below `n` the solution need
not lie in `W^{2,n}(Ω)`, which the Aleksandrov–Bakelman–Pucci maximum principle asks for.

The same holds with a bounded measurable drift `b`, for `L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`
(`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_memVMO`), in the
same range `n < 2p`; the theorem without drift is its case `b = 0`. For `p ≥ n` this needs no
regularity of `A` (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero`).

## The argument

By Morrey's embedding `u` has a representative continuous on `closure Ω` and zero on `∂Ω`, and the
weak maximum principle needs `u ∈ W^{2,n}` only near each compact subset of `Ω`
(`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_wkpLoc`). The
datum of the homogeneous equation is `0`, so the interior `W^{2,q}` regularity of strong solutions
for coefficients of vanishing mean oscillation (in the `TauCeti.PDE` namespace,
`exists_wkp_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq_of_memVMO_of_memLpLoc`), applied with
`q = 2p`, places `u` in `W^{2,2p}` near each compact subset of `Ω`, hence in `W^{2,n}` there, since
`2p > n`.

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

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Uniqueness for the Dirichlet problem with coefficients of vanishing mean oscillation and a
drift.** Let `Ω` be a bounded Lipschitz domain in a nontrivial finite-dimensional real inner product
space `F` of dimension `n`, modelled on `E` (`Set.IsLipschitzDomain`), and let `1 < p < ∞` with
`n < 2p`. Let `A` have vanishing mean oscillation, with `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` and `‖A(x)‖ ≤ Λ` for
almost every `x ∈ Ω` and all `ξ`, `0 < λ`; `A(x)` need not be symmetric. Let `b` and `c` be
measurable and bounded on `Ω`, with `c ≤ 0`. If `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = 0` almost everywhere on `Ω`, then `u = 0`. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hpn : (finrank ℝ F : ℝ≥0∞) < 2 * p) {Omega : Opens F}
    (hΩ : (Omega : Set F).IsLipschitzDomain E) (hb : Bornology.IsBounded (Omega : Set F))
    {A : F → F →L[ℝ] F} (hvmo : MemVMO A volume) {lam Lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hbdd : ∀ᵐ x ∂volume.restrict (Omega : Set F), ‖A x‖ ≤ Lam) {b : F → F} {β : ℝ}
    (hbm : AEStronglyMeasurable b (volume.restrict (Omega : Set F)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set F), ‖b x‖ ≤ β) {c : F → ℝ} {γ : ℝ}
    (hcm : AEStronglyMeasurable c (volume.restrict (Omega : Set F)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set F), |c x| ≤ γ)
    (hc : ∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0)
    {u : Wkp (volume : Measure F) Omega p 2} (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = 0) :
    u = 0 := by
  -- The exponent `2p > n` of the interior regularity.
  have h2p : (1 : ℝ≥0∞) < 2 * p := ENNReal.one_lt_two.trans_le (le_mul_of_one_le_right' hp.le)
  have : Fact (1 ≤ 2 * p) := ⟨h2p.le⟩
  refine eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_wkpLoc hp_top hpn
    hpn.le hΩ hb (hell.mono fun x hx ξ hξ =>
      (mul_pos hlam (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hx ξ))
    (PDE.setLIntegral_ofReal_norm_pow_div_det_ne_top hb.measure_lt_top.ne hlam hell hbβ) hc hu0 heq
    fun K hK hKc => ?_
  -- Near each compact `K ⊆ Ω`, interior regularity puts `u` in `W^{2,2p}`.
  obtain ⟨U, hU, hKU, hUΩ, hUc⟩ := exists_open_between_and_isCompact_closure hKc Omega.isOpen hK
  obtain ⟨v, hv, -⟩ :=
    PDE.exists_wkp_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq_of_memVMO_of_memLpLoc hp
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp_top) hvmo hlam hell hbdd
      (memLp_top_of_bound hbm β hbβ).memLpLoc (memLp_top_of_bound hcm γ hcγ).memLpLoc
      (memLpLoc_zero (p := 2 * p)) u heq (U := ⟨U, hU⟩) hUc hUΩ
  exact ⟨⟨U, hU⟩, hKU, fun x hx => hUΩ (subset_closure hx), v, hv⟩

/-- **Uniqueness for the Dirichlet problem with coefficients of vanishing mean oscillation.** Let
`Ω` be a bounded Lipschitz domain in a nontrivial finite-dimensional real inner product space `F` of
dimension `n`, modelled on `E` (`Set.IsLipschitzDomain`), and let `1 < p < ∞` with `n < 2p`. Let `A`
have vanishing mean oscillation, with `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` and `‖A(x)‖ ≤ Λ` for almost every
`x ∈ Ω` and all `ξ`, `0 < λ`; `A(x)` need not be symmetric. Let `c` be measurable and bounded on
`Ω`, with `c ≤ 0`. If `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solves `tr (A ∘ D²u) + c u = 0` almost
everywhere on `Ω`, then `u = 0`. This is the case `b = 0` of
`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_memVMO`. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hpn : (finrank ℝ F : ℝ≥0∞) < 2 * p) {Omega : Opens F}
    (hΩ : (Omega : Set F).IsLipschitzDomain E) (hb : Bornology.IsBounded (Omega : Set F))
    {A : F → F →L[ℝ] F} (hvmo : MemVMO A volume) {lam Lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hbdd : ∀ᵐ x ∂volume.restrict (Omega : Set F), ‖A x‖ ≤ Lam) {c : F → ℝ} {γ : ℝ}
    (hcm : AEStronglyMeasurable c (volume.restrict (Omega : Set F)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set F), |c x| ≤ γ)
    (hc : ∀ᵐ x ∂volume.restrict (Omega : Set F), c x ≤ 0)
    {u : Wkp (volume : Measure F) Omega p 2} (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) + c x * value 2 u x = 0) :
    u = 0 :=
  eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_memVMO hp hp_top hpn hΩ hb
    hvmo hlam hell hbdd (b := 0) (β := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
    hcm hcγ hc hu0 (heq.mono fun x hx => by simpa using hx)

end TauCeti
