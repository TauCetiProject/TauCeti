/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.Trace
public import TauCeti.Analysis.PDE.MaximumPrinciple.Drift

/-!
# The Dirichlet problem for inverse-coercive operators with a bounded drift

Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be open, and let

`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u`

have a measurable principal coefficient `a`, not necessarily symmetric, which is uniformly elliptic
in the almost-everywhere inverse-coercive sense (`TauCeti.PDE.IsUniformlyEllipticAE`), a measurable
drift with `‖b‖ ≤ β` and a measurable `c` with `0 ≤ c ≤ γ`, all almost everywhere on `Ω`. The size
of the drift is not restricted, so the energy form `B` of `L` need not be coercive on `H¹₀(Ω)`.

On an open set of finite measure this file proves the weak maximum principle for `L`, the
comparison principle, and uniqueness for the Dirichlet problem. On a bounded open set, uniqueness
and the Fredholm alternative give existence: for every `g ∈ H¹(Ω)` and `ℓ ∈ H⁻¹(Ω)` the problem

`L u = ℓ` in `Ω`, `u = g` on `∂Ω`

has exactly one weak solution `u ∈ H¹(Ω)`. The boundary condition is `u - g ∈ H¹₀(Ω)`, and on a
bounded Lipschitz domain it is equality of traces.

The maximum principle is transferred from the pointwise operator-bound predicate
`TauCeti.PDE.UniformlyEllipticOn`: after a change on a null set, which the energy form does not
see, the coefficients satisfy their bounds at every point.

## Main declarations

All are in the namespace `TauCeti.PDE.IsUniformlyEllipticAE`.

* `value_le_const_of_measure_ne_top`: the weak maximum principle for weak subsolutions.
* `abs_value_le_const_of_measure_ne_top`: a weak solution of `L u = 0` with `|u| ≤ k` on `∂Ω`
  satisfies `|u| ≤ k` in `Ω`.
* `value_le_of_measure_ne_top`: the comparison principle.
* `eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`: uniqueness for the Dirichlet problem.
* `existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_mass_nonneg`: existence and
  uniqueness for the Dirichlet problem on a bounded open set.
* `existsUnique_frontierTraceOfIsLipschitzDomain_eq_forall_energyFormH1_eq_of_mass_nonneg`: the
  same on a bounded Lipschitz domain, with the boundary condition read through the trace.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.1, Corollary 8.2 and Theorem 8.3.
-/

public section

noncomputable section

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.PDE.IsUniformlyEllipticAE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {lam Lam beta gamma : ℝ}

/-- Coefficients satisfying their bounds almost everywhere agree almost everywhere, hence in the
energy form, with coefficients satisfying them at every point. -/
private theorem exists_uniformlyEllipticOn_and_energyFormH1_eq
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x) :
    ∃ (a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (c' : EuclideanSpace ℝ ι → ℝ),
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' lam Lam ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      AEStronglyMeasurable b' (mu.restrict Omega) ∧
      AEStronglyMeasurable c' (mu.restrict Omega) ∧
      (∀ x, ‖b' x‖ ≤ |beta|) ∧ (∀ x, ‖c' x‖ ≤ |gamma|) ∧ (∀ x, 0 ≤ c' x) ∧
      ∀ u v : W1p mu Omega 2, energyFormH1 a' b' c' u v = energyFormH1 a b c u v := by
  obtain ⟨a', haa', h'⟩ := h.exists_ae_eq_uniformlyEllipticOn
  obtain ⟨b', hb', hb'_mem, hbb'⟩ := hb.exists_stronglyMeasurable_range_subset
    (s := Metric.closedBall 0 |beta|) Metric.isClosed_closedBall.measurableSet
    ⟨0, Metric.mem_closedBall_self (abs_nonneg _)⟩
    (hb_bound.mono fun x hx ↦ mem_closedBall_zero_iff.2 (hx.trans (le_abs_self _)))
  obtain ⟨c', hc', hc'_mem, hcc'⟩ := hc.exists_stronglyMeasurable_range_subset
    (s := Icc 0 |gamma|) measurableSet_Icc ⟨0, left_mem_Icc.2 (abs_nonneg _)⟩ (by
      filter_upwards [hc_bound, hc_nonneg] with x hx h0
      exact ⟨h0, (Real.le_norm_self _).trans (hx.trans (le_abs_self _))⟩)
  exact ⟨a', b', c', h'.mono_set (subset_univ _), ha.congr haa', hb'.aestronglyMeasurable,
    hc'.aestronglyMeasurable, fun x ↦ mem_closedBall_zero_iff.1 (hb'_mem x),
    fun x ↦ (Real.norm_of_nonneg (hc'_mem x).1).trans_le (hc'_mem x).2, fun x ↦ (hc'_mem x).1,
    energyFormH1_congr_ae haa'.symm hbb'.symm hcc'.symm⟩

variable [Nonempty ι]

/-- **The weak maximum principle for inverse-coercive operators** (Gilbarg–Trudinger,
Theorem 8.1). Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be open with finite measure, let `a` be measurable and
inverse-coercive on `Ω`, and let `b` and `c` be measurable with `‖b‖ ≤ β` and `0 ≤ c ≤ γ` almost
everywhere. If `u ∈ H¹(Ω)` is a weak subsolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≤ 0`, that is
`B(u, v) ≤ 0` for every nonnegative `v ∈ H¹₀(Ω)`, and `u ≤ k` on `∂Ω` for a constant `k ≥ 0`, in
the sense that `(u - k)⁺ ∈ H¹₀(Ω)`, then `u ≤ k` almost everywhere. There is no smallness condition
on `β` and no regularity condition on `∂Ω`. -/
theorem value_le_const_of_measure_ne_top
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hOmega : mu Omega ≠ ∞) {k : ℝ} (hk : 0 ≤ k) {u : W1p mu Omega 2}
    (hboundary : W1p.posPartAbove (by norm_num) hk u ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ k := by
  obtain ⟨a', b', c', h', ha', hb', hc', hb'_bound, hc'_bound, hc'_nonneg, heq⟩ :=
    h.exists_uniformlyEllipticOn_and_energyFormH1_eq ha hb hc hb_bound hc_bound hc_nonneg
  exact h'.value_le_const_of_measure_ne_top ha' hb' hc' (fun x _ ↦ hb'_bound x)
    (fun x _ ↦ hc'_bound x) (fun x _ ↦ hc'_nonneg x) hOmega hk hboundary fun v hv ↦
      (heq u v).trans_le (hu v hv)

/-- **The two-sided maximum principle for inverse-coercive operators.** Under the hypotheses of
`TauCeti.PDE.IsUniformlyEllipticAE.value_le_const_of_measure_ne_top` on `Ω` and the coefficients,
if `u ∈ H¹(Ω)` is a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` and `|u| ≤ k` on `∂Ω` for a
constant `k ≥ 0`, in the sense that `(u - k)⁺` and `(-u - k)⁺` belong to `H¹₀(Ω)`, then `|u| ≤ k`
almost everywhere. -/
theorem abs_value_le_const_of_measure_ne_top
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hOmega : mu Omega ≠ ∞) {k : ℝ} (hk : 0 ≤ k) {u : W1p mu Omega 2}
    (hupper : W1p.posPartAbove (by norm_num) hk u ∈ w1p0Submodule mu Omega 2)
    (hlower : W1p.posPartAbove (by norm_num) hk (-u) ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) :
    ∀ᵐ x ∂mu.restrict Omega, |W1p.value u x| ≤ k := by
  have hle := h.value_le_const_of_measure_ne_top ha hb hc hb_bound hc_bound hc_nonneg hOmega hk
    hupper fun v _ ↦ (hu v).le
  have hge := h.value_le_const_of_measure_ne_top ha hb hc hb_bound hc_bound hc_nonneg hOmega hk
    hlower fun v _ ↦ by rw [energyFormH1_neg_left, hu v, neg_zero]
  exact (W1p.ae_abs_value_le_iff subset_rfl).2 ⟨hle, hge⟩

/-- **The comparison principle for inverse-coercive operators.** Under the hypotheses of
`TauCeti.PDE.IsUniformlyEllipticAE.value_le_const_of_measure_ne_top` on `Ω` and the coefficients,
if `B(u, w) ≤ B(v, w)` for every nonnegative `w ∈ H¹₀(Ω)`, that is `L u ≤ L v` weakly, and `u ≤ v`
on `∂Ω` in the sense that `(u - v)⁺ ∈ H¹₀(Ω)`, then `u ≤ v` almost everywhere. -/
theorem value_le_of_measure_ne_top
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hOmega : mu Omega ≠ ∞) {u v : W1p mu Omega 2}
    (hboundary : W1p.posPart (by norm_num) (u - v) ∈ w1p0Submodule mu Omega 2)
    (huv : ∀ w : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (w : W1p mu Omega 2) x) →
        energyFormH1 a b c u (w : W1p mu Omega 2) ≤
          energyFormH1 a b c v (w : W1p mu Omega 2)) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ W1p.value v x := by
  obtain ⟨a', b', c', h', ha', hb', hc', hb'_bound, hc'_bound, hc'_nonneg, heq⟩ :=
    h.exists_uniformlyEllipticOn_and_energyFormH1_eq ha hb hc hb_bound hc_bound hc_nonneg
  refine h'.value_le_of_measure_ne_top ha' hb' hc' (fun x _ ↦ hb'_bound x)
    (fun x _ ↦ hc'_bound x) (fun x _ ↦ hc'_nonneg x) hOmega hboundary fun w hw ↦ ?_
  simpa only [heq] using huv w hw

/-- **Uniqueness for the Dirichlet problem for inverse-coercive operators** (Gilbarg–Trudinger,
Corollary 8.2). Under the hypotheses of
`TauCeti.PDE.IsUniformlyEllipticAE.value_le_const_of_measure_ne_top` on `Ω` and the coefficients,
if `u, v ∈ H¹(Ω)` have the same boundary values, `u - v ∈ H¹₀(Ω)`, and `B(u, w) = B(v, w)` for every
`w ∈ H¹₀(Ω)`, then `u = v`. -/
theorem eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hOmega : mu Omega ≠ ∞) {u v : W1p mu Omega 2} (hsub : u - v ∈ w1p0Submodule mu Omega 2)
    (huv : ∀ w : W1p0 mu Omega 2,
      energyFormH1 a b c u (w : W1p mu Omega 2) = energyFormH1 a b c v (w : W1p mu Omega 2)) :
    u = v := by
  have hsub' : v - u ∈ w1p0Submodule mu Omega 2 := by
    rw [← neg_sub]
    exact (w1p0Submodule mu Omega 2).toSubmodule.neg_mem hsub
  have hle := h.value_le_of_measure_ne_top ha hb hc hb_bound hc_bound hc_nonneg hOmega
    (W1p.posPart_mem_w1p0Submodule (by norm_num) hsub) fun w _ ↦ (huv w).le
  have hge := h.value_le_of_measure_ne_top ha hb hc hb_bound hc_bound hc_nonneg hOmega
    (W1p.posPart_mem_w1p0Submodule (by norm_num) hsub') fun w _ ↦ (huv w).ge
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [hle, hge] with x h₁ h₂
  exact le_antisymm h₁ h₂

/-- **The Dirichlet problem for inverse-coercive operators with a bounded drift**
(Gilbarg–Trudinger, Theorem 8.3). Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded open set, let `a` be
measurable and inverse-coercive on `Ω`, not necessarily symmetric, and let `b` and `c` be measurable
with `‖b‖ ≤ β` and `0 ≤ c ≤ γ` almost everywhere. For every `g ∈ H¹(Ω)` and every `ℓ ∈ H⁻¹(Ω)`
there is exactly one `u ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)` and `B(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`:
the weak form of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = ℓ` in `Ω`, `u = g` on `∂Ω`. Since `β` is
arbitrary, the energy form `B` need not be coercive. -/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_mass_nonneg
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1p0Submodule mu Omega 2 ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v :=
  h.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq ha hb hc hb_bound hc_bound hOmega
    (fun u hu ↦ Subtype.ext <| h.eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq ha hb hc
      hb_bound hc_bound hc_nonneg hOmega.measure_lt_top.ne (by simp) fun w ↦ by
        rw [hu w, ZeroMemClass.coe_zero, energyFormH1_zero_left]) g ℓ

/-- **The Dirichlet problem for inverse-coercive operators on a bounded Lipschitz domain.** Under
the hypotheses of
`existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_mass_nonneg` on the coefficients, let
`Ω` be a bounded Lipschitz domain. For every `g ∈ H¹(Ω)` and every `ℓ ∈ H⁻¹(Ω)` there is exactly
one `u ∈ H¹(Ω)` with the same trace on `frontier Ω` as `g`
(`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`) and `B(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`. -/
theorem existsUnique_frontierTraceOfIsLipschitzDomain_eq_forall_energyFormH1_eq_of_mass_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hLip : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃! u : W1p mu Omega 2,
      W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hLip hOmega u =
          W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hLip hOmega g ∧
        ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v := by
  simpa only [W1p.sub_mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq (p := 2)
    ENNReal.ofNat_ne_top hLip hOmega] using
    h.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_mass_nonneg ha hb hc hb_bound
      hc_bound hc_nonneg hOmega g ℓ

end TauCeti.PDE.IsUniformlyEllipticAE
