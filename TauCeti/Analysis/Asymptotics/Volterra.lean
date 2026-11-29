/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Volterra.RightTail
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.Algebra.Order.Group.Pointwise.Interval
import TauCeti.Topology.Algebra.Group.Pointwise

/-!
# Volterra integral equations with separable kernel bounds

Let `I : Set ℝ` be an order-connected set (in particular, any finite or infinite interval `(a, b)`
with `-∞ ≤ a < b ≤ ∞`), let `K x v` be a kernel continuous on `{(x, v) | x ∈ I ∧ v ∈ I ∧ x ≤ v}`
with a separable bound `‖K x v‖ ≤ P x * Q v`, where `P, Q ≥ 0` are continuous on `I`, and let `J`,
`ψ` be continuous on `I` such that for every `x ∈ I` the tail integrals

* `Φ x = ∫ v in I ∩ Ioi x, Q v * ‖J v‖` and
* `Ψ x = ∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖`

converge. Then the Volterra integral equation

  `h x = ∫ v in I ∩ Ioi x, K x v • (J v + ψ v • h v)`

has a unique continuous solution `h` on `I` satisfying `h = O(P)` towards the right endpoint of
`I`, and it obeys the bound `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` for every `x ∈ I`. The measurable-data
comparison core requires only `MeasurableSet I`, pointwise integrability on `I ∩ Ioi x`, and a
uniform bound `h = O(P)` on `I ∩ Ici x`.

When `P` is a constant `P₀` and `‖ψ v‖ ≤ ‖J v‖` on `I`, every continuous solution that is bounded
towards the right endpoint obeys the sharper bound `‖h x‖ ≤ exp (P₀ * Φ x) - 1`. In the dual
regime `‖J v‖ ≤ ‖ψ v‖` on `I` (for instance `J = ψ`), continuous bounded solutions obey
`‖h x‖ ≤ exp (P₀ * ∫ v in I ∩ Ioi x, Q v * ‖ψ v‖) - 1`, and an existence theorem holds on `I`
without separate sign hypotheses on `P₀` or `Q`.

When `I` is open, `K x x = 0`, and `∂K/∂x (x, v) = K' x v` exists for `x < v` and satisfies
`‖K' x v‖ ≤ P₁ x * Q v` for a continuous `P₁`, every continuous solution `h` with `h = O(P)`
towards the right endpoint is differentiable on `I` with derivative
`h' x = ∫ v in I ∩ Ioi x, K' x v • (J v + ψ v • h v)`, and when `K'` extends continuously to
`x ≤ v`, `h` is `C¹` on `I`. Its derivative satisfies `‖h' x‖ ≤ P₁ x * Φ x * exp (Ψ x)` and, in
the constant-`P₀` case (`0 ≤ P₀`) with `‖ψ‖ ≤ ‖J‖`, `P₀ * ‖h' x‖ ≤ P₁ x * (exp (P₀ * Φ x) - 1)`.

All of these results also hold for the mirrored left-tail equation
`h x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h v)`, obtained by reflecting `x ↦ -x`.
Specializing any right-tail theorem to a half-line `Ioi a` is immediate using
`ordConnected_Ioi`, `Ioi_subset_Ioi`, and `Filter.map_val_Ioi_atTop`; for downstream compatibility,
`TauCeti.exists_volterra_solution` states right-tail existence directly on `(a, ∞)`.

This formalizes Olver's theorem on Volterra integral equations (Chapter 6, Theorem 10.1), which
underlies the existence, uniqueness, and error-bound theorems for the Liouville–Green
approximation and for linear differential equations at an irregular singularity of rank one
(DLMF §§2.7, 2.8).

The kernel `K` and coefficient `ψ` take values in any normed field `𝕜`, and the forcing `J` and
unknown `h` in any real normed space which is also a normed `𝕜`-space (with completeness assumed
only for existence, and `[NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 E]` only for differentiability).

## Main results

Right-tail Volterra equation on an order-connected or measurable set `I ⊆ ℝ`
(exported from `TauCeti.Analysis.Asymptotics.Volterra.RightTail`):

* `TauCeti.exists_volterra_solution_on`: existence of a continuous solution with the bound
  `‖h x‖ ≤ P x * Φ x * exp (Ψ x)`.
* `TauCeti.isBigO_principal_inter_Ici_of_norm_le_volterra_bound_on`,
  `TauCeti.isBigO_of_norm_le_volterra_bound_on`: any function satisfying the Volterra bound is
  `O(P)` on every right tail `I ∩ Ici x` and towards the right endpoint of `I`.
* `TauCeti.integrableOn_weight_smul_on`, `TauCeti.integrableOn_weight_smul_of_isBigO`,
  `TauCeti.integrableOn_forcing_add_smul_of_isBigO`, `TauCeti.integrableOn_volterra_of_isBigO_on`:
  tail integrability of the weighted and full Volterra integrands under `O(P)` bounds.
* `TauCeti.norm_volterra_solution_le_of_isBigO_principal_Ici_on`,
  `TauCeti.volterra_solution_eqOn_of_integrableOn`,
  `TauCeti.volterra_solution_eqOn_of_aestronglyMeasurable`: a priori bound without continuity or
  measurability, and uniqueness for integrable or measurable data on `I`.
* `TauCeti.norm_volterra_solution_le_on`, `TauCeti.volterra_solution_eqOn`: a priori bound and
  uniqueness among continuous solutions with `h = O(P)`.
* `TauCeti.norm_volterra_solution_le_exp_sub_one_of_isBigO_principal_Ici_on`,
  `TauCeti.norm_volterra_solution_le_exp_sub_one_of_norm_le_on`,
  `TauCeti.norm_volterra_solution_le_exp_sub_one_on`,
  `TauCeti.isBigO_principal_inter_Ici_one_of_norm_le_exp_sub_one_on`,
  `TauCeti.exists_volterra_solution_exp_sub_one_on`: sharper `exp (P₀ * Φ x) - 1` bounds and
  existence.
* `TauCeti.hasDerivAt_volterra_solution_on`, `TauCeti.contDiffOn_volterra_solution_on`:
  derivative integral formula and `C¹` regularity on an open interval `I`.
* `TauCeti.norm_deriv_volterra_solution_le_on`,
  `TauCeti.mul_norm_deriv_volterra_solution_le_mul_exp_sub_one_on`: general and sharper derivative
  bounds.

Left-tail Volterra equation (`I ∩ Iio x`), proved by reflection `x ↦ -x`:

* `TauCeti.exists_volterra_solution_Iio_on`,
  `TauCeti.isBigO_principal_inter_Iic_of_norm_le_volterra_bound_Iio_on`,
  `TauCeti.isBigO_of_norm_le_volterra_bound_Iio_on`,
  `TauCeti.integrableOn_weight_smul_Iio_on`, `TauCeti.integrableOn_weight_smul_Iio_of_isBigO`,
  `TauCeti.integrableOn_forcing_add_smul_Iio_of_isBigO`,
  `TauCeti.integrableOn_volterra_Iio_of_isBigO_on`,
  `TauCeti.norm_volterra_solution_Iio_le_of_isBigO_principal_Iic_on`,
  `TauCeti.volterra_solution_Iio_eqOn_of_integrableOn`,
  `TauCeti.volterra_solution_Iio_eqOn_of_aestronglyMeasurable`,
  `TauCeti.norm_volterra_solution_Iio_le_on`, `TauCeti.volterra_solution_Iio_eqOn`,
  `TauCeti.norm_volterra_solution_Iio_le_exp_sub_one_of_isBigO_principal_Iic_on`,
  `TauCeti.norm_volterra_solution_Iio_le_exp_sub_one_of_norm_le_on`,
  `TauCeti.norm_volterra_solution_Iio_le_exp_sub_one_on`,
  `TauCeti.isBigO_principal_inter_Iic_one_of_norm_le_exp_sub_one_Iio_on`,
  `TauCeti.exists_volterra_solution_Iio_exp_sub_one_on`,
  `TauCeti.hasDerivAt_volterra_solution_Iio_on`, `TauCeti.contDiffOn_volterra_solution_Iio_on`,
  `TauCeti.norm_deriv_volterra_solution_Iio_le_on`,
  `TauCeti.mul_norm_deriv_volterra_solution_Iio_le_mul_exp_sub_one_on`.

Half-line `(a, ∞)` specialization:

* `TauCeti.exists_volterra_solution`: specialization of `TauCeti.exists_volterra_solution_on` to
  `Ioi a` (Olver, Chapter 6, Theorem 10.1).

The discrete analogue is `TauCeti.existsUnique_discrete_volterra_solution`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974; reprinted
  A K Peters, 1997. Chapter 6, §10.
* NIST Digital Library of Mathematical Functions, §2.7(iii), <https://dlmf.nist.gov/2.7.iii>.
-/

public section

open Asymptotics Filter Set MeasureTheory Function
open scoped Nat Pointwise Topology

namespace TauCeti

/-! ### Left-tail Volterra integral equations (`I ∩ Iio x`)

The order-connected and measurable-set right-tail theorems of
`TauCeti.Analysis.Asymptotics.Volterra.RightTail` transfer to the mirrored left-tail equation
`h x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h v)` via the reflection `x ↦ -x`. -/

section LeftTail

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] {I : Set ℝ} {K : ℝ → ℝ → 𝕜} {J : ℝ → E} {ψ : ℝ → 𝕜} {P Q : ℝ → ℝ}

omit [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- Reflecting a nonnegativity hypothesis from `I` to `-I`. -/
private lemma nonneg_comp_neg {f : ℝ → ℝ} (hf : ∀ x ∈ I, 0 ≤ f x) :
    ∀ x ∈ -I, 0 ≤ f (-x) :=
  fun _ hx ↦ hf _ (Set.mem_neg.1 hx)

omit [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- Reflecting a pointwise norm comparison from `I` to `-I`. -/
private lemma norm_le_comp_neg {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    {f : ℝ → α} {g : ℝ → β} (hfg : ∀ v ∈ I, ‖f v‖ ≤ ‖g v‖) :
    ∀ v ∈ -I, ‖f (-v)‖ ≤ ‖g (-v)‖ :=
  fun _ hv ↦ hfg _ (Set.mem_neg.1 hv)

omit [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- Reflecting a separable kernel bound from `v ≤ x` on `I` to `x ≤ v` on `-I`. -/
private lemma kernel_le_comp_neg {K : ℝ → ℝ → 𝕜} {P Q : ℝ → ℝ}
    (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P x * Q v) :
    ∀ x ∈ -I, ∀ v ∈ -I, x ≤ v → ‖K (-x) (-v)‖ ≤ P (-x) * Q (-v) :=
  fun _ hx _ hv hxv ↦ hKle _ (Set.mem_neg.1 hx) _ (Set.mem_neg.1 hv) (neg_le_neg hxv)

omit [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- Reflecting left-tail weight integrability on `I ∩ Iio x` to right-tail weight integrability on
`-I ∩ Ioi x`. -/
private lemma integrableOn_weight_comp_neg {w : ℝ → ℝ}
    (hw : ∀ x ∈ I, IntegrableOn w (I ∩ Iio x)) :
    ∀ x ∈ -I, IntegrableOn (fun v ↦ w (-v)) (-I ∩ Ioi x) :=
  fun x hx ↦ (hw (-x) (Set.mem_neg.1 hx)).comp_neg_inter_Ioi

private lemma volterra_eq_comp_neg {h : ℝ → E}
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h v)) :
    ∀ x ∈ -I, h (-x) = ∫ v in -I ∩ Ioi x, K (-x) (-v) • (J (-v) + ψ (-v) • h (-v)) :=
  fun x hx ↦ (heq (-x) (Set.mem_neg.1 hx)).trans
    (setIntegral_comp_neg_inter_Ioi (fun v ↦ K (-x) v • (J v + ψ v • h v)) I x).symm

/-- Converse of `volterra_eq_comp_neg`: a solution of the reflected right-tail Volterra equation on
`-I` reflects back to a solution of the left-tail Volterra equation on `I`. -/
private lemma volterra_Iio_eq_of_comp_neg {g : ℝ → E}
    (hgeq : ∀ x ∈ -I, g x = ∫ v in -I ∩ Ioi x, K (-x) (-v) • (J (-v) + ψ (-v) • g v)) :
    ∀ x ∈ I, g (-x) = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • g (-v)) := fun x hx ↦ by
  have hx' := hgeq (-x) (Set.neg_mem_neg.2 hx)
  simp only [neg_neg] at hx'
  exact hx'.trans (by simpa only [neg_neg] using
    setIntegral_comp_neg_inter_Ioi (fun v ↦ K x v • (J v + ψ v • g (-v))) I (-x))

omit [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- Reflecting a uniform `big-O` bound on `I ∩ Iic x` to `-I ∩ Ici (-x)`. -/
private lemma isBigO_principal_neg_inter_Ici {α β : Type*} [Norm α] [Norm β]
    {f : ℝ → α} {g : ℝ → β} {x : ℝ} (h : f =O[𝓟 (I ∩ Iic x)] g) :
    (fun v ↦ f (-v)) =O[𝓟 (-I ∩ Ici (-x))] (fun v ↦ g (-v)) := by
  rw [isBigO_principal] at h ⊢
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun v hv ↦ hC (-v) ⟨Set.mem_neg.1 hv.1, neg_le.1 hv.2⟩⟩

omit [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- Reflecting a uniform `big-O` bound on `-I ∩ Ici (-x)` back to `I ∩ Iic x`. -/
private lemma isBigO_principal_inter_Iic_of_neg {α β : Type*} [Norm α] [Norm β]
    {f : ℝ → α} {g : ℝ → β} {x : ℝ}
    (h : (fun v ↦ f (-v)) =O[𝓟 (-I ∩ Ici (-x))] (fun v ↦ g (-v))) :
    f =O[𝓟 (I ∩ Iic x)] g := by
  rw [isBigO_principal] at h ⊢
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun v hv ↦ by
    simpa only [neg_neg] using hC (-v) ⟨Set.neg_mem_neg.2 hv.1, neg_le_neg hv.2⟩⟩

/-- **Left-tail Volterra integral equations, existence on an interval.** Mirrored analogue of
`TauCeti.exists_volterra_solution_on` for `h x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h v)`. -/
theorem exists_volterra_solution_Iio_on [CompleteSpace E] (hI : I.OrdConnected)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.2 ≤ p.1})
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I)
    (hP : ContinuousOn P I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x)) :
    ∃ h : ℝ → E, ContinuousOn h I ∧
      (∀ x ∈ I, h x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h v)) ∧
      ∀ x ∈ I, ‖h x‖ ≤ P x * (∫ v in I ∩ Iio x, Q v * ‖J v‖) *
        Real.exp (∫ v in I ∩ Iio x, P v * Q v * ‖ψ v‖) := by
  obtain ⟨g, hgcont, hgeq, hgle⟩ := exists_volterra_solution_on (I := -I)
    (K := fun x v ↦ K (-x) (-v)) hI.neg hK.uncurry_comp_neg
    hJ.comp_neg hψ.comp_neg hP.comp_neg hQ.comp_neg
    (nonneg_comp_neg hP0) (nonneg_comp_neg hQ0) (kernel_le_comp_neg hKle)
    (integrableOn_weight_comp_neg hΦ) (integrableOn_weight_comp_neg hΨ)
  refine ⟨fun x ↦ g (-x), neg_neg I ▸ hgcont.comp_neg, volterra_Iio_eq_of_comp_neg hgeq,
    fun x hx ↦ ?_⟩
  simpa only [setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖J v‖) I (-x),
    setIntegral_comp_neg_inter_Ioi (fun v ↦ P v * Q v * ‖ψ v‖) I (-x), neg_neg] using
    hgle (-x) (Set.neg_mem_neg.2 hx)

omit [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- Any function satisfying the left-tail Volterra bound on a measurable set `I` is `O(P)`
uniformly on `I ∩ Iic x` for every `x ∈ I`. Mirrored analogue of
`TauCeti.isBigO_principal_inter_Ici_of_norm_le_volterra_bound_on`. -/
theorem isBigO_principal_inter_Iic_of_norm_le_volterra_bound_Iio_on (hI : MeasurableSet I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x))
    {h : ℝ → E}
    (hh : ∀ x ∈ I, ‖h x‖ ≤ P x * (∫ v in I ∩ Iio x, Q v * ‖J v‖) *
      Real.exp (∫ v in I ∩ Iio x, P v * Q v * ‖ψ v‖)) :
    ∀ x ∈ I, h =O[𝓟 (I ∩ Iic x)] P := fun x hx ↦
  isBigO_principal_inter_Iic_of_neg <|
    isBigO_principal_inter_Ici_of_norm_le_volterra_bound_on (I := -I) hI.neg
      (nonneg_comp_neg hP0) (nonneg_comp_neg hQ0) (integrableOn_weight_comp_neg hΦ)
      (integrableOn_weight_comp_neg hΨ)
      (fun y hy ↦ by
        simpa only [setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖J v‖) I y,
          setIntegral_comp_neg_inter_Ioi (fun v ↦ P v * Q v * ‖ψ v‖) I y] using
          hh (-y) (Set.mem_neg.1 hy)) (-x) (Set.neg_mem_neg.2 hx)

omit [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- Any function satisfying the left-tail Volterra bound on `I` is `O(P)` towards the left endpoint
of `I`. -/
theorem isBigO_of_norm_le_volterra_bound_Iio_on (hI : MeasurableSet I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x))
    {h : ℝ → E}
    (hh : ∀ x ∈ I, ‖h x‖ ≤ P x * (∫ v in I ∩ Iio x, Q v * ‖J v‖) *
      Real.exp (∫ v in I ∩ Iio x, P v * Q v * ‖ψ v‖)) :
    h =O[map ((↑) : I → ℝ) atBot] P := by
  rw [← Asymptotics.isBigO_comp_neg_map_atTop I]
  refine isBigO_of_norm_le_volterra_bound_on hI.neg (nonneg_comp_neg hP0) (nonneg_comp_neg hQ0)
    (integrableOn_weight_comp_neg hΦ) (integrableOn_weight_comp_neg hΨ) fun x hx ↦ ?_
  simpa only [setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖J v‖) I x,
    setIntegral_comp_neg_inter_Ioi (fun v ↦ P v * Q v * ‖ψ v‖) I x] using
    hh (-x) (Set.mem_neg.1 hx)

omit [NormedSpace ℝ E] in
/-- Mirrored left-tail analogue of `TauCeti.integrableOn_weight_smul_on`. -/
theorem integrableOn_weight_smul_Iio_on (hI : MeasurableSet I)
    (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x))
    {h : ℝ → E} (hh : ContinuousOn h I) {x : ℝ} (hx : x ∈ I)
    {C : ℝ} (hC : ∀ v ∈ I ∩ Iio x, ‖h v‖ ≤ C * P v) :
    IntegrableOn (fun v ↦ Q v * ‖ψ v • h v‖) (I ∩ Iio x) := by
  have hint := integrableOn_weight_smul_on (I := -I) hI.neg hψ.comp_neg hQ.comp_neg
    (nonneg_comp_neg hQ0) (integrableOn_weight_comp_neg hΨ) hh.comp_neg (Set.neg_mem_neg.2 hx)
    (C := C) fun v hv ↦ hC (-v) ⟨Set.mem_neg.1 hv.1, neg_lt.1 hv.2⟩
  simpa only [neg_neg] using hint.comp_neg_inter_Iio

omit [NormedSpace ℝ E] in
/-- Mirrored left-tail analogue of `TauCeti.integrableOn_weight_smul_of_isBigO`. -/
theorem integrableOn_weight_smul_Iio_of_isBigO (hI : I.OrdConnected)
    (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atBot] P)
    {x : ℝ} (hx : x ∈ I) :
    IntegrableOn (fun v ↦ Q v * ‖ψ v • h v‖) (I ∩ Iio x) := by
  have hint := integrableOn_weight_smul_of_isBigO (I := -I) hI.neg hψ.comp_neg hQ.comp_neg
    (nonneg_comp_neg hP0) (nonneg_comp_neg hQ0) (integrableOn_weight_comp_neg hΨ) hh.comp_neg
    ((Asymptotics.isBigO_comp_neg_map_atTop I).2 hO) (Set.neg_mem_neg.2 hx)
  simpa only [neg_neg] using hint.comp_neg_inter_Iio

omit [NormedSpace ℝ E] in
/-- Mirrored left-tail analogue of `TauCeti.integrableOn_forcing_add_smul_of_isBigO`. -/
theorem integrableOn_forcing_add_smul_Iio_of_isBigO (hI : I.OrdConnected)
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atBot] P)
    {x : ℝ} (hx : x ∈ I) :
    IntegrableOn (fun v ↦ Q v * ‖J v + ψ v • h v‖) (I ∩ Iio x) := by
  have hint := integrableOn_forcing_add_smul_of_isBigO (I := -I) hI.neg hJ.comp_neg hψ.comp_neg
    hQ.comp_neg (nonneg_comp_neg hP0) (nonneg_comp_neg hQ0) (integrableOn_weight_comp_neg hΦ)
    (integrableOn_weight_comp_neg hΨ) hh.comp_neg
    ((Asymptotics.isBigO_comp_neg_map_atTop I).2 hO) (Set.neg_mem_neg.2 hx)
  simpa only [neg_neg] using hint.comp_neg_inter_Iio

omit [NormedSpace ℝ E] in
/-- Mirrored left-tail analogue of `TauCeti.integrableOn_volterra_of_isBigO_on`. -/
theorem integrableOn_volterra_Iio_of_isBigO_on {μ : Measure ℝ} [μ.IsNegInvariant]
    (hI : MeasurableSet I) (hP0 : ∀ x ∈ I, 0 ≤ P x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P x * Q v) {x : ℝ} (hx : x ∈ I)
    (hKm : AEStronglyMeasurable (K x) (μ.restrict (I ∩ Iio x)))
    (hJm : AEStronglyMeasurable J (μ.restrict (I ∩ Iio x)))
    (hψm : AEStronglyMeasurable ψ (μ.restrict (I ∩ Iio x)))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x) μ)
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x) μ) {h : ℝ → E}
    (hm : AEStronglyMeasurable h (μ.restrict (I ∩ Iio x)))
    (hh : h =O[𝓟 (I ∩ Iic x)] P) :
    IntegrableOn (fun v ↦ K x v • (J v + ψ v • h v)) (I ∩ Iio x) μ := by
  have hqmp : QuasiMeasurePreserving (fun v : ℝ ↦ -v)
      (μ.restrict (-I ∩ Ioi (-x))) (μ.restrict (I ∩ Iio x)) := by
    have hpre : (fun v : ℝ ↦ -v) ⁻¹' (I ∩ Iio x) = -I ∩ Ioi (-x) := by
      simp
    rw [← hpre]
    exact ((Measure.measurePreserving_neg μ).restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (I ∩ Iio x)).quasiMeasurePreserving
  have hint := integrableOn_volterra_of_isBigO_on (I := -I) (K := fun t v ↦ K (-t) (-v))
    hI.neg (nonneg_comp_neg hP0) (kernel_le_comp_neg hKle) (x := -x) (Set.neg_mem_neg.2 hx)
    (by simpa only [Function.comp_def, neg_neg] using hKm.comp_quasiMeasurePreserving hqmp)
    (hJm.comp_quasiMeasurePreserving hqmp) (hψm.comp_quasiMeasurePreserving hqmp)
    (MeasureTheory.IntegrableOn.comp_neg_inter_Ioi (x := -x) (by simpa only [neg_neg] using hΦ))
    (MeasureTheory.IntegrableOn.comp_neg_inter_Ioi (x := -x) (by simpa only [neg_neg] using hΨ))
    (hm.comp_quasiMeasurePreserving hqmp) (isBigO_principal_neg_inter_Ici hh)
  simpa only [Function.comp_def, neg_neg] using hint.comp_neg_inter_Iio

/-- **A priori left-tail Volterra bound on a measurable tail.** Mirrored analogue of
`TauCeti.norm_volterra_solution_le_of_isBigO_principal_Ici_on`. -/
theorem norm_volterra_solution_Iio_le_of_isBigO_principal_Iic_on (hI : MeasurableSet I)
    (hP0 : ∀ v ∈ I, 0 ≤ P v) (hKle : ∀ y ∈ I, ∀ v ∈ I, v ≤ y → ‖K y v‖ ≤ P y * Q v)
    {x : ℝ} (hx : x ∈ I) {h : ℝ → E}
    (h_eq : ∀ y ∈ I, y ≤ x → h y = ∫ v in I ∩ Iio y, K y v • (J v + ψ v • h v))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x))
    (hΨ : IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x))
    (h_isBigO : h =O[𝓟 (I ∩ Iic x)] P) :
    ‖h x‖ ≤ P x * (∫ v in I ∩ Iio x, Q v * ‖J v‖) *
      Real.exp (∫ v in I ∩ Iio x, P v * Q v * ‖ψ v‖) := by
  have hle := norm_volterra_solution_le_of_isBigO_principal_Ici_on (I := -I)
    (K := fun y v ↦ K (-y) (-v)) hI.neg (nonneg_comp_neg hP0) (kernel_le_comp_neg hKle)
    (x := -x) (Set.neg_mem_neg.2 hx)
    (fun y hy hxy ↦ (h_eq (-y) (Set.mem_neg.1 hy) (neg_le.1 hxy)).trans
      (setIntegral_comp_neg_inter_Ioi (fun v ↦ K (-y) v • (J v + ψ v • h v)) I y).symm)
    (MeasureTheory.IntegrableOn.comp_neg_inter_Ioi (x := -x) (by simpa only [neg_neg] using hΦ))
    (MeasureTheory.IntegrableOn.comp_neg_inter_Ioi (x := -x) (by simpa only [neg_neg] using hΨ))
    (isBigO_principal_neg_inter_Ici h_isBigO)
  simpa only [setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖J v‖) I (-x),
    setIntegral_comp_neg_inter_Ioi (fun v ↦ P v * Q v * ‖ψ v‖) I (-x), neg_neg] using hle

/-- **Left-tail Volterra integral equations, uniqueness among solutions with integrable
integrands.** Mirrored analogue of `TauCeti.volterra_solution_eqOn_of_integrableOn`. -/
theorem volterra_solution_Iio_eqOn_of_integrableOn (hI : MeasurableSet I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P x * Q v)
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x)) {h₁ h₂ : ℝ → E}
    (h₁_int : ∀ x ∈ I, IntegrableOn (fun v ↦ K x v • (J v + ψ v • h₁ v)) (I ∩ Iio x))
    (h₂_int : ∀ x ∈ I, IntegrableOn (fun v ↦ K x v • (J v + ψ v • h₂ v)) (I ∩ Iio x))
    (h₁_eq : ∀ x ∈ I, h₁ x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h₁ v))
    (h₂_eq : ∀ x ∈ I, h₂ x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h₂ v))
    (h₁_isBigO : ∀ x ∈ I, h₁ =O[𝓟 (I ∩ Iic x)] P)
    (h₂_isBigO : ∀ x ∈ I, h₂ =O[𝓟 (I ∩ Iic x)] P) :
    EqOn h₁ h₂ I := by
  have hint_neg {h : ℝ → E}
      (hint : ∀ x ∈ I, IntegrableOn (fun v ↦ K x v • (J v + ψ v • h v)) (I ∩ Iio x)) :
      ∀ x ∈ -I, IntegrableOn (fun v ↦ K (-x) (-v) • (J (-v) + ψ (-v) • h (-v))) (-I ∩ Ioi x) :=
    fun x hx ↦ (hint (-x) (Set.mem_neg.1 hx)).comp_neg_inter_Ioi
  have heq := volterra_solution_eqOn_of_integrableOn (I := -I) (K := fun x v ↦ K (-x) (-v))
    hI.neg (nonneg_comp_neg hP0) (kernel_le_comp_neg hKle) (integrableOn_weight_comp_neg hΨ)
    (hint_neg h₁_int) (hint_neg h₂_int)
    (volterra_eq_comp_neg h₁_eq) (volterra_eq_comp_neg h₂_eq)
    (fun x hx ↦ neg_neg x ▸ isBigO_principal_neg_inter_Ici (h₁_isBigO (-x) (Set.mem_neg.1 hx)))
    (fun x hx ↦ neg_neg x ▸ isBigO_principal_neg_inter_Ici (h₂_isBigO (-x) (Set.mem_neg.1 hx)))
  intro x hx
  simpa using heq (Set.neg_mem_neg.2 hx)

/-- **Left-tail Volterra integral equations, uniqueness among measurable solutions.** Mirrored
analogue of `TauCeti.volterra_solution_eqOn_of_aestronglyMeasurable`. -/
theorem volterra_solution_Iio_eqOn_of_aestronglyMeasurable (hI : MeasurableSet I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P x * Q v)
    (hKm : ∀ x ∈ I, AEStronglyMeasurable (K x) (volume.restrict (I ∩ Iio x)))
    (hJm : AEStronglyMeasurable J (volume.restrict I))
    (hψm : AEStronglyMeasurable ψ (volume.restrict I))
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x)) {h₁ h₂ : ℝ → E}
    (h₁_meas : AEStronglyMeasurable h₁ (volume.restrict I))
    (h₂_meas : AEStronglyMeasurable h₂ (volume.restrict I))
    (h₁_eq : ∀ x ∈ I, h₁ x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h₁ v))
    (h₂_eq : ∀ x ∈ I, h₂ x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h₂ v))
    (h₁_isBigO : ∀ x ∈ I, h₁ =O[𝓟 (I ∩ Iic x)] P)
    (h₂_isBigO : ∀ x ∈ I, h₂ =O[𝓟 (I ∩ Iic x)] P) :
    EqOn h₁ h₂ I := by
  have hint {h : ℝ → E} (hm : AEStronglyMeasurable h (volume.restrict I))
      (hh : ∀ x ∈ I, h =O[𝓟 (I ∩ Iic x)] P) (x : ℝ) (hx : x ∈ I) :
      IntegrableOn (fun v ↦ K x v • (J v + ψ v • h v)) (I ∩ Iio x) :=
    integrableOn_volterra_Iio_of_isBigO_on hI hP0 hKle hx (hKm x hx)
      (hJm.mono_set inter_subset_left) (hψm.mono_set inter_subset_left)
      (hΦ x hx) (hΨ x hx) (hm.mono_set inter_subset_left) (hh x hx)
  exact volterra_solution_Iio_eqOn_of_integrableOn hI hP0 hKle hΨ (hint h₁_meas h₁_isBigO)
    (hint h₂_meas h₂_isBigO) h₁_eq h₂_eq h₁_isBigO h₂_isBigO

/-- **A priori left-tail Volterra bound.** Mirrored analogue of
`TauCeti.norm_volterra_solution_le_on`. -/
theorem norm_volterra_solution_Iio_le_on (hI : I.OrdConnected)
    (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atBot] P)
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h v)) :
    ∀ x ∈ I, ‖h x‖ ≤ P x * (∫ v in I ∩ Iio x, Q v * ‖J v‖) *
      Real.exp (∫ v in I ∩ Iio x, P v * Q v * ‖ψ v‖) := by
  have hbound := norm_volterra_solution_le_on (I := -I) (K := fun x v ↦ K (-x) (-v))
    hI.neg hψ.comp_neg hQ.comp_neg (nonneg_comp_neg hP0) (nonneg_comp_neg hQ0)
    (kernel_le_comp_neg hKle) (integrableOn_weight_comp_neg hΦ) (integrableOn_weight_comp_neg hΨ)
    hh.comp_neg ((Asymptotics.isBigO_comp_neg_map_atTop I).2 hO) (volterra_eq_comp_neg heq)
  intro x hx
  simpa only [setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖J v‖) I (-x),
    setIntegral_comp_neg_inter_Ioi (fun v ↦ P v * Q v * ‖ψ v‖) I (-x), neg_neg] using
    hbound (-x) (Set.neg_mem_neg.2 hx)

/-- **Left-tail Volterra integral equations, uniqueness.** Mirrored analogue of
`TauCeti.volterra_solution_eqOn`. -/
theorem volterra_solution_Iio_eqOn (hI : I.OrdConnected)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.2 ≤ p.1})
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x))
    {h₁ h₂ : ℝ → E} (hh₁ : ContinuousOn h₁ I) (hh₂ : ContinuousOn h₂ I)
    (hO₁ : h₁ =O[map ((↑) : I → ℝ) atBot] P) (hO₂ : h₂ =O[map ((↑) : I → ℝ) atBot] P)
    (heq₁ : ∀ x ∈ I, h₁ x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h₁ v))
    (heq₂ : ∀ x ∈ I, h₂ x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h₂ v)) :
    EqOn h₁ h₂ I := by
  have heq := volterra_solution_eqOn (I := -I) (K := fun x v ↦ K (-x) (-v))
    hI.neg hK.uncurry_comp_neg hJ.comp_neg hψ.comp_neg hQ.comp_neg
    (nonneg_comp_neg hP0) (nonneg_comp_neg hQ0) (kernel_le_comp_neg hKle)
    (integrableOn_weight_comp_neg hΦ) (integrableOn_weight_comp_neg hΨ)
    hh₁.comp_neg hh₂.comp_neg
    ((Asymptotics.isBigO_comp_neg_map_atTop I).2 hO₁)
    ((Asymptotics.isBigO_comp_neg_map_atTop I).2 hO₂)
    (volterra_eq_comp_neg heq₁) (volterra_eq_comp_neg heq₂)
  intro x hx
  simpa using heq (Set.neg_mem_neg.2 hx)

/-- **Left-tail Volterra integral equations, sharper bound on a measurable tail.** Mirrored analogue
of `TauCeti.norm_volterra_solution_le_exp_sub_one_of_isBigO_principal_Ici_on`. -/
theorem norm_volterra_solution_Iio_le_exp_sub_one_of_isBigO_principal_Iic_on (hI : MeasurableSet I)
    (hKle : ∀ y ∈ I, ∀ v ∈ I, v ≤ y → ‖K y v‖ ≤ Q v) (hJψ : ∀ v ∈ I, ‖J v‖ ≤ ‖ψ v‖)
    {x : ℝ} (hx : x ∈ I) {h : ℝ → E}
    (h_eq : ∀ y ∈ I, y ≤ x → h y = ∫ v in I ∩ Iio y, K y v • (J v + ψ v • h v))
    (hΦ : IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (I ∩ Iio x))
    (h_isBigO : h =O[𝓟 (I ∩ Iic x)] fun _ ↦ (1 : ℝ)) :
    ‖h x‖ ≤ Real.exp (∫ v in I ∩ Iio x, Q v * ‖ψ v‖) - 1 := by
  have hle := norm_volterra_solution_le_exp_sub_one_of_isBigO_principal_Ici_on (I := -I)
    (K := fun y v ↦ K (-y) (-v)) hI.neg
    (fun y hy v hv hvy ↦ hKle (-y) (Set.mem_neg.1 hy) (-v) (Set.mem_neg.1 hv) (neg_le_neg hvy))
    (norm_le_comp_neg hJψ) (x := -x) (Set.neg_mem_neg.2 hx)
    (fun y hy hxy ↦ (h_eq (-y) (Set.mem_neg.1 hy) (neg_le.1 hxy)).trans
      (setIntegral_comp_neg_inter_Ioi (fun v ↦ K (-y) v • (J v + ψ v • h v)) I y).symm)
    (MeasureTheory.IntegrableOn.comp_neg_inter_Ioi (x := -x) (by simpa only [neg_neg] using hΦ))
    (isBigO_principal_neg_inter_Ici h_isBigO)
  simpa only [setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖ψ v‖) I (-x), neg_neg] using hle

/-- **Sharper left-tail Volterra bound for constant `P₀` and `‖ψ‖ ≤ ‖J‖`.** Mirrored analogue of
`TauCeti.norm_volterra_solution_le_exp_sub_one_of_norm_le_on`. -/
theorem norm_volterra_solution_Iio_le_exp_sub_one_of_norm_le_on {P₀ : ℝ} (hI : I.OrdConnected)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P₀ * Q v)
    (hψJ : ∀ v ∈ I, ‖ψ v‖ ≤ ‖J v‖)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atBot] fun _ ↦ (1 : ℝ))
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h v)) :
    ∀ x ∈ I, ‖h x‖ ≤ Real.exp (P₀ * ∫ v in I ∩ Iio x, Q v * ‖J v‖) - 1 := by
  have hbound := norm_volterra_solution_le_exp_sub_one_of_norm_le_on (I := -I)
    (K := fun x v ↦ K (-x) (-v)) (P₀ := P₀) hI.neg (kernel_le_comp_neg (P := fun _ ↦ P₀) hKle)
    (norm_le_comp_neg hψJ) (integrableOn_weight_comp_neg hΦ) hh.comp_neg
    ((Asymptotics.isBigO_comp_neg_map_atTop I).2 hO) (volterra_eq_comp_neg heq)
  intro x hx
  simpa only [setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖J v‖) I (-x), neg_neg] using
    hbound (-x) (Set.neg_mem_neg.2 hx)

/-- **Sharper left-tail Volterra bound for constant `P₀` and `‖J‖ ≤ ‖ψ‖`.** Mirrored analogue of
`TauCeti.norm_volterra_solution_le_exp_sub_one_on`. -/
theorem norm_volterra_solution_Iio_le_exp_sub_one_on {P₀ : ℝ} (hI : I.OrdConnected)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P₀ * Q v)
    (hJψ : ∀ v ∈ I, ‖J v‖ ≤ ‖ψ v‖)
    (hψint : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (I ∩ Iio x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atBot] fun _ ↦ (1 : ℝ))
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h v)) :
    ∀ x ∈ I, ‖h x‖ ≤ Real.exp (P₀ * ∫ v in I ∩ Iio x, Q v * ‖ψ v‖) - 1 := by
  have hbound := norm_volterra_solution_le_exp_sub_one_on (I := -I) (K := fun x v ↦ K (-x) (-v))
    (P₀ := P₀) hI.neg (kernel_le_comp_neg (P := fun _ ↦ P₀) hKle) (norm_le_comp_neg hJψ)
    (integrableOn_weight_comp_neg hψint) hh.comp_neg
    ((Asymptotics.isBigO_comp_neg_map_atTop I).2 hO) (volterra_eq_comp_neg heq)
  intro x hx
  simpa only [setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖ψ v‖) I (-x), neg_neg] using
    hbound (-x) (Set.neg_mem_neg.2 hx)

omit [NormedSpace 𝕜 E] [NormedSpace ℝ E] in
/-- Mirrored left-tail analogue of
`TauCeti.isBigO_principal_inter_Ici_one_of_norm_le_exp_sub_one_on`. -/
theorem isBigO_principal_inter_Iic_one_of_norm_le_exp_sub_one_Iio_on (hI : MeasurableSet I)
    (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (I ∩ Iio x)) {h : ℝ → E}
    (hh : ∀ x ∈ I, ‖h x‖ ≤ Real.exp (∫ v in I ∩ Iio x, Q v * ‖ψ v‖) - 1) :
    ∀ x ∈ I, h =O[𝓟 (I ∩ Iic x)] fun _ ↦ (1 : ℝ) := fun x hx ↦
  isBigO_principal_inter_Iic_of_neg <|
    isBigO_principal_inter_Ici_one_of_norm_le_exp_sub_one_on (I := -I) hI.neg
      (nonneg_comp_neg hQ0) (integrableOn_weight_comp_neg hΦ)
      (fun y hy ↦ by
        simpa only [setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖ψ v‖) I y] using
          hh (-y) (Set.mem_neg.1 hy)) (-x) (Set.neg_mem_neg.2 hx)

/-- **Left-tail Volterra integral equations, existence with the sharper bound (`‖J‖ ≤ ‖ψ‖`).**
Mirrored analogue of `TauCeti.exists_volterra_solution_exp_sub_one_on`. -/
theorem exists_volterra_solution_Iio_exp_sub_one_on [CompleteSpace E] {P₀ : ℝ}
    (hI : I.OrdConnected)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.2 ≤ p.1})
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P₀ * Q v)
    (hJψ : ∀ v ∈ I, ‖J v‖ ≤ ‖ψ v‖)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖ψ v‖) (I ∩ Iio x)) :
    ∃ h : ℝ → E, ContinuousOn h I ∧
      (∀ x ∈ I, h x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h v)) ∧
      ∀ x ∈ I, ‖h x‖ ≤ Real.exp (P₀ * ∫ v in I ∩ Iio x, Q v * ‖ψ v‖) - 1 := by
  obtain ⟨g, hgcont, hgeq, hgle⟩ := exists_volterra_solution_exp_sub_one_on (I := -I)
    (K := fun x v ↦ K (-x) (-v)) hI.neg hK.uncurry_comp_neg
    hJ.comp_neg hψ.comp_neg hQ.comp_neg
    (kernel_le_comp_neg (P := fun _ ↦ P₀) hKle) (norm_le_comp_neg hJψ)
    (integrableOn_weight_comp_neg hΦ)
  refine ⟨fun x ↦ g (-x), neg_neg I ▸ hgcont.comp_neg, volterra_Iio_eq_of_comp_neg hgeq,
    fun x hx ↦ ?_⟩
  simpa only [setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖ψ v‖) I (-x), neg_neg] using
    hgle (-x) (Set.neg_mem_neg.2 hx)

section LeftDifferentiability

variable [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 E] {K' : ℝ → ℝ → 𝕜} {P₁ : ℝ → ℝ}

/-- Reflecting the diagonal partial-derivative hypothesis from `v < x` on `I` to `x < v` on `-I`.
-/
private lemma kernel_deriv_comp_neg
    (hKderiv : ∀ x ∈ I, ∀ v ∈ I, v < x → HasDerivAt (fun t ↦ K t v) (K' x v) x) :
    ∀ x ∈ -I, ∀ v ∈ -I, x < v → HasDerivAt (fun t ↦ K (-t) (-v)) (-K' (-x) (-v)) x :=
  fun x hx v hv hxv ↦ by
    simpa only [Function.comp_def, neg_one_smul] using
      (hKderiv (-x) (Set.mem_neg.1 hx) (-v) (Set.mem_neg.1 hv)
        (neg_lt_neg hxv)).scomp x (hasDerivAt_neg x)

omit [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ E] in
/-- Reflecting the derivative kernel bound from `v ≤ x` on `I` to `x ≤ v` on `-I`. -/
private lemma kernel_deriv_le_comp_neg
    (hK'le : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K' x v‖ ≤ P₁ x * Q v) :
    ∀ x ∈ -I, ∀ v ∈ -I, x ≤ v → ‖-K' (-x) (-v)‖ ≤ P₁ (-x) * Q (-v) :=
  fun x hx v hv hxv ↦ by simpa only [norm_neg] using kernel_le_comp_neg hK'le x hx v hv hxv

/-- **Left-tail Volterra integral equations, derivative formula.** Mirrored analogue of
`TauCeti.hasDerivAt_volterra_solution_on`. -/
theorem hasDerivAt_volterra_solution_Iio_on (hIopen : IsOpen I) (hI : I.OrdConnected)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.2 ≤ p.1})
    (hKdiag : ∀ x ∈ I, K x x = 0)
    (hKderiv : ∀ x ∈ I, ∀ v ∈ I, v < x → HasDerivAt (fun t ↦ K t v) (K' x v) x)
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP₁ : ContinuousOn P₁ I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P x * Q v)
    (hK'le : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K' x v‖ ≤ P₁ x * Q v)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atBot] P)
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h v)) :
    ∀ x ∈ I, HasDerivAt h (∫ v in I ∩ Iio x, K' x v • (J v + ψ v • h v)) x := by
  have hd := hasDerivAt_volterra_solution_on (I := -I) (K := fun x v ↦ K (-x) (-v))
    (K' := fun x v ↦ -K' (-x) (-v)) (P₁ := fun x ↦ P₁ (-x))
    hIopen.neg hI.neg hK.uncurry_comp_neg (fun _ hx ↦ hKdiag _ (Set.mem_neg.1 hx))
    (kernel_deriv_comp_neg hKderiv) hJ.comp_neg hψ.comp_neg hQ.comp_neg hP₁.comp_neg
    (nonneg_comp_neg hP0) (nonneg_comp_neg hQ0) (kernel_le_comp_neg hKle)
    (kernel_deriv_le_comp_neg hK'le) (integrableOn_weight_comp_neg hΦ)
    (integrableOn_weight_comp_neg hΨ) hh.comp_neg
    ((Asymptotics.isBigO_comp_neg_map_atTop I).2 hO) (volterra_eq_comp_neg heq)
  intro x hx
  have h1 := (hd (-x) (Set.neg_mem_neg.2 hx)).scomp x (hasDerivAt_neg x)
  simpa only [Function.comp_def, neg_neg, neg_smul, integral_neg, one_smul,
    setIntegral_comp_neg_inter_Ioi (fun v ↦ K' x v • (J v + ψ v • h v)) I (-x)] using h1

/-- **Left-tail Volterra integral equations, `C¹` regularity.** Mirrored analogue of
`TauCeti.contDiffOn_volterra_solution_on`. -/
theorem contDiffOn_volterra_solution_Iio_on (hIopen : IsOpen I) (hI : I.OrdConnected)
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.2 ≤ p.1})
    (hKdiag : ∀ x ∈ I, K x x = 0)
    (hKderiv : ∀ x ∈ I, ∀ v ∈ I, v < x → HasDerivAt (fun t ↦ K t v) (K' x v) x)
    (hK' : ContinuousOn (uncurry K') {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.2 ≤ p.1})
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I) (hQ : ContinuousOn Q I)
    (hP₁ : ContinuousOn P₁ I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hKle : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K x v‖ ≤ P x * Q v)
    (hK'le : ∀ x ∈ I, ∀ v ∈ I, v ≤ x → ‖K' x v‖ ≤ P₁ x * Q v)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Iio x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Iio x))
    {h : ℝ → E} (hh : ContinuousOn h I) (hO : h =O[map ((↑) : I → ℝ) atBot] P)
    (heq : ∀ x ∈ I, h x = ∫ v in I ∩ Iio x, K x v • (J v + ψ v • h v)) :
    ContDiffOn ℝ 1 h I := by
  have hg := contDiffOn_volterra_solution_on (I := -I) (K := fun x v ↦ K (-x) (-v))
    (K' := fun x v ↦ -K' (-x) (-v)) (P₁ := fun x ↦ P₁ (-x))
    hIopen.neg hI.neg hK.uncurry_comp_neg (fun _ hx ↦ hKdiag _ (Set.mem_neg.1 hx))
    (kernel_deriv_comp_neg hKderiv) hK'.uncurry_comp_neg.neg
    hJ.comp_neg hψ.comp_neg hQ.comp_neg hP₁.comp_neg
    (nonneg_comp_neg hP0) (nonneg_comp_neg hQ0) (kernel_le_comp_neg hKle)
    (kernel_deriv_le_comp_neg hK'le) (integrableOn_weight_comp_neg hΦ)
    (integrableOn_weight_comp_neg hΨ) hh.comp_neg
    ((Asymptotics.isBigO_comp_neg_map_atTop I).2 hO) (volterra_eq_comp_neg heq)
  simpa only [Function.comp_def, neg_neg] using
    hg.comp contDiff_neg.contDiffOn fun _ hx ↦ Set.neg_mem_neg.2 hx

end LeftDifferentiability

private lemma hasDerivAt_comp_neg_volterra {K' : ℝ → ℝ → 𝕜} {h : ℝ → E} {x : ℝ}
    (hderiv : HasDerivAt h (∫ v in I ∩ Iio x, K' x v • (J v + ψ v • h v)) x) :
    HasDerivAt (fun t ↦ h (-t))
      (∫ v in -I ∩ Ioi (-x), (-K' x (-v)) • (J (-v) + ψ (-v) • h (-v))) (-x) := by
  have hd0 : HasDerivAt h (∫ v in I ∩ Iio x, K' x v • (J v + ψ v • h v)) (- -x) := by
    simpa only [neg_neg] using hderiv
  simpa only [Function.comp_def, neg_smul, integral_neg, one_smul,
    setIntegral_comp_neg_inter_Ioi (fun v ↦ K' x v • (J v + ψ v • h v)) I (-x), neg_neg] using
    hd0.scomp (-x) (hasDerivAt_neg (-x))

/-- **Derivative bound for a left-tail Volterra solution.** Mirrored analogue of
`TauCeti.norm_deriv_volterra_solution_le_on`. -/
theorem norm_deriv_volterra_solution_Iio_le_on {K' : ℝ → ℝ → 𝕜} {P₁ : ℝ → ℝ} (hI : MeasurableSet I)
    (hP0 : ∀ v ∈ I, 0 ≤ P v) (hQ0 : ∀ v ∈ I, 0 ≤ Q v) {x : ℝ}
    (hK'le : ∀ v ∈ I, v ≤ x → ‖K' x v‖ ≤ P₁ x * Q v)
    (hΦ : IntegrableOn (fun u ↦ Q u * ‖J u‖) (I ∩ Iio x))
    (hΨ : IntegrableOn (fun u ↦ P u * Q u * ‖ψ u‖) (I ∩ Iio x))
    {h : ℝ → E}
    (hhle : ∀ v ∈ I ∩ Iio x, ‖h v‖ ≤ P v * (∫ u in I ∩ Iio v, Q u * ‖J u‖) *
      Real.exp (∫ u in I ∩ Iio v, P u * Q u * ‖ψ u‖))
    (hderiv : HasDerivAt h (∫ v in I ∩ Iio x, K' x v • (J v + ψ v • h v)) x) :
    ‖deriv h x‖ ≤ P₁ x * (∫ v in I ∩ Iio x, Q v * ‖J v‖) *
      Real.exp (∫ v in I ∩ Iio x, P v * Q v * ‖ψ v‖) := by
  have hle := norm_deriv_volterra_solution_le_on (I := -I) (K' := fun t v ↦ -K' (-t) (-v))
    (P₁ := fun t ↦ P₁ (-t)) hI.neg (nonneg_comp_neg hP0) (nonneg_comp_neg hQ0)
    (x := -x) (fun v hv hxv ↦ by simpa using hK'le (-v) (Set.mem_neg.1 hv) (neg_le.1 hxv))
    (MeasureTheory.IntegrableOn.comp_neg_inter_Ioi (x := -x) (by simpa using hΦ))
    (MeasureTheory.IntegrableOn.comp_neg_inter_Ioi (x := -x) (by simpa using hΨ))
    (fun v hv ↦ by
      have hv' : -v ∈ I ∩ Iio x := ⟨Set.mem_neg.1 hv.1, neg_lt.1 hv.2⟩
      simpa only [setIntegral_comp_neg_inter_Ioi (fun u ↦ Q u * ‖J u‖) I v,
        setIntegral_comp_neg_inter_Ioi (fun u ↦ P u * Q u * ‖ψ u‖) I v] using hhle (-v) hv')
    (by simpa only [neg_neg] using hasDerivAt_comp_neg_volterra hderiv)
  simpa only [deriv_comp_neg, neg_neg, norm_neg,
    setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖J v‖) I (-x),
    setIntegral_comp_neg_inter_Ioi (fun v ↦ P v * Q v * ‖ψ v‖) I (-x)] using hle

/-- **Sharper derivative bound for a left-tail Volterra solution with constant `P₀` and
`‖ψ‖ ≤ ‖J‖`.** Mirrored analogue of
`TauCeti.mul_norm_deriv_volterra_solution_le_mul_exp_sub_one_on`. -/
theorem mul_norm_deriv_volterra_solution_Iio_le_mul_exp_sub_one_on {K' : ℝ → ℝ → 𝕜} {P₁ : ℝ → ℝ}
    {P₀ : ℝ} (hI : MeasurableSet I) (hP₀ : 0 ≤ P₀) (hψJ : ∀ v ∈ I, ‖ψ v‖ ≤ ‖J v‖) {x : ℝ}
    (hK'le : ∀ v ∈ I, v ≤ x → ‖K' x v‖ ≤ P₁ x * Q v)
    (hΦ : IntegrableOn (fun u ↦ Q u * ‖J u‖) (I ∩ Iio x))
    {h : ℝ → E}
    (hhle : ∀ v ∈ I ∩ Iio x, ‖h v‖ ≤ Real.exp (P₀ * ∫ u in I ∩ Iio v, Q u * ‖J u‖) - 1)
    (hderiv : HasDerivAt h (∫ v in I ∩ Iio x, K' x v • (J v + ψ v • h v)) x) :
    P₀ * ‖deriv h x‖ ≤ P₁ x * (Real.exp (P₀ * ∫ v in I ∩ Iio x, Q v * ‖J v‖) - 1) := by
  have hle := mul_norm_deriv_volterra_solution_le_mul_exp_sub_one_on (I := -I)
    (K' := fun t v ↦ -K' (-t) (-v)) (P₁ := fun t ↦ P₁ (-t)) hI.neg hP₀
    (norm_le_comp_neg hψJ) (x := -x)
    (fun v hv hxv ↦ by simpa using hK'le (-v) (Set.mem_neg.1 hv) (neg_le.1 hxv))
    (MeasureTheory.IntegrableOn.comp_neg_inter_Ioi (x := -x) (by simpa using hΦ))
    (fun v hv ↦ by
      have hv' : -v ∈ I ∩ Iio x := ⟨Set.mem_neg.1 hv.1, neg_lt.1 hv.2⟩
      simpa only [setIntegral_comp_neg_inter_Ioi (fun u ↦ Q u * ‖J u‖) I v] using hhle (-v) hv')
    (by simpa only [neg_neg] using hasDerivAt_comp_neg_volterra hderiv)
  simpa only [deriv_comp_neg, neg_neg, norm_neg,
    setIntegral_comp_neg_inter_Ioi (fun v ↦ Q v * ‖J v‖) I (-x)] using hle

end LeftTail

/-! ### Degenerate case `K = 0` -/

example {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Set ℝ} (hI : I.OrdConnected)
    {J : ℝ → E} {ψ : ℝ → 𝕜} {P Q : ℝ → ℝ}
    (hJ : ContinuousOn J I) (hψ : ContinuousOn ψ I) (hP : ContinuousOn P I) (hQ : ContinuousOn Q I)
    (hP0 : ∀ x ∈ I, 0 ≤ P x) (hQ0 : ∀ x ∈ I, 0 ≤ Q x)
    (hΦ : ∀ x ∈ I, IntegrableOn (fun v ↦ Q v * ‖J v‖) (I ∩ Ioi x))
    (hΨ : ∀ x ∈ I, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (I ∩ Ioi x)) :
    ∃ h : ℝ → E, EqOn h 0 I ∧
      ∀ x ∈ I, (0 : ℝ) ≤ P x * (∫ v in I ∩ Ioi x, Q v * ‖J v‖) *
        Real.exp (∫ v in I ∩ Ioi x, P v * Q v * ‖ψ v‖) := by
  have hKle : ∀ x ∈ I, ∀ v ∈ I, x ≤ v → ‖(0 : 𝕜)‖ ≤ P x * Q v := fun x hx v hv _ ↦ by
    simpa using mul_nonneg (hP0 x hx) (hQ0 v hv)
  obtain ⟨h, hcont, heq, hle⟩ := exists_volterra_solution_on (K := fun _ _ ↦ (0 : 𝕜)) hI
    continuousOn_const hJ hψ hP hQ hP0 hQ0 hKle hΦ hΨ
  have hzero : EqOn h 0 I := volterra_solution_eqOn (K := fun _ _ ↦ (0 : 𝕜)) hI
    continuousOn_const hJ hψ hQ hP0 hQ0 hKle hΦ hΨ hcont continuousOn_const
    (isBigO_of_norm_le_volterra_bound_on hI.measurableSet hP0 hQ0 hΦ hΨ hle)
    (Asymptotics.isBigO_zero P _) heq fun _ _ ↦ by simp
  exact ⟨h, hzero, fun x hx ↦ by simpa [hzero hx] using hle x hx⟩

/-! ### Half-line specialization `(a, ∞)` -/

section HalfLine

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] {a : ℝ} {K : ℝ → ℝ → 𝕜} {J : ℝ → E} {ψ : ℝ → 𝕜} {P Q : ℝ → ℝ}

/-- **Volterra integral equations, existence on `(a, ∞)`.** Let `K` be continuous on
`{(x, v) | a < x ≤ v}` with `‖K x v‖ ≤ P x * Q v` there, where `P, Q ≥ 0` are continuous on
`(a, ∞)`, and let `J`, `ψ` be continuous on `(a, ∞)` such that
`Φ x = ∫ v in Ioi x, Q v * ‖J v‖` and `Ψ x = ∫ v in Ioi x, P v * Q v * ‖ψ v‖` converge for
every `x > a`. Then the Volterra integral equation
`h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)` has a solution, continuous on `(a, ∞)`, such
that `‖h x‖ ≤ P x * Φ x * exp (Ψ x)` for every `x > a` (the existence part of Olver, Chapter 6,
Theorem 10.1). -/
theorem exists_volterra_solution [CompleteSpace E]
    (hK : ContinuousOn (uncurry K) {p | a < p.1 ∧ p.1 ≤ p.2})
    (hJ : ContinuousOn J (Ioi a)) (hψ : ContinuousOn ψ (Ioi a))
    (hP : ContinuousOn P (Ioi a)) (hQ : ContinuousOn Q (Ioi a))
    (hP0 : ∀ x ∈ Ioi a, 0 ≤ P x) (hQ0 : ∀ x ∈ Ioi a, 0 ≤ Q x)
    (hKle : ∀ x v, a < x → x ≤ v → ‖K x v‖ ≤ P x * Q v)
    (hΦ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ Q v * ‖J v‖) (Ioi x))
    (hΨ : ∀ x ∈ Ioi a, IntegrableOn (fun v ↦ P v * Q v * ‖ψ v‖) (Ioi x)) :
    ∃ h : ℝ → E, ContinuousOn h (Ioi a) ∧
      (∀ x ∈ Ioi a, h x = ∫ v in Ioi x, K x v • (J v + ψ v • h v)) ∧
      ∀ x ∈ Ioi a, ‖h x‖ ≤ P x * (∫ v in Ioi x, Q v * ‖J v‖) *
        Real.exp (∫ v in Ioi x, P v * Q v * ‖ψ v‖) := by
  have hinter : ∀ x ∈ Ioi a, Ioi a ∩ Ioi x = Ioi x := fun _ hx ↦
    inter_eq_right.2 (Ioi_subset_Ioi (le_of_lt hx))
  obtain ⟨h, hcont, heq, hle⟩ := exists_volterra_solution_on ordConnected_Ioi
    (hK.mono fun _ hp ↦ ⟨hp.1, hp.2.2⟩) hJ hψ hP hQ hP0 hQ0 (fun x hx _ _ hxv ↦ hKle x _ hx hxv)
    (fun x hx ↦ by simpa only [hinter x hx] using hΦ x hx)
    (fun x hx ↦ by simpa only [hinter x hx] using hΨ x hx)
  exact ⟨h, hcont, fun x hx ↦ by simpa only [hinter x hx] using heq x hx,
    fun x hx ↦ by simpa only [hinter x hx] using hle x hx⟩

end HalfLine

end TauCeti
