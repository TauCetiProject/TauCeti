/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Grönwall's inequality for tail integrals

Let `P * g` be integrable on `I ∩ Ioi x` for a measurable set `I ⊆ ℝ` and `u ≤ C * P` on
`I ∩ Ici x`, and suppose that for every `y ∈ I` with `x ≤ y` and every majorant `b` of `u` on
`I ∩ Ioi y` with `g * b` integrable there, `u y ≤ P y * (A + ∫ v in I ∩ Ioi y, g v * b v)`. Then
`u x ≤ P x * A * exp (∫ v in I ∩ Ioi x, P v * g v)`
(`TauCeti.le_mul_exp_integral_inter_Ioi_of_le_mul_add_integral_inter_Ioi`, with the ray
specialization `TauCeti.le_mul_exp_integral_Ioi_of_le_mul_add_integral_Ioi` for `I = Ici x`).

Stating the hypothesis for the majorants `b` of `u` rather than for `u` itself lets `u` be
non-measurable. This is the form in which the inequality bounds an arbitrary solution of a
Volterra integral equation on a measurable set,
`TauCeti.norm_volterra_solution_le_of_isBigO_principal_Ici_on`.
The weight `P` lets the bound grow or decay with `y`; for `P = 1` it is the tail-integral analogue
of the integral Grönwall inequality `TauCeti.le_mul_exp_integral_of_le_add_integral_mul_rev` on a
bounded interval.

The proof iterates the inequality: the `k`-th iterate gives
`u y ≤ P y * (A * ∑ j < k, Ψ y ^ j / j! + C * (Ψ y ^ k / k!))` for `Ψ` the tail integral of
`P * g`, by the identity
`∫ v in I ∩ Ioi y, g v * P v * (Ψ v ^ j / j!) = Ψ y ^ (j + 1) / (j + 1)!`
(`MeasureTheory.IntegrableOn.integral_inter_Ioi_mul_pow_integral_inter_Ioi_div_factorial`), and then
lets `k → ∞`.

More generally, `TauCeti.le_of_tail_integral_step` (and its normed-space specialization
`TauCeti.norm_le_of_tail_integral_step`) provides an iterated tail-integral comparison principle on
any measurable set `I ⊆ ℝ`: if `u ≤ B 0 + R` on `I ∩ Ici x`, each tail bound
`u ≤ B k + R * f` on `I ∩ Ioi v` feeds back into
`u v ≤ B (k + 1) v + R v * ∫ u' in I ∩ Ioi v, g u' * f u'`, and `B k x → B₀`, then `u x ≤ B₀`. Both
`TauCeti.le_mul_exp_integral_inter_Ioi_of_le_mul_add_integral_inter_Ioi` and
`TauCeti.norm_le_of_tail_integral_step` (with constant `B`) follow from it.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974; reprinted
  A K Peters, 1997. Chapter 6, §10.
-/

public section

open Filter Set MeasureTheory
open scoped Nat Topology

namespace TauCeti

/-- **Tail-integral comparison step.** On a measurable set `I ⊆ ℝ`, if `u ≤ B 0 + R` on
`I ∩ Ici x`, every tail bound `u ≤ B k + R * f` on `I ∩ Ioi v` feeds back into
`u v ≤ B (k + 1) v + R v * ∫ w in I ∩ Ioi v, g w * f w`, and `B k x → B₀`, then iterating `k`
times yields a factorial remainder that vanishes as `k → ∞`, giving `u x ≤ B₀`. -/
theorem le_of_tail_integral_step {I : Set ℝ} (hI : MeasurableSet I)
    {g R u : ℝ → ℝ} {B : ℕ → ℝ → ℝ} {B₀ x : ℝ} (hx : x ∈ I)
    (hgint : IntegrableOn g (I ∩ Ioi x))
    (h0 : ∀ v ∈ I, x ≤ v → u v ≤ B 0 v + R v)
    (hstep : ∀ k : ℕ, ∀ v ∈ I, x ≤ v → ∀ (f : ℝ → ℝ),
      (∀ w ∈ I ∩ Ioi v, u w ≤ B k w + R w * f w) →
      IntegrableOn (fun w ↦ g w * f w) (I ∩ Ioi v) →
      u v ≤ B (k + 1) v + R v * ∫ w in I ∩ Ioi v, g w * f w)
    (hlim : Tendsto (fun k ↦ B k x) atTop (𝓝 B₀)) :
    u x ≤ B₀ := by
  set G : ℝ → ℝ := fun v ↦ ∫ w in I ∩ Ioi v, g w
  have hind : ∀ k : ℕ, ∀ v ∈ I, x ≤ v → u v ≤ B k v + R v * (G v ^ k / k.factorial) := by
    intro k
    induction k with
    | zero =>
      intro v hv hxv
      simpa using h0 v hv hxv
    | succ k ih =>
      intro v hv hxv
      have hgint_v : IntegrableOn g (I ∩ Ioi v) :=
        hgint.mono_set (inter_subset_inter_right I (Ioi_subset_Ioi hxv))
      have hpow : IntegrableOn (fun w ↦ g w * (G w ^ k / k.factorial)) (I ∩ Ioi v) :=
        hgint_v.mul_pow_integral_inter_Ioi_div_factorial hI k
      refine (hstep k v hv hxv _ (fun w hw ↦ ih w hw.1 (hxv.trans hw.2.le)) hpow).trans_eq ?_
      rw [hgint_v.integral_inter_Ioi_mul_pow_integral_inter_Ioi_div_factorial hI k]
  have hlim' : Tendsto (fun k ↦ B k x + R x * (G x ^ k / k.factorial)) atTop (𝓝 B₀) := by
    simpa using hlim.add ((FloorSemiring.tendsto_pow_div_factorial_atTop (G x)).const_mul (R x))
  exact ge_of_tendsto' hlim' fun k ↦ hind k x hx le_rfl

/-- **Tail-integral comparison step for norms.** If `‖h‖ ≤ B + R` on `I ∩ Ici x` and every tail
bound `‖h‖ ≤ B + R * f` on `I ∩ Ioi v` feeds back into
`‖h v‖ ≤ B v + R v * ∫ u in I ∩ Ioi v, g u * f u`, then `‖h x‖ ≤ B x`. -/
theorem norm_le_of_tail_integral_step {E : Type*} [NormedAddCommGroup E] {I : Set ℝ}
    (hI : MeasurableSet I) {g B R : ℝ → ℝ} {h : ℝ → E} {x : ℝ} (hx : x ∈ I)
    (hgint : IntegrableOn g (I ∩ Ioi x))
    (h0 : ∀ v ∈ I, x ≤ v → ‖h v‖ ≤ B v + R v)
    (hstep : ∀ v ∈ I, x ≤ v → ∀ (f : ℝ → ℝ),
      (∀ u ∈ I ∩ Ioi v, ‖h u‖ ≤ B u + R u * f u) →
      IntegrableOn (fun u ↦ g u * f u) (I ∩ Ioi v) →
      ‖h v‖ ≤ B v + R v * ∫ u in I ∩ Ioi v, g u * f u) :
    ‖h x‖ ≤ B x :=
  le_of_tail_integral_step hI hx hgint h0 (fun _ ↦ hstep) tendsto_const_nhds

/-- **Grönwall's inequality on a measurable right tail.** Let `I ⊆ ℝ` be measurable, `P * g` be
integrable on `I ∩ Ioi x`, and `u ≤ C * P` on `I ∩ Ici x`, and suppose that for every `y ∈ I` with
`x ≤ y` and every majorant `b` of `u` on `I ∩ Ioi y` with `g * b` integrable there,
`u y ≤ P y * (A + ∫ v in I ∩ Ioi y, g v * b v)`. Then
`u x ≤ P x * A * exp (∫ v in I ∩ Ioi x, P v * g v)`.

Quantifying over the majorants `b` lets `u` be non-measurable. -/
theorem le_mul_exp_integral_inter_Ioi_of_le_mul_add_integral_inter_Ioi {I : Set ℝ}
    (hI : MeasurableSet I) {u P g : ℝ → ℝ} {x A C : ℝ} (hx : x ∈ I)
    (hg : IntegrableOn (fun v ↦ P v * g v) (I ∩ Ioi x))
    (hC : ∀ y ∈ I, x ≤ y → u y ≤ C * P y)
    (hu : ∀ y ∈ I, x ≤ y → ∀ b : ℝ → ℝ, (∀ v ∈ I ∩ Ioi y, u v ≤ b v) →
      IntegrableOn (fun v ↦ g v * b v) (I ∩ Ioi y) →
      u y ≤ P y * (A + ∫ v in I ∩ Ioi y, g v * b v)) :
    u x ≤ P x * A * Real.exp (∫ v in I ∩ Ioi x, P v * g v) := by
  set Ψ : ℝ → ℝ := fun y ↦ ∫ v in I ∩ Ioi y, P v * g v
  set B : ℕ → ℝ → ℝ := fun k y ↦
    P y * A * ∑ j ∈ Finset.range k, Ψ y ^ j / j ! with hB
  refine le_of_tail_integral_step hI (g := fun v ↦ P v * g v) (R := fun y ↦ C * P y) (B := B)
    hx hg (fun y hy hxy ↦ by simpa [hB] using hC y hy hxy) (fun k y hy hxy f hih hfint ↦ ?_) ?_
  · have hgy : IntegrableOn (fun v ↦ P v * g v) (I ∩ Ioi y) :=
      hg.mono_set (inter_subset_inter_right I (Ioi_subset_Ioi hxy))
    have hfun (j : ℕ) : (fun v ↦ g v * (P v * (Ψ v ^ j / j !))) =
        fun v ↦ P v * g v * (Ψ v ^ j / j !) := by ext v; ring
    have hint (j : ℕ) : IntegrableOn (fun v ↦ g v * (P v * (Ψ v ^ j / j !))) (I ∩ Ioi y) := by
      rw [hfun]
      exact hgy.mul_pow_integral_inter_Ioi_div_factorial hI j
    have heq (j : ℕ) :
        ∫ v in I ∩ Ioi y, g v * (P v * (Ψ v ^ j / j !)) = Ψ y ^ (j + 1) / (j + 1)! := by
      rw [hfun]
      exact hgy.integral_inter_Ioi_mul_pow_integral_inter_Ioi_div_factorial hI j
    have hsplit : (fun v ↦ g v * (B k v + C * P v * f v)) = fun v ↦
        A * ∑ j ∈ Finset.range k, g v * (P v * (Ψ v ^ j / j !)) +
          C * (P v * g v * f v) := by
      ext v; simp only [hB, ← Finset.mul_sum]; ring
    have hbint : IntegrableOn (fun v ↦ g v * (B k v + C * P v * f v)) (I ∩ Ioi y) := by
      rw [hsplit]
      exact ((integrable_finsetSum _ fun j _ ↦ hint j).const_mul A).add (hfint.const_mul C)
    refine (hu y hy hxy _ hih hbint).trans_eq ?_
    rw [hsplit, integral_add ((integrable_finsetSum _ fun j _ ↦ hint j).const_mul A)
      (hfint.const_mul C), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hint j]
    simp only [heq, hB, Finset.sum_range_succ' _ k, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    ring
  · have hexp := (NormedSpace.expSeries_div_hasSum_exp (Ψ x)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at hexp
    simpa only [hB, mul_assoc] using hexp.const_mul (P x * A)

/-- **Grönwall's inequality on a ray.** Let `P * g` be integrable on `(x, ∞)` and `u ≤ C * P` on
`[x, ∞)`, and suppose that for every `y ≥ x` and every majorant `b` of `u` on `(y, ∞)` with
`g * b` integrable there, `u y ≤ P y * (A + ∫ v in Ioi y, g v * b v)`. Then
`u x ≤ P x * A * exp (∫ v in Ioi x, P v * g v)`.

Quantifying over the majorants `b` lets `u` be non-measurable. -/
theorem le_mul_exp_integral_Ioi_of_le_mul_add_integral_Ioi {u P g : ℝ → ℝ} {x A C : ℝ}
    (hg : IntegrableOn (fun v ↦ P v * g v) (Ioi x)) (hC : ∀ y ∈ Ici x, u y ≤ C * P y)
    (hu : ∀ y ∈ Ici x, ∀ b : ℝ → ℝ, (∀ v ∈ Ioi y, u v ≤ b v) →
      IntegrableOn (fun v ↦ g v * b v) (Ioi y) → u y ≤ P y * (A + ∫ v in Ioi y, g v * b v)) :
    u x ≤ P x * A * Real.exp (∫ v in Ioi x, P v * g v) := by
  have hIci_inter {y : ℝ} (hy : x ≤ y) : Ici x ∩ Ioi y = Ioi y :=
    inter_eq_right.2 fun _ hw ↦ hy.trans hw.le
  simpa only [hIci_inter le_rfl] using
    le_mul_exp_integral_inter_Ioi_of_le_mul_add_integral_inter_Ioi measurableSet_Ici self_mem_Ici
      (by rwa [hIci_inter le_rfl]) (fun y hy _ ↦ hC y hy) fun y hy hxy b hb hbint ↦ by
        rw [hIci_inter hxy] at hb hbint ⊢
        exact hu y hy b hb hbint

end TauCeti
