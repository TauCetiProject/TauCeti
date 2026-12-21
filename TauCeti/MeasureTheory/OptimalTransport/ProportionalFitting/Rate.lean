/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.SchroedingerSystem
public import TauCeti.MeasureTheory.OptimalTransport.ProportionalFitting
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.InformationTheory.KullbackLeibler.Comparable
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# Geometric convergence of iterative proportional fitting

Let `μ` and `ν` be measures of the same finite mass on arbitrary measurable spaces, and let `R` be
a reference measure comparable to their product, `exp a • μ.prod ν ≤ R ≤ exp b • μ.prod ν`; that is,
`R` has density `exp g` against `μ.prod ν` for a function `g` with values in `[a, b]`. This file
proves that iterative proportional fitting started at `R`
(`MeasureTheory.Measure.proportionalFitting`) converges to the coupling `π` of `μ` and `ν` of least
relative entropy against `R`, the solution of the static Schrödinger problem, at a geometric rate.
With `t = tanh ((b - a) / 2) < 1` and `ε n = (b - a) * t ^ (2 * n + 1)`, the `(n + 1)`-st iterate
`πₙ₊₁` satisfies

```text
exp (-ε n) • π ≤ πₙ₊₁ ≤ exp (ε n) • π,
tvDist πₙ₊₁ π ≤ ε n * μ univ,
klDiv πₙ₊₁ π + klDiv π πₙ₊₁ ≤ (ε n) ^ 2 * μ univ.
```

The constants depend on `b - a` only, so scaling `R` does not change them. If the density of `R`
lies between `m > 0` and `M`, then `b - a = log (M / m)` and `t = (M - m) / (M + m)`.

The proof follows the potentials. A sweep of proportional fitting maps the measure with density
`exp (φ(x) + ψ(y) + g(x, y))` against `μ.prod ν` to a measure of the same form, whose column
potential is the Sinkhorn sweep `TauCeti.sinkhornSweep g μ ν ψ`
(`TauCeti.proportionalFittingStep_withDensity_exp_add`). By Birkhoff's contraction theorem the
potentials converge uniformly at a geometric rate
(`TauCeti.exists_sinkhornSweep_eq_self_and_abs_iterate_sub_le`), and a uniform bound on the
difference of two log-densities bounds the total variation distance and the relative entropies.

The comparison with the product measure is essential: for the reference measure on two points with
masses `!![1, 1; 0, 1]` and uniform marginals, the minimizer is carried by the diagonal while every
iterate charges three points, so no bound `πₙ ≤ C • π` holds.

## Main statements

* `TauCeti.proportionalFittingStep_withDensity_exp_add` and
  `TauCeti.proportionalFitting_succ_withDensity_exp`: the sweep and the iterates of proportional
  fitting in terms of the Sinkhorn potentials.
* `TauCeti.IsCoupling.exists_potentials_proportionalFitting`: the potentials of the iterates
  converge uniformly to Schrödinger potentials, at a geometric rate.
* `TauCeti.IsCoupling.smul_le_proportionalFitting_and_le_smul`: the two-sided order bound.
* `TauCeti.IsCoupling.tvDist_proportionalFitting_le` and
  `TauCeti.IsCoupling.tendsto_tvDist_proportionalFitting`: convergence in total variation.
* `TauCeti.IsCoupling.klDiv_proportionalFitting_add_klDiv_le` and
  `TauCeti.IsCoupling.tendsto_klDiv_proportionalFitting_add_klDiv`: convergence in relative
  entropy, in both directions.
* `TauCeti.IsCoupling.tvDist_proportionalFitting_tilted_le`: the total variation bound for the
  entropically regularised transport problem with a bounded cost.

## References

* G. Birkhoff, *Extensions of Jentzsch's theorem*, Trans. Amer. Math. Soc. 85 (1957), 219–227.
* L. Rüschendorf, *Convergence of the iterative proportional fitting procedure*, Ann. Statist. 23
  (1995), 1160–1174, for convergence on general measurable spaces.
* Y. Chen, T. T. Georgiou and M. Pavon, *Entropic and displacement interpolation: a computational
  approach using the Hilbert metric*, SIAM J. Appl. Math. 76 (2016), 2375–2396, for the contraction
  argument with kernels bounded above and below.
* M. Nutz, *Introduction to Entropic Optimal Transport*, lecture notes, Columbia University, 2021,
  Section 6, for the iteration and its potentials.
-/

public section

noncomputable section

open MeasureTheory InformationTheory Filter Topology Set Measure
open scoped ENNReal NNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {π R : Measure (X × Y)}
  {μ : Measure X} {ν : Measure Y}

/-! ### The iterates in terms of the Sinkhorn potentials -/

section Potentials

variable {g : X × Y → ℝ} {a b : ℝ} {φ : X → ℝ} {ψ : Y → ℝ}

/-- If the law of `f` under the measure with density `exp h` against `ρ` has density `exp u` against
the target `m`, then fitting this law subtracts `u ∘ f` from the log-density. -/
private theorem fitLaw_withDensity_exp {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {ρ : Measure Ω} {m : Measure Z} [SigmaFinite m] {f : Ω → Z} {h : Ω → ℝ} {u : Z → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hu : Measurable u)
    (hmap : (ρ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (h ω))).map f =
      m.withDensity fun z ↦ ENNReal.ofReal (Real.exp (u z))) :
    (ρ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (h ω))).fitLaw f m =
      ρ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (h ω + -u (f ω))) := by
  have : SigmaFinite ((ρ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (h ω))).map f) := by
    rw [hmap]
    exact SigmaFinite.withDensity_ofReal _
  rw [fitLaw_of_map_eq_withDensity_exp hf hu.aemeasurable hmap,
    ← withDensity_ofReal_exp_add (by fun_prop) (by fun_prop)]

/-- **One sweep of proportional fitting is a Sinkhorn sweep of the potentials.** For a kernel `g`
with values in `[a, b]`, bounded measurable `ψ` and measurable `φ`, a sweep maps the measure with
density `exp (φ(x) + ψ(y) + g(x, y))` against `μ.prod ν` to the one whose row potential is
`-logIntegralExp g ν ψ` and whose column potential is `sinkhornSweep g μ ν ψ`. The row potential
`φ` is forgotten. -/
theorem proportionalFittingStep_withDensity_exp_add [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b) (hφ : Measurable φ)
    (hψ : Measurable ψ ∧ ∃ C, ∀ y, |ψ y| ≤ C) :
    ((μ.prod ν).withDensity fun z ↦
        ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 + g z))).proportionalFittingStep μ ν =
      (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal
        (Real.exp ((-logIntegralExp g ν ψ) z.1 + sinkhornSweep g μ ν ψ z.2 + g z)) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [proportionalFittingStep_def, fitLaw_def]
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [proportionalFittingStep_def, fitLaw_def]
  obtain ⟨hφ', C', hC'⟩ := bounded_neg_logIntegralExp (ν := ν) hg hgab hψ
  obtain ⟨hψ, C, hC⟩ := hψ
  have hS : Measurable (sinkhornSweep g μ ν ψ) := by
    rw [sinkhornSweep_def]
    exact (measurable_logIntegralExp (hg.comp measurable_swap) hφ').neg
  have hrow := fitLaw_withDensity_exp (ρ := μ.prod ν) (m := μ) (f := Prod.fst)
    (h := fun z ↦ φ z.1 + ψ z.2 + g z) (u := fun x ↦ φ x + logIntegralExp g ν ψ x) measurable_fst
    (by fun_prop) (hφ.add (measurable_logIntegralExp hg hψ)) (by
      rw [← Measure.fst, fst_withDensity_prod (by fun_prop)]
      congr 1
      funext x
      rw [← lintegral_ofReal_exp_add_eq hν (integrable_exp_add_of_le (by fun_prop)
        (fun y ↦ (hgab (x, y)).2) hψ fun y ↦ le_of_abs_le (hC y))]
      exact lintegral_congr fun y ↦ by ring_nf)
  have hrow' : (fun z : X × Y ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 + g z +
      -(φ z.1 + logIntegralExp g ν ψ z.1)))) = fun z ↦
        ENNReal.ofReal (Real.exp ((-logIntegralExp g ν ψ) z.1 + ψ z.2 + g z)) :=
    funext fun z ↦ by rw [Pi.neg_apply]; ring_nf
  have hcol := fitLaw_withDensity_exp (ρ := μ.prod ν) (m := ν) (f := Prod.snd)
    (h := fun z ↦ (-logIntegralExp g ν ψ) z.1 + ψ z.2 + g z)
    (u := fun y ↦ ψ y - sinkhornSweep g μ ν ψ y) measurable_snd (by fun_prop) (hψ.sub hS) (by
      rw [← Measure.snd, snd_withDensity_prod (by fun_prop)]
      congr 1
      funext y
      rw [sinkhornSweep_def, Pi.neg_apply, sub_neg_eq_add, ← lintegral_ofReal_exp_add_eq hμ
        (integrable_exp_add_of_le (M := b) (C := C')
          ((hg.comp measurable_swap).comp measurable_prodMk_left) (fun x ↦ (hgab (x, y)).2) hφ'
          fun x ↦ le_of_abs_le (hC' x))]
      exact lintegral_congr fun x ↦ by simp only [Function.comp_apply, Prod.swap_prod_mk]; ring_nf)
  rw [proportionalFittingStep_def, hrow, hrow', hcol]
  exact congrArg _ (funext fun z ↦ by ring_nf)

/-- **The iterates of proportional fitting in terms of the Sinkhorn potentials.** Started at the
measure with density `exp g` against `μ.prod ν`, the `(n + 1)`-st iterate has density
`exp (φₙ(x) + ψₙ₊₁(y) + g(x, y))`, where `ψₙ` is the `n`-th iterate of the Sinkhorn sweep started at
`0` and `φₙ = -logIntegralExp g ν ψₙ`. -/
theorem proportionalFitting_succ_withDensity_exp [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hg : Measurable g) (hgab : ∀ z, g z ∈ Icc a b) (n : ℕ) :
    ((μ.prod ν).withDensity fun z ↦
        ENNReal.ofReal (Real.exp (g z))).proportionalFitting μ ν (n + 1) =
      (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (Real.exp
        ((-logIntegralExp g ν ((sinkhornSweep g μ ν)^[n] 0)) z.1 +
          (sinkhornSweep g μ ν)^[n + 1] 0 z.2 + g z)) := by
  have hbd := bounded_sinkhornSweep_iterate (μ := μ) (ν := ν) hg hgab
    (ψ := 0) ⟨measurable_const, 0, fun y ↦ by simp⟩
  induction n with
  | zero =>
    simpa using proportionalFittingStep_withDensity_exp_add (μ := μ) (ν := ν) hg hgab
      (φ := 0) measurable_const (hbd 0)
  | succ n ih =>
    rw [proportionalFitting_succ, ih, Function.iterate_succ_apply' _ (n + 1)]
    exact proportionalFittingStep_withDensity_exp_add hg hgab
      (bounded_neg_logIntegralExp hg hgab (hbd n)).1 (hbd (n + 1))

end Potentials

/-! ### Geometric convergence -/

section Rate

variable {a b : ℝ}

/-- **Geometric convergence of the potentials of proportional fitting.** Let the reference measure
`R` be comparable to the product of the marginals, `exp a • μ.prod ν ≤ R ≤ exp b • μ.prod ν`, and
let `π` be the coupling of `μ` and `ν` of least relative entropy against `R`. Then `π` has density
`exp (φ(x) + ψ(y))` against `R`, the `(n + 1)`-st iterate of proportional fitting has density
`exp (φₙ(x) + ψₙ(y))`, and with `t = tanh ((b - a) / 2) < 1`, uniformly in `x` and `y`,

* `|φₙ(x) - φ(x)| ≤ (b - a) * t ^ (2 * n)` and `|ψₙ(y) - ψ(y)| ≤ (b - a) * t ^ (2 * (n + 1))`;
* `|φₙ(x) + ψₙ(y) - (φ(x) + ψ(y))| ≤ (b - a) * t ^ (2 * n + 1)`.

Schrödinger potentials are determined only up to null sets and an additive constant exchanged
between them; `φ` and `ψ` are chosen so that no constant has to be subtracted along the iteration.
The coupling `π` exists as soon as `μ` and `ν` have the same finite mass, by
`TauCeti.schroedingerValue_ne_top_of_smul_prod_le` and
`TauCeti.exists_isCoupling_klDiv_eq_schroedingerValue`. -/
theorem IsCoupling.exists_potentials_proportionalFitting [IsFiniteMeasure μ]
    (hπ : IsCoupling π μ ν) (hab : a ≤ b) (ha : ENNReal.ofReal (Real.exp a) • μ.prod ν ≤ R)
    (hb : R ≤ ENNReal.ofReal (Real.exp b) • μ.prod ν)
    (hπR : klDiv π R = schroedingerValue R μ ν) :
    ∃ (φ : X → ℝ) (ψ : Y → ℝ) (φ' : ℕ → X → ℝ) (ψ' : ℕ → Y → ℝ), Measurable φ ∧ Measurable ψ ∧
      π = R.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))) ∧
      ∀ n, Measurable (φ' n) ∧ Measurable (ψ' n) ∧ R.proportionalFitting μ ν (n + 1) =
          R.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (φ' n z.1 + ψ' n z.2))) ∧
        (∀ x, |φ' n x - φ x| ≤ (b - a) * Real.tanh ((b - a) / 2) ^ (2 * n)) ∧
        (∀ y, |ψ' n y - ψ y| ≤ (b - a) * Real.tanh ((b - a) / 2) ^ (2 * (n + 1))) ∧
        ∀ x y, |φ' n x + ψ' n y - (φ x + ψ y)| ≤
          (b - a) * Real.tanh ((b - a) / 2) ^ (2 * n + 1) := by
  have := hπ.isFiniteMeasure
  have : IsFiniteMeasure ν := hπ.snd_eq ▸ inferInstance
  have hμν := hπ.measure_univ_eq
  obtain ⟨g, hg, hgab, hR⟩ := exists_eq_withDensity_exp_of_smul_le_of_le_smul hab ha hb
  obtain ⟨ψ, hψ, hfix, hψn, hφn, hn⟩ :=
    exists_sinkhornSweep_eq_self_and_abs_iterate_sub_le hμν hg hab hgab
  have hψC (y : Y) : |ψ y| ≤ b - a := by simpa using hψn 0 y
  obtain ⟨hφ, C, hC⟩ := bounded_neg_logIntegralExp (ν := ν) hg hgab ⟨hψ, _, hψC⟩
  have hbd := bounded_sinkhornSweep_iterate (μ := μ) (ν := ν) hg hgab
    (ψ := 0) ⟨measurable_const, 0, fun y ↦ by simp⟩
  -- Densities against `R` and against `μ.prod ν`.
  have hdens {φ : X → ℝ} {ψ : Y → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
      R.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))) =
        (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 + g z)) := by
    rw [hR, ← withDensity_ofReal_exp_add (by fun_prop) (by fun_prop)]
    simp only [add_comm (g _)]
  have hR' : IsFiniteMeasure R :=
    isFiniteMeasure_of_le ((Real.exp b).toNNReal • μ.prod ν) hb
  have hσ := isCoupling_withDensity_exp_of_sinkhornSweep_eq_self hμν hg
    (fun z ↦ abs_le_max_abs_abs (hgab z).1 (hgab z).2) hψ hψC hfix
  rw [← hdens hφ hψ] at hσ
  refine ⟨-logIntegralExp g ν ψ, ψ, fun n ↦ -logIntegralExp g ν ((sinkhornSweep g μ ν)^[n] 0),
    fun n ↦ (sinkhornSweep g μ ν)^[n + 1] 0, hφ, hψ, ?_, fun n ↦ ?_⟩
  · exact hπ.eq_of_klDiv_eq_schroedingerValue_of_eq_withDensity hπR hσ rfl hφ hψ
      (.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hC))
      (.of_bound hψ.aestronglyMeasurable (b - a) (ae_of_all _ hψC))
  · have hφ' := (bounded_neg_logIntegralExp (ν := ν) hg hgab (hbd n)).1
    refine ⟨hφ', (hbd (n + 1)).1, ?_, hφn n, hψn (n + 1), hn n⟩
    rw [hdens hφ' (hbd (n + 1)).1, hR, proportionalFitting_succ_withDensity_exp hg hgab]

/-- Under the comparison hypothesis every iterate has the mass of the marginals. -/
private theorem IsCoupling.proportionalFitting_succ_univ [IsFiniteMeasure μ]
    (hπ : IsCoupling π μ ν) (ha : ENNReal.ofReal (Real.exp a) • μ.prod ν ≤ R)
    (hb : R ≤ ENNReal.ofReal (Real.exp b) • μ.prod ν) (n : ℕ) :
    R.proportionalFitting μ ν (n + 1) univ = μ univ := by
  have := hπ.isFiniteMeasure
  have : IsFiniteMeasure ν := hπ.snd_eq ▸ inferInstance
  have : IsFiniteMeasure R := isFiniteMeasure_of_le ((Real.exp b).toNNReal • μ.prod ν) hb
  have hfin : schroedingerValue R μ ν ≠ ∞ :=
    schroedingerValue_ne_top_of_smul_prod_le hπ.measure_univ_eq (c := (Real.exp a).toNNReal)
      (by simp [Real.exp_pos]) ha
  rw [hπ.measure_univ_eq, ← Measure.snd_univ, proportionalFitting_succ,
    snd_proportionalFittingStep_proportionalFitting hfin]

private theorem mul_tanh_pow_nonneg (δ : ℝ) (n : ℕ) :
    0 ≤ δ * Real.tanh (δ / 2) ^ (2 * n + 1) := by
  have h : 0 ≤ δ * Real.tanh (δ / 2) := by
    rcases le_total 0 δ with hδ | hδ
    · exact mul_nonneg hδ (Real.tanh_nonneg_iff.2 (by linarith))
    · refine mul_nonneg_of_nonpos_of_nonpos hδ ?_
      rw [← neg_nonneg, ← Real.tanh_neg]
      exact Real.tanh_nonneg_iff.2 (by linarith)
  rw [pow_succ', pow_mul, ← mul_assoc]
  positivity

/-- **Geometric convergence of proportional fitting, as an order bound.** Let the reference measure
`R` be comparable to the product of the marginals, `exp a • μ.prod ν ≤ R ≤ exp b • μ.prod ν`, and
let `π` be the coupling of `μ` and `ν` of least relative entropy against `R`. Then the `(n + 1)`-st
iterate of proportional fitting lies between `exp (-εₙ) • π` and `exp εₙ • π`, where
`εₙ = (b - a) * tanh ((b - a) / 2) ^ (2 * n + 1)`. -/
theorem IsCoupling.smul_le_proportionalFitting_and_le_smul [IsFiniteMeasure μ]
    (hπ : IsCoupling π μ ν) (ha : ENNReal.ofReal (Real.exp a) • μ.prod ν ≤ R)
    (hb : R ≤ ENNReal.ofReal (Real.exp b) • μ.prod ν)
    (hπR : klDiv π R = schroedingerValue R μ ν) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-((b - a) * Real.tanh ((b - a) / 2) ^ (2 * n + 1)))) • π ≤
        R.proportionalFitting μ ν (n + 1) ∧
      R.proportionalFitting μ ν (n + 1) ≤
        ENNReal.ofReal (Real.exp ((b - a) * Real.tanh ((b - a) / 2) ^ (2 * n + 1))) • π := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨φ, ψ, φ', ψ', -, -, hπ', h⟩ := hπ.exists_potentials_proportionalFitting hab ha hb hπR
    obtain ⟨-, -, hP, -, -, hn⟩ := h n
    rw [hP]
    conv in (occs := *) π => all_goals rw [hπ']
    exact smul_le_and_le_smul_withDensity_exp (ae_of_all _ fun z ↦ abs_le.1 (hn z.1 z.2))
  · -- For `b < a` the product measure vanishes, and all measures are zero.
    have : IsFiniteMeasure ν := ⟨hπ.measure_univ_eq ▸ measure_lt_top μ univ⟩
    have hμ : μ univ = 0 := by
      by_contra hμ
      have h := (ha.trans hb) univ
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.mul_le_mul_iff_left
        (by rw [← univ_prod_univ, prod_prod, ← hπ.measure_univ_eq]; exact mul_ne_zero hμ hμ)
        (measure_ne_top _ _),
        ENNReal.ofReal_le_ofReal_iff (Real.exp_pos b).le, Real.exp_le_exp] at h
      exact hab.not_ge h
    have hP := hπ.proportionalFitting_succ_univ ha hb n
    rw [hμ, Measure.measure_univ_eq_zero] at hP
    rw [hπ.measure_univ_left, Measure.measure_univ_eq_zero] at hμ
    rw [hP, hμ]
    simp

/-- **Geometric convergence of proportional fitting in total variation.** Let the reference measure
`R` satisfy `exp a • μ.prod ν ≤ R ≤ exp b • μ.prod ν`, and let `π` be the coupling of `μ` and `ν` of
least relative entropy against `R`. Then the total variation distance between the `(n + 1)`-st
iterate of proportional fitting and `π` is at most `(b - a) * tanh ((b - a) / 2) ^ (2 * n + 1)`
times the common mass of the marginals. -/
theorem IsCoupling.tvDist_proportionalFitting_le (hπ : IsCoupling π μ ν)
    (ha : ENNReal.ofReal (Real.exp a) • μ.prod ν ≤ R)
    (hb : R ≤ ENNReal.ofReal (Real.exp b) • μ.prod ν)
    (hπR : klDiv π R = schroedingerValue R μ ν) (n : ℕ) :
    tvDist (R.proportionalFitting μ ν (n + 1)) π ≤
      (b - a) * Real.tanh ((b - a) / 2) ^ (2 * n + 1) * μ.real univ := by
  by_cases hμ : IsFiniteMeasure μ
  swap
  · -- For marginals of infinite mass both sides are `0`.
    have hπ' : ¬IsFiniteMeasure π := fun _ ↦ hμ (hπ.fst_eq ▸ inferInstance)
    simp [tvDist_of_not_isFiniteMeasure_right hπ', measureReal_def, not_isFiniteMeasure_iff.1 hμ]
  have := hπ.isFiniteMeasure
  have : IsFiniteMeasure ν := hπ.snd_eq ▸ inferInstance
  obtain ⟨h₁, h₂⟩ := hπ.smul_le_proportionalFitting_and_le_smul ha hb hπR n
  have hP : (R.proportionalFitting μ ν (n + 1)).real univ = μ.real univ :=
    congrArg ENNReal.toReal (hπ.proportionalFitting_succ_univ ha hb n)
  have hπ' : π.real univ = μ.real univ := (congrArg ENNReal.toReal hπ.measure_univ_left).symm
  have := tvDist_le_tanh_mul_of_smul_le_of_le_smul h₁ h₂
  rw [hP, hπ', ← two_mul] at this
  have htanh := Real.tanh_le_self (div_nonneg (mul_tanh_pow_nonneg (b - a) n) zero_le_two)
  nlinarith [measureReal_nonneg (μ := μ) (s := univ)]

/-- **Geometric convergence of proportional fitting in relative entropy.** Let the reference measure
`R` satisfy `exp a • μ.prod ν ≤ R ≤ exp b • μ.prod ν`, and let `π` be the coupling of `μ` and `ν` of
least relative entropy against `R`. Then the relative entropies of the `(n + 1)`-st iterate of
proportional fitting and of `π` with respect to each other have sum at most
`((b - a) * tanh ((b - a) / 2) ^ (2 * n + 1)) ^ 2` times the common mass of the marginals. -/
theorem IsCoupling.klDiv_proportionalFitting_add_klDiv_le [IsFiniteMeasure μ]
    (hπ : IsCoupling π μ ν) (ha : ENNReal.ofReal (Real.exp a) • μ.prod ν ≤ R)
    (hb : R ≤ ENNReal.ofReal (Real.exp b) • μ.prod ν)
    (hπR : klDiv π R = schroedingerValue R μ ν) (n : ℕ) :
    klDiv (R.proportionalFitting μ ν (n + 1)) π + klDiv π (R.proportionalFitting μ ν (n + 1)) ≤
      ENNReal.ofReal
        (((b - a) * Real.tanh ((b - a) / 2) ^ (2 * n + 1)) ^ 2 * μ.real univ) := by
  have := hπ.isFiniteMeasure
  obtain ⟨h₁, h₂⟩ := hπ.smul_le_proportionalFitting_and_le_smul ha hb hπR n
  refine (klDiv_add_klDiv_le_ofReal_mul_tvDist h₁ h₂).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [sq, mul_assoc _ _ (μ.real univ)]
  exact mul_le_mul_of_nonneg_left (hπ.tvDist_proportionalFitting_le ha hb hπR n)
    (mul_tanh_pow_nonneg (b - a) n)

private theorem tendsto_mul_tanh_pow (δ : ℝ) :
    Tendsto (fun n : ℕ ↦ δ * Real.tanh (δ / 2) ^ (2 * n + 1)) atTop (𝓝 0) := by
  simp_rw [pow_succ, pow_mul]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
    (Real.tanh_sq_lt_one (δ / 2))).mul_const (Real.tanh (δ / 2))).const_mul δ

/-- **Proportional fitting converges in total variation** to the coupling of least relative
entropy, for a reference measure comparable to the product of the marginals. -/
theorem IsCoupling.tendsto_tvDist_proportionalFitting (hπ : IsCoupling π μ ν)
    (ha : ENNReal.ofReal (Real.exp a) • μ.prod ν ≤ R)
    (hb : R ≤ ENNReal.ofReal (Real.exp b) • μ.prod ν)
    (hπR : klDiv π R = schroedingerValue R μ ν) :
    Tendsto (fun n ↦ tvDist (R.proportionalFitting μ ν n) π) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).1 <| squeeze_zero (fun _ ↦ tvDist_nonneg)
    (hπ.tvDist_proportionalFitting_le ha hb hπR) ?_
  simpa using (tendsto_mul_tanh_pow (b - a)).mul_const (μ.real univ)

/-- **Proportional fitting converges in relative entropy**, in both directions, to the coupling of
least relative entropy, for a reference measure comparable to the product of the marginals. -/
theorem IsCoupling.tendsto_klDiv_proportionalFitting_add_klDiv [IsFiniteMeasure μ]
    (hπ : IsCoupling π μ ν) (ha : ENNReal.ofReal (Real.exp a) • μ.prod ν ≤ R)
    (hb : R ≤ ENNReal.ofReal (Real.exp b) • μ.prod ν)
    (hπR : klDiv π R = schroedingerValue R μ ν) :
    Tendsto (fun n ↦ klDiv (R.proportionalFitting μ ν n) π + klDiv π (R.proportionalFitting μ ν n))
      atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).1 <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun _ ↦ zero_le) (hπ.klDiv_proportionalFitting_add_klDiv_le ha hb hπR)
  simpa using ENNReal.tendsto_ofReal
    (((tendsto_mul_tanh_pow (b - a)).pow 2).mul_const (μ.real univ))

/-- **The Sinkhorn iteration for entropic transport with a bounded cost.** Let `μ` and `ν` be
probability measures, `c ≤ B` a bounded cost and `ε > 0`, and let `π` be the optimal plan of the
regularised transport problem `TauCeti.entropicTransportCost c ε μ ν`. Then the `(n + 1)`-st iterate
of proportional fitting started at the Gibbs measure, proportional to `exp (-c / ε)` against
`μ.prod ν`, is at total variation distance at most
`B / ε * tanh (B / ε / 2) ^ (2 * n + 1)` from `π`. -/
theorem IsCoupling.tvDist_proportionalFitting_tilted_le [IsProbabilityMeasure μ]
    (hπ : IsCoupling π μ ν) {c : X × Y → ℝ≥0∞} (hc : AEMeasurable c (μ.prod ν)) {B : ℝ≥0}
    (hcB : ∀ᵐ z ∂μ.prod ν, c z ≤ B) {ε : ℝ≥0} (hε : ε ≠ 0)
    (hopt : ∫⁻ z, c z ∂π + ε * klDiv π (μ.prod ν) = entropicTransportCost c ε μ ν) (n : ℕ) :
    tvDist (((μ.prod ν).tilted fun z ↦ -((c z).toReal / ε)).proportionalFitting μ ν (n + 1)) π ≤
      B / ε * Real.tanh (B / ε / 2) ^ (2 * n + 1) := by
  have := hπ.isProbabilityMeasure
  have := hπ.isProbabilityMeasure_right
  obtain ⟨ha, hb⟩ := smul_le_and_le_smul_tilted (μ := μ.prod ν) (a := -(B / ε)) (b := 0)
    (hc.ennreal_toReal.div_const (ε : ℝ)).neg (hcB.mono fun z hz ↦
      ⟨neg_le_neg (div_le_div_of_nonneg_right (ENNReal.toReal_le_coe_of_le_coe hz) ε.coe_nonneg),
        neg_nonpos.2 (by positivity)⟩)
  have := hπ.tvDist_proportionalFitting_le ha hb
    ((lintegral_add_mul_klDiv_eq_entropicTransportCost_iff hπ hc
      (hcB.mono fun z hz ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top hz) hε).1 hopt) n
  rwa [sub_sub_sub_cancel_right, zero_sub, neg_neg, probReal_univ, mul_one] at this

end Rate

end TauCeti
