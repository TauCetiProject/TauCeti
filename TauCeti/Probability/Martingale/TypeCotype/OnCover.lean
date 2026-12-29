/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.OnCover.SimpleApproximation

/-!
# Martingale type and cotype on general filtrations

The predicates `TauCeti.MartingaleTypeBound` and `TauCeti.MartingaleCotypeBound` test only
martingales on finite probability spaces. This file shows that the same constants work for every
martingale on a cover (`TauCeti.MartingaleOnCover`) indexed by `ℕ`, up to every finite horizon, on
any measure space whose initial filtration level is σ-finite, for inner and outer exponents at least
`1`. The measure may be infinite and the levels need not be integrable. Conversely, a bound for all
such martingales restricts to the finite tests, so the best constants of the two formulations agree.

The proof has three steps.

* A martingale for a finite nonzero measure whose levels up to time `n` take finitely many values
  factors, up to time `n`, through a measurable map onto `Fin N`. The values of the levels up to
  time `n` determine the point of `Fin N`, the pushed-forward filtration makes the factored
  process a martingale (`MeasureTheory.Martingale.map`), and normalizing the image measure gives
  a finite probability space on which the test applies
  (`MeasureTheory.Martingale.exists_fin_probability_factor_of_finite_range`). The `Lʳ` norms
  change by the same constant factor on both sides.
* A martingale on a cover with `Lʳ` levels is approximated within `δ` in `Lʳ` up to time `n` by a
  finitely-valued martingale for the measure restricted to a set of finite measure
  (`TauCeti.MartingaleOnCover.exists_simple_martingale_eLpNorm_sub_lt`). By Minkowski's inequality
  for the jump norm (`TauCeti.jumpNorm_add_le`), the jump norms of the two processes differ by at
  most `(2n + 1) δ` in `Lʳ`. Letting `δ → 0` gives the bound.
* No level has to be assumed in `Lʳ`. If the right-hand side of a type or cotype bound is infinite,
  the bound is trivial, as the constant of a nontrivial space is at least `1`. If it is finite, all
  levels up to the horizon lie in `Lʳ`: for type because the jump norm dominates the initial value
  and every difference, for cotype because conditioning contracts the `Lʳ` norm.

## Main results

* `TauCeti.MartingaleTypeBound.eLpNorm_le_of_martingaleOnCover`,
  `TauCeti.MartingaleCotypeBound.eLpNorm_jumpNorm_le_of_martingaleOnCover`: a type or cotype
  bound tested on finite probability spaces holds with the same constant for martingales on a
  cover.
* `TauCeti.MartingaleCotypeBound.eLpNorm_jumpMax_le_of_martingaleOnCover`: a cotype bound also
  bounds the maximal jump of these martingales with the same constant, so cotype `q` implies
  cotype `∞`.
* `TauCeti.martingaleTypeBound_iff_forall_martingaleOnCover`,
  `TauCeti.martingaleCotypeBound_iff_forall_martingaleOnCover`: the finite tests and the general
  martingales on a cover have the same admissible constants.
* `TauCeti.martingaleTypeBound_iff_fin`, `TauCeti.martingaleCotypeBound_iff_fin`: it suffices to
  test on the finite probability spaces `Fin N` with their discrete σ-algebra.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.5, pp. 238–244, and Section 3.6, pp. 244–249.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

universe u

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

section FiniteRange

variable {G : Filtration ℕ m} {g : ℕ → Ω → X}

/-- A finitely-valued martingale `g` for a finite nonzero measure is, up to time `n`, a martingale
`f` on a finite probability space whose terminal value and jump norm have the `Lᵖ` norms of those
of `g` times a common nonzero finite factor. So `f` satisfies each of the two inequalities of a type
or cotype bound if and only if `g` does. -/
private theorem exists_fin_test [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hg : Martingale g G μ) {n : ℕ}
    (hfin : ∀ j ≤ n, (range (g j)).Finite) (s : ℝ) (p : ℝ≥0∞) :
    ∃ (N : ℕ) (ν : Measure (Fin N)) (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N)))
      (f : ℕ → Fin N → X), IsProbabilityMeasure ν ∧ Martingale f F ν ∧ ∀ C : ℝ≥0∞,
        (eLpNorm (f n) p ν ≤ C * eLpNorm (jumpNorm f n s) p ν ↔
          eLpNorm (g n) p μ ≤ C * eLpNorm (jumpNorm g n s) p μ) ∧
        (eLpNorm (jumpNorm f n s) p ν ≤ C * eLpNorm (f n) p ν ↔
          eLpNorm (jumpNorm g n s) p μ ≤ C * eLpNorm (g n) p μ) := by
  obtain ⟨N, π, ν, F, f, hν, hf, hfg, k, hk0, hk, hX, hE⟩ :=
    hg.exists_fin_probability_factor_of_finite_range hμ hfin p
  have hJ : jumpNorm f n s ∘ π = jumpNorm g n s := by
    rw [← jumpNorm_comp]
    exact funext fun ω ↦ jumpNorm_congr (fun j hj ↦ congrFun (hfg j hj) ω) s
  refine ⟨N, ν, F, f, hν, hf, fun C ↦ ?_⟩
  simp only [hX, hE, hJ, hfg n le_rfl, mul_left_comm C k, ENNReal.mul_le_mul_iff_right hk0 hk,
    and_self]

/-- A martingale type bound holds for every finitely-valued martingale on a finite measure
space. -/
private theorem MartingaleTypeBound.eLpNorm_le_of_finite_range {t r : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound X t r C) [IsFiniteMeasure μ] (hg : Martingale g G μ) {n : ℕ}
    (hfin : ∀ j ≤ n, (range (g j)).Finite) :
    eLpNorm (g n) (.ofReal r) μ ≤ C * eLpNorm (jumpNorm g n t) (.ofReal r) μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  obtain ⟨N, ν, F, f, hν, hf, hfg⟩ := exists_fin_test hμ hg hfin t (.ofReal r)
  exact ((hfg C).1).1 (h.eLpNorm_le hf n)

/-- A martingale cotype bound holds for every finitely-valued martingale on a finite measure
space. -/
private theorem MartingaleCotypeBound.eLpNorm_jumpNorm_le_of_finite_range {q r : ℝ} {C : ℝ≥0}
    (h : MartingaleCotypeBound X q r C) [IsFiniteMeasure μ] (hg : Martingale g G μ) {n : ℕ}
    (hfin : ∀ j ≤ n, (range (g j)).Finite) :
    eLpNorm (jumpNorm g n q) (.ofReal r) μ ≤ C * eLpNorm (g n) (.ofReal r) μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  obtain ⟨N, ν, F, f, hν, hf, hfg⟩ := exists_fin_test hμ hg hfin q (.ofReal r)
  exact ((hfg C).2).1 (h.eLpNorm_jumpNorm_le hf n)

end FiniteRange

/-- A martingale type bound only needs to be tested on the finite probability spaces `Fin N` with
their discrete σ-algebra. -/
theorem martingaleTypeBound_iff_fin {t r : ℝ} {C : ℝ≥0} : MartingaleTypeBound X t r C ↔
    ∀ (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
      (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (f : ℕ → Fin N → X),
      Martingale f F ν → ∀ n : ℕ,
        eLpNorm (f n) (.ofReal r) ν ≤ C * eLpNorm (jumpNorm f n t) (.ofReal r) ν := by
  refine ⟨fun h N ν _ F f hf n ↦ h.eLpNorm_le hf n,
    fun h ↦ martingaleTypeBound_iff.2 fun S _ a ν _ F g hg n ↦ ?_⟩
  obtain ⟨N, ν', F', f, hν', hf, hfg⟩ := exists_fin_test (IsProbabilityMeasure.ne_zero ν) hg
    (fun j _ ↦ Set.finite_range (g j)) t (.ofReal r)
  exact ((hfg C).1).1 (h N ν' F' f hf n)

/-- A martingale cotype bound only needs to be tested on the finite probability spaces `Fin N`
with their discrete σ-algebra. -/
theorem martingaleCotypeBound_iff_fin {q r : ℝ} {C : ℝ≥0} : MartingaleCotypeBound X q r C ↔
    ∀ (N : ℕ) (ν : Measure (Fin N)) [IsProbabilityMeasure ν]
      (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (f : ℕ → Fin N → X),
      Martingale f F ν → ∀ n : ℕ,
        eLpNorm (jumpNorm f n q) (.ofReal r) ν ≤ C * eLpNorm (f n) (.ofReal r) ν := by
  refine ⟨fun h N ν _ F f hf n ↦ h.eLpNorm_jumpNorm_le hf n,
    fun h ↦ martingaleCotypeBound_iff.2 fun S _ a ν _ F g hg n ↦ ?_⟩
  obtain ⟨N, ν', F', f, hν', hf, hfg⟩ := exists_fin_test (IsProbabilityMeasure.ne_zero ν) hg
    (fun j _ ↦ Set.finite_range (g j)) q (.ofReal r)
  exact ((hfg C).2).1 (h N ν' F' f hf n)

variable {ℱ : Filtration ℕ m} [SigmaFinite (μ.trim (ℱ.le 0))] {f : ℕ → Ω → X} {n : ℕ} {r : ℝ}
  {C : ℝ≥0}

/-- A martingale on a cover with `Lʳ` levels, `r ≥ 1`, is approximated within `δ` in `Lʳ` up to
time `n` by a finitely-valued martingale `g` for `μ` restricted to a set `A` of finite measure.
Since `g` vanishes off `A`, its terminal value and its jump norm with exponent `s > 0` have the
same `Lʳ` norms for `μ.restrict A` as for `μ`. -/
private theorem MartingaleOnCover.exists_finite_range_approx (hf : MartingaleOnCover f ℱ μ)
    (hr : 1 ≤ r) (hL : ∀ j ≤ n, MemLp (f j) (.ofReal r) μ) {δ : ℝ≥0∞} (hδ : δ ≠ 0) {s : ℝ}
    (hs : 0 < s) :
    ∃ (A : Set Ω) (G : Filtration ℕ m) (g : ℕ → Ω → X), IsFiniteMeasure (μ.restrict A) ∧
      Martingale g G (μ.restrict A) ∧ (∀ j, (range (g j)).Finite) ∧
      (∀ j, AEStronglyMeasurable (g j) μ) ∧ (∀ j ≤ n, eLpNorm (f j - g j) (.ofReal r) μ < δ) ∧
      eLpNorm (g n) (.ofReal r) (μ.restrict A) = eLpNorm (g n) (.ofReal r) μ ∧
      eLpNorm (jumpNorm g n s) (.ofReal r) (μ.restrict A) =
        eLpNorm (jumpNorm g n s) (.ofReal r) μ := by
  have hp : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  obtain ⟨A, G, g, -, hμA, hg, -, -, -, hgfin, hfg, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt hp ENNReal.ofReal_ne_top hL hδ
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) μ :=
    ((hg.stronglyAdapted j).mono (G.le j)).aestronglyMeasurable
  -- Off `A`, the approximant and hence its jump norm vanish.
  have hg0 {ω : Ω} (hω : ω ∉ A) : jumpNorm g n s ω = 0 := by
    rw [jumpNorm_congr (g := fun _ _ ↦ (0 : X)) (fun j _ ↦ (hgfin j).2 ω hω) s,
      jumpNorm_const _ _ hs, eNorm_zero]
  refine ⟨A, G, g, isFiniteMeasure_restrict.2 hμA.ne, hg, fun j ↦ (hgfin j).1, hgm, hfg,
    eLpNorm_restrict_eq_of_support_subset (hgm n) fun ω hω ↦ ?_,
    eLpNorm_restrict_eq_of_support_subset
      (aemeasurable_jumpNorm (fun j _ ↦ hgm j) s).aestronglyMeasurable fun ω hω ↦ ?_⟩
  · exact not_not.1 fun hωA ↦ hω ((hgfin n).2 ω hωA)
  · exact not_not.1 fun hωA ↦ hω (hg0 hωA)

/-- A martingale type bound holds for every martingale on a cover whose levels up to time `n` lie
in `Lʳ`. -/
private theorem MartingaleTypeBound.eLpNorm_le_of_forall_memLp {t : ℝ}
    (h : MartingaleTypeBound X t r C) (ht : 1 ≤ t) (hr : 1 ≤ r) (hf : MartingaleOnCover f ℱ μ)
    (hL : ∀ j ≤ n, MemLp (f j) (.ofReal r) μ) :
    eLpNorm (f n) (.ofReal r) μ ≤ C * eLpNorm (jumpNorm f n t) (.ofReal r) μ := by
  have hp : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- Approximate within `δ`, where `(C (2n + 1) + 1) δ < ε`.
  have hK : (C : ℝ≥0∞) * (2 * n + 1) + 1 ≠ ∞ := by finiteness
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hK (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨A, G, g, _, hg, hgfin, hgm, hfg, hgn, hJA⟩ :=
    hf.exists_finite_range_approx hr hL (ENNReal.coe_ne_zero.2 hδ.ne') (one_pos.trans_le ht)
  have hJ : eLpNorm (jumpNorm g n t) (.ofReal r) μ ≤
      eLpNorm (jumpNorm f n t) (.ofReal r) μ + (2 * n + 1) * δ :=
    eLpNorm_jumpNorm_le_add ht hp (fun j _ ↦ hgm j)
      (fun j hj ↦ (hL j hj).aestronglyMeasurable) (fun j hj ↦ by
        rw [eLpNorm_sub_comm]
        exact (hfg j hj).le)
  calc eLpNorm (f n) (.ofReal r) μ
      ≤ eLpNorm (g n) (.ofReal r) μ + eLpNorm (f n - g n) (.ofReal r) μ := by
        simpa using eLpNorm_add_le (f := g n) (g := f n - g n) hp
    _ ≤ C * eLpNorm (jumpNorm g n t) (.ofReal r) μ + δ := by
        rw [← hgn, ← hJA]
        exact add_le_add (h.eLpNorm_le_of_finite_range hg fun j _ ↦ hgfin j) (hfg n le_rfl).le
    -- `gcongr` closes the remaining jump-norm comparison with `hJ`.
    _ ≤ C * (eLpNorm (jumpNorm f n t) (.ofReal r) μ + (2 * n + 1) * δ) + δ := by gcongr
    _ = C * eLpNorm (jumpNorm f n t) (.ofReal r) μ + (C * (2 * n + 1) + 1) * δ := by ring
    _ ≤ C * eLpNorm (jumpNorm f n t) (.ofReal r) μ + ε := by
        gcongr
        rw [mul_comm]
        exact hδε.le

/-- A martingale cotype bound holds for every martingale on a cover whose levels up to time `n` lie
in `Lʳ`. -/
private theorem MartingaleCotypeBound.eLpNorm_jumpNorm_le_of_forall_memLp {q : ℝ}
    (h : MartingaleCotypeBound X q r C) (hq : 1 ≤ q) (hr : 1 ≤ r) (hf : MartingaleOnCover f ℱ μ)
    (hL : ∀ j ≤ n, MemLp (f j) (.ofReal r) μ) :
    eLpNorm (jumpNorm f n q) (.ofReal r) μ ≤ C * eLpNorm (f n) (.ofReal r) μ := by
  have hp : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- Approximate within `δ`, where `(C + 2n + 1) δ < ε`.
  have hK : (C : ℝ≥0∞) + (2 * n + 1) ≠ ∞ := by finiteness
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hK (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨A, G, g, _, hg, hgfin, hgm, hfg, hgn, hJA⟩ :=
    hf.exists_finite_range_approx hr hL (ENNReal.coe_ne_zero.2 hδ.ne') (one_pos.trans_le hq)
  have hJ := eLpNorm_jumpNorm_le_add hq hp (fun j hj ↦ (hL j hj).aestronglyMeasurable)
    (fun j _ ↦ hgm j) fun j hj ↦ (hfg j hj).le
  calc eLpNorm (jumpNorm f n q) (.ofReal r) μ
      ≤ eLpNorm (jumpNorm g n q) (.ofReal r) μ + (2 * n + 1) * δ := hJ
    _ ≤ C * eLpNorm (g n) (.ofReal r) μ + (2 * n + 1) * δ := by
        rw [← hgn, ← hJA]
        gcongr
        exact h.eLpNorm_jumpNorm_le_of_finite_range hg fun j _ ↦ hgfin j
    _ ≤ C * (eLpNorm (f n) (.ofReal r) μ + δ) + (2 * n + 1) * δ := by
        gcongr
        calc eLpNorm (g n) (.ofReal r) μ
            ≤ eLpNorm (f n) (.ofReal r) μ + eLpNorm (g n - f n) (.ofReal r) μ := by
              simpa using eLpNorm_add_le (f := f n) (g := g n - f n) hp
          _ ≤ eLpNorm (f n) (.ofReal r) μ + δ := by
              rw [eLpNorm_sub_comm]
              exact add_le_add le_rfl (hfg n le_rfl).le
    _ = C * eLpNorm (f n) (.ofReal r) μ + (C + (2 * n + 1)) * δ := by ring
    _ ≤ C * eLpNorm (f n) (.ofReal r) μ + ε := by
        gcongr
        rw [mul_comm]
        exact hδε.le

/-- With a nonzero constant, a bound by an `Lᵖ` norm only has to be shown when that norm is
finite. -/
private theorem le_mul_eLpNorm_of_memLp_imp {E : Type*} [TopologicalSpace E] [ENorm E] {g : Ω → E}
    {a : ℝ≥0∞} {p : ℝ≥0∞} (hp : p ≠ 0) (hC : C ≠ 0)
    (h : MemLp g p μ → a ≤ C * eLpNorm g p μ) : a ≤ C * eLpNorm g p μ := by
  by_cases hg : eLpNorm g p μ = ∞
  · simp [hg, hC]
  · exact h ((memLp_iff_eLpNorm_of_ne_zero hp).2 (lt_top_iff_ne_top.2 hg))

/-- **Martingale type on general filtrations.** A martingale type bound with inner exponent
`t ≥ 1`, outer exponent `r ≥ 1` and constant `C`, tested on finite probability spaces, holds for
every martingale on a cover, on a filtration whose initial level is σ-finite. The levels need not
lie in `Lʳ`: if the terminal value does not, the jump norm has infinite `Lʳ` norm. -/
theorem MartingaleTypeBound.eLpNorm_le_of_martingaleOnCover {t : ℝ}
    (h : MartingaleTypeBound X t r C) (ht : 1 ≤ t) (hr : 1 ≤ r) (hf : MartingaleOnCover f ℱ μ) :
    eLpNorm (f n) (.ofReal r) μ ≤ C * eLpNorm (jumpNorm f n t) (.ofReal r) μ := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  rcases subsingleton_or_nontrivial X with hX | hX
  · simp [Subsingleton.elim (f n) 0]
  refine le_mul_eLpNorm_of_memLp_imp (ENNReal.ofReal_pos.2 hr₀).ne'
    (zero_lt_one.trans_le (h.one_le ht₀ hr₀)).ne' fun hJ ↦ ?_
  exact h.eLpNorm_le_of_forall_memLp ht hr hf fun j hj ↦ hJ.of_jumpNorm ht₀
    (fun k _ ↦ ((hf.stronglyAdapted k).mono (ℱ.le k)).aestronglyMeasurable) hj

/-- **Martingale cotype on general filtrations.** A martingale cotype bound with inner exponent
`q ≥ 1`, outer exponent `r ≥ 1` and constant `C`, tested on finite probability spaces, holds for
every martingale on a cover, on a filtration whose initial level is σ-finite. The terminal value
need not lie in `Lʳ`. -/
theorem MartingaleCotypeBound.eLpNorm_jumpNorm_le_of_martingaleOnCover {q : ℝ}
    (h : MartingaleCotypeBound X q r C) (hq : 1 ≤ q) (hr : 1 ≤ r) (hf : MartingaleOnCover f ℱ μ) :
    eLpNorm (jumpNorm f n q) (.ofReal r) μ ≤ C * eLpNorm (f n) (.ofReal r) μ := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  rcases subsingleton_or_nontrivial X with hX | hX
  · exact h.eLpNorm_jumpNorm_le_of_forall_memLp hq hr hf fun j _ ↦ by
      rw [Subsingleton.elim (f j) 0]
      exact .zero
  refine le_mul_eLpNorm_of_memLp_imp (ENNReal.ofReal_pos.2 hr₀).ne'
    (zero_lt_one.trans_le (h.one_le hq₀ hr₀)).ne' fun hfn ↦ ?_
  refine h.eLpNorm_jumpNorm_le_of_forall_memLp hq hr hf fun j hj ↦ ?_
  have : SigmaFinite (μ.trim (ℱ.le j)) := sigmaFiniteTrim_mono (ℱ.le j) (ℱ.mono (Nat.zero_le j))
  exact hf.memLp_of_le hj (ENNReal.one_le_ofReal.2 hr) hfn

/-- **Cotype `q` implies cotype `∞` on general filtrations.** A martingale cotype bound with inner
exponent `q ≥ 1`, outer exponent `r ≥ 1` and constant `C`, tested on finite probability spaces,
bounds with the same constant the maximal jump of every martingale on a cover, on a filtration
whose initial level is σ-finite. -/
theorem MartingaleCotypeBound.eLpNorm_jumpMax_le_of_martingaleOnCover {q : ℝ}
    (h : MartingaleCotypeBound X q r C) (hq : 1 ≤ q) (hr : 1 ≤ r) (hf : MartingaleOnCover f ℱ μ) :
    eLpNorm (jumpMax f n) (.ofReal r) μ ≤ C * eLpNorm (f n) (.ofReal r) μ :=
  (eLpNorm_jumpMax_le_eLpNorm_jumpNorm
    (fun k _ ↦ ((hf.stronglyAdapted k).mono (ℱ.le k)).aestronglyMeasurable)
    (zero_lt_one.trans_le hq) _).trans (h.eLpNorm_jumpNorm_le_of_martingaleOnCover hq hr hf)

/-- A martingale on a finite measure space, lifted to any universe, is a martingale on a cover, and
the lift preserves the `Lʳ` norms of each level and of each jump norm. This lets a bound for
martingales on a cover restrict to the finite tests. -/
private theorem exists_martingaleOnCover_ulift {S : Type} [a : MeasurableSpace S]
    {ν : Measure S} [IsFiniteMeasure ν] {F : Filtration ℕ a} {f : ℕ → S → X}
    (hf : Martingale f F ν) (r : ℝ) :
    ∃ F' : Filtration ℕ (inferInstance : MeasurableSpace (ULift.{u} S)),
      MartingaleOnCover (fun j ↦ f j ∘ ULift.down.{u}) F' (ν.map ULift.up.{u}) ∧
      (∀ j, eLpNorm (f j ∘ ULift.down.{u}) (.ofReal r) (ν.map ULift.up.{u}) =
        eLpNorm (f j) (.ofReal r) ν) ∧
      ∀ n s, eLpNorm (jumpNorm (fun j ↦ f j ∘ ULift.down.{u}) n s) (.ofReal r)
        (ν.map ULift.up.{u}) = eLpNorm (jumpNorm f n s) (.ofReal r) ν := by
  -- Transport the filtration and the martingale along `ULift.up`.
  let F' : Filtration ℕ (inferInstance : MeasurableSpace (ULift.{u} S)) :=
    ⟨fun j ↦ (F j).map ULift.up, fun _ _ h ↦ MeasurableSpace.map_mono (F.mono h),
      fun j ↦ MeasurableSpace.map_mono (F.le j)⟩
  have hdu : (ULift.down.{u} ∘ ULift.up.{u} : S → S) = id := funext fun _ ↦ ULift.down_up _
  -- `ULift.down` is measurable from the pushed-forward level, since `down ∘ up = id`.
  have hdown (j : ℕ) : Measurable[(F j).map ULift.up.{u}, F j] ULift.down.{u} := fun s hs ↦ by
    rwa [MeasurableSpace.map_def, ← Set.preimage_comp, hdu, Set.preimage_id]
  have hf' : Martingale (fun j ↦ f j ∘ ULift.down.{u}) F' (ν.map ULift.up.{u}) :=
    hf.map measurable_up (fun _ ↦ MeasurableSpace.comap_map_le)
      (fun j ↦ (hf.stronglyAdapted j).comp_measurable (hdown j)) fun j ↦ .of_eq <| by
        rw [Function.comp_assoc, hdu, Function.comp_id]
  have hfm (j : ℕ) : AEStronglyMeasurable (f j ∘ ULift.down.{u}) (ν.map ULift.up.{u}) :=
    ((hf'.stronglyAdapted j).mono (F'.le j)).aestronglyMeasurable
  refine ⟨F', hf'.martingaleOnCover, fun j ↦ ?_, fun n s ↦ ?_⟩
  · rw [eLpNorm_map_measure (hfm j) measurable_up.aemeasurable, Function.comp_assoc, hdu,
      Function.comp_id]
  · rw [eLpNorm_map_measure (aemeasurable_jumpNorm (fun j _ ↦ hfm j) s).aestronglyMeasurable
      measurable_up.aemeasurable, jumpNorm_comp, Function.comp_assoc, hdu, Function.comp_id]

/-- The admissible constants of a martingale type bound with inner exponent `t ≥ 1` and outer
exponent `r ≥ 1` are the same on finite probability spaces as for all martingales on a cover, on
filtrations whose initial level is σ-finite. -/
theorem martingaleTypeBound_iff_forall_martingaleOnCover {t : ℝ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    MartingaleTypeBound X t r C ↔
      ∀ (S : Type u) [m : MeasurableSpace S] (μ : Measure S) (ℱ : Filtration ℕ m)
        [SigmaFinite (μ.trim (ℱ.le 0))] (f : ℕ → S → X), MartingaleOnCover f ℱ μ → ∀ n : ℕ,
        eLpNorm (f n) (.ofReal r) μ ≤ C * eLpNorm (jumpNorm f n t) (.ofReal r) μ := by
  refine ⟨fun h S _ μ ℱ _ f hf n ↦ h.eLpNorm_le_of_martingaleOnCover ht hr hf,
    fun H ↦ martingaleTypeBound_iff.2 fun S _ _ ν _ F f hf n ↦ ?_⟩
  obtain ⟨F', hf', hX, hJ⟩ := exists_martingaleOnCover_ulift.{u} hf r
  simpa only [hX, hJ] using H _ _ F' _ hf' n

/-- The admissible constants of a martingale cotype bound with inner exponent `q ≥ 1` and outer
exponent `r ≥ 1` are the same on finite probability spaces as for all martingales on a cover, on
filtrations whose initial level is σ-finite. -/
theorem martingaleCotypeBound_iff_forall_martingaleOnCover {q : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    MartingaleCotypeBound X q r C ↔
      ∀ (S : Type u) [m : MeasurableSpace S] (μ : Measure S) (ℱ : Filtration ℕ m)
        [SigmaFinite (μ.trim (ℱ.le 0))] (f : ℕ → S → X), MartingaleOnCover f ℱ μ → ∀ n : ℕ,
        eLpNorm (jumpNorm f n q) (.ofReal r) μ ≤ C * eLpNorm (f n) (.ofReal r) μ := by
  refine ⟨fun h S _ μ ℱ _ f hf n ↦ h.eLpNorm_jumpNorm_le_of_martingaleOnCover hq hr hf,
    fun H ↦ martingaleCotypeBound_iff.2 fun S _ _ ν _ F f hf n ↦ ?_⟩
  obtain ⟨F', hf', hX, hJ⟩ := exists_martingaleOnCover_ulift.{u} hf r
  simpa only [hX, hJ] using H _ _ F' _ hf' n

end TauCeti
