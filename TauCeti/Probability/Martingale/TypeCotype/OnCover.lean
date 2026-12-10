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
martingale on a cover (`TauCeti.MartingaleOnCover`) indexed by `ℕ` whose levels up to the
horizon lie in `Lʳ`, on any measure space whose initial filtration level is σ-finite, for inner
and outer exponents at least `1`. The measure may be infinite and the terminal value need not be
integrable. Conversely, a bound for all such martingales restricts to the finite tests, so the
best constants of the two formulations agree.

The proof has two steps.

* A martingale for a finite nonzero measure whose levels up to time `n` take finitely many values
  factors, up to time `n`, through a measurable map onto `Fin N`. The values of the levels up to
  time `n` determine the point of `Fin N`, the pushed-forward filtration makes the factored
  process a martingale (`MeasureTheory.Martingale.map`), and normalizing the image measure gives
  a finite probability space on which the test applies. The `Lʳ` norms change by the same
  constant factor on both sides.
* A martingale on a cover with `Lʳ` levels is approximated within `δ` in `Lʳ` up to time `n` by a
  finitely-valued martingale for the measure restricted to a set of finite measure
  (`TauCeti.MartingaleOnCover.exists_simple_martingale_eLpNorm_sub_lt`). By Minkowski's inequality
  for the jump norm (`TauCeti.jumpNorm_add_le`), the jump norms of the two processes differ by at
  most `(2n + 1) δ` in `Lʳ`. Letting `δ → 0` gives the bound.

## Main results

* `TauCeti.MartingaleTypeBound.eLpNorm_le_of_martingaleOnCover`,
  `TauCeti.MartingaleCotypeBound.eLpNorm_jumpNorm_le_of_martingaleOnCover`: a type or cotype
  bound tested on finite probability spaces holds with the same constant for martingales on a
  cover with `Lʳ` levels.
* `TauCeti.martingaleTypeBound_iff_forall_martingaleOnCover`,
  `TauCeti.martingaleCotypeBound_iff_forall_martingaleOnCover`: the finite tests and the general
  martingales on a cover have the same admissible constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.5, pp. 238–244, and Section 3.6, pp. 244–249.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace TauCeti

universe u

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

section FiniteRange

variable {G : Filtration ℕ m} {g : ℕ → Ω → X}

/-- A martingale for a finite measure whose levels up to time `n` take finitely many values is,
up to time `n`, a martingale on some `Fin N`, for the image measure under a measurable map `π`,
composed with `π`. -/
private theorem exists_fin_martingale_map [IsFiniteMeasure μ] (hg : Martingale g G μ) {n : ℕ}
    (hfin : ∀ j ≤ n, (range (g j)).Finite) :
    ∃ (N : ℕ) (π : Ω → Fin N) (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N)))
      (f : ℕ → Fin N → X), Measurable π ∧ Martingale f F (μ.map π) ∧ ∀ j ≤ n, f j ∘ π = g j := by
  classical
  -- The point of `Fin N` records the values of the levels up to time `n`.
  let v : Ω → (Fin (n + 1) → X) := fun ω k ↦ g k ω
  have hv : (range v).Finite :=
    (Set.Finite.pi fun k : Fin (n + 1) ↦ hfin k (Nat.lt_succ_iff.1 k.isLt)).subset <| by
      rintro _ ⟨ω, rfl⟩
      exact Set.mem_univ_pi.2 fun k ↦ ⟨ω, rfl⟩
  have := hv.to_subtype
  have e := Finite.equivFin (range v)
  let π : Ω → Fin (Nat.card (range v)) := fun ω ↦ e ⟨v ω, ω, rfl⟩
  let f : ℕ → Fin (Nat.card (range v)) → X := fun j i ↦
    (e.symm i).val ⟨min j n, Nat.lt_succ_of_le (min_le_right j n)⟩
  have hfπ (j : ℕ) : f j ∘ π = g (min j n) := by
    funext ω
    simp only [Function.comp_apply, f, π, Equiv.symm_apply_apply]
    -- The coordinate `min j n` of `v ω` is `g (min j n) ω` by definition of `v`.
    rfl
  have hgm (k : ℕ) (x : X) : MeasurableSet[G k] {ω | g k ω = x} :=
    (hg.stronglyAdapted k).measurableSet_eq_fun stronglyMeasurable_const
  have hπ : Measurable π := measurable_to_countable' fun i ↦ by
    have : π ⁻¹' {i} = ⋂ k : Fin (n + 1), {ω | g k ω = (e.symm i).val k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, π]
      rw [← Equiv.eq_symm_apply, Subtype.ext_iff, funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun k ↦ G.le k _ (hgm k _)
  -- Freeze the martingale at time `n` and push its filtration forward along `π`.
  have hmin : Monotone fun j : ℕ ↦ min j n := fun _ _ h ↦ min_le_min_right n h
  let F : Filtration ℕ (inferInstance : MeasurableSpace (Fin (Nat.card (range v)))) :=
    ⟨fun j ↦ (G (min j n)).map π, fun _ _ h ↦ MeasurableSpace.map_mono (G.mono (hmin h)),
      fun _ ↦ le_top⟩
  -- Each level is a simple function for the pushed-forward σ-algebra: its fibres pull back to
  -- fibres of `g (min j n)`. The coercion of `SimpleFunc.mk (f j) _ _` is `f j` by definition
  -- (`SimpleFunc.coe_mk`).
  have hfF : StronglyAdapted F f := fun j ↦
    (@SimpleFunc.mk _ (F j) _ (f j) (fun x ↦ MeasurableSpace.map_def.2 <| by
      rw [← Set.preimage_comp, hfπ]
      exact hgm _ x) (Set.toFinite _)).stronglyMeasurable
  refine ⟨_, π, F, f, hπ, ?_, fun j hj ↦ by rw [hfπ, min_eq_left hj]⟩
  exact (hg.comp hmin).map hπ (fun j ↦ by
      simpa only [Filtration.comp_apply] using
        MeasurableSpace.comap_map_le (m := G (min j n)) (f := π)) hfF fun j ↦ .of_eq (hfπ j)

/-- A martingale for a finite nonzero measure whose levels up to time `n` take finitely many
values is, up to time `n`, a martingale on a finite probability space composed with a measurable
map `π`. The `Lᵖ` norms of functions on the finite space are those of their compositions with `π`
times a common constant factor. -/
private theorem exists_fin_martingale [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hg : Martingale g G μ)
    {n : ℕ} (hfin : ∀ j ≤ n, (range (g j)).Finite) (p : ℝ≥0∞) :
    ∃ (N : ℕ) (π : Ω → Fin N) (ν : Measure (Fin N))
      (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (f : ℕ → Fin N → X),
      IsProbabilityMeasure ν ∧ Martingale f F ν ∧ (∀ j ≤ n, f j ∘ π = g j) ∧
      ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧ (∀ φ : Fin N → X, eLpNorm φ p ν = k * eLpNorm (φ ∘ π) p μ) ∧
        ∀ φ : Fin N → ℝ≥0∞, eLpNorm φ p ν = k * eLpNorm (φ ∘ π) p μ := by
  obtain ⟨N, π, F, f, hπ, hM, hfg⟩ := exists_fin_martingale_map hg hfin
  -- Normalize the image measure.
  have hμ0 : μ univ ≠ 0 := by simpa using hμ
  have hc0 : (μ univ).toNNReal ≠ 0 := ENNReal.toNNReal_ne_zero.2 ⟨hμ0, measure_ne_top μ _⟩
  set c : ℝ≥0 := (μ univ).toNNReal⁻¹
  have hc : c ≠ 0 := inv_ne_zero hc0
  have hprob : IsProbabilityMeasure (c • μ.map π) := ⟨by
    rw [smul_apply, Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ,
      ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hc0, ENNReal.coe_toNNReal (measure_ne_top μ _),
      ENNReal.inv_mul_cancel hμ0 (measure_ne_top μ _)]⟩
  refine ⟨N, π, c • μ.map π, F, f, hprob, hM.smul_measure c, hfg, (c : ℝ≥0∞) ^ p.toReal⁻¹, ?_,
    ?_, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · exact (ENNReal.rpow_pos (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)) ENNReal.coe_ne_top).ne'
  · exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) ENNReal.coe_ne_top
  all_goals
    rw [eLpNorm_smul_measure_of_ne_zero' hc, eLpNorm_map_measure .of_discrete hπ.aemeasurable,
      ENNReal.smul_def, smul_eq_mul, ENNReal.coe_rpow_of_ne_zero hc]

/-- A martingale type bound holds for every finitely-valued martingale on a finite measure
space. -/
private theorem MartingaleTypeBound.eLpNorm_le_of_finite_range {t r : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound X t r C) [IsFiniteMeasure μ] (hg : Martingale g G μ) {n : ℕ}
    (hfin : ∀ j ≤ n, (range (g j)).Finite) :
    eLpNorm (g n) (.ofReal r) μ ≤ C * eLpNorm (jumpNorm g n t) (.ofReal r) μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  obtain ⟨N, π, ν, F, f, hν, hf, hfg, k, hk0, hk, hX, hE⟩ :=
    exists_fin_martingale hμ hg hfin (.ofReal r)
  have hJ : jumpNorm f n t ∘ π = jumpNorm g n t := by
    rw [← jumpNorm_comp]
    exact funext fun ω ↦ jumpNorm_congr (fun j hj ↦ congrFun (hfg j hj) ω) t
  have key := h.eLpNorm_le hf n
  rw [hX, hE, hJ, hfg n le_rfl, mul_left_comm] at key
  exact (ENNReal.mul_le_mul_iff_right hk0 hk).1 key

/-- A martingale cotype bound holds for every finitely-valued martingale on a finite measure
space. -/
private theorem MartingaleCotypeBound.eLpNorm_jumpNorm_le_of_finite_range {q r : ℝ} {C : ℝ≥0}
    (h : MartingaleCotypeBound X q r C) [IsFiniteMeasure μ] (hg : Martingale g G μ) {n : ℕ}
    (hfin : ∀ j ≤ n, (range (g j)).Finite) :
    eLpNorm (jumpNorm g n q) (.ofReal r) μ ≤ C * eLpNorm (g n) (.ofReal r) μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  obtain ⟨N, π, ν, F, f, hν, hf, hfg, k, hk0, hk, hX, hE⟩ :=
    exists_fin_martingale hμ hg hfin (.ofReal r)
  have hJ : jumpNorm f n q ∘ π = jumpNorm g n q := by
    rw [← jumpNorm_comp]
    exact funext fun ω ↦ jumpNorm_congr (fun j hj ↦ congrFun (hfg j hj) ω) q
  have key := h.eLpNorm_jumpNorm_le hf n
  rw [hX, hE, hJ, hfg n le_rfl, mul_left_comm] at key
  exact (ENNReal.mul_le_mul_iff_right hk0 hk).1 key

end FiniteRange

variable {ℱ : Filtration ℕ m} [SigmaFinite (μ.trim (ℱ.le 0))] {f : ℕ → Ω → X} {n : ℕ} {r : ℝ}
  {C : ℝ≥0}

/-- **Martingale type on general filtrations.** A martingale type bound with inner exponent
`t ≥ 1`, outer exponent `r ≥ 1` and constant `C`, tested on finite probability spaces, holds for
every martingale on a cover whose levels up to time `n` lie in `Lʳ`, on a filtration whose initial
level is σ-finite. -/
theorem MartingaleTypeBound.eLpNorm_le_of_martingaleOnCover {t : ℝ}
    (h : MartingaleTypeBound X t r C) (ht : 1 ≤ t) (hr : 1 ≤ r) (hf : MartingaleOnCover f ℱ μ)
    (hL : ∀ j ≤ n, MemLp (f j) (.ofReal r) μ) :
    eLpNorm (f n) (.ofReal r) μ ≤ C * eLpNorm (jumpNorm f n t) (.ofReal r) μ := by
  have hp : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- Approximate within `δ`, where `(C (2n + 1) + 1) δ < ε`.
  have hK : (C : ℝ≥0∞) * (2 * n + 1) + 1 ≠ ∞ := by finiteness
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hK (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨s, G, g, -, hμs, hg, -, -, -, hgfin, hfg, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt hp ENNReal.ofReal_ne_top hL
      (ENNReal.coe_ne_zero.2 hδ.ne')
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) μ :=
    ((hg.stronglyAdapted j).mono (G.le j)).aestronglyMeasurable
  -- The approximating martingale vanishes off `s`, so its terminal norm does not see the
  -- restriction.
  have hgn : eLpNorm (g n) (.ofReal r) (μ.restrict s) = eLpNorm (g n) (.ofReal r) μ :=
    eLpNorm_restrict_eq_of_support_subset (hgm n) fun ω hω ↦ by
      by_contra hωs
      exact hω ((hgfin n).2 ω hωs)
  have hJ := eLpNorm_jumpNorm_le_add ht hp (fun j _ ↦ hgm j)
    (fun j hj ↦ (hL j hj).aestronglyMeasurable) (fun j hj ↦ by
      rw [eLpNorm_sub_comm]
      exact (hfg j hj).le)
  calc eLpNorm (f n) (.ofReal r) μ
      ≤ eLpNorm (g n) (.ofReal r) μ + eLpNorm (f n - g n) (.ofReal r) μ := by
        simpa using eLpNorm_add_le (f := g n) (g := f n - g n) hp
    _ ≤ C * eLpNorm (jumpNorm g n t) (.ofReal r) μ + δ := by
        rw [← hgn]
        gcongr
        · exact (h.eLpNorm_le_of_finite_range hg fun j _ ↦ (hgfin j).1).trans
            (by gcongr; exact Measure.restrict_le_self)
        · exact (hfg n le_rfl).le
    _ ≤ C * (eLpNorm (jumpNorm f n t) (.ofReal r) μ + (2 * n + 1) * δ) + δ := by gcongr
    _ = C * eLpNorm (jumpNorm f n t) (.ofReal r) μ + (C * (2 * n + 1) + 1) * δ := by ring
    _ ≤ C * eLpNorm (jumpNorm f n t) (.ofReal r) μ + ε := by
        gcongr
        rw [mul_comm]
        exact hδε.le

/-- **Martingale cotype on general filtrations.** A martingale cotype bound with inner exponent
`q ≥ 1`, outer exponent `r ≥ 1` and constant `C`, tested on finite probability spaces, holds for
every martingale on a cover whose levels up to time `n` lie in `Lʳ`, on a filtration whose initial
level is σ-finite. -/
theorem MartingaleCotypeBound.eLpNorm_jumpNorm_le_of_martingaleOnCover {q : ℝ}
    (h : MartingaleCotypeBound X q r C) (hq : 1 ≤ q) (hr : 1 ≤ r) (hf : MartingaleOnCover f ℱ μ)
    (hL : ∀ j ≤ n, MemLp (f j) (.ofReal r) μ) :
    eLpNorm (jumpNorm f n q) (.ofReal r) μ ≤ C * eLpNorm (f n) (.ofReal r) μ := by
  have hp : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- Approximate within `δ`, where `(C + 2n + 1) δ < ε`.
  have hK : (C : ℝ≥0∞) + (2 * n + 1) ≠ ∞ := by finiteness
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hK (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨s, G, g, -, hμs, hg, -, -, -, hgfin, hfg, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt hp ENNReal.ofReal_ne_top hL
      (ENNReal.coe_ne_zero.2 hδ.ne')
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) μ :=
    ((hg.stronglyAdapted j).mono (G.le j)).aestronglyMeasurable
  -- The approximating martingale and its jump norm vanish off `s`, so their norms do not see the
  -- restriction.
  have hJs : eLpNorm (jumpNorm g n q) (.ofReal r) (μ.restrict s) =
      eLpNorm (jumpNorm g n q) (.ofReal r) μ := by
    refine eLpNorm_restrict_eq_of_support_subset
      (aemeasurable_jumpNorm (fun j _ ↦ hgm j) q).aestronglyMeasurable fun ω hω ↦ ?_
    by_contra hωs
    refine hω ?_
    rw [jumpNorm_congr (g := fun _ _ ↦ (0 : X)) (fun j _ ↦ (hgfin j).2 ω hωs) q,
      jumpNorm_const _ _ (zero_lt_one.trans_le hq), eNorm_zero]
  have hJ := eLpNorm_jumpNorm_le_add hq hp (fun j hj ↦ (hL j hj).aestronglyMeasurable)
    (fun j _ ↦ hgm j) fun j hj ↦ (hfg j hj).le
  calc eLpNorm (jumpNorm f n q) (.ofReal r) μ
      ≤ eLpNorm (jumpNorm g n q) (.ofReal r) μ + (2 * n + 1) * δ := hJ
    _ ≤ C * eLpNorm (g n) (.ofReal r) μ + (2 * n + 1) * δ := by
        rw [← hJs]
        gcongr
        exact (h.eLpNorm_jumpNorm_le_of_finite_range hg fun j _ ↦ (hgfin j).1).trans
          (by gcongr; exact Measure.restrict_le_self)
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

/-- A martingale on a finite probability space, lifted to any universe, is a martingale on a
cover with levels in every `Lʳ`. This lets a bound for martingales on a cover restrict to the
finite tests. -/
private theorem exists_martingaleOnCover_ulift {S : Type} [Finite S] [a : MeasurableSpace S]
    {ν : Measure S} [IsFiniteMeasure ν] {F : Filtration ℕ a} {f : ℕ → S → X}
    (hf : Martingale f F ν) (r : ℝ) :
    ∃ F' : Filtration ℕ (inferInstance : MeasurableSpace (ULift.{u} S)),
      MartingaleOnCover (fun j ↦ f j ∘ ULift.down.{u}) F' (ν.map ULift.up.{u}) ∧
      ∀ j, MemLp (f j ∘ ULift.down.{u}) (.ofReal r) (ν.map ULift.up.{u}) := by
  -- Transport the filtration and the martingale along `ULift.up`.
  let F' : Filtration ℕ (inferInstance : MeasurableSpace (ULift.{u} S)) :=
    ⟨fun j ↦ (F j).map ULift.up, fun _ _ h ↦ MeasurableSpace.map_mono (F.mono h),
      fun j ↦ MeasurableSpace.map_mono (F.le j)⟩
  have hf' : Martingale (fun j ↦ f j ∘ ULift.down.{u}) F' (ν.map ULift.up.{u}) :=
    hf.map measurable_up (fun _ ↦ MeasurableSpace.comap_map_le)
      (fun j ↦ (hf.stronglyAdapted j).comp_measurable fun _ h ↦ h) fun _ ↦ .rfl
  refine ⟨F', hf'.martingaleOnCover, fun j ↦ ?_⟩
  refine (memLp_map_measure_iff ((hf'.stronglyAdapted j).mono (F'.le j)).aestronglyMeasurable
    measurable_up.aemeasurable).2 ?_
  have := Fintype.ofFinite S
  exact MemLp.of_bound ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable
    (∑ x, ‖f j x‖) (.of_forall fun x ↦
      Finset.single_le_sum (f := fun x ↦ ‖f j x‖) (fun _ _ ↦ norm_nonneg _) (mem_univ x))

/-- The admissible constants of a martingale type bound with inner exponent `t ≥ 1` and outer
exponent `r ≥ 1` are the same on finite probability spaces as for all martingales on a cover with
`Lʳ` levels, on filtrations whose initial level is σ-finite. -/
theorem martingaleTypeBound_iff_forall_martingaleOnCover {t : ℝ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    MartingaleTypeBound X t r C ↔
      ∀ (S : Type u) [m : MeasurableSpace S] (μ : Measure S) (ℱ : Filtration ℕ m)
        [SigmaFinite (μ.trim (ℱ.le 0))] (f : ℕ → S → X), MartingaleOnCover f ℱ μ → ∀ n : ℕ,
        (∀ j ≤ n, MemLp (f j) (.ofReal r) μ) →
        eLpNorm (f n) (.ofReal r) μ ≤ C * eLpNorm (jumpNorm f n t) (.ofReal r) μ := by
  refine ⟨fun h S _ μ ℱ _ f hf n hL ↦ h.eLpNorm_le_of_martingaleOnCover ht hr hf hL,
    fun H ↦ martingaleTypeBound_iff.2 fun S _ _ ν _ F f hf n ↦ ?_⟩
  obtain ⟨F', hf', hL⟩ := exists_martingaleOnCover_ulift.{u} hf r
  have key := H _ _ F' _ hf' n fun j _ ↦ hL j
  rw [eLpNorm_map_measure (hL n).aestronglyMeasurable measurable_up.aemeasurable,
    eLpNorm_map_measure (aemeasurable_jumpNorm (fun j _ ↦ (hL j).aestronglyMeasurable)
      t).aestronglyMeasurable measurable_up.aemeasurable, jumpNorm_comp] at key
  -- `ULift.down ∘ ULift.up` is the identity.
  exact key

/-- The admissible constants of a martingale cotype bound with inner exponent `q ≥ 1` and outer
exponent `r ≥ 1` are the same on finite probability spaces as for all martingales on a cover with
`Lʳ` levels, on filtrations whose initial level is σ-finite. -/
theorem martingaleCotypeBound_iff_forall_martingaleOnCover {q : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    MartingaleCotypeBound X q r C ↔
      ∀ (S : Type u) [m : MeasurableSpace S] (μ : Measure S) (ℱ : Filtration ℕ m)
        [SigmaFinite (μ.trim (ℱ.le 0))] (f : ℕ → S → X), MartingaleOnCover f ℱ μ → ∀ n : ℕ,
        (∀ j ≤ n, MemLp (f j) (.ofReal r) μ) →
        eLpNorm (jumpNorm f n q) (.ofReal r) μ ≤ C * eLpNorm (f n) (.ofReal r) μ := by
  refine ⟨fun h S _ μ ℱ _ f hf n hL ↦ h.eLpNorm_jumpNorm_le_of_martingaleOnCover hq hr hf hL,
    fun H ↦ martingaleCotypeBound_iff.2 fun S _ _ ν _ F f hf n ↦ ?_⟩
  obtain ⟨F', hf', hL⟩ := exists_martingaleOnCover_ulift.{u} hf r
  have key := H _ _ F' _ hf' n fun j _ ↦ hL j
  rw [eLpNorm_map_measure (hL n).aestronglyMeasurable measurable_up.aemeasurable,
    eLpNorm_map_measure (aemeasurable_jumpNorm (fun j _ ↦ (hL j).aestronglyMeasurable)
      q).aestronglyMeasurable measurable_up.aemeasurable, jumpNorm_comp] at key
  -- `ULift.down ∘ ULift.up` is the identity.
  exact key

end TauCeti
