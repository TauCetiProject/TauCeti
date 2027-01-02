/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Integral.Lebesgue.Tsum
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.MeasurableSpace.Graph
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Kernel.Finite
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Mecke

/-!
# Infinite chains of atoms of a Poisson random measure

Let `N` be a Poisson random measure with σ-finite intensity `Λ` on a countably separated measurable
space `X`, and let `T ⊆ X × X` be a measurable set of admissible steps. If the steps from almost
every point `x` reach a set of intensity at most `a < 1`, that is `Λ {y | (x, y) ∈ T} ≤ a`, then
almost surely there is no infinite sequence of distinct atoms of `N` whose consecutive terms form
pairs in `T`. For `Λ`-almost every starting point, the expected mass of chains of `n` steps in
`T` through distinct atoms is at most `a ^ n`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.ae_not_exists_injective_chain`: almost surely there
  is no infinite chain of distinct atoms.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 4.1, p. 27, for the Mecke equation.
* R. Meester and R. Roy, *Continuum Percolation*, Cambridge University Press, 1996, §3.2, for the
  comparison of continuum percolation with a branching process.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X} {Λ : Measure X}

section ChainMass

variable {S : ℕ → Set X} {T : Set (X × X)} {x : X} {μ ν : Measure X}

open Classical in
/-- The measure `μ` without its mass at `x`, for `μ` finite on all the sets `S n`, and `0` for the
other measures. -/
private def deleteAtom (S : ℕ → Set X) (p : X × Measure X) : Measure X :=
  if ∀ n, p.2 (S n) ≠ ∞ then p.2.restrict {p.1}ᶜ else 0

/-- The value of `deleteAtom` on a measure that is finite on all the sets `S n`. -/
private theorem deleteAtom_of_forall_ne_top (hμ : ∀ n, μ (S n) ≠ ∞) :
    deleteAtom S (x, μ) = μ.restrict {x}ᶜ :=
  ite_eq_left hμ

/-- Deleting an atom does not increase the measure. -/
private theorem deleteAtom_le (S : ℕ → Set X) (x : X) (μ : Measure X) :
    deleteAtom S (x, μ) ≤ μ := by
  rw [deleteAtom]
  split_ifs
  exacts [Measure.restrict_le_self, Measure.zero_le _]

/-- The measures `deleteAtom S p` are finite on all the sets `S n`. -/
private theorem deleteAtom_ne_top (p : X × Measure X) (n : ℕ) : deleteAtom S p (S n) ≠ ∞ := by
  rw [deleteAtom]
  split_ifs with h
  exacts [ne_top_of_le_ne_top (h n) (Measure.restrict_le_self _), by simp]

/-- Adding a point at `x` does not change `deleteAtom S (x, μ)`. -/
private theorem deleteAtom_add_dirac [MeasurableSingletonClass X] (S : ℕ → Set X) (x : X)
    (μ : Measure X) : deleteAtom S (x, μ + Measure.dirac x) = deleteAtom S (x, μ) := by
  have hd : (Measure.dirac x).restrict {x}ᶜ = 0 := by
    simp [Measure.restrict_eq_zero]
  have hiff : (∀ n, (μ + Measure.dirac x) (S n) ≠ ∞) ↔ ∀ n, μ (S n) ≠ ∞ :=
    forall_congr' fun n ↦ by
      rw [add_apply, ENNReal.add_ne_top, and_iff_left (measure_ne_top _ _)]
  by_cases hμ : ∀ n, μ (S n) ≠ ∞
  · rw [deleteAtom_of_forall_ne_top hμ, deleteAtom_of_forall_ne_top (hiff.2 hμ),
      Measure.restrict_add, hd, add_zero]
  · rw [deleteAtom, deleteAtom, ite_eq_right hμ, ite_eq_right (hiff.not.2 hμ)]

/-- The iterated lower integral over `n` steps in `T` from `x`, deleting each point from `μ` on
departure. The value is one for zero steps and zero for positive lengths if some `S k` has
infinite mass. For a point measure finite on every `S k` with measurable singletons, this counts
chains through distinct atoms other than `x`, weighted by their multiplicities. -/
private def chainMass (S : ℕ → Set X) (T : Set (X × X)) : ℕ → X × Measure X → ℝ≥0∞
  | 0, _ => 1
  | n + 1, p => ∫⁻ y, (Prod.mk p.1 ⁻¹' T).indicator (fun y ↦ chainMass S T n (y, deleteAtom S p)) y
      ∂deleteAtom S p

/-- When the sets `S n` are measurable and cover the space, the mass of the chains is jointly
measurable in the starting point and the measure. -/
private theorem measurable_chainMass [MeasurableEq X] (hS : ∀ n, MeasurableSet (S n))
    (hcover : ⋃ n, S n = univ) (hT : MeasurableSet T) (n : ℕ) : Measurable (chainMass S T n) := by
  have hm : Measurable (deleteAtom S) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hD : MeasurableSet {q : X × X | q.2 ∈ B ∩ {q.1}ᶜ} :=
      (measurable_snd hB).inter (measurableSet_eq_fun measurable_snd measurable_fst).compl
    -- The indicator of `B ∩ {x}ᶜ` at `y` is that of the set `{(x, y) | y ∈ B ∩ {x}ᶜ}` at `(x, y)`.
    have hf : Measurable (uncurry fun x y ↦ (B ∩ {x}ᶜ).indicator (1 : X → ℝ≥0∞) y) :=
      measurable_one.indicator hD
    convert Measurable.indicator_lintegral_measure hf hS hcover using 1
    ext ⟨x, μ⟩
    by_cases hμ : ∀ n, μ (S n) ≠ ∞
    · rw [deleteAtom_of_forall_ne_top hμ, indicator_of_mem (mem_ofPred_eq ▸ hμ),
        Measure.restrict_apply hB,
        lintegral_indicator_one (hB.inter (measurableSet_singleton x).compl)]
    · rw [indicator_of_notMem (mem_ofPred_eq ▸ hμ), deleteAtom, ite_eq_right hμ,
        FunLike.coe_zero, Pi.zero_apply]
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let κ : Kernel (X × Measure X) X := ⟨deleteAtom S, hm⟩
    have : IsSFiniteKernel κ := κ.isSFiniteKernel_of_iUnion_eq_univ hS hcover deleteAtom_ne_top
    have hf : Measurable (uncurry fun (p : X × Measure X) y ↦
        (Prod.mk p.1 ⁻¹' T).indicator (fun y ↦ chainMass S T n (y, deleteAtom S p)) y) :=
      Measurable.indicator (f := fun q : (X × Measure X) × X ↦
        chainMass S T n (q.2, deleteAtom S q.1)) (by fun_prop)
        (s := {q : (X × Measure X) × X | (q.1.1, q.2) ∈ T}) (hT.preimage (by fun_prop))
    exact hf.lintegral_kernel_prod_right (κ := κ)

/-- The mass of the chains is monotone in the measure, below a measure finite on the sets `S n`. -/
private theorem chainMass_mono (hν : ∀ n, ν (S n) ≠ ∞) (hμν : μ ≤ ν) (n : ℕ) (x : X) :
    chainMass S T n (x, μ) ≤ chainMass S T n (x, ν) := by
  induction n generalizing x μ ν with
  | zero => exact le_rfl
  | succ n ih =>
    have hle : deleteAtom S (x, μ) ≤ deleteAtom S (x, ν) := by
      rw [deleteAtom_of_forall_ne_top hν,
        deleteAtom_of_forall_ne_top fun n ↦ ne_top_of_le_ne_top (hν n) (hμν _)]
      exact Measure.restrict_mono_measure hμν _
    exact lintegral_mono' hle fun y ↦ indicator_le_indicator (ih (deleteAtom_ne_top _) hle y)

/-- An infinite chain of distinct atoms of mass at least one has initial segments of every
length. -/
private theorem one_le_chainMass [MeasurableSingletonClass X] (hμ : ∀ n, μ (S n) ≠ ∞) {s : ℕ → X}
    (hs : Injective s) (hat : ∀ k, 1 ≤ μ {s k}) (hstep : ∀ k, (s k, s (k + 1)) ∈ T) (n : ℕ) :
    1 ≤ chainMass S T n (s 0, μ) := by
  induction n generalizing s μ with
  | zero => exact le_rfl
  | succ n ih =>
    have hat' (k : ℕ) : 1 ≤ deleteAtom S (s 0, μ) {s (k + 1)} := by
      rw [deleteAtom_of_forall_ne_top hμ, Measure.restrict_eq_self _
        (singleton_subset_iff.2 (hs.ne k.succ_ne_zero))]
      exact hat _
    have h1 := ih (deleteAtom_ne_top _) (hs.comp (add_left_injective 1)) hat'
      fun k ↦ hstep (k + 1)
    set g := (Prod.mk (s 0) ⁻¹' T).indicator fun y ↦ chainMass S T n (y, deleteAtom S (s 0, μ))
    have hg : 1 ≤ g (s 1) := by
      simpa only [g, indicator_of_mem (mem_preimage.2 (hstep 0)),
        comp_apply, zero_add] using h1
    exact (one_le_mul hg (hat' 0)).trans <|
      (mul_measure_singleton_le_setLIntegral g (mem_univ _)).trans_eq (setLIntegral_univ _)

/-- Adding a point at the start `x` does not change the mass of the chains from `x`. -/
private theorem chainMass_add_dirac [MeasurableSingletonClass X] (n : ℕ) (x : X) (μ : Measure X) :
    chainMass S T n (x, μ + Measure.dirac x) = chainMass S T n (x, μ) := by
  cases n with
  | zero => rfl
  | succ n => simp only [chainMass, deleteAtom_add_dirac]

end ChainMass

variable [SigmaFinite Λ] {T : Set (X × X)} {a : ℝ≥0∞}

/-- Integrating the mean chain bound over starting atoms costs a factor of `Λ A`. -/
private theorem IsPoissonRandomMeasure.lintegral_setLIntegral_chainMass_le [MeasurableEq X]
    (h : IsPoissonRandomMeasure P N Λ) (hT : MeasurableSet T) {n : ℕ}
    (hmean : ∀ᵐ x ∂Λ, ∫⁻ ω, chainMass (spanningSets Λ) T n (x, N ω) ∂P ≤ a) (A : Set X) :
    ∫⁻ ω, ∫⁻ x in A, chainMass (spanningSets Λ) T n (x, N ω) ∂N ω ∂P ≤ a * Λ A := by
  have hm := measurable_chainMass (measurableSet_spanningSets Λ) (iUnion_spanningSets Λ) hT n
  have hA := measurableSet_toMeasurable Λ A
  refine (lintegral_mono fun ω ↦ lintegral_mono_set (subset_toMeasurable Λ A)).trans ?_
  simp_rw [← lintegral_indicator hA]
  rw [h.lintegral_mecke (f := fun x μ ↦ (toMeasurable Λ A).indicator
      (fun x ↦ chainMass (spanningSets Λ) T n (x, μ)) x)
    (hm.indicator (measurable_fst hA)), ← measure_toMeasurable A, ← setLIntegral_const,
    ← lintegral_indicator hA]
  refine lintegral_mono_ae ?_
  filter_upwards [hmean] with x hx
  by_cases hxA : x ∈ toMeasurable Λ A <;> simp [hxA, chainMass_add_dirac, hx]

/-- The mean mass of the chains of `n` steps started at almost every point is at most `a ^ n`. -/
private theorem IsPoissonRandomMeasure.ae_lintegral_chainMass_le [MeasurableEq X]
    (h : IsPoissonRandomMeasure P N Λ) (hT : MeasurableSet T)
    (hΛT : ∀ᵐ x ∂Λ, Λ (Prod.mk x ⁻¹' T) ≤ a) (n : ℕ) :
    ∀ᵐ x ∂Λ, ∫⁻ ω, chainMass (spanningSets Λ) T n (x, N ω) ∂P ≤ a ^ n := by
  have := h.isProbabilityMeasure
  induction n with
  | zero => simp [chainMass]
  | succ n ih =>
    filter_upwards [hΛT] with x hx
    have hTx : MeasurableSet (Prod.mk x ⁻¹' T) := measurable_prodMk_left hT
    calc ∫⁻ ω, chainMass (spanningSets Λ) T (n + 1) (x, N ω) ∂P
        ≤ ∫⁻ ω, ∫⁻ y, (Prod.mk x ⁻¹' T).indicator
            (fun y ↦ chainMass (spanningSets Λ) T n (y, N ω)) y ∂N ω ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_all_iff.2 h.ae_ne_top_spanningSets] with ω hω
          exact lintegral_mono' (deleteAtom_le _ _ _) fun y ↦
            indicator_le_indicator (chainMass_mono hω (deleteAtom_le _ _ _) n y)
      _ ≤ a ^ n * Λ (Prod.mk x ⁻¹' T) := by
          simp_rw [lintegral_indicator hTx]
          exact h.lintegral_setLIntegral_chainMass_le hT ih _
      _ ≤ a ^ (n + 1) := by rw [pow_succ]; gcongr

/-- Almost surely the masses of the chains of `n` steps from the points of a spanning set are
summable in `n`. -/
private theorem IsPoissonRandomMeasure.ae_tsum_chainMass_lt_top [MeasurableEq X]
    (h : IsPoissonRandomMeasure P N Λ) (hT : MeasurableSet T) (ha : a < 1)
    (hΛT : ∀ᵐ x ∂Λ, Λ (Prod.mk x ⁻¹' T) ≤ a) (m : ℕ) :
    ∀ᵐ ω ∂P, ∑' n, ∫⁻ x in spanningSets Λ m, chainMass (spanningSets Λ) T n (x, N ω) ∂N ω < ∞ := by
  have hS := measurableSet_spanningSets Λ
  have hm := measurable_chainMass hS (iUnion_spanningSets Λ) hT
  have hN := h.measurable
  have hmean (n : ℕ) := h.lintegral_setLIntegral_chainMass_le hT
    (h.ae_lintegral_chainMass_le hT hΛT n) (spanningSets Λ m)
  have hae (n : ℕ) : AEMeasurable
      (fun ω ↦ ∫⁻ x in spanningSets Λ m, chainMass (spanningSets Λ) T n (x, N ω) ∂N ω) P := by
    refine Measurable.aemeasurable_lintegral_measure
      (μ := fun ω ↦ (N ω).restrict (spanningSets Λ m))
      (f := fun ω x ↦ chainMass (spanningSets Λ) T n (x, N ω))
      (by fun_prop) (fun t ht ↦ (((Measure.measurable_coe ht).comp
        (Measure.measurable_restrict (hS m))).comp hN).aemeasurable) ?_
    filter_upwards [h.ae_ne_top_spanningSets m] with ω hω
    rwa [Measure.restrict_apply_univ]
  refine (ae_tsum_ne_top_of_tsum_lintegral_ne_top hae
    (ne_top_of_le_ne_top ?_ (tsum_le_tsum hmean))).mono fun _ hω ↦ lt_top_iff_ne_top.2 hω
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top (tsum_geometric_lt_top.2 ha).ne (measure_spanningSets_lt_top Λ m).ne

/-- **A subcritical Poisson random measure has no infinite chain of distinct atoms.** Let `T` be a
measurable set of pairs such that the partners `y` of almost every point `x`, those with
`(x, y) ∈ T`, have intensity at most `a < 1`. Then almost surely there is no infinite sequence of
distinct atoms of `N` whose consecutive terms form pairs in `T`. The intensity may have atoms. -/
theorem IsPoissonRandomMeasure.ae_not_exists_injective_chain
    [MeasurableSpace.CountablySeparated X] (h : IsPoissonRandomMeasure P N Λ)
    (hT : MeasurableSet T) (ha : a < 1) (hΛT : ∀ᵐ x ∂Λ, Λ (Prod.mk x ⁻¹' T) ≤ a) :
    ∀ᵐ ω ∂P, ¬ ∃ s : ℕ → X, Injective s ∧ (∀ k, N ω {s k} ≠ 0) ∧ ∀ k, (s k, s (k + 1)) ∈ T := by
  filter_upwards [ae_all_iff.2 (h.ae_tsum_chainMass_lt_top hT ha hΛT),
    ae_all_iff.2 h.ae_ne_top_spanningSets, h.ae_forall_one_le_singleton] with ω hsum hfin hone
  rintro ⟨s, hs, hat, hstep⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_spanningSets Λ).symm ▸ mem_univ (s 0))
  -- A chain from a spanning set contributes at least one to every term of a convergent series.
  refine (hsum m).ne (top_unique ?_)
  calc ∞ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ _ := tsum_le_tsum fun n ↦ ?_
  have h1 := one_le_chainMass hfin hs (fun k ↦ hone _ (hat k)) hstep n
  exact (one_le_mul h1 (hone _ (hat 0))).trans <| mul_measure_singleton_le_setLIntegral
    (fun x ↦ chainMass (spanningSets Λ) T n (x, N ω)) hm

end TauCeti.Probability
