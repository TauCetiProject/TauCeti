/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
public import TauCeti.Probability.Bandit.Stochastic
import TauCeti.InformationTheory.KullbackLeibler.BretagnolleHuber
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Bandit.Divergence

/-!
# Fixed-budget change of measure and lower bound for best-arm identification

In best-arm identification at a fixed budget `n`, a policy `π` interacts with a stochastic bandit
for `n` rounds and a recommendation rule `ψ` names an arm from the history of those `n` rounds.
This file proves the two fundamental information-theoretic lower bounds at a fixed horizon:

* **Change of measure at a fixed budget**
  (`TauCeti.Bandit.ofReal_mul_log_le_sum_lintegral_pullCount_mul_klDiv`): if an event of the first
  `n` rounds has probability at least `1 - δ` under a bandit `ν` and at most `δ` under `ν'`, with
  `δ ≤ 1 / 2`, then
  `ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) ≤ ∑ a, E_ν[pullCount a n] * klDiv (ν a) (ν' a)`.
  No absolute-continuity assumption between arm reward laws is needed, and the event need not be
  measurable: prefix pushforward along `Finset.restrict (range n)` preserves outer measure on every
  set of histories (`TauCeti.Bandit.map_restrict_range_banditLaw_apply`), via the Ionescu--Tulcea
  disintegration of the trajectory measure.
* **Fixed-budget lower bound for Gaussian bandits**
  (`TauCeti.Bandit.exists_le_measureReal_gap_pos_gaussianBandit`): for `K ≥ 2` arms, every policy
  `π`, every horizon `n`, every recommendation `ψ` (measurable or not), every variance `v ≠ 0`, and
  every real gap `Δ`, there is a Gaussian bandit `a ↦ (gaussianReal (μ a) v).toProbabilityMeasure`
  whose best arm leads every other by at least `Δ` and on which `ψ` names a suboptimal arm with
  probability at least `Real.exp (-(2 * n * Δ ^ 2) / ((K - 1) * v)) / 4`.

## Main results

* `TauCeti.klBin_one_sub_self`, `TauCeti.klBin_le_klBin_of_le_left`,
  `TauCeti.klBin_le_klBin_of_le_right`, `TauCeti.klBin_one_sub_le_klBin`: algebraic and
  monotonicity properties of the binary Kullback--Leibler divergence, proved directly from its
  joint convexity (`TauCeti.convexOn_klBin`).
* `MeasureTheory.Measure.ofReal_mul_log_le_klDiv`: general event-level change of measure for
  probability measures `P` and `Q` on an arbitrary set `A`, without absolute continuity.
* `TauCeti.Bandit.map_restrict_range_banditLaw_apply`,
  `TauCeti.Bandit.map_restrict_range_banditLaw_real_apply`: outer-measure preservation of
  `Finset.restrict (range n)` for `TauCeti.Bandit.banditLaw`.
* `TauCeti.Bandit.ofReal_mul_log_le_sum_lintegral_pullCount_mul_klDiv`: the fixed-budget change of
  measure for stochastic bandits.
* `TauCeti.Bandit.klDiv_map_restrict_gaussianBandit_update`: single-arm divergence decomposition
  for Gaussian bandits on countably many arms.
* `TauCeti.Bandit.exists_le_measureReal_gap_pos_gaussianBandit`: the fixed-budget misidentification
  lower bound for Gaussian bandits.

## References

* E. Kaufmann, O. Cappé and A. Garivier, *On the complexity of best-arm identification in
  multi-armed bandit models*, J. Mach. Learn. Res. **17** (2016), 1--42, Lemma 1.
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Theorem 15.2 and Chapter 33.
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Monotonicity of the binary divergence and event-level change of measure -/

section BinaryKL

namespace TauCeti

/-- At complementary parameters `1 - δ` and `δ`, the binary divergence equals
`(1 - 2 * δ) * Real.log ((1 - δ) / δ)`, unconditionally for all real `δ`. -/
theorem klBin_one_sub_self (δ : ℝ) :
    klBin (1 - δ) δ = (1 - 2 * δ) * Real.log ((1 - δ) / δ) := by
  have hlog : Real.log (δ / (1 - δ)) = -Real.log ((1 - δ) / δ) := by
    rw [← Real.log_inv, inv_div]
  rw [klBin_def, sub_sub_cancel, hlog]
  ring

/-- For fixed `y > 0`, the binary divergence `x ↦ klBin x y` is increasing on `[y, 1]`. -/
theorem klBin_le_klBin_of_le_left {x₁ x₂ y : ℝ} (hy : 0 < y) (hx₁ : y ≤ x₁) (hx : x₁ ≤ x₂)
    (hx₂ : x₂ ≤ 1) : klBin x₁ y ≤ klBin x₂ y := by
  rcases (hx₁.trans hx).eq_or_lt with hEq | hlt
  · rw [le_antisymm hx (hEq.symm.trans_le hx₁)]
  have hy1 : y < 1 := hlt.trans_le hx₂
  have hden : 0 < x₂ - y := sub_pos.2 hlt
  set s := (x₂ - x₁) / (x₂ - y)
  set t := (x₁ - y) / (x₂ - y)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.2 hx) hden.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 hx₁) hden.le
  have hst : s + t = 1 := by simp only [s, t]; field_simp; ring
  have hp₁ : (y, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∪ {(0, 0), (1, 1)} :=
    Or.inl ⟨⟨hy.le, hy1.le⟩, hy, hy1⟩
  have hp₂ : (x₂, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∪ {(0, 0), (1, 1)} :=
    Or.inl ⟨⟨hy.le.trans hlt.le, hx₂⟩, hy, hy1⟩
  have hconv := convexOn_klBin.2 hp₁ hp₂ hs ht hst
  have hx1_eq : s * y + t * x₂ = x₁ := by simp only [s, t]; field_simp; ring
  have hy_eq : s * y + t * y = y := by rw [← add_mul, hst, one_mul]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hx1_eq, hy_eq, klBin_self, mul_zero,
    zero_add] at hconv
  have hnn : 0 ≤ klBin x₂ y := klBin_nonneg ⟨hy.le.trans hlt.le, hx₂⟩ ⟨hy, hy1⟩
  exact hconv.trans (mul_le_of_le_one_left hnn (by linarith))

/-- For fixed `x ≤ 1`, the binary divergence `y ↦ klBin x y` is decreasing on `(0, x]`. -/
theorem klBin_le_klBin_of_le_right {x y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ x)
    (hx : x ≤ 1) : klBin x y₂ ≤ klBin x y₁ := by
  rcases (hy.trans hy₂).eq_or_lt with hEq | hlt
  · rw [le_antisymm (hy₂.trans_eq hEq.symm) hy]
  have hy₁1 : y₁ < 1 := hlt.trans_le hx
  have hden : 0 < x - y₁ := sub_pos.2 hlt
  set s := (x - y₂) / (x - y₁)
  set t := (y₂ - y₁) / (x - y₁)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.2 hy₂) hden.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 hy) hden.le
  have hst : s + t = 1 := by simp only [s, t]; field_simp; ring
  have hp₁ : (x, y₁) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∪ {(0, 0), (1, 1)} :=
    Or.inl ⟨⟨hy₁.le.trans hlt.le, hx⟩, hy₁, hy₁1⟩
  have hp₂ : (x, x) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∪ {(0, 0), (1, 1)} := by
    rcases hx.eq_or_lt with rfl | hx1
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨⟨hy₁.le.trans hlt.le, hx⟩, hy₁.trans hlt, hx1⟩
  have hconv := convexOn_klBin.2 hp₁ hp₂ hs ht hst
  have hx_eq : s * x + t * x = x := by rw [← add_mul, hst, one_mul]
  have hy2_eq : s * y₁ + t * x = y₂ := by simp only [s, t]; field_simp; ring
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hx_eq, hy2_eq, klBin_self, mul_zero,
    add_zero] at hconv
  have hnn : 0 ≤ klBin x y₁ := klBin_nonneg ⟨hy₁.le.trans hlt.le, hx⟩ ⟨hy₁, hy₁1⟩
  exact hconv.trans (mul_le_of_le_one_left hnn (by linarith))

/-- For `0 < q ≤ 1 / 2` and `1 < p`, the binary divergence `klBin p q` exceeds `klBin 1 q`. -/
private theorem klBin_one_le_klBin_of_one_lt {p q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2)
    (hp : 1 < p) : klBin 1 q ≤ klBin p q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq1 : 0 < 1 - q := by linarith
  have hlog1 : Real.log ((1 - p) / (1 - q)) = Real.log ((p - 1) / (1 - q)) := by
    rw [← Real.log_neg_eq_log]
    congr 1
    ring
  have hid : klBin p q = klBin 1 q + (p - 1) * Real.log ((1 - q) / q) +
      (p - 1) * Real.log (p / (p - 1)) + Real.log p := by
    rw [klBin_def, klBin_one_left, hlog1, Real.log_div hp0.ne' hq0.ne',
      Real.log_div hp1.ne' hq1.ne', Real.log_div hq1.ne' hq0.ne', Real.log_div hp0.ne' hp1.ne']
    ring
  have h1 : 0 ≤ (p - 1) * Real.log ((1 - q) / q) :=
    mul_nonneg hp1.le (Real.log_nonneg ((one_le_div hq0).2 (by linarith)))
  have h2 : 0 ≤ (p - 1) * Real.log (p / (p - 1)) :=
    mul_nonneg hp1.le (Real.log_nonneg ((one_le_div hp1).2 (by linarith)))
  have h3 : 0 ≤ Real.log p := Real.log_nonneg hp.le
  linarith

/-- When `0 < q ≤ δ ≤ 1 / 2` and `1 - δ ≤ p`, the binary divergence `klBin p q` is at least
`(1 - 2 * δ) * Real.log ((1 - δ) / δ)`. -/
theorem klBin_one_sub_le_klBin {p q δ : ℝ} (hδ : δ ≤ 1 / 2) (hq0 : 0 < q) (hq : q ≤ δ)
    (hp : 1 - δ ≤ p) :
    (1 - 2 * δ) * Real.log ((1 - δ) / δ) ≤ klBin p q := by
  have hδ0 : 0 < δ := hq0.trans_le hq
  have hδp : δ ≤ 1 - δ := by linarith
  rcases le_or_gt p 1 with hp1 | hp1
  · calc (1 - 2 * δ) * Real.log ((1 - δ) / δ)
        = klBin (1 - δ) δ := (klBin_one_sub_self δ).symm
      _ ≤ klBin p δ := klBin_le_klBin_of_le_left hδ0 hδp hp hp1
      _ ≤ klBin p q := klBin_le_klBin_of_le_right hq0 hq (hδp.trans hp) hp1
  · calc (1 - 2 * δ) * Real.log ((1 - δ) / δ)
        = klBin (1 - δ) δ := (klBin_one_sub_self δ).symm
      _ ≤ klBin 1 δ := klBin_le_klBin_of_le_left hδ0 hδp (by linarith) le_rfl
      _ ≤ klBin 1 q := klBin_le_klBin_of_le_right hq0 hq (by linarith) le_rfl
      _ ≤ klBin p q := klBin_one_le_klBin_of_one_lt hq0 (hq.trans hδ) hp1

end TauCeti

namespace MeasureTheory.Measure

/-- **Event-level change of measure.** For probability measures `P` and `Q`, any set `A` (not
necessarily measurable), and `δ ≤ 1 / 2`, if `1 - δ ≤ P.real A` and `Q.real A ≤ δ` then
`ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) ≤ klDiv P Q`. No absolute-continuity
assumption is required. -/
theorem ofReal_mul_log_le_klDiv {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Set X) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hP : 1 - δ ≤ P.real A) (hQ : Q.real A ≤ δ) :
    ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) ≤ klDiv P Q := by
  have hδ0 : 0 ≤ δ := measureReal_nonneg.trans hQ
  rcases hδ0.eq_or_lt with rfl | hδpos
  · simp
  rcases (measureReal_nonneg (μ := Q) (s := A)).eq_or_lt with hq0 | hqpos
  · have hnotac : ¬ P ≪ Q := by
      intro hac
      have hQA : Q A = 0 := (measureReal_eq_zero_iff (measure_ne_top Q A)).1 hq0.symm
      have hPA : P.real A = 0 := by simp [measureReal_def, hac hQA]
      linarith
    rw [klDiv_of_not_ac hnotac]
    exact le_top
  exact (ENNReal.ofReal_le_ofReal
    (TauCeti.klBin_one_sub_le_klBin hδ hqpos hQ hP)).trans
    (Measure.ofReal_klBin_le_klDiv P Q A)

end MeasureTheory.Measure

end BinaryKL

namespace TauCeti.Bandit

/-! ### Outer-measure preservation for prefix restrictions and fixed-budget change of measure -/

section ChangeOfMeasure

variable {ι : Type*} [MeasurableSpace ι]

/-- For an Ionescu--Tulcea trajectory measure on spaces with measurable singletons, pushforward by
`frestrictLe m` preserves the outer measure of every set of prefixes, measurable or not. -/
private theorem map_frestrictLe_trajMeasure_apply {X : ℕ → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSingletonClass (X k)]
    {μ₀ : Measure (X 0)}
    {κ : (n : ℕ) → Kernel ((i : Iic n) → X i) (X (n + 1))} [∀ n, IsMarkovKernel (κ n)]
    (m : ℕ) (E : Set ((i : Iic m) → X i)) :
    ((Kernel.trajMeasure μ₀ κ).map (frestrictLe m)) E =
      Kernel.trajMeasure μ₀ κ (frestrictLe m ⁻¹' E) := by
  set P := Kernel.trajMeasure μ₀ κ
  have hm : Measurable (frestrictLe (π := X) m) := measurable_frestrictLe m
  refine le_antisymm ?_ ?_
  · set S := toMeasurable P (frestrictLe m ⁻¹' E)
    have hS : MeasurableSet S := measurableSet_toMeasurable P _
    have hES : frestrictLe m ⁻¹' E ⊆ S := subset_toMeasurable P _
    set t : Set ((i : Iic m) → X i) := {h | Kernel.traj κ m h S = 1}
    have ht : MeasurableSet t :=
      (Kernel.measurable_coe (Kernel.traj κ m) hS) (measurableSet_singleton 1)
    have hEt : E ⊆ t := by
      intro h hh
      have hdir : Kernel.traj κ m h (frestrictLe m ⁻¹' {h}) = 1 := by
        rw [← Measure.map_apply hm (measurableSet_singleton h), ← Kernel.map_apply _ hm,
          Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Kernel.id_apply,
          Measure.dirac_apply_of_mem rfl]
      have hsub : frestrictLe m ⁻¹' {h} ⊆ S :=
        (Set.preimage_mono (Set.singleton_subset_iff.2 hh)).trans hES
      exact le_antisymm prob_le_one (hdir ▸ measure_mono hsub)
    have hcomp : Kernel.traj κ m ∘ₘ P.map (frestrictLe m) = P := by
      simp only [P, Kernel.trajMeasure, Measure.map_comp _ _ hm, Kernel.traj_map_frestrictLe,
        Measure.comp_assoc, Kernel.traj_comp_partialTraj (Nat.zero_le m)]
    calc (P.map (frestrictLe m)) E
        ≤ (P.map (frestrictLe m)) t := measure_mono hEt
      _ = ∫⁻ _ in t, (1 : ℝ≥0∞) ∂(P.map (frestrictLe m)) := by simp
      _ = ∫⁻ h in t, Kernel.traj κ m h S ∂(P.map (frestrictLe m)) :=
          setLIntegral_congr_fun ht fun _ hh ↦ hh.symm
      _ ≤ ∫⁻ h, Kernel.traj κ m h S ∂(P.map (frestrictLe m)) := setLIntegral_le_lintegral _ _
      _ = (Kernel.traj κ m ∘ₘ P.map (frestrictLe m)) S :=
          (Measure.bind_apply hS (Kernel.traj κ m).measurable.aemeasurable).symm
      _ = P S := by rw [hcomp]
      _ = P (frestrictLe m ⁻¹' E) := measure_toMeasurable _
  · set T := toMeasurable (P.map (frestrictLe m)) E
    calc P (frestrictLe m ⁻¹' E)
        ≤ P (frestrictLe m ⁻¹' T) := measure_mono (Set.preimage_mono (subset_toMeasurable _ E))
      _ = (P.map (frestrictLe m)) T :=
          (Measure.map_apply hm (measurableSet_toMeasurable _ E)).symm
      _ = (P.map (frestrictLe m)) E := measure_toMeasurable _

/-- Pushing `envLaw ρ π` forward to the first `n` rounds preserves the outer measure of every set
of histories `E`, measurable or not. -/
private theorem map_restrict_range_envLaw_apply [MeasurableSingletonClass ι]
    (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)] (π : Policy ι) (n : ℕ)
    (E : Set (range n → ι × ℝ)) :
    ((envLaw ρ π).map (Finset.restrict (range n))) E =
      envLaw ρ π (Finset.restrict (range n) ⁻¹' E) := by
  cases n with
  | zero =>
    have hE : MeasurableSet E := by
      rcases Set.eq_empty_or_nonempty E with rfl | ⟨h, hh⟩
      · exact MeasurableSet.empty
      · have huniv : E = Set.univ := Set.eq_univ_of_forall fun h' ↦ by
          have heq : h' = h := funext fun i ↦ absurd i.property (by simp)
          exact heq ▸ hh
        rw [huniv]
        exact MeasurableSet.univ
    exact Measure.map_apply (Finset.measurable_restrict (range 0)) hE
  | succ m =>
    have h : ∀ (s : Finset ℕ) (_ : s = Iic m) (F : Set (s → ι × ℝ)),
        ((envLaw ρ π).map (Finset.restrict s)) F = envLaw ρ π (Finset.restrict s ⁻¹' F) := by
      rintro _ rfl F
      rw [envLaw_def]
      exact map_frestrictLe_trajMeasure_apply (X := fun _ ↦ ι × ℝ) m F
    exact h (range (m + 1)) (Nat.range_succ_eq_Iic m) E

/-- Pushing `banditLaw ν π` forward to the first `n` rounds preserves the outer measure of every
set of `n`-round histories `E`, measurable or not. -/
theorem map_restrict_range_banditLaw_apply [MeasurableSingletonClass ι] [Countable ι]
    (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι) (n : ℕ) (E : Set (range n → ι × ℝ)) :
    ((banditLaw ν π).map (Finset.restrict (range n))) E =
      banditLaw ν π (Finset.restrict (range n) ⁻¹' E) := by
  rw [banditLaw_def]
  exact map_restrict_range_envLaw_apply (fun _ ↦ rewardKernel ν) π n E

/-- Real-valued form of `TauCeti.Bandit.map_restrict_range_banditLaw_apply`: the real measure of
any set `E` of `n`-round histories under the pushforward of `banditLaw ν π` equals the real measure
of its preimage under `banditLaw ν π`. -/
theorem map_restrict_range_banditLaw_real_apply [MeasurableSingletonClass ι] [Countable ι]
    (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι) (n : ℕ) (E : Set (range n → ι × ℝ)) :
    ((banditLaw ν π).map (Finset.restrict (range n))).real E =
      (banditLaw ν π).real (Finset.restrict (range n) ⁻¹' E) := by
  simp only [measureReal_def, map_restrict_range_banditLaw_apply]

/-- **Change of measure at a fixed budget.** For two stochastic bandits `ν` and `ν'` on finitely
many arms, any policy `π`, any horizon `n`, any set `E` of `n`-round histories (not necessarily
measurable), and any `δ ≤ 1 / 2`, if the event `Finset.restrict (range n) ω ∈ E` has probability
at least `1 - δ` under `ν` and at most `δ` under `ν'`, then
`ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) ≤ ∑ a, E_ν[T_a(n)] * klDiv (ν a) (ν' a)`.
No absolute-continuity assumption between arm reward laws is required. -/
theorem ofReal_mul_log_le_sum_lintegral_pullCount_mul_klDiv
    [MeasurableSingletonClass ι] [Fintype ι] [DecidableEq ι]
    (ν ν' : ι → ProbabilityMeasure ℝ) (π : Policy ι) (n : ℕ)
    {E : Set (range n → ι × ℝ)} {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (h : 1 - δ ≤ (banditLaw ν π).real (Finset.restrict (range n) ⁻¹' E))
    (h' : (banditLaw ν' π).real (Finset.restrict (range n) ⁻¹' E) ≤ δ) :
    ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) ≤
      ∑ a, (∫⁻ ω, (pullCount a n ω : ℝ≥0∞) ∂banditLaw ν π) *
        klDiv (ν a : Measure ℝ) (ν' a : Measure ℝ) := by
  have hm := Finset.measurable_restrict (X := fun _ : ℕ ↦ ι × ℝ) (range n)
  have : IsProbabilityMeasure ((banditLaw ν π).map (Finset.restrict (range n))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((banditLaw ν' π).map (Finset.restrict (range n))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [← klDiv_map_restrict_banditLaw]
  rw [← map_restrict_range_banditLaw_real_apply] at h h'
  exact Measure.ofReal_mul_log_le_klDiv _ _ E hδ h h'

end ChangeOfMeasure

/-! ### Gaussian bandits -/

section GaussianBandit

variable {ι : Type*}

/-- Internal shorthand for the Gaussian bandit with means `μ` and common variance `v`. Public
statements inline `fun a ↦ (gaussianReal (μ a) v).toProbabilityMeasure` directly. -/
private abbrev gaussianBandit (μ : ι → ℝ) (v : ℝ≥0) : ι → ProbabilityMeasure ℝ :=
  fun a ↦ (gaussianReal (μ a) v).toProbabilityMeasure

/-- The reward law of arm `a` in `gaussianBandit μ v` is `gaussianReal (μ a) v`. -/
private theorem gaussianBandit_apply (μ : ι → ℝ) (v : ℝ≥0) (a : ι) :
    (gaussianBandit μ v a : Measure ℝ) = gaussianReal (μ a) v :=
  (rfl)

/-- The mean reward of arm `a` in `gaussianBandit μ v` is `μ a`, for every variance `v : ℝ≥0`. -/
private theorem mean_gaussianBandit (μ : ι → ℝ) (v : ℝ≥0) (a : ι) :
    mean (gaussianBandit μ v) a = μ a := by
  rw [mean_def, gaussianBandit_apply, integral_id_gaussianReal]

/-- The suboptimality gap of arm `a` in `gaussianBandit μ v` is `max_b μ b - μ a`. -/
private theorem gap_gaussianBandit [Fintype ι] [Nonempty ι] (μ : ι → ℝ) (v : ℝ≥0) (a : ι) :
    gap (gaussianBandit μ v) a = univ.sup' univ_nonempty μ - μ a := by
  rw [gap_def, show mean (gaussianBandit μ v) = μ from funext (mean_gaussianBandit μ v)]

/-- The Lebesgue integral of the pull count equals `ENNReal.ofReal` of its Bochner integral. -/
private theorem lintegral_pullCount_eq_ofReal_integral [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι] (P : Measure (ℕ → ι × ℝ)) [IsFiniteMeasure P]
    (a : ι) (n : ℕ) :
    ∫⁻ ω, (pullCount a n ω : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ ω, (pullCount a n ω : ℝ) ∂P) := by
  have hmeas : Measurable fun ω : ℕ → ι × ℝ ↦ (pullCount a n ω : ℝ) := by fun_prop
  have hint : Integrable (fun ω ↦ (pullCount a n ω : ℝ)) P := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle : pullCount a n ω ≤ n := by
      rw [pullCount_eq_phaseCount, phaseCount_def]
      exact (card_filter_le _ _).trans_eq (by simp)
    exact_mod_cast hle
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  exact lintegral_congr fun ω ↦ (ENNReal.ofReal_natCast (pullCount a n ω)).symm

/-- Divergence decomposition over rounds for two stochastic bandits on countably many arms. -/
private theorem klDiv_map_restrict_banditLaw_sum_range [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] (ν ν' : ι → ProbabilityMeasure ℝ) (π : Policy ι)
    (n : ℕ) :
    klDiv ((banditLaw ν π).map (Finset.restrict (range n)))
        ((banditLaw ν' π).map (Finset.restrict (range n))) =
      ∑ t ∈ range n, ∫⁻ ω, klDiv (ν (ω t).1 : Measure ℝ) (ν' (ω t).1) ∂banditLaw ν π := by
  cases n with
  | zero =>
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (banditLaw ν π)
    have hc : (Finset.restrict (range 0) : (ℕ → ι × ℝ) → _) =
        fun _ ↦ Finset.restrict (range 0) ω₀ :=
      funext fun _ ↦ funext fun i ↦ absurd i.property (by simp)
    rw [hc, Measure.map_const, Measure.map_const, measure_univ, measure_univ, one_smul, klDiv_self,
      range_zero, sum_empty]
  | succ m =>
    have hIic : (Finset.restrict (Iic m) : (ℕ → ι × ℝ) → _) = frestrictLe m := (rfl)
    rw [congrArg (fun s : Finset ℕ ↦ klDiv ((banditLaw ν π).map (Finset.restrict s))
      ((banditLaw ν' π).map (Finset.restrict s))) (Nat.range_succ_eq_Iic m), hIic,
      banditLaw_def, banditLaw_def, klDiv_map_frestrictLe_envLaw]
    simp only [rewardKernel_apply]

/-- **Single-arm Gaussian divergence decomposition.** Changing the mean of a single arm `b` of a
Gaussian bandit of nonzero variance `v` on countably many arms from `μ b` to `c` produces `n`-round
relative entropy `E_μ[pullCount b n] * ((μ b - c) ^ 2 / (2 * v))`. -/
theorem klDiv_map_restrict_gaussianBandit_update [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] [DecidableEq ι] (μ : ι → ℝ) (b : ι) (c : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (π : Policy ι) (n : ℕ) :
    klDiv ((banditLaw (fun a ↦ (gaussianReal (μ a) v).toProbabilityMeasure) π).map
          (Finset.restrict (range n)))
        ((banditLaw (fun a ↦ (gaussianReal (Function.update μ b c a) v).toProbabilityMeasure)
          π).map (Finset.restrict (range n))) =
      ENNReal.ofReal
        ((∫ ω, (pullCount b n ω : ℝ) ∂banditLaw
            (fun a ↦ (gaussianReal (μ a) v).toProbabilityMeasure) π) *
          ((μ b - c) ^ 2 / (2 * v))) := by
  set ν := gaussianBandit μ v
  set ν' := gaussianBandit (Function.update μ b c) v
  have hpt (ω : ℕ → ι × ℝ) :
      ∑ t ∈ range n, klDiv (ν (ω t).1 : Measure ℝ) (ν' (ω t).1) =
        (pullCount b n ω : ℝ≥0∞) * ENNReal.ofReal ((μ b - c) ^ 2 / (2 * v)) := by
    have hterm (t : ℕ) : klDiv (ν (ω t).1 : Measure ℝ) (ν' (ω t).1) =
        if (ω t).1 = b then ENNReal.ofReal ((μ b - c) ^ 2 / (2 * v)) else 0 := by
      by_cases h : (ω t).1 = b
      · simp [ν, ν', h, Real.klDiv_gaussianReal _ _ hv]
      · simp [ν, ν', h]
    simp_rw [hterm, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      pullCount_eq_phaseCount, phaseCount_def, range_eq_Ico]
  have hg : Measurable fun a : ι ↦ klDiv (ν a : Measure ℝ) (ν' a) := measurable_of_countable _
  have hsum := (lintegral_finsetSum (range n) (μ := banditLaw ν π)
    (f := fun t ω ↦ klDiv (ν (ω t).1 : Measure ℝ) (ν' (ω t).1))
    fun t _ ↦ hg.comp (by fun_prop)).symm
  rw [klDiv_map_restrict_banditLaw_sum_range, hsum]
  simp_rw [hpt]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_pullCount_eq_ofReal_integral,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

end GaussianBandit

/-! ### Fixed-budget lower bound for Gaussian bandits -/

section FixedBudgetLower

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Among the `K - 1` arms distinct from `a₀`, some arm has expected pull count at most
`n / (K - 1)`. -/
private theorem exists_ne_integral_pullCount_le [Fintype ι] [DecidableEq ι]
    (hK : 2 ≤ Fintype.card ι) (P : Measure (ℕ → ι × ℝ)) [IsProbabilityMeasure P]
    (a₀ : ι) (n : ℕ) :
    ∃ b ≠ a₀, ∫ ω, (pullCount b n ω : ℝ) ∂P ≤ (n : ℝ) / ((Fintype.card ι : ℝ) - 1) := by
  have hcard : (univ.erase a₀).card = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ a₀), card_univ]
  have hne : (univ.erase a₀).Nonempty := card_pos.1 (by omega)
  obtain ⟨b, hb, hmin⟩ := exists_min_image (univ.erase a₀)
    (fun c ↦ ∫ ω, (pullCount c n ω : ℝ) ∂P) hne
  refine ⟨b, (mem_erase.1 hb).left, ?_⟩
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    linarith
  rw [le_div_iff₀ hpos, mul_comm]
  have hcast : ((univ.erase a₀).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
  calc ((Fintype.card ι : ℝ) - 1) * ∫ ω, (pullCount b n ω : ℝ) ∂P
      = ∑ _c ∈ univ.erase a₀, ∫ ω, (pullCount b n ω : ℝ) ∂P := by
          rw [sum_const, nsmul_eq_mul, hcast]
    _ ≤ ∑ c ∈ univ.erase a₀, ∫ ω, (pullCount c n ω : ℝ) ∂P := sum_le_sum hmin
    _ ≤ ∑ c, ∫ ω, (pullCount c n ω : ℝ) ∂P :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦
          integral_nonneg fun _ ↦ Nat.cast_nonneg _
    _ = n := Measure.sum_integral_pullCount P n

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- In the one-spike Gaussian bandit `μ = Δ · 1_{a₀}` with `Δ > 0`, the suboptimal arms are
precisely those distinct from `a₀`. -/
private theorem gap_gaussianBandit_spike_pos_iff [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (a₀ : ι) {Δ : ℝ} (hΔ : 0 < Δ) (v : ℝ≥0) (c : ι) :
    0 < gap (gaussianBandit (fun a ↦ if a = a₀ then Δ else 0) v) c ↔ c ≠ a₀ := by
  set μ : ι → ℝ := fun a ↦ if a = a₀ then Δ else 0
  have hsup : univ.sup' univ_nonempty μ = Δ := by
    refine le_antisymm (sup'_le _ _ fun a _ ↦ ?_) ?_
    · by_cases ha : a = a₀ <;> simp [μ, ha, hΔ.le]
    · have hle := le_sup' μ (mem_univ a₀)
      simpa only [μ, ite_true] using hle
  rw [gap_gaussianBandit, hsup]
  by_cases hc : c = a₀ <;> simp [μ, hc, hΔ]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- In the perturbed Gaussian bandit `μ'` with `2 * Δ` at `b ≠ a₀`, `Δ` at `a₀`, and `0` elsewhere,
arm `b` beats every other arm by at least `Δ`, and arm `a₀` is strictly suboptimal. -/
private theorem perturbed_gaussianBandit_props [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {a₀ b : ι} (hba : b ≠ a₀) {Δ : ℝ} (hΔ : 0 < Δ) (v : ℝ≥0) :
    let μ' : ι → ℝ := Function.update (fun a ↦ if a = a₀ then Δ else 0) b (2 * Δ)
    (∀ c ≠ b, μ' c + Δ ≤ μ' b) ∧ 0 < gap (gaussianBandit μ' v) a₀ := by
  intro μ'
  have hsep : ∀ c ≠ b, μ' c + Δ ≤ μ' b := by
    intro c hcb
    simp only [μ', Function.update_of_ne hcb, Function.update_self]
    by_cases hca : c = a₀ <;> simp [hca] <;> linarith
  have hgap : 0 < gap (gaussianBandit μ' v) a₀ := by
    rw [gap_gaussianBandit]
    have hle := le_sup' μ' (mem_univ b)
    simp only [μ', Function.update_self] at hle
    have ha₀ : μ' a₀ = Δ := by simp [μ', Function.update_of_ne hba.symm]
    linarith
  exact ⟨hsep, hgap⟩

/-- The misidentification probability on a one-spike Gaussian bandit `Δ · 1_{a₀}` (`Δ > 0`) equals
the pushforward probability of `{h | ψ h ≠ a₀}`. -/
private theorem map_real_ne_eq_err_spike [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (π : Policy ι) (n : ℕ) (ψ : (range n → ι × ℝ) → ι) (a₀ : ι) {Δ : ℝ} (hΔ : 0 < Δ)
    (v : ℝ≥0) :
    let μ : ι → ℝ := fun a ↦ if a = a₀ then Δ else 0
    ((banditLaw (gaussianBandit μ v) π).map (Finset.restrict (range n))).real {h | ψ h ≠ a₀} =
      (banditLaw (gaussianBandit μ v) π).real
        {ω | 0 < gap (gaussianBandit μ v) (ψ (Finset.restrict (range n) ω))} := by
  intro μ
  rw [map_restrict_range_banditLaw_real_apply]
  congr 1; ext ω
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq] using
    (gap_gaussianBandit_spike_pos_iff a₀ hΔ v _).symm

/-- Divergence bound between the one-spike Gaussian bandit `μ = Δ · 1_{a₀}` and its single-arm
perturbation `μ' = update μ b (2 * Δ)` at an arm `b ≠ a₀` with `E_μ[T_b(n)] ≤ n / (K - 1)`. -/
private theorem klDiv_spike_perturbed_le [Fintype ι] [DecidableEq ι]
    (hK : 2 ≤ Fintype.card ι) (π : Policy ι) (n : ℕ) {a₀ b : ι} (hba : b ≠ a₀)
    {v : ℝ≥0} (hv : v ≠ 0) (Δ : ℝ)
    (hbE : ∫ ω, (pullCount b n ω : ℝ) ∂banditLaw
        (gaussianBandit (fun a ↦ if a = a₀ then Δ else 0) v) π ≤
      (n : ℝ) / ((Fintype.card ι : ℝ) - 1)) :
    let μ : ι → ℝ := fun a ↦ if a = a₀ then Δ else 0
    let P := (banditLaw (gaussianBandit μ v) π).map (Finset.restrict (range n))
    let Q := (banditLaw (gaussianBandit (Function.update μ b (2 * Δ)) v) π).map
      (Finset.restrict (range n))
    klDiv P Q ≠ ∞ ∧ (klDiv P Q).toReal ≤ 2 * n * Δ ^ 2 / (((Fintype.card ι : ℝ) - 1) * v) := by
  intro μ P Q
  have : (0 : ℝ) < v := by positivity
  have hKpos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    linarith
  have hkl : klDiv P Q = ENNReal.ofReal
      ((∫ ω, (pullCount b n ω : ℝ) ∂banditLaw (gaussianBandit μ v) π) * (2 * Δ ^ 2 / v)) := by
    rw [klDiv_map_restrict_gaussianBandit_update μ b (2 * Δ) hv π n]
    have hμb : μ b = 0 := by simp [μ, hba]
    congr 2; rw [hμb]; field_simp; ring
  refine ⟨by rw [hkl]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [hkl, ENNReal.toReal_ofReal (mul_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (by positivity))]
  calc (∫ ω, (pullCount b n ω : ℝ) ∂banditLaw (gaussianBandit μ v) π) * (2 * Δ ^ 2 / v)
      ≤ (n / ((Fintype.card ι : ℝ) - 1)) * (2 * Δ ^ 2 / v) := by gcongr
    _ = 2 * n * Δ ^ 2 / (((Fintype.card ι : ℝ) - 1) * v) := by field_simp

/-- Fixed-budget Gaussian lower bound for a positive gap `Δ > 0`. -/
private theorem exists_le_measureReal_gap_pos_gaussianBandit_of_pos [Fintype ι] [Nonempty ι]
    (hK : 2 ≤ Fintype.card ι) (π : Policy ι) (n : ℕ) (ψ : (range n → ι × ℝ) → ι)
    {v : ℝ≥0} (hv : v ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ μ : ι → ℝ, (∃ a, ∀ b ≠ a, μ b + Δ ≤ μ a) ∧
      Real.exp (-(2 * n * Δ ^ 2) / ((Fintype.card ι - 1) * v)) / 4 ≤
        (banditLaw (gaussianBandit μ v) π).real
          {ω | 0 < gap (gaussianBandit μ v) (ψ (Finset.restrict (range n) ω))} := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  set μ : ι → ℝ := fun a ↦ if a = a₀ then Δ else 0
  obtain ⟨b, hba, hbE⟩ :=
    exists_ne_integral_pullCount_le hK (banditLaw (gaussianBandit μ v) π) a₀ n
  set μ' : ι → ℝ := Function.update μ b (2 * Δ)
  set P := (banditLaw (gaussianBandit μ v) π).map (Finset.restrict (range n))
  set Q := (banditLaw (gaussianBandit μ' v) π).map (Finset.restrict (range n))
  have hm := Finset.measurable_restrict (X := fun _ : ℕ ↦ ι × ℝ) (range n)
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  obtain ⟨hkl_ne, hkl_le⟩ := klDiv_spike_perturbed_le hK π n hba hv Δ hbE
  have hBH := TauCeti.half_exp_neg_klDiv_le_measureReal_add_measureReal_compl
    (P := P) (Q := Q) hkl_ne {h | ψ h ≠ a₀}
  have hexp : Real.exp (-(2 * n * Δ ^ 2) / (((Fintype.card ι : ℝ) - 1) * v)) / 2 ≤
      P.real {h | ψ h ≠ a₀} + Q.real {h | ψ h ≠ a₀}ᶜ := by
    refine le_trans ?_ hBH
    rw [neg_div]
    gcongr
  obtain ⟨hsep', hgap'⟩ := perturbed_gaussianBandit_props hba hΔ v
  have hPeq := map_real_ne_eq_err_spike π n ψ a₀ hΔ v
  have hQle : Q.real {h | ψ h ≠ a₀}ᶜ ≤ (banditLaw (gaussianBandit μ' v) π).real
      {ω | 0 < gap (gaussianBandit μ' v) (ψ (Finset.restrict (range n) ω))} := by
    rw [map_restrict_range_banditLaw_real_apply]
    refine measureReal_mono fun ω hω ↦ ?_
    have heq : ψ (Finset.restrict (range n) ω) = a₀ := by
      simpa only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hω
    simpa only [Set.mem_ofPred_eq, heq] using hgap'
  rcases le_or_gt (Real.exp (-(2 * n * Δ ^ 2) / (((Fintype.card ι : ℝ) - 1) * v)) / 4)
      ((banditLaw (gaussianBandit μ v) π).real
        {ω | 0 < gap (gaussianBandit μ v) (ψ (Finset.restrict (range n) ω))}) with hμ | hμ
  · exact ⟨μ, ⟨a₀, fun c hc ↦ by simp [μ, hc]⟩, hμ⟩
  · exact ⟨μ', ⟨b, hsep'⟩, by linarith⟩

omit [MeasurableSingletonClass ι] in
/-- With at least two arms, some arm is avoided by `ψ` with probability at least `1 / 2` under any
probability measure `P` on `n`-round histories. -/
private theorem exists_half_le_measureReal_ne [Fintype ι] (hK : 2 ≤ Fintype.card ι)
    {n : ℕ} (P : Measure (range n → ι × ℝ)) [IsProbabilityMeasure P]
    (ψ : (range n → ι × ℝ) → ι) :
    ∃ a : ι, (1 : ℝ) / 2 ≤ P.real {h | ψ h ≠ a} := by
  obtain ⟨a₀, a₁, hne⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card ι)
  have huniv : ({h | ψ h ≠ a₀} : Set (range n → ι × ℝ)) ∪ {h | ψ h ≠ a₁} = Set.univ := by
    ext h; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h0 : ψ h = a₀
    · exact Or.inr (h0.symm ▸ hne)
    · exact Or.inl h0
  have hsum : (1 : ℝ) ≤ P.real {h | ψ h ≠ a₀} + P.real {h | ψ h ≠ a₁} := by
    rw [← probReal_univ (μ := P), ← huniv]
    exact measureReal_union_le _ _
  rcases le_or_gt ((1 : ℝ) / 2) (P.real {h | ψ h ≠ a₀}) with h0 | h0
  · exact ⟨a₀, h0⟩
  · exact ⟨a₁, by linarith⟩

/-- Raising one arm of the zero Gaussian bandit by `√(v / (4 * (n + 1)))` keeps the `n`-round
relative entropy at most `1 / 8`. -/
private theorem klDiv_zero_spike_le [Finite ι] [DecidableEq ι] (π : Policy ι) (n : ℕ) (a : ι)
    {v : ℝ≥0} (hv : v ≠ 0) :
    let ε : ℝ := √((v : ℝ) / (4 * ((n : ℝ) + 1)))
    klDiv ((banditLaw (gaussianBandit (fun _ : ι ↦ (0 : ℝ)) v) π).map (Finset.restrict (range n)))
        ((banditLaw (gaussianBandit (Function.update (fun _ : ι ↦ (0 : ℝ)) a ε) v) π).map
          (Finset.restrict (range n))) ≤
      ENNReal.ofReal (1 / 8) := by
  cases nonempty_fintype ι
  intro ε
  have : (0 : ℝ) < v := by positivity
  have hεsq : ε ^ 2 = (v : ℝ) / (4 * ((n : ℝ) + 1)) := Real.sq_sqrt (by positivity)
  have hE_le : ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw (gaussianBandit (fun _ ↦ 0) v) π ≤ n := by
    calc ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw (gaussianBandit (fun _ ↦ 0) v) π
        ≤ ∑ c, ∫ ω, (pullCount c n ω : ℝ) ∂banditLaw (gaussianBandit (fun _ ↦ 0) v) π :=
          single_le_sum (f := fun c ↦
            ∫ ω, (pullCount c n ω : ℝ) ∂banditLaw (gaussianBandit (fun _ ↦ 0) v) π)
            (fun c _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) (mem_univ a)
      _ = n := Measure.sum_integral_pullCount _ n
  rw [klDiv_map_restrict_gaussianBandit_update (fun _ ↦ 0) a ε hv π n]
  refine ENNReal.ofReal_le_ofReal ?_
  have hstep : (0 - ε) ^ 2 / (2 * (v : ℝ)) = 1 / (8 * ((n : ℝ) + 1)) := by
    rw [zero_sub, neg_sq, hεsq]; field_simp; ring
  rw [hstep]
  calc (∫ ω, (pullCount a n ω : ℝ) ∂banditLaw (gaussianBandit (fun _ ↦ 0) v) π) *
          (1 / (8 * ((n : ℝ) + 1)))
      ≤ n * (1 / (8 * ((n : ℝ) + 1))) := by gcongr
    _ ≤ ((n : ℝ) + 1) * (1 / (8 * ((n : ℝ) + 1))) := by gcongr; linarith
    _ = 1 / 8 := by field_simp

/-- Fixed-budget Gaussian lower bound at `Δ = 0`, proved by perturbing the zero bandit on an arm
that `ψ` misses with probability at least `1 / 2` and applying Pinsker's inequality. -/
private theorem exists_le_measureReal_gap_pos_gaussianBandit_zero [Fintype ι] [Nonempty ι]
    (hK : 2 ≤ Fintype.card ι) (π : Policy ι) (n : ℕ) (ψ : (range n → ι × ℝ) → ι)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ μ : ι → ℝ, (∃ a, ∀ b ≠ a, μ b ≤ μ a) ∧
      (1 : ℝ) / 4 ≤ (banditLaw (gaussianBandit μ v) π).real
        {ω | 0 < gap (gaussianBandit μ v) (ψ (Finset.restrict (range n) ω))} := by
  classical
  set μ₀ : ι → ℝ := fun _ ↦ 0
  set P₀ := (banditLaw (gaussianBandit μ₀ v) π).map (Finset.restrict (range n))
  have hm := Finset.measurable_restrict (X := fun _ : ℕ ↦ ι × ℝ) (range n)
  have : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  obtain ⟨a, ha⟩ := exists_half_le_measureReal_ne hK P₀ ψ
  have : (0 : ℝ) < v := by positivity
  set ε : ℝ := √((v : ℝ) / (4 * ((n : ℝ) + 1)))
  have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
  set μ : ι → ℝ := Function.update μ₀ a ε
  set P := (banditLaw (gaussianBandit μ v) π).map (Finset.restrict (range n))
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have htv : tvDist P₀ P / 2 ≤ 1 / 4 := by
    calc tvDist P₀ P / 2
        ≤ √((1 / 8 : ℝ) / 2) :=
          TauCeti.tvDist_div_two_le_sqrt_of_klDiv_le (klDiv_zero_spike_le π n a hv)
      _ = 1 / 4 := by
          rw [show (1 / 8 : ℝ) / 2 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdiff := (abs_le.1 (abs_measureReal_sub_le_tvDist_div_two
    (μ := P₀) (ν := P) (by simp) {h | ψ h ≠ a})).right
  have hμeq : μ = fun c ↦ if c = a then ε else 0 := by
    ext c; by_cases hc : c = a <;> simp [μ, μ₀, hc]
  have hPeq : P.real {h | ψ h ≠ a} = (banditLaw (gaussianBandit μ v) π).real
      {ω | 0 < gap (gaussianBandit μ v) (ψ (Finset.restrict (range n) ω))} := by
    simpa only [P, ← hμeq] using map_real_ne_eq_err_spike π n ψ a hε v
  refine ⟨μ, ⟨a, fun b hb ↦ by simp [μ, μ₀, Function.update_of_ne hb, hε.le]⟩, ?_⟩
  linarith

/-- **Fixed-budget lower bound for Gaussian bandits.** For `K ≥ 2` arms, every policy `π`, every
horizon `n`, every recommendation `ψ` from the histories of the first `n` rounds (not necessarily
measurable), every nonzero variance `v`, and every real gap `Δ`, there is a Gaussian bandit
`a ↦ (gaussianReal (μ a) v).toProbabilityMeasure` whose best arm leads every other by at least `Δ`
and on which `ψ` names a suboptimal arm with probability at least
`Real.exp (-(2 * n * Δ ^ 2) / ((K - 1) * v)) / 4`. -/
theorem exists_le_measureReal_gap_pos_gaussianBandit [Fintype ι] [Nonempty ι]
    (hK : 2 ≤ Fintype.card ι) (π : Policy ι) (n : ℕ) (ψ : (range n → ι × ℝ) → ι)
    {v : ℝ≥0} (hv : v ≠ 0) (Δ : ℝ) :
    ∃ μ : ι → ℝ, (∃ a, ∀ b ≠ a, μ b + Δ ≤ μ a) ∧
      Real.exp (-(2 * n * Δ ^ 2) / ((Fintype.card ι - 1) * v)) / 4 ≤
        (banditLaw (fun a ↦ (gaussianReal (μ a) v).toProbabilityMeasure) π).real
          {ω | 0 < gap (fun a ↦ (gaussianReal (μ a) v).toProbabilityMeasure)
            (ψ (Finset.restrict (range n) ω))} := by
  rcases lt_trichotomy Δ 0 with hΔ | rfl | hΔ
  · obtain ⟨μ, ⟨a, ha⟩, hbound⟩ :=
      exists_le_measureReal_gap_pos_gaussianBandit_of_pos hK π n ψ hv (neg_pos.2 hΔ)
    refine ⟨μ, ⟨a, fun b hb ↦ by linarith [ha b hb]⟩, ?_⟩
    simpa only [neg_sq] using hbound
  · obtain ⟨μ, ⟨a, ha⟩, hbound⟩ :=
      exists_le_measureReal_gap_pos_gaussianBandit_zero hK π n ψ hv
    refine ⟨μ, ⟨a, fun b hb ↦ by simpa using ha b hb⟩, ?_⟩
    simpa using hbound
  · exact exists_le_measureReal_gap_pos_gaussianBandit_of_pos hK π n ψ hv hΔ

end FixedBudgetLower

/-! ### Concrete checks and sharpness examples -/

section Examples

/-- Check: at `δ = 1 / 2`, the change-of-measure lower bound vanishes. -/
example :
    ENNReal.ofReal ((1 - 2 * (1 / 2 : ℝ)) * Real.log ((1 - 1 / 2) / (1 / 2))) = 0 := by
  norm_num

/-- Check: when `ν = ν'`, the expected divergence sum is `0`. -/
example {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [DecidableEq ι]
    (ν : ι → ProbabilityMeasure ℝ) (π : Policy ι) (n : ℕ) :
    ∑ a, (∫⁻ ω, (pullCount a n ω : ℝ≥0∞) ∂banditLaw ν π) *
      klDiv (ν a : Measure ℝ) (ν a : Measure ℝ) = 0 := by
  simp

/-- Check: for `Ber(3 / 4)` vs `Ber(1 / 4)` over `n = 3` rounds with `E` = at least two successes
(`P = 27 / 32`, `Q = 5 / 32 = δ`), the change-of-measure inequality
`(11 / 16) log (27 / 5) ≤ 3 * (1 / 2) log 3` holds. -/
example : (11 / 16 : ℝ) * Real.log (27 / 5) ≤ 3 * ((1 / 2 : ℝ) * Real.log 3) := by
  have h : Real.log ((27 / 5 : ℝ) ^ 11) ≤ Real.log ((3 : ℝ) ^ 24) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

/-- Sharpness of `δ ≤ 1 / 2` in `ofReal_mul_log_le_sum_lintegral_pullCount_mul_klDiv`:
for `ν = ν' = Ber(1 / 10)` on one arm, `n = 1`, `δ = 9 / 10`, and the event that round `0`
yields reward `1`, both probability hypotheses hold (`1 / 10 ≤ 1 / 10 ≤ 9 / 10`), the expected
divergence is `0`, yet the left side is `ENNReal.ofReal ((4 / 5) * Real.log 9) > 0`. -/
example :
    let ν : Fin 1 → ProbabilityMeasure ℝ :=
      fun _ ↦ ⟨bernoulliMeasure (1 : ℝ) 0 ⟨1 / 10, by norm_num⟩, inferInstance⟩
    let π : Policy (Fin 1) := Policy.const 0
    let E : Set (range 1 → Fin 1 × ℝ) := {h | (h ⟨0, by simp⟩).2 = 1}
    1 - (9 / 10 : ℝ) ≤ (banditLaw ν π).real (Finset.restrict (range 1) ⁻¹' E) ∧
      (banditLaw ν π).real (Finset.restrict (range 1) ⁻¹' E) ≤ 9 / 10 ∧
      ¬ ENNReal.ofReal ((1 - 2 * (9 / 10 : ℝ)) * Real.log ((1 - 9 / 10) / (9 / 10))) ≤
          ∑ a, (∫⁻ ω, (pullCount a 1 ω : ℝ≥0∞) ∂banditLaw ν π) *
            klDiv (ν a : Measure ℝ) (ν a : Measure ℝ) := by
  intro ν π E
  have hpre : Finset.restrict (range 1) ⁻¹' E = (fun ω : ℕ → Fin 1 × ℝ ↦ ω 0) ⁻¹'
      (Prod.snd ⁻¹' ({1} : Set ℝ)) := rfl
  have hmeas : (banditLaw ν π).real (Finset.restrict (range 1) ⁻¹' E) = 1 / 10 := by
    have hm0 : Measurable fun ω : ℕ → Fin 1 × ℝ ↦ ω 0 := measurable_pi_apply 0
    rw [hpre, measureReal_def,
      ← Measure.map_apply hm0 (measurable_snd (measurableSet_singleton 1)),
      banditLaw_map_eval_zero_of_first_eq_dirac (Policy.const_first (0 : Fin 1)),
      Measure.map_apply measurable_prodMk_left (measurable_snd (measurableSet_singleton 1))]
    have hset : Prod.mk (0 : Fin 1) ⁻¹' (Prod.snd ⁻¹' ({1} : Set ℝ)) = {1} := rfl
    rw [hset]
    simp [ν, bernoulliMeasure]
  refine ⟨by linarith, by linarith, ?_⟩
  simp only [klDiv_self, mul_zero, sum_const_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  have hlog : (1 - 2 * (9 / 10 : ℝ)) * Real.log ((1 - 9 / 10) / (9 / 10)) =
      (4 / 5 : ℝ) * Real.log 9 := by
    have : (1 - (9 / 10 : ℝ)) / (9 / 10) = (9 : ℝ)⁻¹ := by norm_num
    rw [this, Real.log_inv]
    ring
  rw [hlog]
  exact not_le.2 (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- Sharpness of `2 ≤ Fintype.card ι` in `exists_le_measureReal_gap_pos_gaussianBandit`:
with `K = 1` arm (`Fin 1`), the gap is always `0` so the misidentification probability is `0`,
while the lower bound evaluates to `Real.exp (-x / 0) / 4 = 1 / 4`. -/
example (π : Policy (Fin 1)) (n : ℕ) (ψ : (range n → Fin 1 × ℝ) → Fin 1) (v : ℝ≥0) (Δ : ℝ) :
    ¬ ∃ μ : Fin 1 → ℝ,
        Real.exp (-(2 * n * Δ ^ 2) / ((Fintype.card (Fin 1) - 1 : ℝ) * v)) / 4 ≤
          (banditLaw (gaussianBandit μ v) π).real
            {ω | 0 < gap (gaussianBandit μ v) (ψ (Finset.restrict (range n) ω))} := by
  rintro ⟨μ, h⟩
  simp only [Fintype.card_fin, Nat.cast_one, sub_self, zero_mul, div_zero, Real.exp_zero,
    gap_eq_zero_of_subsingleton, lt_self_iff_false, Set.ofPred_false, measureReal_empty] at h
  norm_num at h

/-- Under the deterministic two-round policy playing arm `0` then arm `1` on a zero-variance
Gaussian bandit `gaussianBandit μ 0`, rounds `0` and `1` almost surely observe `(0, μ 0)` and
`(1, μ 1)`. -/
private theorem ae_twoRound_dirac (μ : Fin 2 → ℝ) :
    let π : Policy (Fin 2) := Policy.deterministic 0 (fun m _ ↦ if m = 0 then 1 else 0)
      (fun _ ↦ measurable_const)
    ∀ᵐ ω ∂banditLaw (gaussianBandit μ 0) π, ω 0 = (0, μ 0) ∧ ω 1 = (1, μ 1) := by
  intro π
  have hae0 : ∀ᵐ ω ∂banditLaw (gaussianBandit μ 0) π, ω 0 = (0, μ 0) := by
    have hmap : (banditLaw (gaussianBandit μ 0) π).map (fun ω ↦ ω 0) = Measure.dirac (0, μ 0) := by
      rw [banditLaw_map_eval_zero_of_first_eq_dirac Policy.deterministic_first,
        gaussianBandit_apply, gaussianReal_zero_var, Measure.map_dirac' measurable_prodMk_left]
    have hq : ∀ᵐ q ∂(banditLaw (gaussianBandit μ 0) π).map (fun ω ↦ ω 0), q = (0, μ 0) := by
      rw [hmap]; simp
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hq
  have hae1 : ∀ᵐ ω ∂banditLaw (gaussianBandit μ 0) π, ω 1 = (1, μ 1) := by
    have harm1 : (banditLaw (gaussianBandit μ 0) π).map (fun ω ↦ (ω 1).1) = Measure.dirac 1 := by
      have hsnd := congrArg Measure.snd
        (envLaw_map_history_arm_succ (fun _ ↦ rewardKernel (gaussianBandit μ 0)) π 0)
      have hnext : π.next 0 = Kernel.const _ (Measure.dirac (1 : Fin 2)) := by
        ext x : 1; simp [π, Kernel.deterministic_apply]
      rw [Measure.snd_map_prodMk (by fun_prop) (by fun_prop), hnext, Measure.compProd_const,
        Measure.snd_prod] at hsnd
      rw [banditLaw_def]
      exact hsnd
    have hmap : (banditLaw (gaussianBandit μ 0) π).map (fun ω ↦ ω 1) = Measure.dirac (1, μ 1) := by
      rw [banditLaw_def, envLaw_map_eval, ← banditLaw_def, harm1, Measure.dirac_compProd,
        rewardKernel_apply, gaussianBandit_apply, gaussianReal_zero_var,
        Measure.map_dirac' measurable_prodMk_left]
    have hq : ∀ᵐ q ∂(banditLaw (gaussianBandit μ 0) π).map (fun ω ↦ ω 1), q = (1, μ 1) := by
      rw [hmap]; simp
    exact ae_of_ae_map (measurable_pi_apply 1).aemeasurable hq
  exact hae0.and hae1

/-- Sharpness of `v ≠ 0` in `exists_le_measureReal_gap_pos_gaussianBandit`:
at `v = 0` (Dirac arms) on `Fin 2` with horizon `n = 2`, the policy that plays arm `0` then arm `1`
and recommends the arm with the larger observed reward never errs on any `μ`, while the lower bound
evaluates to `Real.exp (-x / 0) / 4 = 1 / 4`. -/
example (Δ : ℝ) :
    let π : Policy (Fin 2) := Policy.deterministic 0 (fun m _ ↦ if m = 0 then 1 else 0)
      (fun _ ↦ measurable_const)
    let ψ : (range 2 → Fin 2 × ℝ) → Fin 2 :=
      fun h ↦ if (h ⟨0, by simp⟩).2 < (h ⟨1, by simp⟩).2 then 1 else 0
    ¬ ∃ μ : Fin 2 → ℝ,
        Real.exp (-(2 * (2 : ℕ) * Δ ^ 2) / ((Fintype.card (Fin 2) - 1 : ℝ) * ((0 : ℝ≥0) : ℝ))) /
            4 ≤
          (banditLaw (gaussianBandit μ 0) π).real
            {ω | 0 < gap (gaussianBandit μ 0) (ψ (Finset.restrict (range 2) ω))} := by
  intro π ψ
  rintro ⟨μ, h⟩
  have hzero : (banditLaw (gaussianBandit μ 0) π).real
      {ω | 0 < gap (gaussianBandit μ 0) (ψ (Finset.restrict (range 2) ω))} = 0 := by
    rw [measureReal_eq_zero_iff (measure_ne_top _ _), ← compl_mem_ae_iff]
    filter_upwards [ae_twoRound_dirac μ] with ω ⟨h0, h1⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, ψ, Finset.restrict, h0, h1]
    have hle : gap (gaussianBandit μ 0) (if μ 0 < μ 1 then 1 else 0) = 0 := by
      rw [gap_eq_zero_iff]
      intro c
      simp only [mean_gaussianBandit]
      split_ifs with hlt <;> fin_cases c <;> simp <;> linarith
    exact hle.le
  rw [hzero] at h
  simp only [NNReal.coe_zero, mul_zero, div_zero, Real.exp_zero] at h
  norm_num at h

/-- Check: at horizon `n = 0`, the recommendation `ψ` sees the unique empty history and is constant;
`exists_le_measureReal_gap_pos_gaussianBandit` yields error probability at least `1 / 4`. -/
example {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]
    (hK : 2 ≤ Fintype.card ι) (π : Policy ι) (ψ : (range 0 → ι × ℝ) → ι)
    {v : ℝ≥0} (hv : v ≠ 0) (Δ : ℝ) :
    ∃ μ : ι → ℝ, (∃ a, ∀ b ≠ a, μ b + Δ ≤ μ a) ∧
      (1 : ℝ) / 4 ≤ (banditLaw (gaussianBandit μ v) π).real
        {ω | 0 < gap (gaussianBandit μ v) (ψ (Finset.restrict (range 0) ω))} := by
  simpa using exists_le_measureReal_gap_pos_gaussianBandit hK π 0 ψ hv Δ

/-- Check: `exists_le_measureReal_gap_pos_gaussianBandit` applies at `Δ = 0` without positivity on
`Δ`, giving a Gaussian bandit with error probability at least `1 / 4`. -/
example {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]
    (hK : 2 ≤ Fintype.card ι) (π : Policy ι) (n : ℕ) (ψ : (range n → ι × ℝ) → ι)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ μ : ι → ℝ, (∃ a, ∀ b ≠ a, μ b ≤ μ a) ∧
      (1 : ℝ) / 4 ≤ (banditLaw (gaussianBandit μ v) π).real
        {ω | 0 < gap (gaussianBandit μ v) (ψ (Finset.restrict (range n) ω))} := by
  simpa using exists_le_measureReal_gap_pos_gaussianBandit hK π n ψ hv 0

/-- Check: `klBin_one_sub_le_klBin` holds beyond `p = 1`, e.g. at `p = 2`, `q = δ = 1 / 4`. -/
example : (1 - 2 * (1 / 4 : ℝ)) * Real.log ((1 - 1 / 4) / (1 / 4)) ≤
    TauCeti.klBin 2 (1 / 4) :=
  TauCeti.klBin_one_sub_le_klBin (by norm_num) (by norm_num) le_rfl (by norm_num)

end Examples

end TauCeti.Bandit
