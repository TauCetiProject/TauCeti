/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.Asymptotics.ModerateGrowth
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Constant terms along a subgroup

Let `Γ` and `N` be subgroups of a topological group `𝒢`, with `Γ ∩ N` discrete and cocompact in the
locally compact group `N`. The *constant term* of a left `Γ`-invariant function `f` on `𝒢` along `N`
is the mean of `f` over the compact space `(Γ ∩ N) \ N`,

  `f_N(g) = ∫_{(Γ ∩ N) \ N} f(n g) dn`,

for the invariant measure of total mass one. For `𝒢 = G(𝔸_F)`, `Γ = G(F)` and `N = N_P(𝔸_F)` the
adelic points of the unipotent radical of a rational parabolic subgroup `P`, this is the constant
term of an automorphic form along `P`, and a form is cuspidal when all of these vanish for proper
`P`. For a Fuchsian group and the stabiliser of a cusp it is the zeroth Fourier coefficient there.

The definition `Subgroup.constantTerm` averages against the orbit cutoff measure of `Γ ∩ N` for a
Haar measure of `N`. It does not depend on the Haar measure (`Subgroup.constantTerm_eq_average`),
and for continuous left `Γ`-invariant `f` it is the average over any fundamental domain
(`Subgroup.constantTerm_eq_setAverage`). It can also be written as an integral against a compactly
supported probability measure on `N`, the same for all `f`
(`Subgroup.exists_isProbabilityMeasure_constantTerm_eq_integral`); regularity and growth of `f` pass
to the constant term through this formula.

## Main results

* `Subgroup.constantTerm`: the constant term of `f` along `N`.
* `Subgroup.constantTerm_comp_mul_right`: it commutes with right translation.
* `Subgroup.constantTerm_mul_left`: it is left `N`-invariant.
* `Subgroup.constantTerm_mul_left_of_map_conj_eq`: for `γ ∈ Γ`, the constant term along `γ N γ⁻¹` at
  `γ g` is the constant term along `N` at `g`. So the constant term along `N` is left invariant
  under the elements of `Γ` normalising `N` (`Subgroup.constantTerm_mul_left_of_mem_normalizer`);
  for a parabolic subgroup `P` these include the rational points of `P`.
* `Subgroup.constantTerm_constantTerm`: taking the constant term is idempotent.
* `Subgroup.constantTerm_eq_self`: a left `N`-invariant function is its own constant term. In
  particular the constant term along the trivial subgroup is the identity
  (`Subgroup.constantTerm_bot`).
* `Subgroup.continuous_constantTerm`, `TauCeti.HasModerateGrowth.constantTerm`: the constant term is
  continuous, and has moderate growth if `f` does.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), Definition 6.13.
-/

public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace Subgroup

variable {𝒢 V : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (Γ N : Subgroup 𝒢) [LocallyCompactSpace N]

/-- The **constant term** of `f` along `N`: the mean of `n ↦ f (n * g)` over `(Γ ∩ N) \ N`. It has
this meaning when `Γ ∩ N` is discrete and cocompact in `N` and `f` is continuous and left invariant
under `Γ`. The Haar measure of `N` used here does not matter, see
`Subgroup.constantTerm_eq_average`. -/
def constantTerm (f : 𝒢 → V) (g : 𝒢) : V :=
  letI : MeasurableSpace N := borel N
  haveI : BorelSpace N := ⟨rfl⟩
  ⨍ n : N, f (n * g) ∂(Γ.subgroupOf N).cutoffMeasure haar

/-- The constant term can be computed with any Haar measure on `N`. -/
theorem constantTerm_eq_average [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [μ.IsHaarMeasure] (f : 𝒢 → V) (g : 𝒢) :
    Γ.constantTerm N f g = ⨍ n : N, f (n * g) ∂(Γ.subgroupOf N).cutoffMeasure μ := by
  borelize ↥N
  have h : (haar : Measure N) = (haarScalarFactor haar μ : ℝ≥0∞) • μ :=
    (isMulLeftInvariant_eq_smul haar μ).trans (ENNReal.smul_def _ _)
  rw [constantTerm, h, Subgroup.cutoffMeasure, Measure.cutoffMeasure_smul,
    TauCeti.average_smul_measure
      (ENNReal.coe_ne_zero.mpr (haarScalarFactor_pos_of_isHaarMeasure haar μ).ne')
      ENNReal.coe_ne_top]

/-! ### Formal properties -/

variable {Γ N} in
/-- A bound for `f` on the coset `N g` bounds the constant term at `g`. -/
theorem norm_constantTerm_le {f : 𝒢 → V} {g : 𝒢} {c : ℝ} (h : ∀ n ∈ N, ‖f (n * g)‖ ≤ c) :
    ‖Γ.constantTerm N f g‖ ≤ c := by
  borelize ↥N
  set ρ := (Γ.subgroupOf N).cutoffMeasure (haar : Measure N)
  -- the normalised measure has mass at most one, whatever the mass of `ρ`
  have hρ : ((ρ univ)⁻¹ • ρ).real univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top
      (ENNReal.inv_mul_le_one (ρ univ))
  rw [constantTerm, average_eq']
  refine (norm_integral_le_of_norm_le_const (.of_forall fun n : N ↦ h n n.property)).trans ?_
  exact mul_le_of_le_one_right ((norm_nonneg _).trans (h 1 N.one_mem)) hρ

@[simp]
theorem constantTerm_zero : Γ.constantTerm N (0 : 𝒢 → V) = 0 := by
  ext g
  simp [constantTerm]

@[simp]
theorem constantTerm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
    (c : 𝕜) (f : 𝒢 → V) : Γ.constantTerm N (c • f) = c • Γ.constantTerm N f := by
  ext g
  simp only [constantTerm, average_eq', Pi.smul_apply, integral_smul]

@[simp]
theorem constantTerm_neg (f : 𝒢 → V) : Γ.constantTerm N (-f) = -Γ.constantTerm N f := by
  ext g
  simp [constantTerm]

/-- The constant term commutes with right translation. -/
theorem constantTerm_comp_mul_right (f : 𝒢 → V) (y : 𝒢) :
    Γ.constantTerm N (fun x ↦ f (x * y)) = fun g ↦ Γ.constantTerm N f (g * y) := by
  ext g
  simp only [constantTerm, mul_assoc]

section Discrete

variable [SecondCountableTopology N] [T2Space N] [DiscreteTopology (Γ.subgroupOf N)]

/-! ### Fundamental domains and transport of structure -/

variable {Γ N} in
/-- The constant term of a continuous left `Γ`-invariant function is its average over any
fundamental domain for `Γ ∩ N` in `N`. -/
theorem constantTerm_eq_setAverage [MeasurableSpace N] [BorelSpace N] {μ : Measure N}
    [μ.IsHaarMeasure] {D : Set N} (hD : IsFundamentalDomain (Γ.subgroupOf N) D μ) {f : 𝒢 → V}
    (hf : Continuous f) (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (g : 𝒢) :
    Γ.constantTerm N f g = ⨍ n in D, f (n * g) ∂μ := by
  borelize V
  have : Countable (Γ.subgroupOf N) := countable_of_discreteTopology _
  rw [constantTerm_eq_average Γ N μ]
  refine (identDistrib_cutoffMeasure_restrict hD (F := fun n : N ↦ f (n * g))
    (hf.comp (by fun_prop)).measurable fun γ n ↦ ?_).average_eq
  simpa [Subgroup.smul_def, mul_assoc] using hinv γ (mem_subgroupOf.mp γ.property) (n * g)

/-- **Transport of structure.** An isomorphism `e` of topological groups carrying `Γ` to `Γ'` and
`N` to `N'` carries the constant term of `f ∘ e` along `N` to the constant term of `f` along
`N'`. -/
theorem constantTerm_map_continuousMulEquiv {𝒢' : Type*} [Group 𝒢'] [TopologicalSpace 𝒢']
    [IsTopologicalGroup 𝒢'] (e : 𝒢 ≃ₜ* 𝒢') {Γ' N' : Subgroup 𝒢'} [LocallyCompactSpace N']
    (hΓ : Γ.map (e : 𝒢 →* 𝒢') = Γ') (hN : N.map (e : 𝒢 →* 𝒢') = N') {f : 𝒢' → V}
    (hf : Continuous f) (hinv : ∀ γ ∈ Γ', ∀ x, f (γ * x) = f x) (g : 𝒢) :
    Γ'.constantTerm N' f (e g) = Γ.constantTerm N (f ∘ e) g := by
  subst hΓ hN
  borelize ↥N ↥(N.map (e : 𝒢 →* 𝒢')) V
  let eN : N ≃ₜ* N.map (e : 𝒢 →* 𝒢') := e.subgroupMap N
  have he (n : N) : (eN n : 𝒢') = e n := e.coe_subgroupMap_apply N n
  have := eN.toHomeomorph.symm.isEmbedding.secondCountableTopology
  have := eN.toHomeomorph.symm.isEmbedding.t2Space
  -- `e` restricts to a bijection of the discrete subgroups, preserving counting measure
  let σ : Γ.subgroupOf N ≃ (Γ.map (e : 𝒢 →* 𝒢')).subgroupOf (N.map (e : 𝒢 →* 𝒢')) :=
    eN.toEquiv.subtypeEquiv fun n ↦ by simp [mem_subgroupOf, he]
  have : Countable (Γ.subgroupOf N) := countable_of_discreteTopology _
  have : Countable ((Γ.map (e : 𝒢 →* 𝒢')).subgroupOf (N.map (e : 𝒢 →* 𝒢'))) :=
    σ.symm.injective.countable
  let σm : Γ.subgroupOf N ≃ᵐ (Γ.map (e : 𝒢 →* 𝒢')).subgroupOf (N.map (e : 𝒢 →* 𝒢')) :=
    ⟨σ, measurable_of_countable _, measurable_of_countable _⟩
  have hσ : MeasurePreserving σm count count := σ.measurePreserving_count
  let T : N ≃ᵐ N.map (e : 𝒢 →* 𝒢') := eN.toHomeomorph.toMeasurableEquiv
  have hT (l : Γ.subgroupOf N) (n : N) : T (l • n) = σm l • T n := map_mul eN (l : N) n
  -- compare the Haar measure `μ` of `N` with its image, a Haar measure of `N'`
  let μ : Measure N := haar
  have : (μ.map T).IsHaarMeasure := eN.isHaarMeasure_map μ
  have : HasOrbitCutoff (count : Measure ((Γ.map (e : 𝒢 →* 𝒢')).subgroupOf
      (N.map (e : 𝒢 →* 𝒢')))) (N.map (e : 𝒢 →* 𝒢')) :=
    hσ.map_eq ▸ ((isOrbitCutoff_orbitCutoff (count : Measure (Γ.subgroupOf N))).map
      σm.measurable T hT).hasOrbitCutoff
  rw [constantTerm_eq_average _ _ (μ.map T), constantTerm_eq_average _ _ μ]
  refine ((identDistrib_cutoffMeasure_comp hσ ⟨T.measurable, rfl⟩ hT (F := fun n ↦ f (n * e g))
    (hf.comp (by fun_prop)).measurable fun γ n ↦ ?_).average_eq.symm).trans ?_
  · simpa [Subgroup.smul_def, mul_assoc] using hinv γ (mem_subgroupOf.mp γ.property) (n * e g)
  · refine congrArg (fun F : N → V ↦ ⨍ n, F n ∂(Γ.subgroupOf N).cutoffMeasure μ)
      (funext fun n ↦ ?_)
    simp [show ((T n : N.map (e : 𝒢 →* 𝒢')) : 𝒢') = e n from he n]

/-- **Constant terms along conjugate subgroups.** For `γ ∈ Γ` and `N' = γ N γ⁻¹`, the constant term
along `N'` at `γ g` is the constant term along `N` at `g`. -/
theorem constantTerm_mul_left_of_map_conj_eq {γ : 𝒢} (hγ : γ ∈ Γ) {N' : Subgroup 𝒢}
    [LocallyCompactSpace N'] (hN : N.map (MulAut.conj γ) = N') {f : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (g : 𝒢) :
    Γ.constantTerm N' f (γ * g) = Γ.constantTerm N f g := by
  let c : 𝒢 ≃ₜ* 𝒢 :=
    { MulAut.conj γ with
      continuous_toFun := IsTopologicalGroup.continuous_conj γ
      continuous_invFun := (IsTopologicalGroup.continuous_conj γ⁻¹).congr fun x ↦ by simp }
  have hΓ : Γ.map (c : 𝒢 →* 𝒢) = Γ := mem_normalizer_iff_map_conj_eq.mp (le_normalizer hγ)
  have h := constantTerm_map_continuousMulEquiv Γ N c hΓ hN hf hinv (g * γ)
  have hc (x : 𝒢) : c x = γ * x * γ⁻¹ := MulAut.conj_apply γ x
  -- by left invariance, conjugating the variable of `f` is a right translation
  have hfc : f ∘ c = fun x ↦ f (x * γ⁻¹) := funext fun x ↦ by
    rw [Function.comp_apply, hc, mul_assoc, hinv γ hγ]
  rw [hfc, constantTerm_comp_mul_right, hc] at h
  simpa [mul_assoc] using h

/-- The constant term along `N` is left invariant under the elements of `Γ` normalising `N`. -/
theorem constantTerm_mul_left_of_mem_normalizer {γ : 𝒢} (hγ : γ ∈ Γ)
    (hN : γ ∈ normalizer (N : Set 𝒢)) {f : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (g : 𝒢) :
    Γ.constantTerm N f (γ * g) = Γ.constantTerm N f g :=
  constantTerm_mul_left_of_map_conj_eq Γ N hγ (mem_normalizer_iff_map_conj_eq.mp hN) hf hinv g

/-! ### Invariance under `N` -/

/-- The constant term along `N` is left `N`-invariant. -/
theorem constantTerm_mul_left {n : 𝒢} (hn : n ∈ N) {f : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (g : 𝒢) :
    Γ.constantTerm N f (n * g) = Γ.constantTerm N f g := by
  borelize ↥N V
  let μ : Measure N := haar
  simp only [constantTerm_eq_average Γ N μ]
  by_cases hfin : IsFiniteMeasure ((Γ.subgroupOf N).cutoffMeasure μ)
  · have : Countable (Γ.subgroupOf N) := countable_of_discreteTopology _
    -- `N` has a discrete subgroup of finite covolume, so it is unimodular
    have := (Γ.subgroupOf N).isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure (μ := μ)
    have h := (identDistrib_cutoffMeasure_mul_right (ν := (count : Measure (Γ.subgroupOf N)))
      (μ := μ) (⟨n, hn⟩ : N) (F := fun n : N ↦ f (n * g)) (hf.comp (by fun_prop)).measurable
      fun γ n ↦ by
        simpa [Subgroup.smul_def, mul_assoc] using
          hinv γ (mem_subgroupOf.mp γ.property) (n * g)).average_eq
    simpa only [coe_mul, mul_assoc] using h
  · -- averages for an infinite measure are zero
    simp [average_eq, measureReal_def, not_isFiniteMeasure_iff.mp hfin]

/-- Taking the constant term along `N` twice is the same as taking it once. -/
theorem constantTerm_constantTerm {f : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) :
    Γ.constantTerm N (Γ.constantTerm N f) = Γ.constantTerm N f := by
  borelize ↥N
  ext g
  let μ : Measure N := haar
  rw [constantTerm_eq_average Γ N μ (Γ.constantTerm N f)]
  simp only [constantTerm_mul_left Γ N (Subtype.property _) hf hinv g]
  by_cases hV : CompleteSpace V
  · by_cases hfin : IsFiniteMeasure ((Γ.subgroupOf N).cutoffMeasure μ)
    · exact average_const _ _
    · simp [constantTerm_eq_average Γ N μ, average_eq, measureReal_def,
        not_isFiniteMeasure_iff.mp hfin]
  · -- integrals with values in an incomplete space are zero
    simp [constantTerm_eq_average Γ N μ, average_eq, integral_of_not_completeSpace hV]

/-! ### Compact quotients -/

variable [CompactSpace (N ⧸ Γ.subgroupOf N)]

omit [SecondCountableTopology N] [T2Space N] [DiscreteTopology (Γ.subgroupOf N)] in
/-- A compact subset of `N` meets every coset of `Γ ∩ N`. -/
private theorem exists_isCompact_subgroupOf_mul_eq_univ_of_compactSpace :
    ∃ C : Set N, IsCompact C ∧ (Γ.subgroupOf N : Set N) * C = univ := by
  obtain ⟨K, hK, hKΛ⟩ := (QuotientGroup.compactSpace_iff_exists_isCompact_mul_eq_univ
    (Γ := Γ.subgroupOf N)).mp inferInstance
  exact ⟨K⁻¹, hK.inv, by rw [← inv_univ, ← hKΛ, mul_inv_rev, inv_coe_set]⟩

/-- **The constant term as an integral over a compact set.** There are a compact set `C ⊆ N` and a
probability measure `ρ` on `N` carried by `C` such that `f_N(g) = ∫ f (n * g) dρ(n)` for all
continuous left `Γ`-invariant functions `f`. -/
theorem exists_isProbabilityMeasure_constantTerm_eq_integral.{w} [MeasurableSpace N]
    [BorelSpace N] :
    ∃ (C : Set N) (ρ : Measure N), IsCompact C ∧ IsProbabilityMeasure ρ ∧ (∀ᵐ n ∂ρ, n ∈ C) ∧
      ∀ {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : 𝒢 → V}, Continuous f →
        (∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) → ∀ g,
          Γ.constantTerm N f g = ∫ n, f (n * g) ∂ρ := by
  obtain ⟨C, hC, hΛC⟩ := exists_isCompact_subgroupOf_mul_eq_univ_of_compactSpace Γ N
  obtain ⟨D, hDC, hDm, hD⟩ :=
    (Γ.subgroupOf N).exists_isFundamentalDomain_subset_of_isCompact hC hΛC
  have : Countable (Γ.subgroupOf N) := countable_of_discreteTopology _
  let μ : Measure N := haar
  have hμ₀ : μ D ≠ 0 := (hD μ).measure_ne_zero (NeZero.ne μ)
  have hμ : μ D ≠ ∞ := ((measure_mono hDC).trans_lt hC.measure_lt_top).ne
  refine ⟨C, (μ D)⁻¹ • μ.restrict D, hC, ⟨?_⟩, ?_, fun hf hinv g ↦ ?_⟩
  · simp [ENNReal.inv_mul_cancel hμ₀ hμ]
  · exact Measure.ae_smul_measure ((ae_restrict_mem hDm).mono fun n hn ↦ hDC hn) _
  · rw [constantTerm_eq_setAverage (hD μ) hf hinv, setAverage_eq']

variable {Γ N} in
omit [NormedSpace ℝ V] in
/-- A continuous left `Γ`-invariant function is integrable over `(Γ ∩ N) \ N`. -/
private theorem integrable_cutoffMeasure_subgroupOf [MeasurableSpace N] [BorelSpace N]
    {μ : Measure N} [μ.IsHaarMeasure] {f : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (g : 𝒢) :
    Integrable (fun n : N ↦ f (n * g)) ((Γ.subgroupOf N).cutoffMeasure μ) := by
  obtain ⟨C, hC, hΛC⟩ := exists_isCompact_subgroupOf_mul_eq_univ_of_compactSpace Γ N
  exact (Γ.subgroupOf N).integrable_cutoffMeasure_of_isCompact hC hΛC (by fun_prop)
    fun γ hγ n ↦ by simpa [mul_assoc] using hinv γ (mem_subgroupOf.mp hγ) (n * g)

/-- The constant term is additive on continuous left `Γ`-invariant functions. -/
theorem constantTerm_add {f f' : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (hf' : Continuous f')
    (hinv' : ∀ γ ∈ Γ, ∀ x, f' (γ * x) = f' x) :
    Γ.constantTerm N (f + f') = Γ.constantTerm N f + Γ.constantTerm N f' := by
  borelize ↥N
  ext g
  simp only [Pi.add_apply, constantTerm_eq_average Γ N haar, average_eq]
  rw [integral_add (integrable_cutoffMeasure_subgroupOf hf hinv g)
    (integrable_cutoffMeasure_subgroupOf hf' hinv' g), smul_add]

/-- The constant term is subtractive on continuous left `Γ`-invariant functions. -/
theorem constantTerm_sub {f f' : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (hf' : Continuous f')
    (hinv' : ∀ γ ∈ Γ, ∀ x, f' (γ * x) = f' x) :
    Γ.constantTerm N (f - f') = Γ.constantTerm N f - Γ.constantTerm N f' := by
  rw [sub_eq_add_neg, constantTerm_add Γ N hf hinv hf'.neg fun γ hγ x ↦ by simp [hinv' γ hγ x],
    constantTerm_neg, sub_eq_add_neg]

/-- A constant function is its own constant term. -/
@[simp]
theorem constantTerm_const [CompleteSpace V] (c : V) :
    Γ.constantTerm N (fun _ ↦ c) = fun _ ↦ c := by
  borelize ↥N
  exact funext fun _ ↦ average_const _ _

variable {Γ N} in
/-- A left `N`-invariant function is its own constant term along `N`. -/
theorem constantTerm_eq_self [CompleteSpace V] {f : 𝒢 → V} (hf : ∀ n ∈ N, ∀ x, f (n * x) = f x) :
    Γ.constantTerm N f = f := by
  ext g
  have h : Γ.constantTerm N f g = Γ.constantTerm N (fun _ ↦ f g) g := by
    simp only [constantTerm]
    exact congrArg _ (funext fun n ↦ hf n n.property g)
  rw [h, constantTerm_const]

/-- The constant term of a continuous left `Γ`-invariant function is continuous. -/
theorem continuous_constantTerm {f : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) : Continuous (Γ.constantTerm N f) := by
  borelize ↥N
  obtain ⟨C, hC, hΛC⟩ := exists_isCompact_subgroupOf_mul_eq_univ_of_compactSpace Γ N
  simp only [funext (constantTerm_eq_average Γ N haar f), average_eq]
  refine ((Γ.subgroupOf N).continuous_integral_cutoffMeasure_of_isCompact hC hΛC
    (f := fun g n ↦ f (n * g)) (by fun_prop) fun g γ hγ n ↦ ?_).const_smul _
  simpa [mul_assoc] using hinv γ (mem_subgroupOf.mp hγ) (n * g)

end Discrete

/-- The constant term along the trivial subgroup is the identity. -/
theorem constantTerm_bot [CompleteSpace V] (f : 𝒢 → V) : Γ.constantTerm ⊥ f = f :=
  constantTerm_eq_self fun n hn x ↦ by rw [mem_bot.mp hn, one_mul]

end Subgroup

/-- **Moderate growth of constant terms.** Let `H` be a nonnegative height such that left
multiplication by a compact set raises `H` by at most a constant factor. If a continuous left
`Γ`-invariant function has moderate growth for `H`, so does its constant term along `N`. -/
theorem TauCeti.HasModerateGrowth.constantTerm {𝒢 V : Type*} [Group 𝒢] [TopologicalSpace 𝒢]
    [IsTopologicalGroup 𝒢] [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ N : Subgroup 𝒢}
    [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
    [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)] {H : 𝒢 → ℝ}
    (hH : ∀ x, 0 ≤ H x)
    (hmul : ∀ C : Set 𝒢, IsCompact C → ∃ c : ℝ, ∀ k ∈ C, ∀ x, H (k * x) ≤ c * H x)
    {f : 𝒢 → V} (hg : HasModerateGrowth H f) (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) : HasModerateGrowth H (Γ.constantTerm N f) := by
  borelize ↥N
  obtain ⟨C, ρ, hC, _, hρC, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  obtain ⟨c, hc⟩ := hmul _ (hC.image continuous_subtypeVal)
  obtain ⟨r, hr, A, hA, hfA⟩ := hasModerateGrowth_iff.mp hg
  refine hasModerateGrowth_iff.mpr ⟨r, hr, A * max c 0 ^ r, by positivity, fun g ↦ ?_⟩
  rw [hρ hf hinv]
  refine (norm_integral_le_of_norm_le_const (C := A * max c 0 ^ r * H g ^ r) ?_).trans_eq (by simp)
  filter_upwards [hρC] with n hn
  -- on `C` the height of `n * g` is at most `max c 0 * H g`
  have h : H (n * g) ≤ max c 0 * H g := (hc n (mem_image_of_mem _ hn) g).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hH g))
  calc
    ‖f (n * g)‖ ≤ A * H (n * g) ^ r := hfA _
    _ ≤ A * (max c 0 * H g) ^ r := by gcongr; exact hH _
    _ = A * max c 0 ^ r * H g ^ r := by
      rw [Real.mul_rpow (le_max_right _ _) (hH g), mul_assoc]
