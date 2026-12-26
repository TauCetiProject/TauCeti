/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Extension
public import TauCeti.Analysis.Distribution.Mass.Normal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Distribution.TestFunction.Separable
import TauCeti.Analysis.Normed.Module.Alternating.SecondCountable
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Measurable families of currents

Let `Ω` be an open set of a real normed space `E`, and let `a ↦ T a` be a family of continuous
linear functionals on the test functions `𝓓^{n}(Ω, F)`, indexed by a measurable space. The family
is **weakly measurable** if `a ↦ T a φ` is measurable for every test function `φ`. This file shows
that Borel restriction, in particular restriction to a sublevel set, preserves weak measurability,
and that the mass is a measurable function of the parameter. These facts are what makes it
possible to integrate over the parameter, for instance over the level at which a current is sliced.

If `F` is second countable, the test functions with support in a fixed compact set form a second
countable space, so the supremum defining a mass can be taken over one countable set of tests which
does not depend on the functional. The Borel restriction `T a ⌞ A` to an open set `A` is the limit
of `T a (fᵢ φ)` for smooth `fᵢ` increasing to the indicator of `A`, and the general measurable set
is reached by a `π`-`λ` argument.

## Main declarations

* `Distribution.exists_countable_localMass_eq_biSup`: a countable set of tests which computes the
  mass in `U` of every continuous linear functional.
* `Distribution.exists_countable_forall_eq_imp_eq`: countably many tests determine a continuous
  linear functional.
* `Distribution.measurable_localMass`, `Distribution.measurable_mass`: the mass of a weakly
  measurable family is measurable.
* `Distribution.measurableSet_hasLocallyFiniteMass`, `Distribution.measurableSet_isNormal`: the
  parameters at which a weakly measurable family has locally finite mass, or is a normal current,
  form a measurable set.
* `Distribution.measurable_massRestrict_apply`: Borel restriction to a fixed set preserves weak
  measurability.
* `Distribution.measurable_massRestrict_lt_apply`: the restriction `(T a ⌞ {u < t}) φ` to a sublevel
  set is jointly measurable in `(a, t)`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Filter TestFunction
open scoped ENNReal Distributions Topology ContDiff

namespace Distribution

variable {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-! ### Measurability of the mass -/


/-- **A countable set of tests computes the mass.** For second countable `F` there is a countable
set `D` of test functions, supported in `U` and bounded by `1`, such that the mass in `U` of every
continuous linear functional `T` is the supremum of `‖T φ‖ₑ` over `φ ∈ D`. -/
theorem exists_countable_localMass_eq_biSup [SecondCountableTopology F] (U : Set E) :
    ∃ D : Set 𝓓^{n}(Ω, F), D.Countable ∧ (∀ φ ∈ D, tsupport φ ⊆ U ∧ ∀ x, ‖φ x‖ ≤ 1) ∧
      ∀ T : 𝓓^{n}(Ω, F) →L[ℝ] ℝ, localMass T U = ⨆ φ ∈ D, ‖T φ‖ₑ := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · refine ⟨∅, countable_empty, by simp, fun T => ?_⟩
    have h : localMass T U ≤ 0 := localMass_le_iff.2 fun φ _ _ => by
      simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE]
    simpa using h
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  obtain ⟨K, hKc, hKΩ, -, hKsup⟩ :=
    Ω.isOpen.exists_monotone_isCompact_subset_forall_isCompact_subset_exists_subset
  let Kc (j : ℕ) : Compacts E := ⟨K j, hKc j⟩
  have hK (j : ℕ) : (Kc j : Set E) ⊆ Ω := hKΩ j
  let S (j : ℕ) : Set 𝓓^{n}_{Kc j}(E, F) := {f | tsupport f ⊆ U ∧ ∀ x, ‖f x‖ ≤ 1}
  choose c hc hcd using fun j => exists_countable_dense (S j)
  refine ⟨⋃ j, (fun f : S j => ofSupportedIn (hK j) f) '' c j,
    countable_iUnion fun j => (hc j).image _, ?_, fun T => le_antisymm ?_ ?_⟩
  · simp only [mem_iUnion, mem_image]
    rintro _ ⟨j, f, -, rfl⟩
    exact f.property
  · refine localMass_le_iff.2 fun φ hφU hφ => ?_
    obtain ⟨j, hφK⟩ := hKsup _ φ.hasCompactSupport φ.tsupport_subset
    let f : S j := ⟨.of_support_subset φ.contDiff ((subset_tsupport φ).trans hφK), hφU, hφ⟩
    have hf : ofSupportedIn (hK j) f.val = φ := by ext x; rfl
    have hcl : IsClosed {g : S j | ‖T (ofSupportedIn (hK j) g.val)‖ₑ ≤
        ⨆ φ ∈ ⋃ j, (fun f : S j => ofSupportedIn (hK j) f.val) '' c j, ‖T φ‖ₑ} :=
      isClosed_le (continuous_eNorm.comp (T.continuous.comp
        ((continuous_ofSupportedIn (hK j)).comp continuous_subtypeVal))) continuous_const
    have hall := closure_minimal (s := c j) (fun g hg =>
      le_iSup₂ (f := fun φ _ => ‖T φ‖ₑ) (ofSupportedIn (hK j) g.val)
        (mem_iUnion.2 ⟨j, mem_image_of_mem _ hg⟩)) hcl (hcd j f)
    simpa only [mem_ofPred_eq, hf] using hall
  · simp only [iSup_le_iff, mem_iUnion, mem_image]
    rintro _ ⟨j, f, -, rfl⟩
    exact enorm_le_localMass f.property.1 f.property.2

/-- Countably many test functions separate the continuous linear functionals: there is a countable
set of tests such that two functionals which agree on it are equal. -/
theorem exists_countable_forall_eq_imp_eq [SecondCountableTopology F] :
    ∃ D : Set 𝓓^{n}(Ω, F), D.Countable ∧
      ∀ T S : 𝓓^{n}(Ω, F) →L[ℝ] ℝ, (∀ φ ∈ D, T φ = S φ) → T = S := by
  obtain ⟨D, hD, -, h⟩ := exists_countable_localMass_eq_biSup (Ω := Ω) (n := n) (F := F) univ
  refine ⟨D, hD, fun T S hTS ↦ sub_eq_zero.1 ?_⟩
  have h0 : mass (T - S) = 0 := by
    rw [← localMass_univ, h (T - S)]
    simp +contextual [hTS]
  ext φ
  simpa using congrFun ((mass_eq_zero_iff (T - S)).1 h0) φ

variable {T : α → 𝓓^{n}(Ω, F) →L[ℝ] ℝ}

/-- The mass in `U` of a weakly measurable family of functionals is measurable. -/
theorem measurable_localMass [SecondCountableTopology F] (hT : ∀ φ, Measurable fun a => T a φ)
    (U : Set E) : Measurable fun a => localMass (T a) U := by
  obtain ⟨D, hD, -, hDT⟩ := exists_countable_localMass_eq_biSup (Ω := Ω) (n := n) (F := F) U
  simp_rw [hDT]
  exact .biSup D hD fun φ _ => (hT φ).eNorm

/-- The mass of a weakly measurable family of functionals is measurable. -/
theorem measurable_mass [SecondCountableTopology F] (hT : ∀ φ, Measurable fun a => T a φ) :
    Measurable fun a => mass (T a) := by
  simpa using measurable_localMass hT univ

/-- The parameters at which a weakly measurable family has locally finite mass form a measurable
set. -/
theorem measurableSet_hasLocallyFiniteMass [SecondCountableTopology F]
    (hT : ∀ φ, Measurable fun a => T a φ) :
    MeasurableSet {a | HasLocallyFiniteMass (T a)} := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · have h (a : α) : HasLocallyFiniteMass (T a) := hasLocallyFiniteMass_of_mass_ne_top (T a) <| by
      simp [mass_eq_zero_of_not_finiteDimensional hE]
    simp [h]
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  obtain ⟨K, hKc, hK, -, hKsup⟩ :=
    Ω.isOpen.exists_monotone_isCompact_subset_forall_isCompact_subset_exists_subset
  have h : {a | HasLocallyFiniteMass (T a)} =
      ⋂ j, {a | localMass (T a) (K j) ≠ ⊤} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, hasLocallyFiniteMass_iff_localMass_ne_top]
    refine ⟨fun h j => h _ (hKc j) (hK j), fun h C hC hCΩ => ?_⟩
    obtain ⟨j, hj⟩ := hKsup C hC hCΩ
    exact ne_top_of_le_ne_top (h j) (localMass_mono hj)
  rw [h]
  exact .iInter fun j => (measurable_localMass hT _) (measurableSet_singleton ⊤).compl

/-- The parameters at which a weakly measurable family of currents is normal form a measurable
set. -/
theorem measurableSet_isNormal [SecondCountableTopology F] {k : ℕ}
    {T : α → 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} (hT : ∀ φ, Measurable fun a => T a φ) :
    MeasurableSet {a | IsNormal (T a)} := by
  have hfin {j : ℕ} {S : α → 𝓓(Ω, E [⋀^Fin j]→L[ℝ] F) →L[ℝ] ℝ}
      (hS : ∀ φ, Measurable fun a => S a φ) : MeasurableSet {a | mass (S a) ≠ ⊤} := by
    by_cases hE : FiniteDimensional ℝ E
    · exact measurable_mass hS (measurableSet_singleton ⊤).compl
    · simp [mass_eq_zero_of_not_finiteDimensional hE]
  cases k with
  | zero => simpa only [isNormal_finZero_iff] using hfin hT
  | succ k =>
    simp only [isNormal_succ_iff, ofPred_and]
    exact (hfin hT).inter (hfin fun φ => hT (extDerivCLM φ))

/-! ### Measurability of the Borel restriction -/

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]

private theorem measurable_indicator_massRestrict_apply_of_isOpen [SecondCountableTopology F]
    [FiniteDimensional ℝ E] (hT : ∀ φ, Measurable fun a => T a φ) {A : Set Ω} (hA : IsOpen A)
    (φ : 𝓓^{n}(Ω, F)) :
    Measurable ({a | HasLocallyFiniteMass (T a)}.indicator
      fun a => massRestrict (T a) hA.measurableSet φ) := by
  set s : Set α := {a | HasLocallyFiniteMass (T a)}
  have hs : MeasurableSet s := measurableSet_hasLocallyFiniteMass hT
  obtain ⟨f, hf, hfs, hfr⟩ :=
    (Ω.isOpen.isOpenMap_subtypeVal A hA).exists_contDiff_support_eq (n := n)
  have hfA : A = {x : Ω | 0 < f x} := by
    refine Set.ext fun x => ?_
    have hx : (x : E) ∈ Function.support f ↔ x ∈ A := by simp [hf]
    have h0 : 0 ≤ f x := (hfr (mem_range_self _)).1
    rw [← hx, Function.mem_support, mem_ofPred, h0.lt_iff_ne']
  refine measurable_of_tendsto_metrizable (f := fun (i : ℕ) => s.indicator fun a =>
    T a (TestFunction.smulLeftCLM _ _ _ (fun x => Real.smoothTransition ((i + 1) * f x)) φ))
    (fun i => (hT _).indicator hs) (tendsto_pi_nhds.2 fun a => ?_)
  by_cases ha : a ∈ s
  · simp only [indicator_of_mem ha]
    refine tendsto_apply_smulLeftCLM_massRestrict (T := T a) (C := 1) ha _
      (fun i => Real.smoothTransition.contDiff.comp (contDiff_const.mul hfs))
      (fun i x _ => Real.smoothTransition.abs_le_one _) (fun x => ?_) φ
    simpa [← hfA] using Real.smoothTransition.tendsto_indicator (fun y : Ω => f y) 0 x
  · simp [indicator_of_notMem ha]

/-- **Borel restriction preserves weak measurability.** If `a ↦ T a φ` is measurable for every test
function `φ`, then so is `a ↦ (T a ⌞ A) φ`, for every measurable `A ⊆ Ω`. -/
theorem measurable_massRestrict_apply [SecondCountableTopology F]
    (hT : ∀ φ, Measurable fun a => T a φ) {A : Set Ω} (hA : MeasurableSet A) (φ : 𝓓^{n}(Ω, F)) :
    Measurable fun a => massRestrict (T a) hA φ := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE]
  set s : Set α := {a | HasLocallyFiniteMass (T a)}
  have hs : MeasurableSet s := measurableSet_hasLocallyFiniteMass hT
  -- Off `s`, every restriction is zero.
  have hoff {B : Set Ω} (hB : MeasurableSet B) :
      s.indicator (fun a => massRestrict (T a) hB φ) = fun a => massRestrict (T a) hB φ :=
    indicator_eq_self.2 fun a ha => by
      by_contra has
      have h0 : massRestrict (T a) hB = 0 := massRestrict_eq_zero hB (by
        simp [massMeasure_of_not_hasLocallyFiniteMass (T := T a) has])
      exact ha (by simp [h0])
  induction A, hA using MeasurableSpace.induction_on_inter
    (BorelSpace.measurable_eq (X := Ω)) isPiSystem_isOpen with
  | empty => simp [massRestrict_eq_zero MeasurableSet.empty measure_empty]
  | basic A hA =>
    rw [← hoff]
    exact measurable_indicator_massRestrict_apply_of_isOpen hT hA φ
  | compl A hA ih =>
    rw [← hoff]
    have h : s.indicator (fun a => massRestrict (T a) hA.compl φ) =
        s.indicator fun a => T a φ - massRestrict (T a) hA φ :=
      indicator_congr fun a ha =>
        eq_sub_of_add_eq' (massRestrict_add_massRestrict_compl_apply (T := T a) ha hA φ)
    rw [h]
    exact ((hT φ).sub ih).indicator hs
  | iUnion A hd hA ih =>
    have hU (N : ℕ) : MeasurableSet (accumulate A N) := by
      rw [accumulate_def]
      exact .biUnion (to_countable _) fun i _ => hA i
    refine measurable_of_tendsto_metrizable (f := fun N a => massRestrict (T a) (hU N) φ)
      (fun N => ?_) (tendsto_pi_nhds.2 fun a => tendsto_massRestrict_apply hU (.iUnion hA)
        (ae_of_all _ fun x => ?_) φ)
    · induction N with
      | zero => simpa only [accumulate_zero_nat] using ih 0
      | succ N ihN =>
        simp only [accumulate_succ, massRestrict_union (hU N) (hA (N + 1))
          (disjoint_accumulate hd N.lt_succ_self), add_apply]
        exact ihN.add (ih (N + 1))
    · by_cases hx : x ∈ ⋃ i, A i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        filter_upwards [eventually_ge_atTop i] with N hN
        simpa only [hx, iff_true] using mem_accumulate.2 ⟨i, hN, hi⟩
      · exact .of_forall fun N => by
          simpa only [hx, iff_false] using fun h => hx (accumulate_subset_iUnion N h)

/-- **Joint measurability of restrictions to sublevel sets.** If `a ↦ T a φ` is measurable for every
test function `φ` and `u` is measurable, then `(T a ⌞ {u < t}) φ` is measurable in `(a, t)`. -/
theorem measurable_massRestrict_lt_apply [SecondCountableTopology F]
    (hT : ∀ φ, Measurable fun a => T a φ) {u : Ω → ℝ} (hu : Measurable u) (φ : 𝓓^{n}(Ω, F)) :
    Measurable fun p : α × ℝ =>
      massRestrict (T p.1) (measurableSet_lt hu (measurable_const (a := p.2))) φ := by
  -- The levels `(⌈(m + 1) t⌉ - 1) / (m + 1)` increase to `t` from below, and take countably many
  -- values.
  let q (m : ℕ) (z : ℤ) : ℝ := (z - 1) / (m + 1)
  have hq (m : ℕ) (t : ℝ) : t - 1 / (m + 1) ≤ q m ⌈(m + 1) * t⌉ ∧ q m ⌈(m + 1) * t⌉ < t := by
    have hm : (0 : ℝ) < m + 1 := m.cast_add_one_pos
    constructor
    · rw [le_div_iff₀ hm, sub_mul, one_div_mul_cancel hm.ne', mul_comm t]
      gcongr
      exact Int.le_ceil _
    · rw [div_lt_iff₀ hm, sub_lt_iff_lt_add, mul_comm t]
      exact Int.ceil_lt_add_one _
  have hH (m : ℕ) : Measurable fun p : α × ℤ =>
      massRestrict (T p.1) (measurableSet_lt hu (measurable_const (a := q m p.2))) φ :=
    measurable_from_prod_countable_left fun z =>
      measurable_massRestrict_apply hT (measurableSet_lt hu (measurable_const (a := q m z))) φ
  refine measurable_of_tendsto_metrizable (fun m => (hH m).comp
    (measurable_fst.prodMk (Int.measurable_ceil.comp (measurable_snd.const_mul ((m : ℝ) + 1)))))
    (tendsto_pi_nhds.2 fun p => tendsto_massRestrict_apply _ _ (ae_of_all _ fun x => ?_) φ)
  by_cases hx : u x < p.2
  · have hlim : Tendsto (fun m : ℕ => p.2 - 1 / ((m : ℝ) + 1)) atTop (𝓝 p.2) := by
      simpa using
        (tendsto_const_nhds (x := p.2)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [hlim.eventually_const_lt hx] with m hm
    simpa [hx] using hm.trans_le (hq m p.2).1
  · exact .of_forall fun m => by simpa [hx] using (hq m p.2).2.le.trans (not_lt.1 hx)

end Distribution
