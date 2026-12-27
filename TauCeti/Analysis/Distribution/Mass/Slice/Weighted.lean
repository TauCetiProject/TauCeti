/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Slice.Basic
import TauCeti.Analysis.Distribution.Mass.Restriction
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.MeasureTheory.Covering.OneDim
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# The slicing inequality with a weight on the levels

Let `T` be a locally normal `(k + 1)`-current on an open set `Ω` of a real normed space, and let
`u` be `L`-Lipschitz on `Ω`. The slicing inequality on strips
(`Distribution.setLIntegral_mass_slice_le_of_lipschitzOnWith`),
`∫_a^b M(⟨T, u, t⟩) dt ≤ (k + 1) L ‖T‖{a < u < b}`, says that two measures on the line of levels
compare on open intervals: the measure with density `t ↦ M(⟨T, u, t⟩)` for Lebesgue measure, and
`(k + 1) L` times the image `u_* ‖T‖` of the mass measure. If the second one is locally finite, as
for `T` of finite mass, they compare on all sets
(`Distribution.withDensity_mass_slice_le_of_lipschitzOnWith`). Integrating a weight `h` on the
levels gives the weighted slicing inequality

`∫ h(t) M(⟨T, u, t⟩) dt ≤ (k + 1) L ∫ h(u(x)) d‖T‖(x)`

(`Distribution.lintegral_mul_mass_slice_le_of_lipschitzOnWith`). It holds without any finiteness
assumption: `T` has finite mass on relatively compact open subsets of `Ω`, slicing commutes with
restriction to them, and the masses of the restrictions increase to `M(⟨T, u, t⟩)`.

With the weight `t ^ -(q + 1)` near `0`, this controls slices close to the zero set of `u ≥ 0`. If
`∫_{0 < u < δ} u ^ -(q + 1) d‖T‖` is finite, then `∫_0^δ t ^ -q M(⟨T, u, t⟩) dt / t` is finite, and
as `∫_0^δ dt / t` is infinite there are arbitrarily small levels `t > 0` at which the slice has mass
at most `η t ^ q`, for any `η > 0`, among the levels with any property holding almost everywhere
(`Distribution.frequently_mass_slice_le_mul_rpow_of_lipschitzOnWith`). In the deformation theorem
of Federer and Fleming, `u` is the distance to the dual skeleton of a cubical grid, near which the
retraction onto the skeleton has Lipschitz constant of order `1 / u`, and the finiteness of this
energy comes from averaging over the translates of the grid: restricting `T` to `{u > t}` at such
levels and pushing it forward costs a boundary term of mass of order `t ^ -q M(⟨T, u, t⟩)`, which
tends to zero.

## Main declarations

* `Distribution.withDensity_mass_slice_le_of_lipschitzOnWith`: the slicing inequality as an
  inequality of measures on the levels.
* `Distribution.lintegral_mul_mass_slice_le_of_lipschitzOnWith`: the slicing inequality with a
  weight on the levels.
* `Distribution.frequently_mass_slice_le_mul_rpow_of_lipschitzOnWith`: small slices at arbitrarily
  small levels when `u ^ -(q + 1)` is integrable near the zero set of `u`.

## References

* H. Federer, *Geometric Measure Theory*, §4.2.1 (the slicing inequality) and §4.2.7–4.2.9 (its
  use in the deformation theorem).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal NNReal Distributions Topology

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {k : ℕ} {u : E → ℝ} {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} {L : ℝ≥0}

/-- **The slicing inequality as an inequality of measures.** For a locally normal `(k + 1)`-current
`T` and a function `u` that is `L`-Lipschitz on `Ω`, such that the image `u_* ‖T‖` of the mass
measure is locally finite, the measure on the levels with density `t ↦ M(⟨T, u, t⟩)` is at most
`(k + 1) L` times `u_* ‖T‖`. If `T` has finite mass, `u_* ‖T‖` is finite
(`Distribution.isFiniteMeasure_massMeasure_iff`). -/
theorem withDensity_mass_slice_le_of_lipschitzOnWith
    [IsLocallyFiniteMeasure ((massMeasure T).map fun x : Ω ↦ u x)] (hT : IsLocallyNormal T)
    (hu : LipschitzOnWith L u Ω) :
    volume.withDensity (fun t ↦ mass (slice T u t)) ≤
      ((k + 1 : ℝ≥0) * L) • (massMeasure T).map (fun x : Ω ↦ u x) := by
  have hum : Measurable fun x : Ω ↦ u x := hu.continuousOn.domRestrict.measurable
  refine Measure.le_of_forall_measure_Ioo_le fun a b ↦ ?_
  rw [withDensity_apply _ measurableSet_Ioo, smul_apply,
    Measure.map_apply hum measurableSet_Ioo, ENNReal.smul_def, smul_eq_mul]
  push_cast
  exact setLIntegral_mass_slice_le_of_lipschitzOnWith hT hu a b

/-- The slicing inequality with a weight on the levels, for a current of finite mass. -/
private theorem lintegral_mul_mass_slice_le_of_mass_ne_top [SecondCountableTopology F]
    (hT : IsLocallyNormal T) (hfin : mass T ≠ ⊤) (hu : LipschitzOnWith L u Ω) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ t, h t * mass (slice T u t) ≤ (k + 1) * L * ∫⁻ x, h (u x) ∂massMeasure T := by
  have hum : Measurable fun x : Ω ↦ u x := hu.continuousOn.domRestrict.measurable
  have := (isFiniteMeasure_massMeasure_iff hT.hasLocallyFiniteMass).2 hfin
  calc ∫⁻ t, h t * mass (slice T u t)
      = ∫⁻ t, h t ∂volume.withDensity fun t ↦ mass (slice T u t) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_mass_slice T u) hh]
        simp_rw [Pi.mul_apply, mul_comm]
    _ ≤ ∫⁻ t, h t ∂(((k + 1 : ℝ≥0) * L) • (massMeasure T).map fun x : Ω ↦ u x) :=
        lintegral_mono' (withDensity_mass_slice_le_of_lipschitzOnWith hT hu) le_rfl
    _ = (k + 1) * L * ∫⁻ x, h (u x) ∂massMeasure T := by
        simp [lintegral_smul_measure, lintegral_map hh hum, ENNReal.smul_def]

/-- **The slicing inequality with a weight on the levels.** For a locally normal `(k + 1)`-current
`T`, a function `u` that is `L`-Lipschitz on `Ω` and a measurable weight `h` on the levels,
`∫ h(t) M(⟨T, u, t⟩) dt ≤ (k + 1) L ∫ h(u(x)) d‖T‖(x)`. The mass of `T` may be infinite. -/
theorem lintegral_mul_mass_slice_le_of_lipschitzOnWith [SecondCountableTopology F]
    (hT : IsLocallyNormal T) (hu : LipschitzOnWith L u Ω) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ t, h t * mass (slice T u t) ≤ (k + 1) * L * ∫⁻ x, h (u x) ∂massMeasure T := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [slice_eq_zero_of_not_finiteDimensional _ hE]
  have : ProperSpace E := FiniteDimensional.proper_real E
  -- Exhaust `Ω` by open sets `V n` on which `T` has finite mass.
  obtain ⟨V, hVc, hVΩ, hVm, hVU, -⟩ := Ω.exists_monotone_isCompact_closure_iUnion_eq
  have hle (n : ℕ) : V n ≤ Ω := fun x hx ↦ hVΩ n (subset_closure hx)
  let S (n : ℕ) : 𝓓(V n, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ := T ∘L TestFunction.monoCLM ℝ
  have hSmass (n : ℕ) : mass (S n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ((hasLocallyFiniteMass_iff_localMass_ne_top T).1
      hT.hasLocallyFiniteMass _ (hVc n) (hVΩ n)) ?_
    exact (mass_comp_monoCLM (hle n)).trans_le (localMass_mono subset_closure)
  have hslice (n : ℕ) (t : ℝ) : localMass (slice T u t) (V n) = mass (slice (S n) u t) := by
    rw [slice_comp_monoCLM hT (hle n)]
    exact (mass_comp_monoCLM (hle n)).symm
  have hmass (t : ℝ) : mass (slice T u t) = ⨆ n, localMass (slice T u t) (V n) := by
    rw [← localMass_eq_mass_of_subset hVU.symm.subset,
      localMass_iUnion_of_directed (fun n ↦ (V n).isOpen) (Monotone.directed_le hVm)]
  have hmeas (n : ℕ) : Measurable fun t ↦ h t * localMass (slice T u t) (V n) := by
    simp_rw [hslice]
    exact hh.mul (measurable_mass_slice (S n) u)
  simp_rw [hmass, ENNReal.mul_iSup]
  rw [lintegral_iSup hmeas fun m n hmn t ↦ mul_le_mul_right (localMass_mono (hVm hmn)) _]
  refine iSup_le fun n ↦ ?_
  simp_rw [hslice]
  refine (lintegral_mul_mass_slice_le_of_mass_ne_top hT.comp_monoCLM (hSmass n)
    (hu.mono (hle n)) hh).trans (mul_le_mul_right ?_ _)
  -- The mass measure of `S n` is that of `T` restricted to `V n`.
  have hmap : (massMeasure (S n)).map (inclusion (hle n)) =
      (massMeasure T).restrict ((↑) ⁻¹' (V n : Set E)) := by
    rw [massMeasure_clm_comp_monoCLM hT.hasLocallyFiniteMass (hle n),
      (Opens.isOpenEmbedding_of_le (hle n)).measurableEmbedding.map_comap]
    exact congrArg _ (range_inclusion (hle n))
  calc ∫⁻ x, h (u x) ∂massMeasure (S n)
      = ∫⁻ x, h (u x) ∂(massMeasure T).restrict ((↑) ⁻¹' (V n : Set E)) := by
        rw [← hmap]
        exact ((Opens.isOpenEmbedding_of_le (hle n)).measurableEmbedding.lintegral_map
          fun x : Ω ↦ h (u x)).symm
    _ ≤ ∫⁻ x, h (u x) ∂massMeasure T := setLIntegral_le_lintegral _ _

/-- **Small slices near the zero set.** Let `T` be a locally normal `(k + 1)`-current
and let `u` be `L`-Lipschitz on `Ω`. If `∫_{0 < u < δ} u ^ -(q + 1) d‖T‖` is finite for some
`δ > 0`, then for every `η > 0` there are arbitrarily small levels `t > 0` with
`M(⟨T, u, t⟩) ≤ η t ^ q`, among the levels with any property `P` holding almost everywhere. -/
theorem frequently_mass_slice_le_mul_rpow_of_lipschitzOnWith [SecondCountableTopology F]
    (hT : IsLocallyNormal T) (hu : LipschitzOnWith L u Ω) {q δ : ℝ} (hδ : 0 < δ)
    (hint : ∫⁻ x in {x : Ω | u x ∈ Ioo 0 δ}, ENNReal.ofReal (u x) ^ (-(q + 1)) ∂massMeasure T ≠ ⊤)
    {P : ℝ → Prop} (hP : ∀ᵐ t, P t) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ᶠ t in 𝓝[>] 0, P t ∧ mass (slice T u t) ≤ η * ENNReal.ofReal t ^ q := by
  by_contra hcon
  obtain ⟨δ', hδ', hδ'P⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (not_frequently.1 hcon)
  set s := Ioo (0 : ℝ) (min δ δ')
  have hs : s ⊆ Ioo 0 δ := Ioo_subset_Ioo_right (min_le_left _ _)
  have hum : Measurable fun x : Ω ↦ u x := hu.continuousOn.domRestrict.measurable
  -- Weight the levels in `s` by `t ^ -(q + 1)`.
  set h : ℝ → ℝ≥0∞ := s.indicator fun t ↦ ENNReal.ofReal t ^ (-(q + 1)) with h_def
  have hh : Measurable h :=
    (by fun_prop : Measurable fun t ↦ ENNReal.ofReal t ^ (-(q + 1))).indicator measurableSet_Ioo
  -- At almost every level `t ∈ s`, the weighted mass of the slice is at least `η / t`.
  have hlow : ∀ᵐ t, t ∈ s → η * (ENNReal.ofReal t)⁻¹ ≤ h t * mass (slice T u t) := by
    filter_upwards [hP] with t ht hts
    have htpos : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.2 hts.1
    have hmass : η * ENNReal.ofReal t ^ q < mass (slice T u t) :=
      not_le.1 fun hle ↦ hδ'P ⟨hts.1, hts.2.trans_le (min_le_right _ _)⟩ ⟨ht, hle⟩
    calc η * (ENNReal.ofReal t)⁻¹ = h t * (η * ENNReal.ofReal t ^ q) := by
          rw [h_def, indicator_of_mem hts, mul_left_comm,
            ← ENNReal.rpow_add _ _ htpos.ne' ENNReal.ofReal_ne_top, show -(q + 1) + q = -1 by ring,
            ENNReal.rpow_neg_one]
      _ ≤ h t * mass (slice T u t) := by gcongr
  refine (lintegral_mul_mass_slice_le_of_lipschitzOnWith hT hu hh).not_gt ?_
  calc (k + 1) * L * ∫⁻ x, h (u x) ∂massMeasure T
      ≤ (k + 1) * L * ∫⁻ x in {x : Ω | u x ∈ Ioo 0 δ},
          ENNReal.ofReal (u x) ^ (-(q + 1)) ∂massMeasure T := by
        refine mul_le_mul_right ?_ _
        have hm : MeasurableSet {x : Ω | u x ∈ Ioo 0 δ} := measurableSet_Ioo.preimage hum
        rw [← lintegral_indicator hm]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : u x ∈ s
        · rw [h_def, indicator_of_mem hx,
            indicator_of_mem (show x ∈ {x : Ω | u x ∈ Ioo 0 δ} from hs hx)]
        · rw [h_def, indicator_of_notMem hx]
          exact zero_le
    _ < ⊤ := ENNReal.mul_lt_top (by finiteness) (lt_top_iff_ne_top.2 hint)
    _ = η * ∫⁻ t in s, (ENNReal.ofReal t)⁻¹ := by
        have hdiv : ∫⁻ t in s, (ENNReal.ofReal t)⁻¹ = ⊤ := by
          rw [← TauCeti.lintegral_Ioo_inv_pow_eq_top le_rfl (lt_min hδ hδ')]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [pow_one, ENNReal.ofReal_inv_of_pos ht.1]
        rw [hdiv, ENNReal.mul_top hη]
    _ ≤ ∫⁻ t, h t * mass (slice T u t) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        exact (setLIntegral_mono_ae' measurableSet_Ioo hlow).trans (setLIntegral_le_lintegral _ _)

end Distribution
