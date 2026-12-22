/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Geometry.Manifold.Sard.Basic
public import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.MeasureTheory.Function.Jacobian.ImageBound

/-!
# Quantitative selection of transverse regular levels

In any set of levels of nonzero finite measure there is a regular level whose cost is at most
the mean cost over that set. In particular, an integral bound on the lengths of level sets gives
a regular level no longer than the mean length over the chosen interval. A single level can also
be chosen regular for each of countably many differentiable side restrictions and away from
prescribed corner values.
The side derivatives are taken within the given parameter sets, so endpoints can use
one-sided derivatives. For each Hausdorff exponent `d`, Eilenberg's inequality bounds the
`d`-dimensional measure of a level using the Lipschitz bound and the `(1 + d)`-dimensional
Hausdorff measure of the slab of allowed levels.
-/

public section

open Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} {n : ℕ∞ω} {f : M → ℝ} {D : Set M} {J : Type*} [Countable J]

section Mean

variable [TopologicalSpace M] [LindelofSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
  [IsManifold I n M]

/-- Almost every level is regular on the given set and has nonzero side derivatives at
all intersections with the prescribed countable family of side restrictions. The derivatives
are taken within the side parameter sets, including their endpoints. -/
theorem ae_regularLevel_transverse
    (hn : ((Module.finrank ℝ E - 1 + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hf : ∀ x ∈ D, ContMDiffAt I 𝓘(ℝ) n f x)
    (γ : J → ℝ → M) (S : J → Set ℝ) {γ' : J → ℝ → ℝ}
    (hγ : ∀ i s, s ∈ S i → HasDerivWithinAt (f ∘ γ i) (γ' i s) (S i) s) :
    ∀ᵐ t, (∀ x ∈ D, f x = t → IsRegularPoint I 𝓘(ℝ) f x) ∧
      ∀ i s, s ∈ S i → f (γ i s) = t → γ' i s ≠ 0 := by
  let C := f '' {x ∈ D | ¬ IsRegularPoint I 𝓘(ℝ) f x}
  let C' (i : J) := (f ∘ γ i) '' {s ∈ S i | γ' i s = 0}
  have hC : volume C = 0 := by
    apply (isNullSet_modelWithCornersSelf_iff volume).mp
    refine isNullSet_image_of_not_isRegularPoint_of_contMDiffAt ?_
      (fun x hx ↦ hf x hx.1) (fun _ hx ↦ hx.2)
    simpa only [Module.finrank_self] using hn
  have hC' (i : J) : volume (C' i) = 0 :=
    volume_image_eq_zero_of_ae_deriv_eq_zero
      (fun s hs ↦ (hγ i s hs.1).mono (fun _ hx ↦ hx.1))
      (ae_of_all _ fun _ hs ↦ hs.2)
  let N := C ∪ ⋃ i, C' i
  have hN : volume N = 0 :=
    measure_union_null hC (measure_iUnion_null_iff.mpr hC')
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with t htN
  constructor
  · intro x hx hxt
    exact Classical.byContradiction fun hxC ↦ htN (Or.inl ⟨x, ⟨hx, hxC⟩, hxt⟩)
  · intro i s hs hst hsC
    exact htN (Or.inr (mem_iUnion.mpr ⟨i, s, ⟨hs, hsC⟩, hst⟩))

/-- In a set of levels of nonzero finite measure, a regular level outside a countable set can be
chosen so that an a.e.-measurable cost is at most its mean over that set. At every intersection
with a prescribed side, the given derivative of the side restriction within its parameter set is
nonzero. -/
theorem exists_regularLevel_le_setLAverage {g : ℝ → ℝ≥0∞} {T : Set ℝ}
    (hT₀ : volume T ≠ 0) (hT : volume T ≠ ⊤) (hg : AEMeasurable g (volume.restrict T))
    (hn : ((Module.finrank ℝ E - 1 + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hf : ∀ x ∈ D, ContMDiffAt I 𝓘(ℝ) n f x)
    (γ : J → ℝ → M) (S : J → Set ℝ) {γ' : J → ℝ → ℝ}
    (hγ : ∀ i s, s ∈ S i → HasDerivWithinAt (f ∘ γ i) (γ' i s) (S i) s)
    {B : Set ℝ} (hB : B.Countable) :
    ∃ t ∈ T, t ∉ B ∧ (∀ x ∈ D, f x = t → IsRegularPoint I 𝓘(ℝ) f x) ∧
      (∀ i s, s ∈ S i → f (γ i s) = t → γ' i s ≠ 0) ∧
      g t ≤ ⨍⁻ y in T, g y := by
  obtain ⟨t, ⟨ht, htlen⟩, htB, htreg, htγ⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (measure_le_setLAverage_pos hT₀ hT hg).ne'
      (ae_restrict_of_ae ((hB.ae_notMem volume).and (ae_regularLevel_transverse hn hf γ S hγ)))
  exact ⟨t, ht, htB, htreg, htγ, htlen⟩

end Mean

variable [EMetricSpace M] [LindelofSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
  [IsManifold I n M] [MeasurableSpace M] [BorelSpace M]

/-- An integral bound on the `d`-dimensional Hausdorff measures of the levels gives a regular level
with measure at most the corresponding average bound, transverse to the prescribed sides and
avoiding the prescribed corner values. -/
theorem exists_short_regularLevel_of_lintegral_le {a b d : ℝ} (hab : a < b)
    (hn : ((Module.finrank ℝ E - 1 + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hf : ∀ x ∈ D, ContMDiffAt I 𝓘(ℝ) n f x)
    (γ : J → ℝ → M) (S : J → Set ℝ) {γ' : J → ℝ → ℝ}
    (hγ : ∀ i s, s ∈ S i → HasDerivWithinAt (f ∘ γ i) (γ' i s) (S i) s)
    {B : Set ℝ} (hB : B.Countable)
    (hμ : AEMeasurable (fun t ↦ μH[d] (D ∩ f ⁻¹' {t})) (volume.restrict (Ioo a b)))
    {A : ℝ≥0∞} (hA : ∫⁻ t in Ioo a b, μH[d] (D ∩ f ⁻¹' {t}) ≤ A) :
    ∃ t ∈ Ioo a b, t ∉ B ∧ (∀ x ∈ D, f x = t → IsRegularPoint I 𝓘(ℝ) f x) ∧
      (∀ i s, s ∈ S i → f (γ i s) = t → γ' i s ≠ 0) ∧
      μH[d] (D ∩ f ⁻¹' {t}) ≤ A / ENNReal.ofReal (b - a) := by
  obtain ⟨t, ht, htB, htreg, htγ, htlen⟩ :=
    exists_regularLevel_le_setLAverage ((Measure.measure_Ioo_pos volume).2 hab).ne'
      measure_Ioo_lt_top.ne hμ hn hf γ S hγ hB
  rw [setLAverage_eq, Real.volume_Ioo] at htlen
  refine ⟨t, ht, htB, htreg, htγ, htlen.trans ?_⟩
  gcongr

/-- A Lipschitz bound on the slab of allowed levels gives a regular transverse level whose
`d`-dimensional Hausdorff measure is controlled by the `(1 + d)`-dimensional Hausdorff measure
of that slab. On a surface, `d = 1` bounds the length of the level by the area of the slab. -/
theorem exists_short_regularLevel_of_lipschitzOnWith {a b d : ℝ} (hab : a < b)
    (hn : ((Module.finrank ℝ E - 1 + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hf : ∀ x ∈ D, ContMDiffAt I 𝓘(ℝ) n f x)
    (γ : J → ℝ → M) (S : J → Set ℝ) {γ' : J → ℝ → ℝ}
    (hγ : ∀ i s, s ∈ S i → HasDerivWithinAt (f ∘ γ i) (γ' i s) (S i) s)
    {B : Set ℝ} (hB : B.Countable) {K : ℝ≥0}
    (hK : LipschitzOnWith K f (D ∩ f ⁻¹' Ioo a b)) :
    ∃ t ∈ Ioo a b, t ∉ B ∧ (∀ x ∈ D, f x = t → IsRegularPoint I 𝓘(ℝ) f x) ∧
      (∀ i s, s ∈ S i → f (γ i s) = t → γ' i s ≠ 0) ∧
      μH[d] (D ∩ f ⁻¹' {t}) ≤ (2 * K * μH[1 + d] (D ∩ f ⁻¹' Ioo a b)) /
        ENNReal.ofReal (b - a) := by
  obtain ⟨g, hgm, hg, hgi⟩ := hK.exists_measurable_hausdorffMeasure_inter_preimage_le
    (t := d) volume
  obtain ⟨t, ht, htB, htreg, htγ, htlen⟩ :=
    exists_regularLevel_le_setLAverage ((Measure.measure_Ioo_pos volume).2 hab).ne'
      measure_Ioo_lt_top.ne hgm.aemeasurable hn hf γ S hγ hB
  have hslab : (D ∩ f ⁻¹' Ioo a b) ∩ f ⁻¹' {t} = D ∩ f ⁻¹' {t} := by
    rw [inter_assoc, ← preimage_inter, inter_eq_right.mpr (singleton_subset_iff.mpr ht)]
  rw [setLAverage_eq, Real.volume_Ioo] at htlen
  refine ⟨t, ht, htB, htreg, htγ, ((hslab ▸ hg t).trans htlen).trans ?_⟩
  gcongr
  have hgi' : ∫⁻ y, g y ≤ 2 * K * μH[1 + d] (D ∩ f ⁻¹' Ioo a b) := by
    simpa [Real.volume_ball] using hgi
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans hgi'

end TauCeti.Manifold
