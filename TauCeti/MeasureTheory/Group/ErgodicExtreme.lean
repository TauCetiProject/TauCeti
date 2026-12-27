/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Dynamics.Ergodic.Extreme
public import TauCeti.MeasureTheory.Group.Action
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# Ergodic group actions and extreme invariant measures

For an action of `G` on `X` with measurable scalar maps, an invariant measure of finite total
mass is ergodic exactly when it is an extreme point of the invariant measures of that total mass.
For probabilities, this characterizes ergodicity by extremality among invariant probabilities.
This is the action form of Mathlib's
`Ergodic.iff_mem_extremePoints`, which concerns a single measure-preserving map.

Two general facts about an ergodic action carry the characterisation and are useful on their
own: an almost invariant function is almost everywhere constant
(`ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀`), and an invariant measure absolutely
continuous with respect to an ergodic one is a multiple of it
(`ErgodicSMul.eq_smul_of_absolutelyContinuous`). For group actions, the proportionality
result also holds for σ-finite measures with a finite scalar.

The reverse direction conditions on a measurable almost invariant event and its complement.
These conditional probabilities are invariant under every scalar map.

Extremality also has an integral form: an ergodic probability measure written as a mixture
`κ ∘ₘ π` of almost surely invariant probability measures has almost every component equal to
itself (`ErgodicSMul.ae_eq_of_comp_eq`). This is what removes a global randomization parameter
from a functional representation of an ergodic law.

## Main results

* `TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq`, with its membership and convexity
  lemmas; the invariant probability measures are the case of total mass one
* `ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀`
* `ErgodicSMul.eq_smul_of_absolutelyContinuous` for finite measures
* `ErgodicSMul.eq_smul_of_absolutelyContinuous_of_sigmaFinite` for σ-finite measures
  under group actions, with a finite scalar
* `ErgodicSMul.eq_of_absolutelyContinuous_measure_univ_eq`, `ErgodicSMul.eq_of_absolutelyContinuous`
* `ErgodicSMul.iff_mem_extremePoints_measure_univ_eq`, `ErgodicSMul.iff_mem_extremePoints`
* `TauCeti.MeasureTheory.smulInvariantMeasure_comp`, `ErgodicSMul.ae_eq_of_comp_eq`: a mixture of
  invariant measures is invariant, and an ergodic probability measure written as such a mixture
  has almost every component equal to itself
* `IsExtreme.cond_mem`: a face of the invariant probability measures is closed under conditioning
  on almost invariant events of positive mass

## References

The proofs of `eq_smul_of_absolutelyContinuous`, its σ-finite variant
`eq_smul_of_absolutelyContinuous_of_sigmaFinite`, `eq_of_absolutelyContinuous_measure_univ_eq`,
`mem_extremePoints_measure_univ_eq` and `of_mem_extremePoints_measure_univ_eq` are adapted from
Mathlib's `Mathlib/Dynamics/Ergodic/Extreme.lean` by Yury Kudryashov, transposed from a single
measure-preserving map to an action; `ae_eq_const_of_forall_ae_eq_comp_smul₀` follows
`PreErgodic.ae_eq_const_of_ae_eq_comp` in `Mathlib/Dynamics/Ergodic/Function.lean`. The same
argument for the sortwise relabelling action on relational structures appears in
`Graphon/RelErgodicExtreme.lean` of `cameronfreer/graphon` (Apache 2.0) at commit
`18d47ebb4155d32031090ec3412eb71583a94f69`.
-/

public section

open Filter Set Function MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

/-! ### Invariant measures and ergodic actions of a scalar multiplication -/

namespace TauCeti.MeasureTheory

variable {G X : Type*} [SMul G X] {m : MeasurableSpace X} {ν : Measure X}

/-- The `G`-invariant measures on `X` of total mass `c`, a convex set of measures. -/
def invariantMeasuresOfMeasureUnivEq (G X : Type*) [SMul G X] [MeasurableSpace X] (c : ℝ≥0∞) :
    Set (Measure X) :=
  {ν | SMulInvariantMeasure G X ν ∧ ν univ = c}

/-- Membership in the invariant measures of total mass `c`. -/
@[simp]
theorem mem_invariantMeasuresOfMeasureUnivEq_iff {c : ℝ≥0∞} :
    ν ∈ invariantMeasuresOfMeasureUnivEq G X c ↔ SMulInvariantMeasure G X ν ∧ ν univ = c :=
  Iff.rfl

/-- The invariant measures of a fixed total mass form a convex set. -/
theorem convex_invariantMeasuresOfMeasureUnivEq {c : ℝ≥0∞} :
    Convex ℝ≥0∞ (invariantMeasuresOfMeasureUnivEq G X c) := by
  rintro ν₁ ⟨hν₁, hν₁u⟩ ν₂ ⟨hν₂, hν₂u⟩ a b _ _ hab
  refine ⟨inferInstance, ?_⟩
  simp [_root_.add_apply, _root_.smul_apply, hν₁u, hν₂u, ← add_mul, hab]

/-- If each scalar preserves almost every measure of a kernel, the mixture is invariant.
The exceptional set can depend on the scalar. -/
@[to_additive
/-- If each translation preserves almost every measure of a kernel, the mixture is invariant.
The exceptional set can depend on the translation. -/]
theorem smulInvariantMeasure_comp_of_forall_ae {Z : Type*} {mZ : MeasurableSpace Z}
    {π : Measure Z} {κ : Kernel Z X}
    (h : ∀ g : G, ∀ᵐ z ∂π, MeasurePreserving (g • ·) (κ z) (κ z)) :
    SMulInvariantMeasure G X (κ ∘ₘ π) := by
  constructor
  intro g s hs
  by_cases hπ : π = 0
  · simp [hπ]
  have : NeZero π := ⟨hπ⟩
  obtain ⟨_, hg⟩ := (h g).exists
  rw [Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply (hg.measurable hs) κ.aemeasurable]
  exact lintegral_congr_ae ((h g).mono fun _ hz ↦ hz.measure_preimage hs.nullMeasurableSet)

/-- **A mixture of invariant measures is invariant**: if almost every measure of the kernel `κ` is
`G`-invariant, then so is its mixture `κ ∘ₘ π`. The integral counterpart of the convexity of
`invariantMeasuresOfMeasureUnivEq`. -/
theorem smulInvariantMeasure_comp [MeasurableConstSMul G X] {Z : Type*} {mZ : MeasurableSpace Z}
    {π : Measure Z} {κ : Kernel Z X} (hκ : ∀ᵐ z ∂π, SMulInvariantMeasure G X (κ z)) :
    SMulInvariantMeasure G X (κ ∘ₘ π) :=
  smulInvariantMeasure_comp_of_forall_ae (mZ := mZ) fun g ↦
    hκ.mono fun z _hz ↦ measurePreserving_smul g (κ z)

/-- **Conditioning on an invariant event stays in a face.** If `S` is a face of the invariant
probability measures, then a measure of `S` conditioned on a null measurable, almost invariant
event of positive mass is again in `S`. -/
theorem _root_.IsExtreme.cond_mem [MeasurableConstSMul G X] {S : Set (Measure X)}
    (hS : IsExtreme ℝ≥0∞ (invariantMeasuresOfMeasureUnivEq G X 1) S) (hν : ν ∈ S) {t : Set X}
    (ht : NullMeasurableSet t ν) (htg : ∀ g : G, (fun x => g • x) ⁻¹' t =ᵐ[ν] t)
    (ht₀ : ν t ≠ 0) : ν[|t] ∈ S := by
  obtain ⟨_, hν₁⟩ := mem_invariantMeasuresOfMeasureUnivEq_iff.1 (hS.subset hν)
  have : IsProbabilityMeasure ν := ⟨hν₁⟩
  -- replace `t` by a measurable version `t'`; the conditioned measure does not change
  obtain ⟨t', -, ht', htt'⟩ := ht.exists_measurable_subset_ae_eq
  have hcond : ν[|t] = ν[|t'] := by
    simp only [ProbabilityTheory.cond, measure_congr htt', Measure.restrict_congr_set htt']
  rw [hcond]
  rw [← measure_congr htt'] at ht₀
  have htg' : ∀ g : G, (fun x => g • x) ⁻¹' t' =ᵐ[ν] t' := fun g =>
    preimage_smul_ae_eq_self_of_ae_eq htt' (htg g)
  have hmem {u : Set X} (hu : MeasurableSet u) (hug : ∀ g : G, (fun x => g • x) ⁻¹' u =ᵐ[ν] u)
      (hu₀ : ν u ≠ 0) : ν[|u] ∈ invariantMeasuresOfMeasureUnivEq G X 1 :=
    mem_invariantMeasuresOfMeasureUnivEq_iff.2
      ⟨SMulInvariantMeasure.cond hu hug, (cond_isProbabilityMeasure hu₀).measure_univ⟩
  rcases eq_or_ne (ν t'ᶜ) 0 with hc | hc
  · -- `t'` has full measure, so conditioning on it does not change `ν`
    have h1 : ν t' = 1 := (prob_compl_eq_zero_iff ht').1 hc
    rwa [ProbabilityTheory.cond, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hc), h1, inv_one,
      one_smul]
  · -- otherwise `ν = ν(t') ν[|t'] + ν(t'ᶜ) ν[|t'ᶜ]` is a proper convex combination
    have htc : ∀ g : G, (fun x => g • x) ⁻¹' t'ᶜ =ᵐ[ν] t'ᶜ := fun g => by
      rw [preimage_compl]
      exact (htg' g).compl
    refine hS.left_mem_of_mem_openSegment (hmem ht' htg' ht₀) (hmem ht'.compl htc hc) hν
      ⟨ν t', ν t'ᶜ, pos_iff_ne_zero.2 ht₀, pos_iff_ne_zero.2 hc, prob_add_prob_compl ht', ?_⟩
    ext u -
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [mul_comm (ν t'), mul_comm (ν t'ᶜ)]
    exact cond_add_cond_compl_eq ht' ν

end TauCeti.MeasureTheory

namespace ErgodicSMul

open TauCeti.MeasureTheory

section SMul

variable {X : Type*} {m : MeasurableSpace X} {μ ν : Measure X}

/-- **An almost invariant function under an ergodic action is almost everywhere constant.** The
target may be any nonempty countably separated measurable space; the action-level analogue of
`Ergodic.ae_eq_const_of_ae_eq_comp₀`. -/
@[to_additive ae_eq_const_of_forall_ae_eq_comp_vadd₀ /-- **An almost invariant function under an
ergodic additive action is almost everywhere constant.** The target may be any nonempty countably
separated measurable space. -/]
theorem ae_eq_const_of_forall_ae_eq_comp_smul₀ (G : Type*) [SMul G X]
    {β : Type*} [Nonempty β] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    [ErgodicSMul G X μ] {g : X → β} (hgm : NullMeasurable g μ)
    (hg : ∀ c : G, g ∘ (c • ·) =ᵐ[μ] g) : ∃ b, g =ᵐ[μ] const X b :=
  exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => by
    have h := MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq G (μ := μ) (s := g ⁻¹' U)
      (hgm hU)
      fun c => by rw [← preimage_comp]; exact (hg c).preimage U
    exact eventuallyEmptyOrUniv_iff.mp h

/-- **An invariant finite measure absolutely continuous with respect to an ergodic one is a
multiple of it.** The action-level analogue of `Ergodic.eq_smul_of_absolutelyContinuous`. -/
theorem eq_smul_of_absolutelyContinuous (G : Type*) [SMul G X] [MeasurableConstSMul G X]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [ErgodicSMul G X μ] [SMulInvariantMeasure G X ν]
    (hνμ : ν ≪ μ) : ∃ c : ℝ≥0∞, ν = c • μ := by
  have hinv : ∀ g : G, ν.rnDeriv μ ∘ (g • ·) =ᵐ[μ] ν.rnDeriv μ := fun g =>
    MeasurePreserving.rnDeriv_comp_aeEq (measurePreserving_smul g ν) (measurePreserving_smul g μ)
  obtain ⟨c, hc⟩ := ae_eq_const_of_forall_ae_eq_comp_smul₀ G
    (measurable_rnDeriv ν μ).nullMeasurable hinv
  refine ⟨c, ?_⟩
  ext s _
  calc ν s = ∫⁻ a in s, ν.rnDeriv μ a ∂μ := .symm <| setLIntegral_rnDeriv hνμ _
    _ = ∫⁻ _ in s, c ∂μ := lintegral_congr_ae <| hc.filter_mono <| ae_mono restrict_le_self
    _ = (c • μ) s := by simp

/-- **An invariant finite measure absolutely continuous with respect to an ergodic one, of the
same total mass, equals it.** The action-level analogue of
`Ergodic.eq_of_absolutelyContinuous_measure_univ_eq`. -/
theorem eq_of_absolutelyContinuous_measure_univ_eq (G : Type*) [SMul G X]
    [MeasurableConstSMul G X] [IsFiniteMeasure μ] [ErgodicSMul G X μ]
    [SMulInvariantMeasure G X ν] (hνμ : ν ≪ μ) (huniv : ν univ = μ univ) : ν = μ := by
  have : IsFiniteMeasure ν := ⟨by rw [huniv]; exact measure_lt_top μ _⟩
  obtain ⟨c, rfl⟩ := eq_smul_of_absolutelyContinuous G hνμ
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  · have hc : c = 1 := by
      rw [_root_.smul_apply, smul_eq_mul] at huniv
      exact (ENNReal.mul_eq_right (measure_univ_ne_zero.mpr hμ0) (measure_ne_top μ _)).mp huniv
    rw [hc, one_smul]

/-- **An invariant probability measure absolutely continuous with respect to an ergodic one equals
it.** -/
theorem eq_of_absolutelyContinuous (G : Type*) [SMul G X] [MeasurableConstSMul G X]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [ErgodicSMul G X μ]
    [SMulInvariantMeasure G X ν] (hνμ : ν ≪ μ) : ν = μ :=
  eq_of_absolutelyContinuous_measure_univ_eq G hνμ (by simp)

/-- **An ergodic finite measure is an extreme point** of the invariant measures of its total
mass. -/
theorem mem_extremePoints_measure_univ_eq {G : Type*} [SMul G X] [MeasurableConstSMul G X]
    [IsFiniteMeasure μ] [ErgodicSMul G X μ] :
    μ ∈ extremePoints ℝ≥0∞ (invariantMeasuresOfMeasureUnivEq G X (μ univ)) := by
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨inferInstance, rfl⟩, ?_⟩
  rintro ν₁ ⟨hν₁, hν₁u⟩ ν₂ ⟨_, _⟩ ⟨a, b, ha, _, _, hμ⟩
  have : IsFiniteMeasure ν₁ := ⟨by rw [hν₁u]; exact measure_lt_top μ _⟩
  have hac : ν₁ ≪ μ := hμ ▸ (absolutelyContinuous_smul ha.ne').add_right _
  exact eq_of_absolutelyContinuous_measure_univ_eq G hac hν₁u

/-- **An ergodic probability measure is an extreme point** of the invariant measures of total
mass one, the invariant probability measures. -/
theorem mem_extremePoints {G : Type*} [SMul G X] [MeasurableConstSMul G X]
    [IsProbabilityMeasure μ] [ErgodicSMul G X μ] :
    μ ∈ extremePoints ℝ≥0∞ (invariantMeasuresOfMeasureUnivEq G X 1) :=
  measure_univ (μ := μ) ▸ mem_extremePoints_measure_univ_eq

/-- For a group action, a σ-finite invariant measure absolutely continuous with respect
to a σ-finite ergodic measure is a finite scalar multiple of that measure. -/
theorem eq_smul_of_absolutelyContinuous_of_sigmaFinite
    (G : Type*) [Group G] [MulAction G X] [MeasurableConstSMul G X]
    [SigmaFinite μ] [SigmaFinite ν] [ErgodicSMul G X μ] [SMulInvariantMeasure G X ν]
    (hνμ : ν ≪ μ) : ∃ c : NNReal, ν = c • μ := by
  by_cases h : μ = 0
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    exact Measure.measure_univ_eq_zero.mp (hνμ (by simp [h]))
  have : NeZero μ := ⟨h⟩
  have hinv (g : G) : ν.rnDeriv μ ∘ (g • ·) =ᵐ[μ] ν.rnDeriv μ := by
    have he : MeasurableEmbedding (g • · : X → X) := measurableEmbedding_const_smul _
    have hv := he.rnDeriv_map ν μ
    rw [(measurePreserving_smul g ν).map_eq, (measurePreserving_smul g μ).map_eq] at hv
    exact hv
  obtain ⟨c, hc⟩ := ae_eq_const_of_forall_ae_eq_comp_smul₀ G
    (measurable_rnDeriv ν μ).nullMeasurable hinv
  obtain ⟨x, hx, hx'⟩ := (hc.and (ν.rnDeriv_lt_top μ)).exists
  have ht : c ≠ ∞ := (show c < ∞ from (show ν.rnDeriv μ x = c from hx) ▸ hx').ne
  refine ⟨c.toNNReal, ?_⟩
  calc
    ν = μ.withDensity (ν.rnDeriv μ) := (Measure.withDensity_rnDeriv_eq ν μ hνμ).symm
    _ = μ.withDensity (fun _ ↦ c) := withDensity_congr_ae hc
    _ = c.toNNReal • μ := by
      rw [withDensity_const, ← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal ht]

end SMul

/-! ### The reverse direction -/

section Action

variable {G X : Type*} [SMul G X] {m : MeasurableSpace X} {μ : Measure X}

/-- **An extreme invariant measure of finite total mass is ergodic.** -/
theorem of_mem_extremePoints_measure_univ_eq {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : μ ∈ extremePoints ℝ≥0∞ (invariantMeasuresOfMeasureUnivEq G X c)) : ErgodicSMul G X μ := by
  have hinv : SMulInvariantMeasure G X μ := h.1.1
  rcases eq_or_ne c 0 with rfl | hc₀
  · have : μ = 0 := measure_univ_eq_zero.mp h.1.2
    subst this
    exact ⟨fun _ _ => EventuallyEmptyOrUniv.bot.anti ae_zero.le⟩
  have : IsFiniteMeasure μ := ⟨by rw [h.1.2]; exact lt_top_iff_ne_top.mpr hc⟩
  refine ⟨fun {t} htm htinv ↦ ?_⟩
  have hmem {u : Set X} (hum : MeasurableSet u)
      (huinv : ∀ g : G, (fun x => g • x) ⁻¹' u =ᵐ[μ] u)
      (hu0 : μ u ≠ 0) : c • μ[|u] ∈ invariantMeasuresOfMeasureUnivEq G X c := by
    have := SMulInvariantMeasure.cond hum huinv
    refine ⟨inferInstance, ?_⟩
    rw [_root_.smul_apply, (cond_isProbabilityMeasure hu0).measure_univ, smul_eq_mul, mul_one]
  by_contra H
  obtain ⟨hs, hs'⟩ : μ t ≠ 0 ∧ μ tᶜ ≠ 0 := by
    simpa [eventuallyEmptyOrUniv_iff, ae_iff, and_comm] using! H
  have hcond : c • μ[|t] = μ := by
    have htinv_compl (g : G) : (fun x => g • x) ⁻¹' tᶜ =ᵐ[μ] tᶜ := by
      rw [preimage_compl]
      exact (htinv g).compl
    apply h.2 (hmem htm htinv hs) (hmem htm.compl htinv_compl hs')
    refine ⟨μ t / c, μ tᶜ / c, ENNReal.div_pos hs hc, ENNReal.div_pos hs' hc, ?_, ?_⟩
    · rw [← ENNReal.add_div, measure_add_measure_compl htm, h.1.2, ENNReal.div_self hc₀ hc]
    · simp [ProbabilityTheory.cond, smul_smul, ← mul_assoc, ENNReal.div_mul_cancel,
        ENNReal.mul_inv_cancel, hs, hs', hc₀, hc, measure_ne_top,
        Measure.restrict_add_restrict_compl htm]
  rw [← hcond] at hs'
  simp [ProbabilityTheory.cond_apply, htm] at hs'

/-- **An extreme invariant probability measure is ergodic**: an extreme point of the invariant
measures of total mass one is ergodic. -/
theorem of_mem_extremePoints
    (h : μ ∈ extremePoints ℝ≥0∞ (invariantMeasuresOfMeasureUnivEq G X 1)) : ErgodicSMul G X μ :=
  of_mem_extremePoints_measure_univ_eq ENNReal.one_ne_top h

variable [MeasurableConstSMul G X]

/-- **Ergodicity is extremality** for an action with measurable scalar maps, among
invariant measures of the same finite total mass. -/
theorem iff_mem_extremePoints_measure_univ_eq [IsFiniteMeasure μ] :
    ErgodicSMul G X μ ↔ μ ∈ extremePoints ℝ≥0∞ (invariantMeasuresOfMeasureUnivEq G X (μ univ)) :=
  ⟨fun _ => mem_extremePoints_measure_univ_eq,
    of_mem_extremePoints_measure_univ_eq (measure_ne_top μ _)⟩

/-- **Ergodicity is extremality** for an action with measurable scalar maps, among
invariant probability measures. -/
theorem iff_mem_extremePoints [IsProbabilityMeasure μ] :
    ErgodicSMul G X μ ↔ μ ∈ extremePoints ℝ≥0∞ (invariantMeasuresOfMeasureUnivEq G X 1) :=
  ⟨fun _ => mem_extremePoints, of_mem_extremePoints⟩

end Action

/-! ### Integral decompositions of an ergodic measure -/

section Mixture

variable {G X Z : Type*} [SMul G X] {m : MeasurableSpace X} [MeasurableConstSMul G X]
  {mZ : MeasurableSpace Z} {μ : Measure X} {π : Measure Z} {κ : Kernel Z X}

/-- **An ergodic probability measure is not a nontrivial mixture of invariant measures.** If `μ`
is the mixture `κ ∘ₘ π` of a Markov kernel whose measures are almost all invariant, then almost
every `κ z` equals `μ`. This is the integral form of `mem_extremePoints`: an extreme point of a
convex set is not a proper finite convex combination, and an ergodic measure is not even a
proper integral one. -/
theorem ae_eq_of_comp_eq [MeasurableSpace.CountablyGenerated X] [IsProbabilityMeasure μ]
    [ErgodicSMul G X μ] [IsMarkovKernel κ] (hκ : ∀ᵐ z ∂π, SMulInvariantMeasure G X (κ z))
    (hμ : κ ∘ₘ π = μ) : ∀ᵐ z ∂π, κ z = μ := by
  have : IsProbabilityMeasure π :=
    ⟨by rw [← Measure.comp_apply_univ (κ := κ), hμ, measure_univ]⟩
  -- The mixture over a measurable set `B` of parameters is an invariant measure below `μ`, hence
  -- the multiple `π B • μ` of it.
  have hmix : ∀ B, MeasurableSet B → κ ∘ₘ π.restrict B = π B • μ := by
    intro B _
    have happly : ∀ s, MeasurableSet s → (κ ∘ₘ π.restrict B) s = ∫⁻ z in B, κ z s ∂π :=
      fun s hs => Measure.bind_apply hs κ.aemeasurable
    have hle : κ ∘ₘ π.restrict B ≤ μ := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [happly s hs, ← hμ, Measure.bind_apply hs κ.aemeasurable]
      exact setLIntegral_le_lintegral _ _
    have := smulInvariantMeasure_comp (π := π.restrict B) (ae_restrict_of_ae hκ)
    obtain ⟨c, hc⟩ := eq_smul_of_absolutelyContinuous G (Measure.absolutelyContinuous_of_le hle)
    have hcB : c = π B := by
      have huniv := congrArg (fun ρ : Measure X => ρ Set.univ) hc
      simpa [Measure.comp_apply_univ] using huniv.symm
    rw [hc, hcB]
  -- Hence `κ z s = μ s` almost surely for each measurable `s`, and a countable generating algebra
  -- of sets pins down a probability measure.
  have hset : ∀ s, MeasurableSet s → (fun z => κ z s) =ᵐ[π] fun _ => μ s := fun s hs =>
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ.measurable_coe hs) measurable_const
      fun B hB _ => by
        rw [← Measure.bind_apply hs κ.aemeasurable, hmix B hB, setLIntegral_const,
          _root_.smul_apply, smul_eq_mul, mul_comm]
  have hall : ∀ᵐ z ∂π, ∀ s : ProbabilityMeasureCodeIndex X, κ z s.val = μ s.val :=
    ae_all_iff.2 fun s => hset _ (measurableSet_probabilityMeasureCodeIndex s)
  filter_upwards [hall] with z hz
  let P : ProbabilityMeasure X := ⟨κ z, inferInstance⟩
  let Q : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  have hcode : P = Q := probabilityMeasureCode_injective <| funext fun s => by
    rw [probabilityMeasureCode_apply, probabilityMeasureCode_apply]
    exact hz s
  exact congrArg Subtype.val hcode

end Mixture

end ErgodicSMul
