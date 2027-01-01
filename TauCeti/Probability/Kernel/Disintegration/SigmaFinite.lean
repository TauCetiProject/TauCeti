/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Prod.Marginal
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.DiracSelection
import TauCeti.Probability.RandomMeasure.AeEq

/-!
# Disintegration with a sigma-finite first marginal

A joint measure whose first marginal is sigma-finite admits a Markov disintegration when its
second space is nonempty standard Borel. This extends Mathlib's finite-measure `Measure.condKernel`:
weight the first marginal by a strictly positive integrable function, disintegrate the resulting
finite joint measure, and remove the weight. The conditional kernel is unique only almost
everywhere for the first marginal; no choice of weight or values on null sets changes it there.

For any kernel `κ` that disintegrates `ρ`, over an arbitrary base and with countably generated
second space, uniqueness holds among s-finite kernels
(`MeasureTheory.Measure.compProd_eq_iff_ae_eq`), and among all families of probability measures,
whether or not they depend measurably on the point, that give the right masses to measurable
rectangles (`MeasureTheory.Measure.ae_eq_of_compProd_fst_eq_of_forall_apply_prod_eq`). If moreover
the diagonal of the second space is measurable, such a `κ` is almost everywhere a Dirac mass
`δ_{P x}` exactly when `ρ` is carried by the graph of `P`
(`MeasureTheory.Measure.ae_eq_dirac_iff_of_compProd_fst_eq`).

A kernel that disintegrates `ρ` also disintegrates the restrictions of `ρ` to cylinders `s × β`
(`MeasureTheory.Measure.compProd_fst_restrict_preimage_fst`) and the multiples of `ρ`
(`MeasureTheory.Measure.compProd_fst_smul`). Its pullback along a measurable embedding `f` of the
base disintegrates the pullback of `ρ` along `f × id`
(`MeasureTheory.Measure.compProd_fst_comap_prodMap_id`).

The Markov disintegration is the one needed for Campbell measures and Palm kernels, whose intensity
marginals need not have finite total mass. The conditioning space has no topological or
standard-Borel assumption.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Chapter 13.

The finite disintegration is Mathlib's `Measure.condKernel`. Its uniqueness among finite kernels is
Mathlib's `ProbabilityTheory.eq_condKernel_of_measure_eq_compProd`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A strictly positive finite weight depending only on the first coordinate does not change
whether a kernel disintegrates a joint measure. -/
theorem withDensity_fst_compProd_eq_iff (ρ : Measure (α × β)) [SFinite ρ.fst]
    (κ : Kernel α β) [IsSFiniteKernel κ] {g : α → ℝ≥0}
    (hg : Measurable g) (hpos : ∀ x, 0 < g x) :
    (ρ.withDensity (fun p ↦ (g p.1 : ℝ≥0∞))).fst ⊗ₘ κ =
        ρ.withDensity (fun p ↦ (g p.1 : ℝ≥0∞)) ↔ ρ.fst ⊗ₘ κ = ρ := by
  rw [fst_withDensity ρ hg.coe_nnreal_ennreal.aemeasurable,
    withDensity_compProd hg.coe_nnreal_ennreal]
  constructor
  · intro h
    have hinv (μ : Measure (α × β)) :
        (μ.withDensity (fun p ↦ (g p.1 : ℝ≥0∞))).withDensity
          (fun p ↦ (g p.1 : ℝ≥0∞)⁻¹) = μ :=
      withDensity_inv_same (by fun_prop)
        (ae_of_all _ fun p ↦ by exact_mod_cast (hpos p.1).ne')
        (ae_of_all _ fun _ ↦ ENNReal.coe_ne_top)
    simpa only [hinv] using congrArg
      (fun μ : Measure (α × β) ↦ μ.withDensity (fun p ↦ (g p.1 : ℝ≥0∞)⁻¹)) h
  · intro h
    rw [h]

/-- Almost all the measures of a kernel that disintegrates `ρ` over its first marginal are
probability measures. The kernel is not assumed to be finite. -/
theorem ae_isProbabilityMeasure_of_compProd_fst_eq {ρ : Measure (α × β)} [SigmaFinite ρ.fst]
    {κ : Kernel α β} (h : ρ.fst ⊗ₘ κ = ρ) : ∀ᵐ x ∂ρ.fst, IsProbabilityMeasure (κ x) := by
  by_cases hκ : IsSFiniteKernel κ
  · have huniv : (fun x ↦ κ x Set.univ) =ᵐ[ρ.fst] fun _ ↦ 1 := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        (κ.measurable_coe MeasurableSet.univ) measurable_const fun s hs _ ↦ ?_
      rw [← compProd_apply_prod hs MeasurableSet.univ, h, Set.prod_univ, setLIntegral_one,
        fst_apply hs]
    filter_upwards [huniv] with x hx using ⟨hx⟩
  · rw [compProd_of_not_isSFiniteKernel _ _ hκ] at h
    simp [← h]

/-- **Uniqueness of disintegrations into probability measures.** Let `κ` be a kernel that
disintegrates `ρ` over its first marginal. A family `ν` of measures, almost all of them probability
measures, with `ρ (s ×ˢ t) = ∫⁻ x in s, ν x t ∂ρ.fst` for all measurable `s` and `t`, agrees almost
everywhere with `κ`. The family is not assumed to depend measurably on `x`. -/
theorem ae_eq_of_compProd_fst_eq_of_forall_apply_prod_eq [MeasurableSpace.CountablyGenerated β]
    {ρ : Measure (α × β)} [SigmaFinite ρ.fst] {κ : Kernel α β} (hκ : ρ.fst ⊗ₘ κ = ρ)
    {ν : α → Measure β} (hprob : ∀ᵐ x ∂ρ.fst, IsProbabilityMeasure (ν x))
    (h : ∀ s t, MeasurableSet s → MeasurableSet t → ρ (s ×ˢ t) = ∫⁻ x in s, ν x t ∂ρ.fst) :
    ν =ᵐ[ρ.fst] κ := by
  by_cases hκs : IsSFiniteKernel κ
  swap
  · rw [compProd_of_not_isSFiniteKernel _ _ hκs] at hκ
    simp [← hκ, Filter.EventuallyEq]
  -- `x ↦ ν x t` has a measurable minorant with the same integrals, which must be `x ↦ κ x t`.
  have hle {t : Set β} (ht : MeasurableSet t) : ∀ᵐ x ∂ρ.fst, κ x t ≤ ν x t := by
    obtain ⟨g, hg, hgle, hgi⟩ := exists_measurable_le_forall_setLIntegral_eq ρ.fst fun x ↦ ν x t
    have hκg : (fun x ↦ κ x t) =ᵐ[ρ.fst] g := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ.measurable_coe ht) hg
        fun s hs _ ↦ ?_
      rw [← hgi, ← compProd_apply_prod hs ht, hκ, h s t hs ht]
    filter_upwards [hκg] with x hx using hx.trans_le (hgle x)
  -- The same bound for the complement gives equality, since both measures have total mass `1`.
  have hκprob := ae_isProbabilityMeasure_of_compProd_fst_eq hκ
  have heq {t : Set β} (ht : MeasurableSet t) : ∀ᵐ x ∂ρ.fst, ν x t = κ x t := by
    filter_upwards [hle ht, hle ht.compl, hprob, hκprob] with x h₁ h₂ _ _
    refine le_antisymm ?_ h₁
    rw [← compl_compl t, prob_compl_eq_one_sub ht.compl, prob_compl_eq_one_sub ht.compl]
    exact tsub_le_tsub_left h₂ 1
  exact ae_eq_of_forall_ae_eq_of_cover (s := fun _ : Unit ↦ Set.univ) (fun _ ↦ .univ)
    (Set.iUnion_const _) (fun _ ↦ hprob.mono fun _ _ ↦ measure_ne_top _ _) fun _ ht ↦ heq ht

/-- Two kernels that disintegrate `ρ` over its first marginal agree almost everywhere. Neither is
assumed to be finite. -/
theorem ae_eq_of_compProd_fst_eq [MeasurableSpace.CountablyGenerated β] {ρ : Measure (α × β)}
    [SigmaFinite ρ.fst] {κ η : Kernel α β} (hκ : ρ.fst ⊗ₘ κ = ρ) (hη : ρ.fst ⊗ₘ η = ρ) :
    κ =ᵐ[ρ.fst] η := by
  by_cases hκs : IsSFiniteKernel κ
  swap
  · rw [compProd_of_not_isSFiniteKernel _ _ hκs] at hκ
    simp [← hκ, Filter.EventuallyEq]
  refine ae_eq_of_compProd_fst_eq_of_forall_apply_prod_eq hη
    (ae_isProbabilityMeasure_of_compProd_fst_eq hκ) fun s t hs ht ↦ ?_
  rw [← compProd_apply_prod hs ht, hκ]

/-- If `η` disintegrates `ρ` over its first marginal, then an s-finite kernel disintegrates `ρ`
exactly when it is almost everywhere equal to `η`. -/
theorem compProd_eq_iff_ae_eq [MeasurableSpace.CountablyGenerated β] {ρ : Measure (α × β)}
    [SigmaFinite ρ.fst] {κ η : Kernel α β} [IsSFiniteKernel κ] (hη : ρ.fst ⊗ₘ η = ρ) :
    ρ.fst ⊗ₘ κ = ρ ↔ κ =ᵐ[ρ.fst] η := by
  refine ⟨fun hκ ↦ ae_eq_of_compProd_fst_eq hκ hη, fun h ↦ ?_⟩
  by_cases hηs : IsSFiniteKernel η
  · rw [compProd_congr h, hη]
  · rw [compProd_of_not_isSFiniteKernel _ _ hηs] at hη
    simp [← hη]

/-- A kernel that disintegrates `ρ` over its first marginal is almost everywhere the Dirac mass at
`P x` exactly when `ρ` is carried by the graph of `P`. The second space is countably generated with
measurable diagonal; the map `P` is not assumed to be measurable. -/
theorem ae_eq_dirac_iff_of_compProd_fst_eq [MeasurableSpace.CountablyGenerated β] [MeasurableEq β]
    {ρ : Measure (α × β)} [SigmaFinite ρ.fst] {κ : Kernel α β} (hκ : ρ.fst ⊗ₘ κ = ρ) {P : α → β} :
    (∀ᵐ x ∂ρ.fst, κ x = dirac (P x)) ↔ ∀ᵐ p ∂ρ, p.2 = P p.1 := by
  by_cases hκs : IsSFiniteKernel κ
  swap
  · rw [compProd_of_not_isSFiniteKernel _ _ hκs] at hκ
    simp [← hκ]
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp [eq_zero_of_isEmpty ρ]
  constructor
  · intro h
    -- `P` agrees almost everywhere with a measurable map `Q`.
    obtain ⟨Q, hQ, hκQ⟩ :=
      κ.exists_ae_eq_deterministic_of_ae_exists_eq_dirac (h.mono fun x hx ↦ ⟨P x, hx⟩)
    have hPQ : ∀ᵐ x ∂ρ.fst, P x = Q x := by
      filter_upwards [h, hκQ] with x hx hx'
      rwa [hx, Kernel.deterministic_apply, dirac_eq_dirac_iff] at hx'
    have hρ : ρ = TauCeti.graphPlan Q ρ.fst := by
      rw [TauCeti.graphPlan_def, ← compProd_deterministic hQ, ← compProd_congr hκQ, hκ]
    rw [hρ]
    exact (TauCeti.ae_snd_eq_graphPlan_iff hQ.aemeasurable).2 (hPQ.mono fun _ hx ↦ hx.symm)
  · intro h
    rw [← hκ] at h
    filter_upwards [ae_ae_of_ae_compProd h, ae_isProbabilityMeasure_of_compProd_fst_eq hκ]
      with x hx _
    exact eq_dirac_of_measure_singleton_eq_one
      ((mem_ae_iff_prob_eq_one (measurableSet_singleton _)).1 hx)

/-- The first marginal of a measure that is disintegrated over it by some kernel is s-finite. -/
private theorem sFinite_fst_of_compProd_fst_eq {ρ : Measure (α × β)} {κ : Kernel α β}
    (hκ : ρ.fst ⊗ₘ κ = ρ) : SFinite ρ.fst := by
  by_contra h
  rw [compProd_of_not_sfinite _ _ h] at hκ
  exact h (by rw [← hκ, fst_zero]; infer_instance)

/-- A kernel that disintegrates `ρ` over its first marginal also disintegrates the restriction of
`ρ` to the pairs with first coordinate in a measurable set. -/
theorem compProd_fst_restrict_preimage_fst {ρ : Measure (α × β)} {κ : Kernel α β}
    (hκ : ρ.fst ⊗ₘ κ = ρ) {s : Set α} (hs : MeasurableSet s) :
    (ρ.restrict (Prod.fst ⁻¹' s)).fst ⊗ₘ κ = ρ.restrict (Prod.fst ⁻¹' s) := by
  have := sFinite_fst_of_compProd_fst_eq hκ
  rw [fst_restrict_preimage_fst ρ hs, compProd_restrict_left _ _ hs, hκ, Set.prod_univ]

/-- A kernel that disintegrates `ρ` over its first marginal also disintegrates the multiples of
`ρ`. -/
theorem compProd_fst_smul {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    {ρ : Measure (α × β)} {κ : Kernel α β} (hκ : ρ.fst ⊗ₘ κ = ρ) (c : R) :
    (c • ρ).fst ⊗ₘ κ = c • ρ := by
  rw [fst_smul, ← smul_one_smul ℝ≥0∞ c ρ.fst, compProd_smul_left', hκ, smul_one_smul]

/-- If `κ` disintegrates `ρ` over its first marginal and `f` is a measurable embedding into the
base, then the pullback of `κ` along `f` disintegrates the pullback of `ρ` along `f × id`. -/
theorem compProd_fst_comap_prodMap_id {γ : Type*} [MeasurableSpace γ] {ρ : Measure (α × β)}
    {κ : Kernel α β} (hκ : ρ.fst ⊗ₘ κ = ρ) {f : γ → α} (hf : MeasurableEmbedding f) :
    (ρ.comap (Prod.map f id)).fst ⊗ₘ κ.comap f hf.measurable = ρ.comap (Prod.map f id) := by
  by_cases hκs : IsSFiniteKernel κ
  swap
  · rw [compProd_of_not_isSFiniteKernel _ _ hκs] at hκ
    rw [← hκ, comap_zero, fst_zero, compProd_zero_left]
  have := sFinite_fst_of_compProd_fst_eq hκ
  rw [hf.fst_comap_prodMap_id, ← hf.comap_compProd ρ.fst κ, hκ]

variable [StandardBorelSpace β] [Nonempty β]

/-- Existence of a Markov disintegration for a measure with sigma-finite first marginal.
The second space must be standard Borel, but the first space is arbitrary measurable. -/
theorem exists_isMarkovKernel_compProd_eq (ρ : Measure (α × β)) [SigmaFinite ρ.fst] :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ ρ.fst ⊗ₘ κ = ρ := by
  obtain ⟨g, hpos, hg, hint⟩ := exists_pos_lintegral_lt_of_sigmaFinite ρ.fst one_ne_zero
  let σ := ρ.withDensity (fun p ↦ (g p.1 : ℝ≥0∞))
  have : IsFiniteMeasure σ :=
    ρ.isFiniteMeasure_withDensity_fst hg.coe_nnreal_ennreal.aemeasurable hint.ne_top
  exact ⟨σ.condKernel, inferInstance,
    (withDensity_fst_compProd_eq_iff ρ σ.condKernel hg hpos).1 (σ.disintegrate σ.condKernel)⟩

/-- A chosen Markov disintegration of a joint measure with sigma-finite first marginal.
It is characterized up to first-marginal-almost-everywhere equality by
`compProd_fst_sigmaFiniteCondKernel` and `eq_sigmaFiniteCondKernel_of_measure_eq_compProd`. -/
def sigmaFiniteCondKernel (ρ : Measure (α × β)) [SigmaFinite ρ.fst] : Kernel α β :=
  (exists_isMarkovKernel_compProd_eq ρ).choose

instance (ρ : Measure (α × β)) [SigmaFinite ρ.fst] :
    IsMarkovKernel ρ.sigmaFiniteCondKernel :=
  (exists_isMarkovKernel_compProd_eq ρ).choose_spec.1

/-- The chosen sigma-finite conditional kernel reconstructs the original joint measure. -/
theorem compProd_fst_sigmaFiniteCondKernel (ρ : Measure (α × β)) [SigmaFinite ρ.fst] :
    ρ.fst ⊗ₘ ρ.sigmaFiniteCondKernel = ρ :=
  (exists_isMarkovKernel_compProd_eq ρ).choose_spec.2

instance (ρ : Measure (α × β)) [SigmaFinite ρ.fst] :
    ρ.IsCondKernel ρ.sigmaFiniteCondKernel :=
  ⟨compProd_fst_sigmaFiniteCondKernel ρ⟩

/-- Any kernel reconstructing the joint measure agrees with its chosen sigma-finite conditional
kernel almost everywhere. In particular the choice of positive weight is immaterial. -/
theorem eq_sigmaFiniteCondKernel_of_measure_eq_compProd
    (ρ : Measure (α × β)) [SigmaFinite ρ.fst] (κ : Kernel α β)
    (hκ : ρ.fst ⊗ₘ κ = ρ) : κ =ᵐ[ρ.fst] ρ.sigmaFiniteCondKernel :=
  ae_eq_of_compProd_fst_eq hκ (compProd_fst_sigmaFiniteCondKernel ρ)

/-- An s-finite kernel is a disintegration exactly when it is almost everywhere equal to the
chosen sigma-finite conditional kernel. -/
theorem compProd_eq_iff_ae_eq_sigmaFiniteCondKernel (ρ : Measure (α × β)) [SigmaFinite ρ.fst]
    (κ : Kernel α β) [IsSFiniteKernel κ] :
    ρ.fst ⊗ₘ κ = ρ ↔ κ =ᵐ[ρ.fst] ρ.sigmaFiniteCondKernel :=
  compProd_eq_iff_ae_eq (compProd_fst_sigmaFiniteCondKernel ρ)

/-- For finite joint measures the sigma-finite construction agrees almost everywhere with
Mathlib's finite conditional kernel. -/
theorem sigmaFiniteCondKernel_ae_eq_condKernel (ρ : Measure (α × β)) [IsFiniteMeasure ρ] :
    ρ.sigmaFiniteCondKernel =ᵐ[ρ.fst] ρ.condKernel :=
  (eq_sigmaFiniteCondKernel_of_measure_eq_compProd ρ ρ.condKernel
    (ρ.disintegrate ρ.condKernel)).symm

end MeasureTheory.Measure
