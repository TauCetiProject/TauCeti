/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Disintegrating transport plans

A coupling can be read in two equivalent ways: as a measure on a product with prescribed
marginals, or as a source measure followed by a probability kernel whose averaged law is the
target. This file connects the coupling API to Mathlib's composition-product and regular
conditional-kernel APIs.

For a Markov kernel `κ : Kernel X Y`, the composition-product `μ ⊗ₘ κ` couples `μ` to the
averaged law `κ ∘ₘ μ`. Conversely, when the target space is standard Borel, a finite coupling
`π` reconstructs as `μ ⊗ₘ π.condKernel`, and its conditional kernel averages to the prescribed
target. Any other finite kernel reconstructing the same plan agrees with `π.condKernel`
`μ`-almost everywhere.

When the plan is concentrated on a set that meets almost every vertical line in at most one
point, the conditional kernel is almost everywhere a Dirac mass, so the plan is determined by its
source marginal and that set; this is the form in which uniqueness of contact partners becomes
uniqueness of optimal plans.

## Main statements

* `TauCeti.isCoupling_compProd` constructs a coupling from a source measure and a Markov kernel;
* `TauCeti.isCoupling_compProd_iff` characterizes when that coupling has a specified target;
* `TauCeti.IsCoupling.compProd` extends a base coupling by a kernel of fibre couplings;
* `TauCeti.IsCoupling.compProd_condKernel` reconstructs a finite coupling from its source
  marginal and Mathlib's conditional kernel;
* `TauCeti.IsCoupling.condKernel_comp` identifies the averaged conditional law with the target
  marginal;
* `TauCeti.IsCoupling.ae_eq_condKernel_iff_compProd_eq` gives the coupling-facing uniqueness
  criterion for conditional kernels;
* `TauCeti.IsCoupling.compProd_condDistrib` and
  `TauCeti.IsCoupling.condDistrib_ae_eq_condKernel` give the same reconstruction through the
  conditional distribution of the two coordinate maps and identify the two Mathlib interfaces;
* `TauCeti.IsCoupling.ae_exists_condKernel_eq_dirac` and
  `TauCeti.IsCoupling.eq_of_ae_mem_of_subsingleton` — a coupling concentrated on a set with
  almost all sections subsingletons has Dirac conditional laws, and is determined by its source
  marginal and that set;
* the corresponding declarations in `TauCeti.Coupling` specialize these results to the bundled
  probability-coupling type.

The construction and uniqueness theorem consume Mathlib's `MeasureTheory.Measure.disintegrate` and
`ProbabilityTheory.eq_condKernel_of_measure_eq_compProd`; no disintegration is rebuilt here.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, 2009, Chapter 5, especially
  Theorem 5.3 (disintegration of measures). The presentation here uses Mathlib's regular
  conditional kernels on a standard Borel target.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

universe u v

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}

/-- The composition-product of a measure and a Markov kernel couples the measure to the law
obtained by averaging the kernel against it. This is the unbundled reconstruction of a joint law
from a marginal and a conditional probability kernel. -/
theorem isCoupling_compProd (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsCoupling (μ ⊗ₘ κ) μ (κ ∘ₘ μ) where
  fst_eq := Measure.fst_compProd μ κ
  snd_eq := Measure.snd_compProd μ κ

/-- A composition-product has prescribed marginals `μ` and `ν` exactly when averaging its Markov
kernel against `μ` gives `ν`. -/
@[simp]
theorem isCoupling_compProd_iff (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsCoupling (μ ⊗ₘ κ) μ ν ↔ κ ∘ₘ μ = ν := by
  constructor
  · intro h
    simpa only [Measure.snd_compProd] using h.snd_eq
  · intro h
    exact ⟨Measure.fst_compProd μ κ, (Measure.snd_compProd μ κ).trans h⟩

namespace IsCoupling

open MeasureTheory.Measure in
open scoped BoundedContinuousFunction in
/-- The increment of a coupling with integrable marginals is integrable, and its integral
against a test function of the first coordinate can be computed fibrewise. -/
theorem integral_mul_sub_compProd {μ ν : Measure ℝ} {κ : Kernel ℝ ℝ}
    (hπ : IsCoupling (μ ⊗ₘ κ) μ ν) (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable (fun z : ℝ × ℝ ↦ z.2 - z.1) (μ ⊗ₘ κ) ∧
      ∀ g : ℝ →ᵇ ℝ, ∫ z, g z.1 * (z.2 - z.1) ∂(μ ⊗ₘ κ) =
        ∫ x, g x * ∫ y, (y - x) ∂κ x ∂μ := by
  have hi : Integrable (fun z : ℝ × ℝ ↦ z.2 - z.1) (μ ⊗ₘ κ) :=
    (hπ.measurePreserving_snd.integrable_comp_of_integrable hν).sub
      (hπ.measurePreserving_fst.integrable_comp_of_integrable hμ)
  refine ⟨hi, fun g ↦ ?_⟩
  have hg : Integrable (fun z : ℝ × ℝ ↦ g z.1 * (z.2 - z.1)) (μ ⊗ₘ κ) :=
    hi.bdd_mul (c := ‖g‖) (by fun_prop) (ae_of_all _ fun z ↦ g.norm_coe_le_norm z.1)
  by_cases h : μ = 0
  · simp [h]
  have hne : μ ⊗ₘ κ ≠ 0 := fun he ↦ h (by rw [← hπ.fst_eq, he]; simp)
  have : SFinite μ := Classical.byContradiction fun hn ↦ hne (compProd_of_not_sfinite μ κ hn)
  have : IsSFiniteKernel κ :=
    Classical.byContradiction fun hn ↦ hne (compProd_of_not_isSFiniteKernel μ κ hn)
  rw [Measure.integral_compProd hg]
  simp only [integral_const_mul]

/-- Extend an s-finite coupling by an s-finite kernel coupling the fibre laws almost everywhere.
Pairing each base coordinate with its fibre gives a coupling of the composition-products. -/
theorem compProd {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] [SFinite π]
    {κ : Kernel X S} {η : Kernel Y T}
    [IsSFiniteKernel κ] [IsSFiniteKernel η] {ξ : Kernel (X × Y) (S × T)} [IsSFiniteKernel ξ]
    (hπ : IsCoupling π μ ν) (hξ : ∀ᵐ z ∂π, IsCoupling (ξ z) (κ z.1) (η z.2)) :
    IsCoupling ((π ⊗ₘ ξ).map fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
  have h₁ : MeasurePreserving (Prod.map Prod.fst Prod.fst) (π ⊗ₘ ξ) (μ ⊗ₘ κ) :=
    hπ.measurePreserving_fst.compProd measurable_fst (hξ.mono fun _ hz ↦ hz.measurePreserving_fst)
  have h₂ : MeasurePreserving (Prod.map Prod.snd Prod.snd) (π ⊗ₘ ξ) (ν ⊗ₘ η) :=
    hπ.measurePreserving_snd.compProd measurable_snd (hξ.mono fun _ hz ↦ hz.measurePreserving_snd)
  exact isCoupling_map_prodMk_of_measurePreserving h₁ h₂

variable [StandardBorelSpace Y] [Nonempty Y] [IsFiniteMeasure π]

/-- A finite coupling is reconstructed by composing its source marginal with Mathlib's regular
conditional kernel of the second coordinate given the first. -/
theorem compProd_condKernel (hπ : IsCoupling π μ ν) : μ ⊗ₘ π.condKernel = π := by
  rw [← hπ.fst_eq]
  exact Measure.disintegrate π π.condKernel

/-- Averaging the conditional kernel of a finite coupling against its source marginal gives its
target marginal. -/
theorem condKernel_comp (hπ : IsCoupling π μ ν) : π.condKernel ∘ₘ μ = ν := by
  let _ : IsFiniteMeasure μ := by
    rw [← hπ.fst_eq]
    infer_instance
  rw [← Measure.snd_compProd, hπ.compProd_condKernel, hπ.snd_eq]

/-- A finite kernel agrees almost everywhere with the regular conditional kernel of a finite
coupling exactly when its composition-product with the source marginal reconstructs that
coupling. This is the coupling-facing uniqueness theorem for disintegration. -/
theorem ae_eq_condKernel_iff_compProd_eq (hπ : IsCoupling π μ ν) (κ : Kernel X Y)
    [IsFiniteKernel κ] : κ =ᵐ[μ] π.condKernel ↔ μ ⊗ₘ κ = π := by
  let _ : IsFiniteMeasure μ := by
    rw [← hπ.fst_eq]
    infer_instance
  constructor
  · intro hκ
    exact (Measure.compProd_congr hκ).trans hπ.compProd_condKernel
  · intro hκ
    have hreconstruct : π = π.fst ⊗ₘ κ := by
      rw [hπ.fst_eq, hκ]
    have hunique := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hreconstruct
    rw [hπ.fst_eq] at hunique
    filter_upwards [hunique] with x hx
    exact hx

/-- The conditional distribution of the second coordinate given the first reconstructs a finite
coupling from its source marginal. This is the coordinate-map form of
`TauCeti.IsCoupling.compProd_condKernel`. -/
theorem compProd_condDistrib (hπ : IsCoupling π μ ν) :
    μ ⊗ₘ condDistrib Prod.snd Prod.fst π = π := by
  rw [← hπ.fst_eq]
  have heta : (fun z : X × Y ↦ (z.1, z.2)) = id := funext Prod.eta
  simpa only [Measure.fst, heta, Measure.map_id] using
    (ProbabilityTheory.compProd_map_condDistrib (μ := π) (X := Prod.fst) (Y := Prod.snd)
      measurable_fst.aemeasurable measurable_snd.aemeasurable)

/-- The conditional distribution of the second coordinate given the first averages against the
source marginal to the target marginal. -/
theorem condDistrib_comp (hπ : IsCoupling π μ ν) :
    condDistrib Prod.snd Prod.fst π ∘ₘ μ = ν := by
  rw [← hπ.fst_eq, ← hπ.snd_eq]
  exact ProbabilityTheory.condDistrib_comp_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable

/-- For a finite coupling, the conditional distribution of the second coordinate given the first
is almost everywhere the same kernel as Mathlib's regular conditional kernel of the joint
measure. -/
theorem condDistrib_ae_eq_condKernel (hπ : IsCoupling π μ ν) :
    condDistrib Prod.snd Prod.fst π =ᵐ[μ] π.condKernel :=
  (hπ.ae_eq_condKernel_iff_compProd_eq _).2 hπ.compProd_condDistrib

/-- A finite coupling concentrated on a set whose sections `{y | (x, y) ∈ s}` are
`μ`-almost all subsingletons is deterministic: for `μ`-almost every `x`, its conditional kernel
at `x` is the Dirac mass at the unique point of the section. No measurability of `s` is
needed. -/
theorem ae_exists_condKernel_eq_dirac (hπ : IsCoupling π μ ν) {s : Set (X × Y)}
    (hs : ∀ᵐ z ∂π, z ∈ s) (hsub : ∀ᵐ x ∂μ, {y | (x, y) ∈ s}.Subsingleton) :
    ∀ᵐ x ∂μ, ∃ y, (x, y) ∈ s ∧ π.condKernel x = Measure.dirac y := by
  let _ : IsFiniteMeasure μ := by
    rw [← hπ.fst_eq]
    infer_instance
  rw [← hπ.compProd_condKernel] at hs
  filter_upwards [Measure.ae_ae_of_ae_compProd hs, hsub] with x hx hxsub
  obtain ⟨y, hy⟩ := hx.exists
  refine ⟨y, hy, ?_⟩
  have hae : ∀ᵐ y' ∂π.condKernel x, y' ∈ ({y} : Finset Y) :=
    hx.mono fun y' hy' ↦ Finset.mem_singleton.2 (hxsub hy' hy)
  rw [Measure.ae_mem_finset_iff, Finset.sum_singleton] at hae
  have hy1 : π.condKernel x {y} = 1 := by
    simpa using (congrArg (fun m : Measure Y ↦ m Set.univ) hae).symm
  rw [hae, hy1, one_smul]

omit [Nonempty Y] in
/-- Two finite couplings with the same source marginal, concentrated on a common set whose
sections are `μ`-almost all subsingletons, are equal. In particular their target marginals
agree. -/
theorem eq_of_ae_mem_of_subsingleton {π' : Measure (X × Y)} {ν' : Measure Y}
    (hπ : IsCoupling π μ ν) (hπ' : IsCoupling π' μ ν') {s : Set (X × Y)}
    (hs : ∀ᵐ z ∂π, z ∈ s) (hs' : ∀ᵐ z ∂π', z ∈ s)
    (hsub : ∀ᵐ x ∂μ, {y | (x, y) ∈ s}.Subsingleton) : π = π' := by
  rcases isEmpty_or_nonempty Y with hY | _
  · have : IsEmpty (X × Y) := ⟨fun z ↦ hY.false z.2⟩
    exact Subsingleton.elim _ _
  let _ : IsFiniteMeasure μ := by
    rw [← hπ.fst_eq]
    infer_instance
  let _ : IsFiniteMeasure π' := hπ'.isFiniteMeasure
  rw [← hπ.compProd_condKernel, ← hπ'.compProd_condKernel]
  refine Measure.compProd_congr ?_
  filter_upwards [hπ.ae_exists_condKernel_eq_dirac hs hsub,
    hπ'.ae_exists_condKernel_eq_dirac hs' hsub, hsub] with x ⟨y, hy, hκ⟩ ⟨y', hy', hκ'⟩ hxsub
  rw [hκ, hκ', hxsub hy hy']

end IsCoupling

namespace Coupling

variable {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
  [StandardBorelSpace Y] [Nonempty Y]

/-- The underlying measure of a bundled probability coupling is reconstructed from its source
law and regular conditional kernel. -/
@[simp]
theorem compProd_condKernel (π : Coupling μ ν) :
    μ.toMeasure ⊗ₘ π.val.toMeasure.condKernel = π.val.toMeasure :=
  π.property.compProd_condKernel

/-- The regular conditional kernel of a bundled probability coupling averages to its prescribed
target law. -/
@[simp]
theorem condKernel_comp (π : Coupling μ ν) :
    π.val.toMeasure.condKernel ∘ₘ μ.toMeasure = ν.toMeasure :=
  π.property.condKernel_comp

/-- A finite kernel is a version of the regular conditional kernel of a bundled probability
coupling exactly when it reconstructs the coupling from its source law. -/
theorem ae_eq_condKernel_iff_compProd_eq (π : Coupling μ ν) (κ : Kernel X Y)
    [IsFiniteKernel κ] :
    κ =ᵐ[μ.toMeasure] π.val.toMeasure.condKernel ↔ μ.toMeasure ⊗ₘ κ = π.val.toMeasure :=
  π.property.ae_eq_condKernel_iff_compProd_eq κ

/-- The coordinate conditional distribution of a bundled probability coupling reconstructs its
underlying joint law. -/
@[simp]
theorem compProd_condDistrib (π : Coupling μ ν) :
    μ.toMeasure ⊗ₘ condDistrib Prod.snd Prod.fst π.val.toMeasure = π.val.toMeasure :=
  π.property.compProd_condDistrib

/-- The coordinate conditional distribution of a bundled probability coupling averages to its
target law. -/
@[simp]
theorem condDistrib_comp (π : Coupling μ ν) :
    condDistrib Prod.snd Prod.fst π.val.toMeasure ∘ₘ μ.toMeasure = ν.toMeasure :=
  π.property.condDistrib_comp

/-- The coordinate conditional distribution and regular conditional kernel of a bundled
probability coupling agree almost everywhere under its source law. -/
theorem condDistrib_ae_eq_condKernel (π : Coupling μ ν) :
    condDistrib Prod.snd Prod.fst π.val.toMeasure =ᵐ[μ.toMeasure]
      π.val.toMeasure.condKernel :=
  π.property.condDistrib_ae_eq_condKernel

/-- A bundled coupling concentrated on a set with almost everywhere subsingleton sections has
Dirac conditional laws at points of those sections. -/
theorem ae_exists_condKernel_eq_dirac (π : Coupling μ ν) {s : Set (X × Y)}
    (hs : ∀ᵐ z ∂π.val.toMeasure, z ∈ s)
    (hsub : ∀ᵐ x ∂μ.toMeasure, {y | (x, y) ∈ s}.Subsingleton) :
    ∀ᵐ x ∂μ.toMeasure, ∃ y, (x, y) ∈ s ∧
      π.val.toMeasure.condKernel x = Measure.dirac y :=
  π.property.ae_exists_condKernel_eq_dirac hs hsub

omit [Nonempty Y] in
/-- Bundled couplings with the same source and almost everywhere the same uniquely determined
partner in a set have equal underlying plan measures. -/
theorem eq_of_ae_mem_of_subsingleton {ν' : ProbabilityMeasure Y}
    (π : Coupling μ ν) (π' : Coupling μ ν') {s : Set (X × Y)}
    (hs : ∀ᵐ z ∂π.val.toMeasure, z ∈ s)
    (hs' : ∀ᵐ z ∂π'.val.toMeasure, z ∈ s)
    (hsub : ∀ᵐ x ∂μ.toMeasure, {y | (x, y) ∈ s}.Subsingleton) :
    π.val.toMeasure = π'.val.toMeasure :=
  π.property.eq_of_ae_mem_of_subsingleton π'.property hs hs' hsub

end Coupling

end TauCeti
