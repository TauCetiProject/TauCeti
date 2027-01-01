/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.Subshift
public import TauCeti.MeasureTheory.Group.ErgodicExtreme
public import Mathlib.Probability.Kernel.Proper
public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Gibbs.Quasilocal
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.Data.Finset.Update
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.MarkovRandomField.Brook
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Specifications and Gibbs measures on a subshift

Let `X` be a subshift of configurations `I → S` (`TauCeti.Subshift`). A *specification* on `X`
(`TauCeti.Specification X`) is a family of Markov kernels `γ_Λ`, indexed by the finite sets
`Λ ⊆ I`, where `γ_Λ (· | ω)` is the law of a configuration resampled inside `Λ` given the
configuration `ω` outside `Λ`. Formally:

* `γ_Λ` is a kernel from `X` with the exterior σ-algebra `𝓕_{Λᶜ}` (`TauCeti.Subshift.exterior`)
  to `X` with the trace of the product σ-algebra, so `ω ↦ γ_Λ (C | ω)` depends only on the
  coordinates of `ω` outside `Λ`;
* each `γ_Λ` is proper (Mathlib's `ProbabilityTheory.Kernel.IsProper`):
  `γ_Λ (C ∩ B | ω) = 1_B(ω) γ_Λ (C | ω)` for exterior events `B`, so `γ_Λ (· | ω)` keeps the
  configuration outside `Λ`;
* the family is consistent: `γ_Λ ∘ₖ γ_Δ = γ_Δ` for `Λ ⊆ Δ`, that is, resampling `Δ` and then
  `Λ` is resampling `Δ`.

The finite-region kernels on the full shift are finite sums of point masses
(`Specification.kernel_eq_sum_updateFinset`). Positive single-site kernels determine the
specification (`Specification.eq_of_kernel_singleton_eq`, Georgii, Comment (3.2)); this also
provides the uniqueness step for positive homogeneous Markov specifications.

A measure `μ` is Gibbs for `γ` (`TauCeti.Specification.IsGibbs`) when `μ.bind γ_Λ = μ` for every
finite `Λ`. These are the DLR equations of statistical mechanics: for probability measures,
`μ` is Gibbs iff each `γ_Λ (C | ·)` is a version of the conditional probability of `C` given the
configuration outside `Λ` (`TauCeti.Specification.isGibbs_iff_ae_eq_condExp`). By consistency it
suffices to check the equations on a cofinal family of finite sets
(`TauCeti.Specification.isGibbs_of_forall_exists_subset`), and for a finite measure it
suffices to check `∫ γ_Λ (C | ω) dμ(ω) = μ(C)` on the measurable cylinder events `C`
(`TauCeti.Specification.isGibbs_iff_forall_lintegral_eq`).

The Gibbs probability measures form a convex set (`TauCeti.Specification.convex_gibbsMeasures`),
as do the invariant ones (`TauCeti.Specification.gibbsInvariant`, a subset of Tau Ceti's convex
set `TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq` of invariant probability measures).
An invariant measure on all configurations that is carried by `X` pulls back to an invariant
measure on `X` of the same mass
(`TauCeti.Subshift.comap_val_mem_invariantMeasuresOfMeasureUnivEq`).
The kernels of the specifications built from finite-volume laws `ν ω` on the configurations are
their pull-backs `ω ↦ (ν ω).comap Subtype.val` to a measurable subshift
(`TauCeti.Subshift.comapValKernel`). Such a kernel is proper as soon as each `ν ω` is carried by
the configurations equal to `ω` off `Λ` (`TauCeti.Subshift.isProper_comapValKernel`).
For an equivariant specification the action of `Γ` preserves the Gibbs measures
(`TauCeti.Specification.IsGibbs.map_smul`).
A specification is quasilocal (`TauCeti.Specification.IsQuasilocal`) when the mass
`γ_Λ (C | ω)` of every cylinder event `C` is a continuous function of `ω`. A specification on the
full shift is uniformly quasilocal (`TauCeti.Specification.IsUniformlyQuasilocal`) when each such
mass is a quasilocal function of `ω` (`TauCeti.IsQuasilocalFun`): it is determined up to `ε` by
the spins of `ω` in a finite set. Whether a specification is uniformly quasilocal does not depend
on the topology of the spin space, which is needed only to form the full shift. Over a discrete
spin space a uniformly quasilocal specification is quasilocal
(`TauCeti.Specification.IsUniformlyQuasilocal.isQuasilocal`), and over a finite discrete spin
space the two notions agree (`TauCeti.Specification.isUniformlyQuasilocal_iff_isQuasilocal`), by
compactness of the configuration space. This is Georgii's quasilocality of a specification,
Definition (2.23), read on cylinder events.
Uniformly quasilocal kernels preserve bounded measurable quasilocal functions
(`Specification.IsUniformlyQuasilocal.isQuasilocalFun_integral_kernel`). On the full shift the
kernel `γ_Λ (· | ω)` only resamples the spins in `Λ` (`Specification.map_updateFinset_kernel`),
so its integrals are integrals over the joint law of these spins
(`Specification.integral_kernel_eq_integral_updateFinset`); the forms for one site are
`Specification.map_update_kernel_singleton` and
`Specification.integral_kernel_singleton_eq_integral_update`. Over a finite discrete spin space
the single-site kernel is the finite sum of point masses `Specification.kernel_singleton_eq_sum`,
whose masses add up to `1` (`Specification.sum_kernel_singleton_apply_eq_one`); integrals against
it are the corresponding weighted sums (`Specification.integral_kernel_singleton`). The
preservation of quasilocal functions and the resampling identity adapt
`isUniformlyLocal_siteMean` and `map_singleSiteLaw_update` from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), `MSSS/Lattice/Gibbs/Dobrushin.lean`.
Reweighting a Gibbs measure by a density measurable for every exterior σ-algebra, such as a
tail-measurable density, gives a Gibbs measure (`TauCeti.Specification.IsGibbs.withDensity`);
this is the step of the face property of invariant Gibbs measures that involves the
specification.

The definition follows Georgii, *Gibbs measures and phase transitions* (2nd ed., 2011),
Chapter 1, and Sheffield, *Random surfaces* (Astérisque 304, 2005), Section 1.1.2.
Its shape, with kernels `Kernel[cylinderEvents Λᶜ]` and the consistency equation
`(γ Λ).comap id _ ∘ₖ γ Δ = γ Δ`, is that of the specifications of the GibbsMeasure project of
Yaël Dillies and Matteo Cipollina (`github.com/YaelDillies/gibbs-measure`, file
`GibbsMeasure/Specification.lean`), which live on the full product space; here they live on a
subshift, and the Markov property and properness are fields of the structure.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.MeasureTheory
open scoped ENNReal Pointwise

namespace TauCeti

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S] [MeasurableSpace S]

/-- An invariant measure of mass `c` on the configurations, carried by a subshift `X`, pulls back
to an invariant measure of mass `c` on `X`, for an action on configurations given by
`(g • ω) i = ω (g⁻¹ • i)`. -/
theorem Subshift.comap_val_mem_invariantMeasuresOfMeasureUnivEq [OpensMeasurableSpace (I → S)]
    {X : Subshift Γ I S} [SMul Γ (I → S)]
    (hσ : ∀ (g : Γ) (ω : I → S) i, (g • ω) i = ω (g⁻¹ • i)) {c : ℝ≥0∞} {μ : Measure (I → S)}
    (hμ : μ ∈ invariantMeasuresOfMeasureUnivEq Γ (I → S) c) (hX : ∀ᵐ ω ∂μ, ω ∈ X) :
    μ.comap ((↑) : X → I → S) ∈ invariantMeasuresOfMeasureUnivEq Γ X c := by
  obtain ⟨hinv, huniv⟩ := mem_invariantMeasuresOfMeasureUnivEq_iff.1 hμ
  have hemb : MeasurableEmbedding ((↑) : X → I → S) :=
    MeasurableEmbedding.subtypeVal X.measurableSet_coe
  refine mem_invariantMeasuresOfMeasureUnivEq_iff.2
    ⟨(hemb.smulInvariantMeasure_map_iff fun g ω => funext fun i => (hσ g ω i).symm).1 ?_, ?_⟩
  · rw [X.map_comap_val_of_ae_mem hX]
    exact hinv
  · rw [hemb.comap_apply, image_univ, Subtype.range_coe_subtype, ← huniv]
    exact measure_congr (ae_eq_univ.2 (ae_iff.1 hX))

namespace Subshift

variable {X : Subshift Γ I S}

variable (X) in
/-- The kernel on a measurable subshift `X` that pulls a family `ν ω` of measures on the
configurations back to `X`, `ω ↦ (ν ω).comap Subtype.val`, built with `Kernel.comapRight`. It is
measurable for the exterior σ-algebra of `Λ` as soon as each mass `ν ω (A)` of a measurable set
is. The kernels of the specifications built from finite-volume laws are of this form. -/
noncomputable def comapValKernel (hX : MeasurableSet (X : Set (I → S))) (Λ : Set I)
    (ν : (I → S) → Measure (I → S))
    (hν : ∀ ⦃A : Set (I → S)⦄, MeasurableSet A → Measurable[X.exterior Λ] fun ω : X ↦ ν ω.val A) :
    Kernel[X.exterior Λ] X X :=
  Kernel.comapRight (@Kernel.mk _ _ (X.exterior Λ) _ (fun ω ↦ ν ω.val) <|
    Measure.measurable_of_measurable_coe (mβ := X.exterior Λ) _ hν) (.subtypeVal hX)

variable {hX : MeasurableSet (X : Set (I → S))} {Λ : Set I} {ν : (I → S) → Measure (I → S)}
  {hν : ∀ ⦃A : Set (I → S)⦄, MeasurableSet A → Measurable[X.exterior Λ] fun ω : X ↦ ν ω.val A}

/-- The measure `X.comapValKernel hX Λ ν hν ω` is the pull-back of `ν ω` to `X`. -/
theorem comapValKernel_apply_eq_comap (ω : X) :
    X.comapValKernel hX Λ ν hν ω = (ν ω.val).comap Subtype.val :=
  (rfl)

/-- The kernel `X.comapValKernel hX Λ ν hν` gives a set `C ⊆ X` the `ν ω`-mass of its image. -/
@[simp]
theorem comapValKernel_apply (ω : X) (C : Set X) :
    X.comapValKernel hX Λ ν hν ω C = ν ω.val (Subtype.val '' C) :=
  (MeasurableEmbedding.subtypeVal hX).comap_apply _ _

/-- If `ν ω` is carried by `X`, pushing the measure `X.comapValKernel hX Λ ν hν ω` forward along
the inclusion of `X` into the configurations gives `ν ω` back. -/
theorem map_val_comapValKernel {ω : X} (hω : ∀ᵐ x ∂ν ω.val, x ∈ X) :
    (X.comapValKernel hX Λ ν hν ω).map Subtype.val = ν ω.val := by
  have hemb : MeasurableEmbedding (Subtype.val : X → I → S) := .subtypeVal hX
  rw [comapValKernel_apply_eq_comap, hemb.map_comap, Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem hω]

/-- If `ν ω` is carried by `X`, integrating against `X.comapValKernel hX Λ ν hν ω` is integrating
against `ν ω`. -/
theorem lintegral_comapValKernel {ω : X} (hω : ∀ᵐ x ∂ν ω.val, x ∈ X) (f : (I → S) → ℝ≥0∞) :
    ∫⁻ x, f x.val ∂X.comapValKernel hX Λ ν hν ω = ∫⁻ x, f x ∂ν ω.val := by
  have hemb : MeasurableEmbedding (Subtype.val : X → I → S) := .subtypeVal hX
  rw [← map_val_comapValKernel (hX := hX) (hν := hν) hω, hemb.lintegral_map]

/-- **Properness of a pulled-back kernel.** If each `ν ω` is carried by the configurations equal to
`ω` off `Λ`, the kernel `X.comapValKernel hX Λ ν hν` is proper: an exterior event of `Λ` holds
`ν ω`-almost surely when it holds for `ω`, and fails `ν ω`-almost surely otherwise. -/
theorem isProper_comapValKernel (h : ∀ ω : X, ν ω.val {x | ∀ i ∉ Λ, x i = ω.val i}ᶜ = 0) :
    (X.comapValKernel hX Λ ν hν).IsProper := by
  refine (Kernel.isProper_iff_inter_eq_indicator_mul (X.exterior_le Λ)).2 fun A _ B hB ω ↦ ?_
  rw [exterior_def, MeasurableSpace.measurableSet_comap] at hB
  obtain ⟨B, hB, rfl⟩ := hB
  have hdep := hB.dependsOn_of_cylinderEvents
  have hmem {x : I → S} (hx : ∀ i ∉ Λ, x i = ω.val i) : (x ∈ B) = (ω.val ∈ B) :=
    hdep fun i hi ↦ hx i hi
  rw [comapValKernel_apply, comapValKernel_apply, image_inter_preimage]
  by_cases hωB : ω.val ∈ B
  · rw [indicator_of_mem (mem_preimage.2 hωB), Pi.one_apply, one_mul]
    have hsub : {x : I → S | ∀ i ∉ Λ, x i = ω.val i} ⊆ B := fun x hx ↦ hmem hx ▸ hωB
    exact measure_inter_conull (measure_mono_null (compl_subset_compl.2 hsub) (h ω))
  · rw [indicator_of_notMem (mt mem_preimage.1 hωB), zero_mul]
    have hsub : B ⊆ {x : I → S | ∀ i ∉ Λ, x i = ω.val i}ᶜ := fun x hxB hx ↦ hωB (hmem hx ▸ hxB)
    exact measure_mono_null (inter_subset_right.trans hsub) (h ω)

end Subshift

/-- A specification on a subshift `X`: a family, indexed by the finite sets `Λ`, of Markov kernels
`γ_Λ` measurable for the exterior σ-algebra `𝓕_{Λᶜ}` on the source, each proper, and consistent:
`γ_Λ ∘ₖ γ_Δ = γ_Δ` for `Λ ⊆ Δ`, with `γ_Λ` read as a kernel for the full σ-algebra on its
source. -/
structure Specification (X : Subshift Γ I S) where
  /-- The kernel `γ_Λ` of a finite set `Λ`. -/
  kernel (Λ : Finset I) : Kernel[X.exterior Λ] X X
  /-- Each kernel is Markov. -/
  isMarkovKernel (Λ : Finset I) : IsMarkovKernel (kernel Λ)
  /-- Each kernel is proper: `γ_Λ (C ∩ B | ω) = 1_B(ω) γ_Λ (C | ω)` for exterior events `B`. -/
  isProper (Λ : Finset I) : (kernel Λ).IsProper
  /-- Consistency: resampling `Δ` and then `Λ ⊆ Δ` is resampling `Δ`. -/
  comp_eq ⦃Λ Δ : Finset I⦄ (h : Λ ⊆ Δ) :
    (kernel Λ).comap id (measurable_id'' (X.exterior_le Λ)) ∘ₖ kernel Δ = kernel Δ

namespace Specification

variable {X : Subshift Γ I S}

@[ext]
theorem ext {γ γ' : Specification X} (h : ∀ Λ, γ.kernel Λ = γ'.kernel Λ) : γ = γ' := by
  obtain ⟨κ, _, _, _⟩ := γ
  obtain ⟨κ', _, _, _⟩ := γ'
  obtain rfl : κ = κ' := funext h
  rfl

variable (γ : Specification X)

instance (Λ : Finset I) : IsMarkovKernel (γ.kernel Λ) :=
  γ.isMarkovKernel Λ

/-- Each kernel of a specification is measurable for the full σ-algebra on its source. -/
theorem measurable_kernel (Λ : Finset I) : Measurable (γ.kernel Λ) :=
  (γ.kernel Λ).measurable.mono (X.exterior_le Λ) le_rfl

/-- The mass `γ_Λ (C | ω)` of a measurable set is a measurable function of `ω` for the full
σ-algebra. -/
theorem measurable_kernel_apply (Λ : Finset I) {C : Set X} (hC : MeasurableSet C) :
    Measurable fun ω => γ.kernel Λ ω C :=
  ((γ.kernel Λ).measurable_coe hC).mono (X.exterior_le Λ) le_rfl

/-- Integrating a measurable function against a kernel of a specification gives a measurable
function of the boundary condition. -/
theorem measurable_integral_kernel (Λ : Finset I)
    {h : X → ℝ} (hm : Measurable h) : Measurable fun ω ↦ ∫ η, h η ∂γ.kernel Λ ω :=
  (hm.stronglyMeasurable.integral_kernel
    (κ := (γ.kernel Λ).comap id (measurable_id'' (X.exterior_le Λ)))).measurable

/-- The real mass `γ_Λ (C | ω)` of a measurable set takes values in `[0, 1]`, so it is integrable
for every finite measure. -/
theorem integrable_kernel_real (Λ : Finset I) {C : Set X} (hC : MeasurableSet C) (ν : Measure X)
    [IsFiniteMeasure ν] : Integrable (fun ω => (γ.kernel Λ ω).real C) ν :=
  -- The comap along `id` only enlarges the source σ-algebra; `Kernel.comap_apply` is `rfl`.
  Kernel.IsMarkovKernel.integrable ν ((γ.kernel Λ).comap id (measurable_id'' (X.exterior_le Λ))) hC

/-- The integral of the real mass `γ_Λ (C | ·)` of a measurable set is the real part of its lower
integral. -/
theorem integral_kernel_real (Λ : Finset I) {C : Set X} (hC : MeasurableSet C) (ν : Measure X) :
    ∫ ω, (γ.kernel Λ ω).real C ∂ν = (∫⁻ ω, γ.kernel Λ ω C ∂ν).toReal :=
  integral_toReal (γ.measurable_kernel_apply Λ hC).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)

/-- The kernel `γ_Λ (· | ω)` of a specification depends only on the boundary condition `ω` off
`Λ`. -/
theorem kernel_eq_of_forall_notMem_eq (Λ : Finset I) {ω ω' : X}
    (h : ∀ k ∉ Λ, ω.val k = ω'.val k) : γ.kernel Λ ω = γ.kernel Λ ω' := by
  ext C hC
  -- Name the event mass before rewriting the source σ-algebra of its measurability proof.
  let F : X → ℝ≥0∞ := fun x ↦ γ.kernel Λ x C
  have hm : Measurable[X.exterior (Λ : Set I)] F := (γ.kernel Λ).measurable_coe hC
  rw [Subshift.exterior_def, TauCeti.MeasureTheory.cylinderEvents_eq_comap_domRestrict,
    MeasurableSpace.comap_comp] at hm
  exact hm.factorsThrough (a := ω) (b := ω') (funext fun k ↦ h k.val k.property)

/-- Properness of the kernels of a specification. -/
theorem kernel_apply_inter (Λ : Finset I) {C B : Set X} (hC : MeasurableSet C)
    (hB : MeasurableSet[X.exterior Λ] B) (ω : X) :
    γ.kernel Λ ω (C ∩ B) = B.indicator 1 ω * γ.kernel Λ ω C :=
  (γ.isProper Λ).inter_eq_indicator_mul (X.exterior_le Λ) hC hB ω

/-- The kernel `γ_Λ (· | ω)` gives an exterior event mass `1` if `ω` lies in it and `0`
otherwise. -/
theorem kernel_apply_of_measurableSet_exterior (Λ : Finset I) {B : Set X}
    (hB : MeasurableSet[X.exterior Λ] B) (ω : X) : γ.kernel Λ ω B = B.indicator 1 ω := by
  simpa using γ.kernel_apply_inter Λ MeasurableSet.univ hB ω

/-- The single-site kernel at `y` gives `{x}` the mass of the spin `x.val i` at `x` if
`y` agrees with `x` off `i`, and zero otherwise. -/
theorem kernel_singleton_apply_singleton [Countable I] [MeasurableSingletonClass S] (i : I)
    (y x : X) :
    γ.kernel {i} y {x} =
      {σ : X | ∀ k ∉ ({i} : Finset I), σ.val k = x.val k}.indicator
        (fun _ ↦ γ.kernel {i} x {σ | σ.val i = x.val i}) y := by
  set B : Set X := {σ | ∀ k ∉ ({i} : Finset I), σ.val k = x.val k}
  have hB : MeasurableSet[X.exterior ({i} : Finset I)] B :=
    Subshift.measurableSet_exterior_setOf_forall_notMem_eq _ x.val
  rw [Subshift.singleton_eq_inter_setOf_notMem_eq x i,
    γ.kernel_apply_inter _ (Subshift.measurableSet_setOf_apply_eq i _) hB]
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply, one_mul,
      γ.kernel_eq_of_forall_notMem_eq {i} hy]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]

/-- **The single-site equations of a specification.** For `i ∈ Λ`, consistency gives
`γ_Λ ({x} | ω) = γ_{{i}} (σ_i = x_i | x) γ_Λ (σ = x off i | ω)`. -/
theorem kernel_apply_singleton_eq_mul [Countable I] [MeasurableSingletonClass S]
    {Λ : Finset I} {i : I} (hi : i ∈ Λ) (ω x : X) :
    γ.kernel Λ ω {x} = γ.kernel {i} x {σ | σ.val i = x.val i} *
      γ.kernel Λ ω {σ | ∀ k ∉ ({i} : Finset I), σ.val k = x.val k} := by
  have hB := Subshift.measurableSet_exterior_setOf_forall_notMem_eq (X := X)
    ({i} : Finset I) x.val
  simp only [Finset.mem_coe] at hB
  have hcomp := DFunLike.congr_fun (γ.comp_eq (Finset.singleton_subset_iff.2 hi)) ω
  conv_lhs => rw [← hcomp, Kernel.comp_apply' _ _ _ (measurableSet_singleton x)]
  simp only [Kernel.comap_apply, id_eq, γ.kernel_singleton_apply_singleton]
  rw [lintegral_indicator_const ((Subshift.exterior_le _ _) hB)]

section FullShift

variable (γ : Specification (⊤ : Subshift Γ I S))

/-- **The kernel of `Λ` resamples the spins in `Λ`.** The kernel `γ_Λ(· | ω)` on the full shift is
the law of the configuration equal to `ω` off `Λ` whose spins in `Λ` are drawn from their joint law
under `γ_Λ(· | ω)`. -/
theorem map_updateFinset_kernel [DecidableEq I] (Λ : Finset I) (ω : (⊤ : Subshift Γ I S)) :
    (γ.kernel Λ ω).map (fun η ↦ (⟨Function.updateFinset ω.val Λ (Λ.restrict η.val),
      Subshift.mem_top _⟩ : (⊤ : Subshift Γ I S))) = γ.kernel Λ ω := by
  set u : (⊤ : Subshift Γ I S) → (⊤ : Subshift Γ I S) :=
    fun η ↦ ⟨Function.updateFinset ω.val Λ (Λ.restrict η.val), Subshift.mem_top _⟩
  have hr : Measurable fun η : (⊤ : Subshift Γ I S) ↦ Λ.restrict η.val :=
    (Finset.measurable_restrict Λ).comp measurable_subtypeVal
  have hu : Measurable u := (measurable_updateFinset.comp hr).subtype_mk
  -- The spins in `Λ` and the exterior events of `Λ` generate the σ-algebra.
  have hsup : (Subtype.instMeasurableSpace : MeasurableSpace (⊤ : Subshift Γ I S)) =
      .comap (fun η ↦ Λ.restrict η.val) inferInstance ⊔ (⊤ : Subshift Γ I S).exterior Λ := by
    refine le_antisymm (Measurable.comap_le (@measurable_pi_iff _ _ _ (_ ⊔ _) _ _ |>.2
      fun k ↦ ?_)) (sup_le hr.comap_le ((⊤ : Subshift Γ I S).exterior_le Λ))
    by_cases hk : k ∈ Λ
    · exact ((measurable_pi_apply (⟨k, hk⟩ : Λ)).comp (comap_measurable
        fun η : (⊤ : Subshift Γ I S) ↦ Λ.restrict η.val)).mono le_sup_left le_rfl
    · exact (Subshift.measurable_apply_exterior (by simpa using hk)).mono le_sup_right le_rfl
  refine ext_of_generate_finite _
    (hsup.trans (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet _ _))
    (MeasurableSpace.isPiSystem_inter_measurableSet _ _) ?_ (by simp [Measure.map_apply hu .univ])
  rintro _ ⟨_, B, ⟨A, hA, rfl⟩, hB, rfl⟩
  -- An exterior event of `Λ` contains `u η` if and only if it contains `ω`.
  have hBu (η : (⊤ : Subshift Γ I S)) : u η ∈ B ↔ ω ∈ B := by
    have h := γ.kernel_apply_of_measurableSet_exterior Λ hB (u η)
    rw [γ.kernel_eq_of_forall_notMem_eq Λ (ω' := ω) fun k hk ↦
      Function.updateFinset_apply_of_notMem hk,
      γ.kernel_apply_of_measurableSet_exterior Λ hB ω] at h
    by_cases h₁ : ω ∈ B <;> by_cases h₂ : u η ∈ B <;> simp_all
  rw [Measure.map_apply hu ((hr hA).inter (Subshift.exterior_le _ _ hB)),
    γ.kernel_apply_inter Λ (hr hA) hB ω]
  by_cases hω : ω ∈ B
  · have : u ⁻¹' ((fun η ↦ Λ.restrict η.val) ⁻¹' A ∩ B) = (fun η ↦ Λ.restrict η.val) ⁻¹' A := by
      ext η; simp [u, hBu, hω, Function.restrict_updateFinset]
    simp [this, hω]
  · have : u ⁻¹' ((fun η ↦ Λ.restrict η.val) ⁻¹' A ∩ B) = ∅ := by
      ext η; simp [hBu, hω]
    simp [this, hω]

/-- **The single-site kernel resamples one spin.** The kernel `γ_{{i}}(· | ω)` on the full shift
is the law of the configuration equal to `ω` off `i` whose spin at `i` is drawn from the law of
the spin at `i` under `γ_{{i}}(· | ω)`. -/
theorem map_update_kernel_singleton [DecidableEq I] (i : I) (ω : (⊤ : Subshift Γ I S)) :
    (γ.kernel {i} ω).map (fun η ↦ (⟨Function.update ω.val i (η.val i), Subshift.mem_top _⟩ :
      (⊤ : Subshift Γ I S))) = γ.kernel {i} ω := by
  simpa only [Function.updateFinset_singleton, Finset.restrict_def] using
    γ.map_updateFinset_kernel {i} ω

/-- Integrals against the kernel `γ_Λ(· | ω)` only see the spins in `Λ`:
`∫ h dγ_Λ(· | ω) = ∫ h(ω with the spins of η in Λ) dγ_Λ(η | ω)`. -/
theorem integral_kernel_eq_integral_updateFinset [DecidableEq I] (Λ : Finset I)
    (ω : (⊤ : Subshift Γ I S)) {h : (⊤ : Subshift Γ I S) → ℝ} (hm : Measurable h) :
    ∫ η, h η ∂γ.kernel Λ ω = ∫ η, h ⟨Function.updateFinset ω.val Λ (Λ.restrict η.val),
      Subshift.mem_top _⟩ ∂γ.kernel Λ ω := by
  conv_lhs => rw [← γ.map_updateFinset_kernel Λ ω]
  exact integral_map (measurable_updateFinset.comp
    ((Finset.measurable_restrict Λ).comp measurable_subtypeVal)).subtype_mk.aemeasurable
    hm.aestronglyMeasurable

/-- Integrals against the single-site kernel `γ_{{i}}(· | ω)` only see the spin at `i`:
`∫ h dγ_{{i}}(· | ω) = ∫ h(ω with spin η_i at i) dγ_{{i}}(η | ω)`. -/
theorem integral_kernel_singleton_eq_integral_update [DecidableEq I] (i : I)
    (ω : (⊤ : Subshift Γ I S)) {h : (⊤ : Subshift Γ I S) → ℝ} (hm : Measurable h) :
    ∫ η, h η ∂γ.kernel {i} ω =
      ∫ η, h ⟨Function.update ω.val i (η.val i), Subshift.mem_top _⟩ ∂γ.kernel {i} ω := by
  simpa only [Function.updateFinset_singleton, Finset.restrict_def] using
    γ.integral_kernel_eq_integral_updateFinset {i} ω hm

end FullShift

section SingleSite

variable [Countable I] [DiscreteMeasurableSpace S]
  (γ : Specification (⊤ : Subshift Γ I S))

/-- **A kernel of a specification over a finite spin space.** The kernel `γ_Λ (· | ω)` is
carried by the finitely many configurations that agree with `ω` off `Λ`. -/
theorem kernel_eq_sum_updateFinset [DecidableEq I] [Fintype S] (Λ : Finset I)
    (ω : (⊤ : Subshift Γ I S)) :
    γ.kernel Λ ω = ∑ ζ : Λ → S,
      γ.kernel Λ ω {⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩} •
        Measure.dirac (⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ :
          (⊤ : Subshift Γ I S)) := by
  set x : (Λ → S) → (⊤ : Subshift Γ I S) :=
    fun ζ ↦ ⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ with hx
  set B : Set (⊤ : Subshift Γ I S) := {η | ∀ k ∉ Λ, η.val k = ω.val k}
  have hB : MeasurableSet[Subshift.exterior (⊤ : Subshift Γ I S) Λ] B :=
    Subshift.measurableSet_exterior_setOf_forall_notMem_eq _ ω.val
  have hBx : B = ⋃ ζ, {x ζ} := by
    ext η
    simp only [B, mem_ofPred_eq, mem_iUnion, mem_singleton_iff]
    refine ⟨fun h ↦ ⟨Λ.restrict η.val,
      Subtype.ext (Function.updateFinset_restrict_of_eqOn_compl h).symm⟩, ?_⟩
    rintro ⟨ζ, rfl⟩ k hk
    simp [hx, hk]
  have hinj : Function.Injective x := fun ζ ζ' h ↦ by
    simpa [hx, Function.restrict_updateFinset] using
      congrArg (fun η : (⊤ : Subshift Γ I S) ↦ Λ.restrict η.val) h
  ext C hC
  rw [sum_apply]
  have hκB : γ.kernel Λ ω C = γ.kernel Λ ω (C ∩ B) := by
    rw [γ.kernel_apply_inter _ hC hB]
    simp [B]
  have hdisj : Pairwise (Function.onFun Disjoint fun ζ ↦ C ∩ {x ζ}) := fun ζ ζ' h ↦
    Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_singleton.2 fun h' ↦ h (hinj h'))
  rw [hκB, hBx, inter_iUnion, measure_iUnion hdisj fun ζ ↦ hC.inter (measurableSet_singleton _),
    tsum_fintype]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hC, smul_eq_mul]
  -- The Dirac term still contains the explicit updateFinset configuration; name it `x ζ`.
  change γ.kernel Λ ω (C ∩ {x ζ}) = γ.kernel Λ ω {x ζ} * C.indicator 1 (x ζ)
  by_cases hζ : x ζ ∈ C
  · simp [hζ]
  · simp [hζ, inter_singleton_eq_empty.2 hζ]

/-- The masses of the configurations agreeing with `ω` off `Λ` under `γ_Λ (· | ω)` add up to
`1`. -/
theorem sum_kernel_apply_singleton_updateFinset_eq_one [DecidableEq I] [Fintype S] (Λ : Finset I)
    (ω : (⊤ : Subshift Γ I S)) :
    ∑ ζ : Λ → S, γ.kernel Λ ω {⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩} = 1 := by
  have h := congrArg (· univ) (γ.kernel_eq_sum_updateFinset Λ ω)
  simpa [sum_apply, smul_apply] using h.symm

omit [MeasurableSpace S] [Countable I] [DiscreteMeasurableSpace S] in
private theorem setOf_forall_notMem_singleton_updateFinset_update [DecidableEq I] {Λ : Finset I}
    (ω : I → S) (i : Λ) (ζ : Λ → S) (s : S) :
    {σ : (⊤ : Subshift Γ I S) | ∀ k ∉ ({i.val} : Finset I),
        σ.val k = Function.updateFinset ω Λ (Function.update ζ i s) k} =
      {σ : (⊤ : Subshift Γ I S) | ∀ k ∉ ({i.val} : Finset I),
        σ.val k = Function.updateFinset ω Λ ζ k} := by
  ext σ
  refine forall₂_congr fun k hk ↦ ?_
  have hki : k ≠ i.val := by simpa using hk
  by_cases hkΛ : k ∈ Λ
  · have : (⟨k, hkΛ⟩ : Λ) ≠ i := fun h ↦ hki (congrArg Subtype.val h)
    simp [hkΛ, Function.update_of_ne this]
  · simp [hkΛ]

/-- Under positive single-site kernels on `Λ`, every configuration agreeing with `ω` off `Λ` has
nonzero mass under `γ_Λ (· | ω)`. -/
theorem kernel_apply_singleton_ne_zero [Finite S] {Λ : Finset I}
    (hpos : ∀ i ∈ Λ, ∀ η s, γ.kernel {i} η {σ | σ.val i = s} ≠ 0)
    {ω x : (⊤ : Subshift Γ I S)} (hx : ∀ k ∉ Λ, x.val k = ω.val k) :
    γ.kernel Λ ω {x} ≠ 0 := by
  classical
  have := Fintype.ofFinite S
  set y : (Λ → S) → (⊤ : Subshift Γ I S) :=
    fun ζ ↦ ⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩
  have hw (i : Λ) (ζ : Λ → S) : γ.kernel Λ ω {y ζ} =
      γ.kernel {i.val} (y ζ) {σ | σ.val i = (y ζ).val i} *
        γ.kernel Λ ω {σ | ∀ k ∉ ({i.val} : Finset I),
          σ.val k = Function.updateFinset ω.val Λ ζ k} :=
    γ.kernel_apply_singleton_eq_mul i.property ω (y ζ)
  obtain ⟨η, -, hη⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((γ.sum_kernel_apply_singleton_updateFinset_eq_one Λ ω).symm ▸ one_ne_zero)
  have hq (i : Λ) (ξ : Λ → S) :
      γ.kernel {i.val} (y ξ) {σ | σ.val i = (y ξ).val i} ≠ 0 := hpos i.val i.property _ _
  have hc := Function.apply_eq_apply_of_forall_update_eq (F := fun ξ ↦ γ.kernel Λ ω {y ξ} = 0)
    (fun ξ i s ↦ by
      simp only [hw i, mul_eq_zero, hq, false_or,
        setOf_forall_notMem_singleton_updateFinset_update]) (Λ.restrict x.val) η
  have hx_eq : y (Λ.restrict x.val) = x :=
    Subtype.ext (Function.updateFinset_restrict_of_eqOn_compl hx)
  rw [← hx_eq]
  exact fun hz ↦ hη ((iff_of_eq hc).mp hz)

/-- **A positive specification is determined by its single-site kernels.** Over a finite spin
space, two specifications on the full shift with the same single-site kernels, which give
positive mass to every event `σ_i = s`, are equal (Georgii, Comment (3.2)). -/
theorem eq_of_kernel_singleton_eq [Finite S] {γ γ' : Specification (⊤ : Subshift Γ I S)}
    (h : ∀ i, γ.kernel {i} = γ'.kernel {i})
    (hpos : ∀ i ω s, γ.kernel {i} ω {σ | σ.val i = s} ≠ 0) : γ = γ' := by
  classical
  have := Fintype.ofFinite S
  ext Λ ω : 2
  set x : (Λ → S) → (⊤ : Subshift Γ I S) :=
    fun ζ ↦ ⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ with hx
  let π (ν : Specification (⊤ : Subshift Γ I S)) (ζ : Λ → S) := (ν.kernel Λ ω {x ζ}).toNNReal
  have hπ (ν : Specification (⊤ : Subshift Γ I S)) (ζ : Λ → S) :
      (π ν ζ : ℝ≥0∞) = ν.kernel Λ ω {x ζ} := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hmass (ν : Specification (⊤ : Subshift Γ I S)) : ∑' ζ, (π ν ζ : ℝ≥0∞) = 1 := by
    simp only [tsum_fintype, hπ, hx, ν.sum_kernel_apply_singleton_updateFinset_eq_one Λ ω]
  let q (i : Λ) (ζ : Λ → S) := γ.kernel {i.val} (x ζ) {σ | σ.val i = (x ζ).val i}
  have hcond (ν : Specification (⊤ : Subshift Γ I S)) (he : ∀ i, γ.kernel {i} = ν.kernel {i}) :
      (∀ ζ, π ν ζ ≠ 0) ∧ ∀ (i : Λ) ζ s,
        fullConditional (fun _ ↦ Measure.count) (π ν) i ζ s =
          q i (Function.update ζ i s) / ∑ t, q i (Function.update ζ i t) := by
    have hw (i : Λ) (ζ : Λ → S) : ν.kernel Λ ω {x ζ} = q i ζ *
        ν.kernel Λ ω {σ | ∀ k ∉ ({i.val} : Finset I),
          σ.val k = Function.updateFinset ω.val Λ ζ k} := by
      simpa only [q, he] using ν.kernel_apply_singleton_eq_mul i.property ω (x ζ)
    have hn (ζ : Λ → S) : ν.kernel Λ ω {x ζ} ≠ 0 :=
      ν.kernel_apply_singleton_ne_zero (fun i _ η s ↦ he i ▸ hpos i η s)
        fun k hk ↦ Function.updateFinset_apply_of_notMem hk
    refine ⟨fun ζ ↦ ENNReal.coe_ne_zero.mp (by rw [hπ]; exact hn ζ), ?_⟩
    intro i ζ s
    have hb := right_ne_zero_of_mul (hw i ζ ▸ hn ζ)
    simp only [fullConditional_def, siteNormalizer_count, tsum_fintype, hπ, hw i,
      setOf_forall_notMem_singleton_updateFinset_update, ← Finset.sum_mul,
      ENNReal.mul_div_mul_right _ _ hb (measure_ne_top _ _)]
  obtain ⟨hp, hc⟩ := hcond γ (fun _ ↦ rfl)
  have hw := eq_of_fullConditional_eq_of_satisfiesPositivity (satisfiesPositivity_of_ne_zero hp)
    ((hmass γ).trans (hmass γ').symm) (by rw [hmass]; exact ENNReal.one_ne_top)
    (fun i ζ ↦ funext fun s ↦ (hc i ζ s).trans ((hcond γ' h).2 i ζ s).symm)
  rw [γ.kernel_eq_sum_updateFinset, γ'.kernel_eq_sum_updateFinset]
  exact Finset.sum_congr rfl fun ζ _ ↦ by rw [← hπ, ← hπ γ', hw]

/-- **The single-site kernel of a specification on the full shift.** The kernel `γ_{{i}} (· | ω)`
is the law of the configuration obtained from `ω` by replacing its spin at `i` with a random spin
`s`, of law `γ_{{i}} (σ_i = s | ω)`. -/
theorem kernel_singleton_eq_sum [Fintype S] [DecidableEq I] (i : I) (ω : (⊤ : Subshift Γ I S)) :
    γ.kernel {i} ω = ∑ s : S, γ.kernel {i} ω {η | η.val i = s} •
      Measure.dirac (⟨Function.update ω.val i s, Subshift.mem_top _⟩ : (⊤ : Subshift Γ I S)) := by
  conv_lhs => rw [γ.kernel_eq_sum_updateFinset]
  refine Fintype.sum_equiv (Equiv.funUnique ({i} : Finset I) S) _ _ fun ζ ↦ ?_
  rw [Function.updateFinset_singleton]
  have hζ : ζ ⟨i, Finset.mem_singleton_self i⟩ = ζ default :=
    congrArg ζ (Subsingleton.elim _ _)
  rw [hζ, Equiv.funUnique_apply]
  congr 1
  let x : (⊤ : Subshift Γ I S) := ⟨Function.update ω.val i (ζ default), Subshift.mem_top _⟩
  have hω : ω ∈ {σ : (⊤ : Subshift Γ I S) | ∀ k ∉ ({i} : Finset I), σ.val k = x.val k} := by
    rw [Set.mem_ofPred_eq]
    exact fun k hk ↦ (Function.update_of_ne (Finset.notMem_singleton.mp hk) _ _).symm
  rw [γ.kernel_singleton_apply_singleton, indicator_of_mem hω,
    ← γ.kernel_eq_of_forall_notMem_eq {i} hω]
  simp

/-- The masses of the events `σ_i = s` under the single-site kernel at `i` add up to `1`. -/
theorem sum_kernel_singleton_apply_eq_one [Fintype S] (i : I) (ω : (⊤ : Subshift Γ I S)) :
    ∑ s : S, γ.kernel {i} ω {η | η.val i = s} = 1 := by
  classical
  have h := congrArg (· univ) (γ.kernel_singleton_eq_sum i ω)
  simpa [sum_apply, smul_apply] using h.symm

/-- The mass of the event `σ_i ∈ A`, for a finite set `A` of spins, is the sum of the masses of
the events `σ_i = s`, `s ∈ A`. -/
theorem kernel_singleton_apply_setOf_mem [Finite S] (i : I) (ω : (⊤ : Subshift Γ I S))
    (A : Finset S) :
    γ.kernel {i} ω {η | η.val i ∈ A} = ∑ s ∈ A, γ.kernel {i} ω {η | η.val i = s} := by
  classical
  have := Fintype.ofFinite S
  have h := congrArg (· {η : (⊤ : Subshift Γ I S) | η.val i ∈ A}) (γ.kernel_singleton_eq_sum i ω)
  have hm : MeasurableSet {η : (⊤ : Subshift Γ I S) | η.val i ∈ A} :=
    (A.finite_toSet.measurableSet).preimage (Subshift.measurable_val_apply i)
  simp only [sum_apply, smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul] at h
  rw [h, ← Finset.univ_inter A, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Set.indicator_apply]

/-- **Integrals against the single-site kernel**: `∫ h dγ_{{i}} (· | ω)` is the average of the
values of `h` at the configurations obtained from `ω` by setting the spin at `i` to `s`, with
weights `γ_{{i}} (σ_i = s | ω)`. -/
theorem integral_kernel_singleton [Fintype S] [DecidableEq I] (i : I) (ω : (⊤ : Subshift Γ I S))
    (h : (⊤ : Subshift Γ I S) → ℝ) :
    ∫ η, h η ∂(γ.kernel {i} ω) = ∑ s : S, (γ.kernel {i} ω {η | η.val i = s}).toReal *
      h ⟨Function.update ω.val i s, Subshift.mem_top _⟩ := by
  conv_lhs => rw [γ.kernel_singleton_eq_sum i ω, integral_finsetSum_measure fun s _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top _ _)]
  simp [integral_smul_measure, integral_dirac]

end SingleSite

/-- Consistency of a specification, for measures: resampling `Δ` and then `Λ ⊆ Δ` is
resampling `Δ`. -/
theorem bind_bind_kernel_of_subset {Λ Δ : Finset I} (h : Λ ⊆ Δ) (μ : Measure X) :
    (μ.bind (γ.kernel Δ)).bind (γ.kernel Λ) = μ.bind (γ.kernel Δ) := by
  rw [Measure.bind_bind (γ.measurable_kernel Δ).aemeasurable
    (γ.measurable_kernel Λ).aemeasurable]
  congr 1
  funext ω
  have := DFunLike.congr_fun (γ.comp_eq h) ω
  rwa [Kernel.comp_apply, Kernel.coe_comap, Function.comp_id] at this

/-- Resampling a probability measure by a kernel of a specification gives a probability
measure. -/
instance (μ : Measure X) [IsProbabilityMeasure μ] (Λ : Finset I) :
    IsProbabilityMeasure (μ.bind (γ.kernel Λ)) :=
  ⟨by simp [Measure.bind_apply MeasurableSet.univ (γ.measurable_kernel Λ).aemeasurable]⟩

/-- A measure `μ` is Gibbs for a specification `γ` when `μ.bind γ_Λ = μ` for every finite `Λ`:
resampling any finite set according to `γ` leaves `μ` unchanged. -/
def IsGibbs (μ : Measure X) : Prop :=
  ∀ Λ : Finset I, μ.bind (γ.kernel Λ) = μ

variable {γ} {μ ν : Measure X}

theorem isGibbs_iff : γ.IsGibbs μ ↔ ∀ Λ : Finset I, μ.bind (γ.kernel Λ) = μ :=
  Iff.rfl

theorem IsGibbs.bind_kernel (hμ : γ.IsGibbs μ) (Λ : Finset I) : μ.bind (γ.kernel Λ) = μ :=
  hμ Λ

/-- A measure is Gibbs iff it is invariant (Mathlib's `ProbabilityTheory.Kernel.Invariant`) under
every kernel `γ_Λ`, read as a kernel for the full σ-algebra on its source. -/
theorem isGibbs_iff_invariant :
    γ.IsGibbs μ ↔
      ∀ Λ : Finset I, ((γ.kernel Λ).comap id (measurable_id'' (X.exterior_le Λ))).Invariant μ := by
  simp only [isGibbs_iff, Kernel.Invariant, Kernel.coe_comap, Function.comp_id]

/-- By consistency, a measure is Gibbs as soon as the equations `μ.bind γ_Δ = μ` hold for a
cofinal family of finite sets `Δ`. -/
theorem isGibbs_of_forall_exists_subset
    (h : ∀ Λ : Finset I, ∃ Δ, Λ ⊆ Δ ∧ μ.bind (γ.kernel Δ) = μ) : γ.IsGibbs μ := by
  intro Λ
  obtain ⟨Δ, hΛΔ, hΔ⟩ := h Λ
  calc μ.bind (γ.kernel Λ) = (μ.bind (γ.kernel Δ)).bind (γ.kernel Λ) := by rw [hΔ]
    _ = μ := by rw [γ.bind_bind_kernel_of_subset hΛΔ, hΔ]

/-- **The DLR equations.** For a Gibbs measure `μ`, the integral of `γ_Λ (C | ·)` over an
exterior event `B` is `μ (C ∩ B)`. -/
theorem IsGibbs.setLIntegral_kernel (hμ : γ.IsGibbs μ) (Λ : Finset I) {C B : Set X}
    (hC : MeasurableSet C) (hB : MeasurableSet[X.exterior Λ] B) :
    ∫⁻ ω in B, γ.kernel Λ ω C ∂μ = μ (C ∩ B) := by
  rw [(γ.isProper Λ).setLIntegral_eq_comp (X.exterior_le Λ) hC hB, hμ Λ]

/-- For a Gibbs measure `μ`, the integral of `γ_Λ (C | ·)` is `μ C`. -/
theorem IsGibbs.lintegral_kernel (hμ : γ.IsGibbs μ) (Λ : Finset I) {C : Set X}
    (hC : MeasurableSet C) : ∫⁻ ω, γ.kernel Λ ω C ∂μ = μ C := by
  simpa using hμ.setLIntegral_kernel Λ hC (@MeasurableSet.univ _ (X.exterior Λ))

/-- If the conditional probability `γ_Λ (B | ω)` of `B` given the spins off `Λ` is at most `p` for
almost every `ω`, every event `A` determined by the spins off `Λ` satisfies `μ (B ∩ A) ≤ p μ A`. -/
theorem IsGibbs.measure_inter_le_mul (hμ : γ.IsGibbs μ) {Λ : Finset I} {B A : Set X}
    (hB : MeasurableSet B) (hA : MeasurableSet[X.exterior Λ] A) {p : ℝ≥0∞}
    (hp : ∀ᵐ ω ∂μ, γ.kernel Λ ω B ≤ p) : μ (B ∩ A) ≤ p * μ A := by
  rw [← hμ.setLIntegral_kernel Λ hB hA, ← setLIntegral_const]
  exact lintegral_mono_ae (ae_restrict_of_ae hp)

/-- Let each `B j`, `j ∈ s`, be determined by the spins off `Λ i` for every other `i ∈ s`. If the
conditional probability of `B i` given the spins off `Λ i` is almost surely at most `r i`, the
events `B i` occur simultaneously with measure at most `∏ i ∈ s, r i` times the total mass. -/
theorem IsGibbs.measure_biInter_le_prod (hμ : γ.IsGibbs μ) {ι : Type*} {Λ : ι → Finset I}
    {B : ι → Set X} {s : Finset ι} (hB : ∀ i ∈ s, MeasurableSet (B i))
    (hext : (s : Set ι).Pairwise fun i j ↦ MeasurableSet[X.exterior (Λ i)] (B j)) {r : ι → ℝ≥0∞}
    (hr : ∀ i ∈ s, ∀ᵐ ω ∂μ, γ.kernel (Λ i) ω (B i) ≤ r i) :
    μ (⋂ i ∈ s, B i) ≤ (∏ i ∈ s, r i) * μ univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, pairwise_insert_of_notMem (by exact_mod_cast hi)] at hext
    rw [Finset.forall_mem_insert] at hB hr
    have hA : MeasurableSet[X.exterior (Λ i)] (⋂ j ∈ s, B j) :=
      .biInter s.countable_toSet fun j hj ↦ (hext.2 j hj).1
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, mul_assoc]
    exact (hμ.measure_inter_le_mul hB.1 hA hr.1).trans (by gcongr; exact ih hB.2 hext.1 hr.2)

/-- A property holding almost everywhere for a Gibbs measure holds almost everywhere under
each specification kernel for almost every boundary condition. -/
theorem IsGibbs.ae_ae_kernel (hμ : γ.IsGibbs μ) (Λ : Finset I) {p : X → Prop}
    (hp : ∀ᵐ ω ∂μ, p ω) : ∀ᵐ ω ∂μ, ∀ᵐ η ∂γ.kernel Λ ω, p η := by
  rw [← hμ.bind_kernel Λ] at hp
  exact Measure.ae_ae_of_ae_bind (γ.measurable_kernel Λ).aemeasurable hp

/-- A Gibbs measure is preserved by integrating an integrable function against a kernel of the
specification: `∫ (∫ h dγ_Λ (· | ω)) dμ(ω) = ∫ h dμ`. -/
theorem IsGibbs.integral_integral_kernel (hμ : γ.IsGibbs μ) (Λ : Finset I) {h : X → ℝ}
    (hh : Integrable h μ) :
    ∫ ω, ∫ η, h η ∂(γ.kernel Λ ω) ∂μ = ∫ ω, h ω ∂μ := by
  rw [← hμ.bind_kernel Λ] at hh
  rw [← Measure.integral_bind (γ.measurable_kernel Λ).aemeasurable hh, hμ.bind_kernel Λ]

/-- For a Gibbs measure, the expectations of an integrable function under a kernel of the
specification are integrable in the boundary condition. -/
theorem IsGibbs.integrable_integral_kernel (hμ : γ.IsGibbs μ) (Λ : Finset I) {h : X → ℝ}
    (hh : Integrable h μ) : Integrable (fun ω ↦ ∫ η, h η ∂(γ.kernel Λ ω)) μ := by
  rw [← hμ.bind_kernel Λ] at hh
  exact Measure.integrable_integral_bind (γ.measurable_kernel Λ).aemeasurable hh

/-- **The DLR equations on cylinder events.** A finite measure is Gibbs for `γ` iff
`∫ γ_Λ (C | ω) dμ(ω) = μ(C)` for every finite `Λ` and every measurable cylinder `C`. -/
theorem isGibbs_iff_forall_lintegral_eq [IsFiniteMeasure μ] :
    γ.IsGibbs μ ↔ ∀ (Λ : Finset I), ∀ A ∈ measurableCylinders (fun _ : I => S),
      ∫⁻ ω, γ.kernel Λ ω ((↑) ⁻¹' A) ∂μ = μ ((↑) ⁻¹' A) := by
  have hmeas (A : Set (I → S)) (hA : A ∈ measurableCylinders fun _ : I => S) :
      MeasurableSet ((↑) ⁻¹' A : Set X) :=
    measurable_subtypeVal (MeasurableSet.of_mem_measurableCylinders hA)
  refine ⟨fun h Λ A hA => h.lintegral_kernel Λ (hmeas A hA), fun h Λ => ?_⟩
  refine (ext_of_generate_finite _ Subshift.measurableSpace_eq_generateFrom_measurableCylinders
    ((isPiSystem_measurableCylinders).comap _) (fun B hB => ?_) ?_).symm
  · obtain ⟨A, hA, rfl⟩ := hB
    rw [Measure.bind_apply (hmeas A hA) (γ.measurable_kernel Λ).aemeasurable, h Λ A hA]
  · have := h Λ univ (univ_mem_measurableCylinders _)
    rw [preimage_univ] at this
    rw [Measure.bind_apply MeasurableSet.univ (γ.measurable_kernel Λ).aemeasurable, this]

/-- **Gibbs measures are those whose conditional probabilities are given by the specification.**
A finite measure `μ` is Gibbs for `γ` iff for every finite `Λ` and every measurable `C`, the
function `γ_Λ (C | ·)` is a version of the conditional expectation of `1_C` given the exterior
σ-algebra `𝓕_{Λᶜ}`. -/
theorem isGibbs_iff_ae_eq_condExp [IsFiniteMeasure μ] :
    γ.IsGibbs μ ↔ ∀ (Λ : Finset I) (C : Set X), MeasurableSet C →
      (fun ω => (γ.kernel Λ ω).real C) =ᵐ[μ] μ[C.indicator 1 | X.exterior Λ] := by
  have hκ (Λ : Finset I) {C : Set X} (hC : MeasurableSet C) :
      Measurable[X.exterior Λ] fun ω => (γ.kernel Λ ω).real C :=
    ((γ.kernel Λ).measurable_coe hC).ennreal_toReal
  refine ⟨fun hμ Λ C hC => ?_, fun h Λ => ?_⟩
  · refine ae_eq_condExp_of_forall_setIntegral_eq (X.exterior_le Λ)
      ((integrable_const (1 : ℝ)).indicator hC)
      (fun _ _ _ => (γ.integrable_kernel_real Λ hC μ).integrableOn) (fun B hB _ => ?_)
      (hκ Λ hC).aestronglyMeasurable
    rw [γ.integral_kernel_real Λ hC, hμ.setLIntegral_kernel Λ hC hB, setIntegral_indicator hC]
    simp [measureReal_def, inter_comm]
  · ext C hC
    rw [Measure.bind_apply hC (γ.measurable_kernel Λ).aemeasurable]
    refine (ENNReal.toReal_eq_toReal_iff' ?_ (measure_ne_top μ C)).1 ?_
    · exact ne_top_of_le_ne_top (measure_ne_top μ univ)
        ((lintegral_mono fun _ => prob_le_one).trans_eq lintegral_one)
    · calc (∫⁻ ω, γ.kernel Λ ω C ∂μ).toReal = ∫ ω, (γ.kernel Λ ω).real C ∂μ :=
          (γ.integral_kernel_real Λ hC μ).symm
        _ = ∫ ω, (μ[C.indicator 1 | X.exterior Λ]) ω ∂μ := integral_congr_ae (h Λ C hC)
        _ = ∫ ω, C.indicator 1 ω ∂μ := integral_condExp (X.exterior_le Λ)
        _ = (μ C).toReal := by simp [integral_indicator_one hC, measureReal_def]

/-- A sum of Gibbs measures is Gibbs. -/
theorem IsGibbs.add (hμ : γ.IsGibbs μ) (hν : γ.IsGibbs ν) : γ.IsGibbs (μ + ν) :=
  isGibbs_iff_invariant.2 fun Λ => (isGibbs_iff_invariant.1 hμ Λ).add (isGibbs_iff_invariant.1 hν Λ)

/-- A multiple of a Gibbs measure is Gibbs. -/
theorem IsGibbs.smul (hμ : γ.IsGibbs μ) (c : ℝ≥0∞) : γ.IsGibbs (c • μ) :=
  isGibbs_iff_invariant.2 fun Λ => (isGibbs_iff_invariant.1 hμ Λ).smul c

/-- **Reweighting by an exterior density, one finite set at a time.** If `μ.bind γ_Λ = μ` and `f`
is measurable for the exterior σ-algebra `𝓕_{Λᶜ}`, then `f • μ` also satisfies
`(f • μ).bind γ_Λ = f • μ`. -/
theorem bind_kernel_withDensity {Λ : Finset I} (hμ : μ.bind (γ.kernel Λ) = μ) {f : X → ℝ≥0∞}
    (hf : Measurable[X.exterior Λ] f) :
    (μ.withDensity f).bind (γ.kernel Λ) = μ.withDensity f := by
  have hfm : Measurable f := hf.mono (X.exterior_le Λ) le_rfl
  ext C hC
  have hCf : Measurable fun ω => f ω * C.indicator 1 ω := hfm.mul (measurable_one.indicator hC)
  -- Properness pulls the exterior-measurable density inside each kernel.
  have hprop (ω : X) :
      f ω * γ.kernel Λ ω C = ∫⁻ ω', f ω' * C.indicator 1 ω' ∂(γ.kernel Λ ω) := by
    rw [(γ.isProper Λ).lintegral_mul (X.exterior_le Λ) (measurable_one.indicator hC) hf,
      lintegral_indicator_one hC]
  rw [Measure.bind_apply hC (γ.measurable_kernel Λ).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hfm (γ.measurable_kernel_apply Λ hC),
    withDensity_apply _ hC]
  simp only [Pi.mul_apply, hprop]
  rw [← Measure.lintegral_bind (γ.measurable_kernel Λ).aemeasurable hCf.aemeasurable, hμ,
    ← lintegral_indicator hC]
  congr 1 with ω
  by_cases hω : ω ∈ C <;> simp [hω]

/-- **Reweighting by a tail density.** If `μ` is Gibbs and `f` is measurable for the exterior
σ-algebra of every finite set, as a tail-measurable density is, then `f • μ` is Gibbs. -/
theorem IsGibbs.withDensity (hμ : γ.IsGibbs μ) {f : X → ℝ≥0∞}
    (hf : ∀ Λ : Finset I, Measurable[X.exterior Λ] f) : γ.IsGibbs (μ.withDensity f) :=
  fun Λ => bind_kernel_withDensity (hμ Λ) (hf Λ)

/-- The zero measure is Gibbs. -/
@[simp]
theorem isGibbs_zero : γ.IsGibbs 0 :=
  isGibbs_iff_invariant.2 fun _ => Kernel.Invariant.zero _

variable (γ)

/-- The Gibbs measures `𝒢(γ)` of a specification: the probability measures that are Gibbs. -/
def gibbsMeasures : Set (Measure X) :=
  {μ | IsProbabilityMeasure μ ∧ γ.IsGibbs μ}

/-- The invariant Gibbs measures `𝒢_inv(γ)`: the invariant probability measures that are
Gibbs. -/
def gibbsInvariant : Set (Measure X) :=
  {μ | μ ∈ invariantMeasuresOfMeasureUnivEq Γ X 1 ∧ γ.IsGibbs μ}

variable {γ}

@[simp]
theorem mem_gibbsMeasures_iff : μ ∈ γ.gibbsMeasures ↔ IsProbabilityMeasure μ ∧ γ.IsGibbs μ :=
  Iff.rfl

@[simp]
theorem mem_gibbsInvariant_iff :
    μ ∈ γ.gibbsInvariant ↔ μ ∈ invariantMeasuresOfMeasureUnivEq Γ X 1 ∧ γ.IsGibbs μ :=
  Iff.rfl

/-- The invariant Gibbs measures are Gibbs measures. -/
theorem gibbsInvariant_subset_gibbsMeasures : γ.gibbsInvariant ⊆ γ.gibbsMeasures :=
  fun _ h => ⟨⟨(mem_invariantMeasuresOfMeasureUnivEq_iff.1 h.1).2⟩, h.2⟩

variable (γ)

/-- The Gibbs measures of a specification form a convex set. -/
theorem convex_gibbsMeasures : Convex ℝ≥0∞ γ.gibbsMeasures := by
  rintro μ ⟨hμ, hγμ⟩ ν ⟨hν, hγν⟩ a b - - hab
  refine ⟨⟨?_⟩, (hγμ.smul a).add (hγν.smul b)⟩
  simp [hab]

/-- The invariant Gibbs measures of a specification form a convex set. -/
theorem convex_gibbsInvariant : Convex ℝ≥0∞ γ.gibbsInvariant := by
  rintro μ ⟨hμ, hγμ⟩ ν ⟨hν, hγν⟩ a b ha hb hab
  exact ⟨convex_invariantMeasuresOfMeasureUnivEq hμ hν ha hb hab,
    (hγμ.smul a).add (hγν.smul b)⟩

/-- A specification is equivariant when moving the boundary condition by `g` moves the resampled
law: `γ_{g • Λ} (g • C | g • ω) = γ_Λ (C | ω)`, stated as the push-forward of `γ_Λ (· | ω)` by
`g` being `γ_{g • Λ} (· | g • ω)`. -/
def IsEquivariant [DecidableEq I] : Prop :=
  ∀ (g : Γ) (Λ : Finset I) (ω : X), (γ.kernel Λ ω).map (g • ·) = γ.kernel (g • Λ) (g • ω)

variable {γ}

theorem isEquivariant_iff [DecidableEq I] :
    γ.IsEquivariant ↔
      ∀ (g : Γ) (Λ : Finset I) (ω : X), (γ.kernel Λ ω).map (g • ·) = γ.kernel (g • Λ) (g • ω) :=
  Iff.rfl

/-- For an equivariant specification, the action of `Γ` preserves the Gibbs measures. -/
theorem IsGibbs.map_smul [DecidableEq I] (hγ : γ.IsEquivariant) (hμ : γ.IsGibbs μ) (g : Γ) :
    γ.IsGibbs (μ.map (g • ·)) := by
  intro Λ
  have hg : Measurable fun ω : X => g • ω := measurable_const_smul g
  have hk (ω : X) : γ.kernel Λ (g • ω) = (γ.kernel (g⁻¹ • Λ) ω).map (g • ·) := by
    rw [hγ g, smul_inv_smul g Λ]
  rw [Measure.bind_map hg.aemeasurable (γ.measurable_kernel Λ).aemeasurable, funext hk,
    ← Measure.map_bind (γ.measurable_kernel _).aemeasurable hg.aemeasurable, hμ]

/-- For an equivariant specification, the action of `Γ` preserves `𝒢(γ)`. -/
theorem map_smul_mem_gibbsMeasures [DecidableEq I] (hγ : γ.IsEquivariant)
    (hμ : μ ∈ γ.gibbsMeasures) (g : Γ) : μ.map (g • ·) ∈ γ.gibbsMeasures :=
  have := hμ.1
  ⟨inferInstance, hμ.2.map_smul hγ g⟩

variable (γ) in
/-- A specification is quasilocal when the mass `γ_Λ (C | ω)` of every cylinder event `C` is a
continuous function of the boundary condition `ω`. -/
def IsQuasilocal : Prop :=
  ∀ (Λ s : Finset I) (t : Set (s → S)), MeasurableSet t →
    Continuous fun ω : X => γ.kernel Λ ω ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t)

theorem isQuasilocal_iff :
    γ.IsQuasilocal ↔ ∀ (Λ s : Finset I) (t : Set (s → S)), MeasurableSet t →
      Continuous fun ω : X => γ.kernel Λ ω ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t) :=
  Iff.rfl

end Specification

/-! ### Uniform quasilocality on the full shift -/

namespace Specification

variable (γ : Specification (⊤ : Subshift Γ I S))

/-- A specification on the full shift is uniformly quasilocal when the mass `γ_Λ(C | ω)` of every
measurable cylinder event `C` is a quasilocal function of the boundary condition `ω`. -/
def IsUniformlyQuasilocal : Prop :=
  ∀ (Λ s : Finset I) (t : Set (s → S)), MeasurableSet t →
    IsQuasilocalFun fun ω : I → S ↦
      (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩ ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t)).toReal

variable {γ}

theorem isUniformlyQuasilocal_iff :
    γ.IsUniformlyQuasilocal ↔ ∀ (Λ s : Finset I) (t : Set (s → S)), MeasurableSet t →
      IsQuasilocalFun fun ω : I → S ↦
        (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩ ((↑) ⁻¹' cylinder (α := fun _ : I => S) s t)).toReal :=
  Iff.rfl

/-- **Quasilocality is preserved by the kernels.** For a uniformly quasilocal specification on
the full shift, integrating a bounded measurable quasilocal function against `γ_Λ` gives a
quasilocal function of the boundary condition. -/
theorem IsUniformlyQuasilocal.isQuasilocalFun_integral_kernel (hγ : γ.IsUniformlyQuasilocal)
    (Λ : Finset I) {h : (⊤ : Subshift Γ I S) → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ ω, |h ω| ≤ C) (hh : IsQuasilocalFun fun ω ↦ h ⟨ω, Subshift.mem_top ω⟩) :
    IsQuasilocalFun fun ω : I → S ↦ ∫ η, h η ∂γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩ := by
  rcases isEmpty_or_nonempty (I → S) with hI | ⟨⟨ζ⟩⟩
  · exact isQuasilocalFun_iff.2 fun ε _ ↦ ⟨∅, fun ω ↦ isEmptyElim ω⟩
  classical
  -- Up to `ε`, `h` is a combination of indicators of cylinder events, whose masses are quasilocal.
  have hC' (ω : (⊤ : Subshift Γ I S)) : ‖h ω‖ ≤ C := (Real.norm_eq_abs _).trans_le (hC ω)
  refine IsQuasilocalFun.of_forall_exists_abs_sub_le fun ε hε ↦ ?_
  -- `h` is within `ε / 2` of `G` of the spins in a finite set `Δ`, and `G` of a simple `a`.
  obtain ⟨Δ, hΔ⟩ := hh.exists_abs_sub_updateFinset_le ζ (half_pos hε)
  set G : (Δ → S) → ℝ := fun x ↦ h ⟨Function.updateFinset ζ Δ x, Subshift.mem_top _⟩
  have hG : Measurable G := hm.comp measurable_updateFinset.subtype_mk
  set C' := max C 0
  have h0 : (0 : ℝ) ∈ Icc (-C') C' := ⟨by simp [C'], le_max_right C 0⟩
  have hGC (x : Δ → S) : G x ∈ closure (Icc (-C') C') :=
    subset_closure (abs_le.1 ((hC _).trans (le_max_left C 0)))
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 (SimpleFunc.tendstoUniformly_approxOn hG h0
    isCompact_Icc.totallyBounded hGC) (ε / 2) (half_pos hε)).exists
  set a := SimpleFunc.approxOn G hG (Icc (-C') C') 0 h0 n
  have hr : Measurable fun η : (⊤ : Subshift Γ I S) ↦ Δ.restrict η.val :=
    (Finset.measurable_restrict Δ).comp measurable_subtypeVal
  refine ⟨fun ω ↦ ∑ x ∈ a.range, x * (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩
      ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) Δ (a ⁻¹' {x}))).toReal,
    isQuasilocalFun_finsetSum _ fun x _ ↦
      (isUniformlyQuasilocal_iff.1 hγ Λ Δ _ (a.measurableSet_fiber x)).const_mul x,
    fun ω ↦ ?_⟩
  -- The combination is the integral of `a` of the spins in `Δ`.
  have hsum : ∫ η, a (Δ.restrict η.val) ∂γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩ =
      ∑ x ∈ a.range, x * (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩
        ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) Δ (a ⁻¹' {x}))).toReal := by
    rw [← integral_map hr.aemeasurable a.measurable.aestronglyMeasurable,
      ← a.integral_eq_integral (a.integrable_of_isFiniteMeasure), SimpleFunc.integral_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, mul_comm, measureReal_def, Measure.map_apply hr (a.measurableSet_fiber x)]
    -- A cylinder is the preimage under restriction, composed here with subtype inclusion.
    rfl
  have hclose (η : (⊤ : Subshift Γ I S)) : ‖h η - a (Δ.restrict η.val)‖ ≤ ε := by
    have h₁ := hΔ η.val
    have h₂ := (hn (Δ.restrict η.val)).le
    rw [Real.dist_eq] at h₂
    rw [Real.norm_eq_abs]
    exact (abs_sub_le _ (G (Δ.restrict η.val)) _).trans (by linarith)
  have ha : Integrable (fun η : (⊤ : Subshift Γ I S) ↦ a (Δ.restrict η.val))
      (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩) :=
    a.integrable_of_isFiniteMeasure.comp_measurable hr
  beta_reduce
  rw [← hsum, ← integral_sub (.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC')) ha,
    ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const
    (μ := γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩) (ae_of_all _ hclose)

/-- Over a discrete spin space, a uniformly quasilocal specification on the full shift is
quasilocal: each quasilocal mass `γ_Λ(C | ω)` is continuous in `ω`. -/
theorem IsUniformlyQuasilocal.isQuasilocal [DiscreteTopology S] (h : γ.IsUniformlyQuasilocal) :
    γ.IsQuasilocal := by
  refine isQuasilocal_iff.2 fun Λ s t ht ↦ ?_
  -- the masses are finite, and `ω ↦ ⟨ω, _⟩` identifies the configurations with the full shift
  have hc := ((isUniformlyQuasilocal_iff.1 h) Λ s t ht).continuous.comp
    (continuous_subtypeVal (p := (· ∈ (⊤ : Subshift Γ I S))))
  exact (ENNReal.continuous_ofReal.comp hc).congr fun ω ↦
    ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- **Agreement with continuity.** Over a finite discrete spin space, a specification on the full
shift is uniformly quasilocal if and only if it is quasilocal, that is, the mass `γ_Λ(C | ω)` of
every measurable cylinder event `C` is continuous in `ω`. -/
theorem isUniformlyQuasilocal_iff_isQuasilocal [Finite S] [DiscreteTopology S] :
    γ.IsUniformlyQuasilocal ↔ γ.IsQuasilocal := by
  refine ⟨IsUniformlyQuasilocal.isQuasilocal, fun h ↦ isUniformlyQuasilocal_iff.2
    fun Λ s t ht ↦ Continuous.isQuasilocalFun ?_⟩
  -- the masses are finite, and `ω ↦ ⟨ω, _⟩` identifies the configurations with the full shift
  exact (ENNReal.continuousOn_toReal.comp_continuous (isQuasilocal_iff.1 h Λ s t ht)
    fun _ ↦ measure_ne_top _ _).comp (continuous_id.subtype_mk Subshift.mem_top)

end Specification

end TauCeti
