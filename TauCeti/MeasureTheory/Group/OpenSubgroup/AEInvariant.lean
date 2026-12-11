/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Functions almost everywhere invariant under an open subgroup

Let `H` be an open subgroup of a second countable topological group `G` with a right-invariant
s-finite measure `μ`, and let `f : G → E` be almost everywhere strongly measurable. Suppose that
each right translation by an element of `H` fixes `f` almost everywhere:
`f (u * x) = f u` for `μ`-almost every `u`, the null set depending on `x ∈ H`. Then `f` is almost
everywhere equal to a function `g` with `g (u * x) = g u` for *every* `u` and every `x ∈ H`; such a
`g` is constant on the open cosets `u • H`, hence locally constant
(`MeasureTheory.exists_isLocallyConstant_ae_eq_of_forall_ae_mul_eq`).

The proof first swaps the two almost-everywhere quantifiers (Fubini, `MeasureTheory.ae_ae_comm`):
almost every `a` is *good*, in the sense that `f (a * x) = f a` for almost every `x ∈ H`. On a coset
of `H` containing a good point `a`, the function `f` is then almost everywhere equal to `f a`,
since left translation by `a⁻¹` is quasi-measure-preserving for a right-invariant measure; on a
coset with no good point, `f` may be changed arbitrarily, because that coset is null. Choosing a
good representative of each coset that has one defines `g`, and the set where `f ≠ g` is null
near every point, hence null by second countability (`MeasureTheory.measure_null_of_locally_null`).

For the additive group of a finite-dimensional space over a nonarchimedean local field, this is
the step showing that an `Lᵖ` class invariant under translations by a compact open subgroup has a
locally constant representative.
-/

public section

open Filter Topology Set

namespace MeasureTheory

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [TopologicalSpace G] [SecondCountableTopology G] [OpensMeasurableSpace G]
  [SeparatelyContinuousMul G] {μ : Measure G} [SFinite μ] [μ.IsMulRightInvariant]
  [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] {H : Subgroup G} {f : G → E}

/-- The strongly measurable case of
`MeasureTheory.exists_isLocallyConstant_ae_eq_of_forall_ae_mul_eq`. -/
@[to_additive]
private theorem exists_forall_mul_eq_ae_eq_of_stronglyMeasurable (hH : IsOpen (H : Set G))
    (hf : StronglyMeasurable f) (h : ∀ x ∈ H, (fun u ↦ f (u * x)) =ᵐ[μ] f) :
    ∃ g : G → E, (∀ u, ∀ x ∈ H, g (u * x) = g u) ∧ f =ᵐ[μ] g := by
  classical
  -- The good points `a`, at which `f (a * x) = f a` for almost every `x ∈ H`.
  set A : Set G := {a | ∀ᵐ x ∂μ, x ∈ H → f (a * x) = f a}
  have hgood : ∀ᵐ a ∂μ, a ∈ A := by
    have hmeas : MeasurableSet {z : G × G | z.2 ∈ H → f (z.1 * z.2) = f z.1} := by
      simp_rw [imp_iff_not_or]
      exact (hH.measurableSet.preimage measurable_snd).compl.union
        ((hf.comp_measurable measurable_mul).measurableSet_eq_fun
          (hf.comp_measurable measurable_fst))
    refine (Measure.ae_ae_comm hmeas).mpr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ H
    · filter_upwards [h x hx] with a ha using fun _ ↦ ha
    · exact ae_of_all _ fun a hx' ↦ absurd hx' hx
  -- A good representative of each coset that contains a good point.
  let rep : G ⧸ H → G := fun q ↦ if hq : ∃ a ∈ A, (a : G ⧸ H) = q then hq.choose else q.out
  refine ⟨fun u ↦ f (rep u), fun u x hx ↦ by simp only [QuotientGroup.mk_mul_of_mem u hx], ?_⟩
  refine ae_iff.mpr (measure_null_of_locally_null _ fun u₀ _ ↦ ?_)
  -- The coset of `u₀` is an open neighbourhood of `u₀`.
  have hC : {u : G | (u : G ⧸ H) = u₀} ∈ 𝓝 u₀ := by
    have : {u : G | (u : G ⧸ H) = u₀} = (u₀⁻¹ * ·) ⁻¹' H :=
      Set.ext fun _ ↦ eq_comm.trans QuotientGroup.eq
    rw [this]
    exact (hH.preimage SeparatelyContinuousMul.continuous_const_mul).mem_nhds (by simp)
  refine ⟨_, inter_mem_nhdsWithin _ hC, ?_⟩
  by_cases hex : ∃ a ∈ A, (a : G ⧸ H) = u₀
  · -- On the coset of a good point `a`, `f` is almost everywhere `f a`.
    have hrep : rep u₀ = hex.choose := by simp [rep, hex]
    obtain ⟨ha, hau⟩ := hex.choose_spec
    have hnull : ∀ᵐ u ∂μ, hex.choose⁻¹ * u ∈ H → f u = f hex.choose := by
      filter_upwards [(quasiMeasurePreserving_mul_left μ hex.choose⁻¹).ae ha] with u hu hmem
      simpa using hu hmem
    refine measure_mono_null (fun u hu ↦ ?_) (ae_iff.mp hnull)
    obtain ⟨hne, hu⟩ : f u ≠ f (rep u) ∧ (u : G ⧸ H) = u₀ := hu
    rw [hu, hrep] at hne
    exact fun himp ↦ hne (himp (QuotientGroup.eq.mp (hau.trans hu.symm)))
  · -- A coset without good points is null.
    refine measure_mono_null (fun u hu ↦ ?_) (ae_iff.mp hgood)
    exact fun hu' ↦ hex ⟨u, hu', hu.2⟩

/-- **An almost invariant function has an invariant locally constant representative.** Let `H` be
an open subgroup of a second countable topological group with a right-invariant s-finite measure
`μ`. If `f` is almost everywhere strongly measurable and, for each `x ∈ H`,
`f (u * x) = f u` for almost every `u`, then `f` is almost everywhere equal to a locally constant
function `g` satisfying `g (u * x) = g u` for all `u` and all `x ∈ H`. -/
@[to_additive /-- **An almost invariant function has an invariant locally constant
representative.** Let `H` be an open subgroup of a second countable topological additive group
with a right-invariant s-finite measure `μ`. If `f` is almost everywhere strongly measurable and,
for each `x ∈ H`, `f (u + x) = f u` for almost every `u`, then `f` is almost everywhere equal to a
locally constant function `g` satisfying `g (u + x) = g u` for all `u` and all `x ∈ H`. -/]
theorem exists_isLocallyConstant_ae_eq_of_forall_ae_mul_eq (hH : IsOpen (H : Set G))
    (hf : AEStronglyMeasurable f μ) (h : ∀ x ∈ H, (fun u ↦ f (u * x)) =ᵐ[μ] f) :
    ∃ g : G → E, IsLocallyConstant g ∧ (∀ u, ∀ x ∈ H, g (u * x) = g u) ∧ f =ᵐ[μ] g := by
  have hmk : ∀ x ∈ H, (fun u ↦ hf.mk f (u * x)) =ᵐ[μ] hf.mk f := fun x hx ↦
    ((measurePreserving_mul_right μ x).quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk.symm).trans
      ((h x hx).trans hf.ae_eq_mk)
  obtain ⟨g, hg, hfg⟩ :=
    exists_forall_mul_eq_ae_eq_of_stronglyMeasurable hH hf.stronglyMeasurable_mk hmk
  refine ⟨g, (IsLocallyConstant.iff_eventually_eq g).mpr fun u ↦ ?_, hg, hf.ae_eq_mk.trans hfg⟩
  have hU : {v : G | u⁻¹ * v ∈ H} ∈ 𝓝 u :=
    (hH.preimage SeparatelyContinuousMul.continuous_const_mul).mem_nhds (by simp)
  filter_upwards [hU] with v hv
  simpa using hg u _ hv

end MeasureTheory
