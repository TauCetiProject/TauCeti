/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
public import TauCeti.MeasureTheory.Group.OrbitCutoff.ConjugacyClass
public import TauCeti.RepresentationTheory.Automorphic.Kernel
import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Group.Quotient.RightRel

/-!
# The geometric side of the trace formula for a compact quotient

Let `Γ` be a discrete subgroup of a second countable locally compact Hausdorff group `G` with
`Γ \ G` compact, and let `f` be a continuous function of compact support on `G`, with automorphic
kernel `K_f (x, y) = ∑ γ : Γ, f (x⁻¹ γ y)`. This file computes the integral of the kernel over the
diagonal of `Γ \ G` as a sum over the conjugacy classes of `Γ`:

`∫_{Γ\G} K_f (x, x) dx = ∑_[γ] c_γ⁻¹ vol ((Γ ∩ H_γ) \ H_γ) ∫_{H_γ\G} f (x⁻¹ γ x) dx`.

Here `H_γ` is any closed subgroup of the centralizer `G_γ` of `γ` in `G` such that `Γ ∩ H_γ` has
finite index `c_γ` in `Γ ∩ G_γ`, and every volume is finite. For `H_γ = G_γ` all the `c_γ` are `1`.
In the trace formula for a reductive group `H_γ` consists of the adelic points of the identity
component of the centralizer, and the indices `c_γ` need not be `1`.

The sum of `‖f (x⁻¹ δ x)‖` over `δ ∈ Γ` has finite integral over `Γ \ G`, as the kernel of `‖f‖` is
bounded on the compact space `(Γ \ G) × (Γ \ G)`. This justifies integrating the kernel term by term
and grouping the terms by conjugacy class.

## Main results

* `Subgroup.lintegral_tsum_enorm_conj_lt_top`: the sum of `‖f (x⁻¹ δ x)‖` over `δ ∈ Γ` has finite
  integral over `Γ \ G`.
* `Subgroup.hasSum_orbitalIntegral_integral_automorphicKernel_diag`: the displayed formula.
* `Subgroup.hasSum_orbitalIntegral_centralizer_integral_automorphicKernel_diag`: the case
  `H_γ = G_γ`.

## References

* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005), §1, (1.1)–(1.3).

The proofs of finiteness and of the grouping by conjugacy class follow
`TauCeti.FramedHermitianSpace.lintegral_tsum_enorm_kernelTerm_lt_top` and
`TauCeti.FramedHermitianSpace.hasSum_orbitalIntegral`, which are adapted from
`New.Space.lintegral_tsum_polyTerm_lt_top` and `New.Space.hasSum_classIntegral` in
`src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ G)]
  (μ : Measure G) [μ.IsHaarMeasure] {E : Type*} [NormedAddCommGroup E] {f : G → E}

/-- **Absolute convergence on the diagonal.** For `Γ \ G` compact and `f` continuous of compact
support, the sum of `‖f (x⁻¹ δ x)‖` over `δ ∈ Γ` has finite integral over `Γ \ G`. -/
theorem lintegral_tsum_enorm_conj_lt_top (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫⁻ x, ∑' δ : Γ, ‖f (x⁻¹ * δ * x)‖ₑ ∂Γ.cutoffMeasure μ < ∞ := by
  have : CompactSpace (G ⧸ Γ) :=
    (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ).compactSpace
  have hK := Γ.continuous_automorphicKernel hf.norm hc.norm
  obtain ⟨C, hC⟩ := (isCompact_range hK).bddAbove
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal C) fun x ↦ ?_).trans_lt
    (lintegral_const_lt_top ENNReal.ofReal_ne_top)
  have h := Γ.hasSum_automorphicKernel hc.norm x x
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h.summable, h.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (hC ⟨(⟦x⟧, ⟦x⟧), rfl⟩)

variable [NormedSpace ℝ E] [SecondCountableTopology E]
  (ν : Measure (orbitRel.Quotient Γ G)) [QuotientMeasureEqMeasurePreimage μ ν]

/-- **The geometric side of the trace formula for a compact quotient.** Let `Γ` be discrete with
`Γ \ G` compact, and let `f` be continuous of compact support. Choose a representative `γ c` of each
conjugacy class `c` of `Γ`, a closed subgroup `H c` of its centralizer in `G` whose trace on `Γ` has
finite index in the centralizer of `γ c` in `Γ`, and a Haar measure `η c` on `H c`. The integral of
the automorphic kernel of `f` over the diagonal of `Γ \ G` is the unconditionally convergent sum
over the classes `c` of the inverse of this index, times the volume of `(Γ ∩ H c) \ H c`, times the
integral of `f` against the orbital measure of `γ c` for `H c`. -/
theorem hasSum_orbitalIntegral_integral_automorphicKernel_diag (hf : Continuous f)
    (hc : HasCompactSupport f) {γ : ConjClasses Γ → Γ} (hγ : ∀ c, ConjClasses.mk (γ c) = c)
    {H : ConjClasses Γ → Subgroup G}
    (hH : ∀ c, IsClosed (H c : Set G)) (hHγ : ∀ c, H c ≤ centralizer {(γ c : G)})
    [∀ c, (H c).IsFiniteRelIndex (Γ ⊓ centralizer {(γ c : G)})]
    (η : ∀ c, Measure (H c)) [∀ c, (η c).IsHaarMeasure] :
    HasSum (fun c ↦ ((H c).relIndex (Γ ⊓ centralizer {(γ c : G)}) : ℝ)⁻¹ •
        (covolume (Γ.subgroupOf (H c)) (H c) (η c)).toReal •
          ∫ z, f z ∂μ.orbitalMeasure (η c) (hHγ c))
      (∫ x, Γ.automorphicKernel f x x ∂ν) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  borelize E
  have : CompactSpace (G ⧸ Γ) :=
    (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ).compactSpace
  have : Countable Γ := Γ.countable_of_discreteTopology
  have h_fin := Γ.lintegral_tsum_enorm_conj_lt_top μ hf hc
  -- the diagonal integral of the kernel, on representatives
  have h_diag : ∫ x, Γ.automorphicKernel f x x ∂ν =
      ∫ x, ∑' δ : Γ, f (x⁻¹ * δ * x) ∂Γ.cutoffMeasure μ := by
    have h_cont : Continuous fun x ↦ Γ.automorphicKernel f x x :=
      (Γ.continuous_automorphicKernel hf hc).comp (continuous_id.prodMk continuous_id)
    rw [← Γ.quotientMeasure_count_eq μ ν,
      integral_quotientMeasure h_cont.aestronglyMeasurable]
    simp only [automorphicKernel_mk]
  have h_sum : HasSum (fun δ : Γ ↦ ∫ x, f (x⁻¹ * δ * x) ∂Γ.cutoffMeasure μ)
      (∫ x, Γ.automorphicKernel f x x ∂ν) :=
    h_diag ▸ hasSum_integral_of_lintegral_tsum_enorm_ne_top
      (fun δ ↦ Continuous.aestronglyMeasurable (by fun_prop)) h_fin.ne
  -- group the elements of `Γ` by conjugacy class
  refine ((Equiv.sigmaFiberEquiv ConjClasses.mk).hasSum_iff.2 h_sum).sigma fun c ↦ ?_
  have h_class : {δ : Γ | ConjClasses.mk δ = c} = conjugatesOf (γ c) := by
    -- `conjugatesOf a` is by definition the set of `δ` with `IsConj a δ`
    have h : {δ : Γ | ConjClasses.mk δ = ConjClasses.mk (γ c)} = conjugatesOf (γ c) :=
      Set.ext fun _ ↦ ConjClasses.mk_eq_mk_iff_isConj.trans isConj_comm
    rw [← h, hγ c]
  have h_fin_class :
      ∫⁻ x, ∑' δ : conjugatesOf (γ c), ‖f (x⁻¹ * δ * x)‖ₑ ∂Γ.cutoffMeasure μ < ∞ :=
    (lintegral_mono fun x ↦ tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun δ : Γ ↦ ‖f (x⁻¹ * δ * x)‖ₑ).trans_lt h_fin
  -- the quotient of `H c` by its trace on `Γ` is compact, so `H c` is unimodular
  have : IsClosed (H c : Set G) := hH c
  have := (hH c).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := Γ.compactSpace_quotient_subgroupOf_of_le_centralizer (γ c).property (hH c) (hHγ c)
  have := (Γ.subgroupOf (H c)).isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure (μ := η c)
  rw [← Γ.integral_tsum_conjugatesOf_eq_smul_integral_orbitalMeasure μ hf.measurable (γ c)
    h_fin_class (hH c) (hHγ c) (η c), ← h_class]
  rw [← h_class] at h_fin_class
  exact hasSum_integral_of_lintegral_tsum_enorm_ne_top
      (fun δ ↦ Continuous.aestronglyMeasurable (by fun_prop)) h_fin_class.ne

/-- **The geometric side, for full centralizers.** The integral of the automorphic kernel of `f`
over the diagonal of the compact space `Γ \ G` is the unconditionally convergent sum over the
conjugacy classes of `Γ`, with representatives `γ c`, of the volume of `(Γ ∩ G_γ) \ G_γ` times the
integral of `f` against the orbital measure of `γ`, where `G_γ` is the centralizer of `γ = γ c` in
`G`. -/
theorem hasSum_orbitalIntegral_centralizer_integral_automorphicKernel_diag (hf : Continuous f)
    (hc : HasCompactSupport f) {γ : ConjClasses Γ → Γ} (hγ : ∀ c, ConjClasses.mk (γ c) = c)
    (η : ∀ c, Measure (centralizer {(γ c : G)})) [∀ c, (η c).IsHaarMeasure] :
    HasSum (fun c ↦ (covolume (Γ.subgroupOf (centralizer {(γ c : G)}))
        (centralizer {(γ c : G)}) (η c)).toReal • ∫ z, f z ∂μ.orbitalMeasure (η c) le_rfl)
      (∫ x, Γ.automorphicKernel f x x ∂ν) := by
  have h_index (c) : (centralizer {(γ c : G)}).relIndex (Γ ⊓ centralizer {(γ c : G)}) = 1 :=
    relIndex_eq_one.2 inf_le_right
  have h_fin (c) : (centralizer {(γ c : G)}).IsFiniteRelIndex (Γ ⊓ centralizer {(γ c : G)}) :=
    ⟨by simp [h_index]⟩
  simpa [h_index] using Γ.hasSum_orbitalIntegral_integral_automorphicKernel_diag μ ν hf hc hγ
    (H := fun c ↦ centralizer {(γ c : G)}) (fun _ ↦ isClosed_centralizer _) (fun _ ↦ le_rfl) η

end Subgroup
