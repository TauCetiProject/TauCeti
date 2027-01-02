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
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.Group.Quotient.RightRel

/-!
# The geometric side of the trace formula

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

If `Γ \ G` is not compact, the same expansion holds for the part of the kernel given by a set `C` of
conjugacy classes of `Γ`, as soon as the elements `x` for which `x⁻¹ δ x`, with `δ` in a class of
`C`, lies in the support of `f` are contained in `Γ D` for a compact set `D`. This is proved first,
and the case of a compact quotient follows from it. For `GLₙ` over a number field it applies to the
classes of the matrices with irreducible characteristic polynomial.

## Main results

* `Subgroup.lintegral_tsum_enorm_conj_lt_top_of_forall_mem_mul` and
  `Subgroup.hasSum_orbitalIntegral_integral_tsum_conj_of_forall_mem_mul`: absolute convergence and
  the expansion for a set of conjugacy classes, when `Γ \ G` need not be compact.
* `Subgroup.lintegral_tsum_enorm_conj_lt_top`: the sum of `‖f (x⁻¹ δ x)‖` over `δ ∈ Γ` has finite
  integral over `Γ \ G`.
* `Subgroup.hasSum_orbitalIntegral_integral_automorphicKernel_diag`: the displayed formula.
* `Subgroup.hasSum_orbitalIntegral_centralizer_integral_automorphicKernel_diag`: the case
  `H_γ = G_γ`.

## References

* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005), §1, (1.1)–(1.3).

The proof of finiteness follows
`TauCeti.FramedHermitianSpace.lintegral_tsum_enorm_kernelTerm_lt_top`, and the grouping by conjugacy
class is `MeasureTheory.hasSum_integral_tsum_conjugatesOf`. These are adapted from
`New.Space.lintegral_tsum_polyTerm_lt_top` and `New.Space.hasSum_classIntegral` in
`src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] {f : G → E}

/-- **Absolute convergence of a part of the trace formula.** Let `S` be a set of elements of `Γ`,
and let `D` be a compact set such that `f (x⁻¹ δ x) ≠ 0` with `δ ∈ S` is only possible for
`x ∈ Γ D`. Then the sum of `‖f (x⁻¹ δ x)‖` over `δ ∈ S` has finite integral over `Γ \ G`, for `f`
continuous of compact support. The quotient `Γ \ G` need not be compact. -/
theorem lintegral_tsum_enorm_conj_lt_top_of_forall_mem_mul {S : Set Γ} {D : Set G}
    (hD : IsCompact D) (hSD : ∀ δ ∈ S, ∀ x, f (x⁻¹ * δ * x) ≠ 0 → x ∈ (Γ : Set G) * D)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫⁻ x, ∑' δ : S, ‖f (x⁻¹ * (δ : Γ) * x)‖ₑ ∂Γ.cutoffMeasure μ < ∞ := by
  -- On `Γ D` the sum is at most the value on the diagonal of the kernel of `‖f‖`, which is bounded
  -- on the image of `D`. Off `Γ D` the sum is zero.
  have hK : Continuous fun x : G ↦ Γ.automorphicKernel (fun z ↦ ‖f z‖) ⟦x⟧ ⟦x⟧ :=
    (Γ.continuous_automorphicKernel hf.norm hc.norm).comp
      (continuous_quot_mk.prodMk continuous_quot_mk)
  obtain ⟨C, hC⟩ := (hD.image hK).bddAbove
  refine (lintegral_mono (g := ((Γ : Set G) * D).indicator fun _ ↦ ENNReal.ofReal C)
    fun x ↦ ?_).trans_lt ((lintegral_indicator_const_le _ _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (Γ.cutoffMeasure_coe_mul_lt_top_of_isCompact hD)))
  by_cases hx : x ∈ (Γ : Set G) * D
  swap
  · rw [indicator_of_notMem hx, nonpos_iff_eq_zero, tsum_eq_zero_iff]
    exact fun δ ↦ eNorm_eq_zero.2 (by_contra fun h ↦ hx (hSD δ δ.property x h))
  rw [indicator_of_mem hx]
  refine (tsum_comp_le_tsum_of_injective Subtype.val_injective
    fun δ : Γ ↦ ‖f (x⁻¹ * δ * x)‖ₑ).trans ?_
  have h := Γ.hasSum_automorphicKernel hc.norm x x
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h.summable, h.tsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨γ, hγ, d, hd, rfl⟩ := hx
  have hq : (⟦γ * d⟧ : orbitRel.Quotient Γ G) = ⟦d⟧ := Quotient.sound ⟨⟨γ, hγ⟩, rfl⟩
  exact hq ▸ hC ⟨d, hd, rfl⟩

variable [NormedSpace ℝ E] [SecondCountableTopology E]

/-- **The geometric expansion of a part of the trace formula.** Let `C` be a set of conjugacy
classes of `Γ`, and let `f` be continuous of compact support. Suppose that there is a compact set
`D` such that `f (x⁻¹ δ x) ≠ 0`, for `δ` in a class of `C`, is only possible for `x ∈ Γ D`. Choose a
representative `γ c` of each class `c ∈ C`, a closed subgroup `H c` of its centralizer in `G` whose
trace on `Γ` has finite index in the centralizer of `γ c` in `Γ`, and a Haar measure `η c` on `H c`.
The integral over `Γ \ G` of the sum of `f (x⁻¹ δ x)` over the elements `δ` of the classes in `C` is
the unconditionally convergent sum over `c ∈ C` of the inverse of this index, times the volume of
`(Γ ∩ H c) \ H c`, times the integral of `f` against the orbital measure of `γ c` for `H c`.

The quotient `Γ \ G` need not be compact. If some conjugate of `γ c` meets the support of `f`, then
`(Γ ∩ H c) \ H c` is compact; otherwise the term of `c` is zero. -/
theorem hasSum_orbitalIntegral_integral_tsum_conj_of_forall_mem_mul
    {C : Set (ConjClasses Γ)} {D : Set G} (hD : IsCompact D)
    (hCD : ∀ δ : Γ, ConjClasses.mk δ ∈ C → ∀ x, f (x⁻¹ * δ * x) ≠ 0 → x ∈ (Γ : Set G) * D)
    (hf : Continuous f) (hc : HasCompactSupport f)
    {γ : C → Γ} (hγ : ∀ c, ConjClasses.mk (γ c) = c) {H : C → Subgroup G}
    (hH : ∀ c, IsClosed (H c : Set G)) (hHγ : ∀ c, H c ≤ centralizer {(γ c : G)})
    [∀ c, (H c).IsFiniteRelIndex (Γ ⊓ centralizer {(γ c : G)})]
    (η : ∀ c, Measure (H c)) [∀ c, (η c).IsHaarMeasure] :
    HasSum (fun c ↦ ((H c).relIndex (Γ ⊓ centralizer {(γ c : G)}) : ℝ)⁻¹ •
        (covolume (Γ.subgroupOf (H c)) (H c) (η c)).toReal •
          ∫ z, f z ∂μ.orbitalMeasure (η c) (hHγ c))
      (∫ x, ∑' δ : ConjClasses.mk ⁻¹' C, f (x⁻¹ * (δ : Γ) * x) ∂Γ.cutoffMeasure μ) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  borelize E
  have : Countable Γ := Γ.countable_of_discreteTopology
  have h_fin := Γ.lintegral_tsum_enorm_conj_lt_top_of_forall_mem_mul μ
    (S := ConjClasses.mk ⁻¹' C) hD hCD hf hc
  have h_sum := hasSum_integral_tsum_conjugatesOf (μ := Γ.cutoffMeasure μ) (C := C)
    (F := fun (δ : Γ) x ↦ f (x⁻¹ * δ * x)) (γ := γ) hγ
    (fun δ _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) h_fin.ne
  refine h_sum.congr_fun fun c ↦ ?_
  have hcC {δ : Γ} (hδ : δ ∈ conjugatesOf (γ c)) : ConjClasses.mk δ ∈ C := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj.2 hδ, hγ]; exact c.property
  have : IsClosed (H c : Set G) := hH c
  have := (hH c).isClosedEmbedding_subtypeVal.locallyCompactSpace
  by_cases h0 : ∃ x, f (x⁻¹ * γ c * x) ≠ 0
  swap
  · -- no conjugate of `γ c` meets the support of `f`, and both sides are zero
    push Not at h0
    have h0' (x : G) (δ : conjugatesOf (γ c)) : f (x⁻¹ * (δ : Γ) * x) = 0 := by
      obtain ⟨y, hy⟩ := isConj_iff.1 δ.property
      have := h0 (y⁻¹ * x)
      rw [← hy]
      simpa [mul_assoc] using this
    rw [Measure.integral_orbitalMeasure μ (η c) (hHγ c) hf.aestronglyMeasurable]
    simp [h0, h0']
  -- the quotient of `H c` by its trace on `Γ` is compact, so `H c` is unimodular
  obtain ⟨y, hy⟩ := h0
  have hHD : (H c : Set G) ⊆ (Γ : Set G) * (D * {y⁻¹}) := fun h hh ↦ by
    have hcomm : h * γ c = γ c * h := mem_centralizer_singleton_iff.1 (hHγ c hh)
    have hconj : (h * y)⁻¹ * γ c * (h * y) = y⁻¹ * γ c * y := by
      simp only [mul_inv_rev, mul_assoc]
      rw [← mul_assoc _ h, ← hcomm]
      simp [mul_assoc]
    rw [← mul_assoc]
    exact ⟨h * y, hCD (γ c) (hcC (mem_conjugatesOf_self)) _ (hconj ▸ hy), y⁻¹, rfl, by simp⟩
  have := Γ.compactSpace_quotient_subgroupOf_of_le_centralizer_of_subset_mul (γ c).property
    (hH c) (hHγ c) (hD.mul isCompact_singleton) hHD
  have := (Γ.subgroupOf (H c)).isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure (μ := η c)
  have h_fin_class :
      ∫⁻ x, ∑' δ : conjugatesOf (γ c), ‖f (x⁻¹ * δ * x)‖ₑ ∂Γ.cutoffMeasure μ < ∞ :=
    (lintegral_mono fun x ↦ tsum_comp_le_tsum_of_injective
      (Set.inclusion_injective fun δ hδ ↦ hcC hδ)
      fun δ : ConjClasses.mk ⁻¹' C ↦ ‖f (x⁻¹ * (δ : Γ) * x)‖ₑ).trans_lt h_fin
  exact (Γ.integral_tsum_conjugatesOf_eq_smul_integral_orbitalMeasure μ hf.measurable (γ c)
    h_fin_class (hH c) (hHγ c) (η c)).symm

section Compact

variable [CompactSpace (orbitRel.Quotient Γ G)]

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [DiscreteTopology Γ] in
private theorem exists_isCompact_coe_mul_eq_univ : ∃ D : Set G, IsCompact D ∧
    (Γ : Set G) * D = univ := by
  have : CompactSpace (G ⧸ Γ) :=
    (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ).compactSpace
  exact QuotientGroup.compactSpace_iff_exists_isCompact_coe_mul_eq_univ.1 this

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
/-- **Absolute convergence on the diagonal.** For `Γ \ G` compact and `f` continuous of compact
support, the sum of `‖f (x⁻¹ δ x)‖` over `δ ∈ Γ` has finite integral over `Γ \ G`. -/
theorem lintegral_tsum_enorm_conj_lt_top (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫⁻ x, ∑' δ : Γ, ‖f (x⁻¹ * δ * x)‖ₑ ∂Γ.cutoffMeasure μ < ∞ := by
  obtain ⟨D, hD, hΓD⟩ := Γ.exists_isCompact_coe_mul_eq_univ
  simpa only [fun x ↦ tsum_univ fun δ : Γ ↦ ‖f (x⁻¹ * δ * x)‖ₑ] using
    Γ.lintegral_tsum_enorm_conj_lt_top_of_forall_mem_mul μ (S := univ) hD
      (fun _ _ x _ ↦ hΓD ▸ mem_univ x) hf hc

variable (ν : Measure (orbitRel.Quotient Γ G)) [QuotientMeasureEqMeasurePreimage μ ν]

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
  have : Countable Γ := Γ.countable_of_discreteTopology
  -- the diagonal integral of the kernel, on representatives
  have h_diag : ∫ x, Γ.automorphicKernel f x x ∂ν =
      ∫ x, ∑' δ : Γ, f (x⁻¹ * δ * x) ∂Γ.cutoffMeasure μ := by
    have h_cont : Continuous fun x ↦ Γ.automorphicKernel f x x :=
      (Γ.continuous_automorphicKernel hf hc).comp (continuous_id.prodMk continuous_id)
    rw [← Γ.quotientMeasure_count_eq μ ν,
      integral_quotientMeasure h_cont.aestronglyMeasurable]
    simp only [automorphicKernel_mk]
  obtain ⟨D, hD, hΓD⟩ := Γ.exists_isCompact_coe_mul_eq_univ
  have h_sum := Γ.hasSum_orbitalIntegral_integral_tsum_conj_of_forall_mem_mul μ (C := univ) hD
    (fun _ _ x _ ↦ hΓD ▸ mem_univ x) hf hc (γ := fun c ↦ γ c) (fun c ↦ hγ c)
    (H := fun c ↦ H c) (fun c ↦ hH c) (fun c ↦ hHγ c) (fun c ↦ η c)
  simp only [preimage_univ, fun x ↦ tsum_univ fun δ : Γ ↦ f (x⁻¹ * δ * x)] at h_sum
  rw [h_diag]
  exact (Equiv.Set.univ _).symm.hasSum_iff.2 h_sum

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

end Compact

end Subgroup
