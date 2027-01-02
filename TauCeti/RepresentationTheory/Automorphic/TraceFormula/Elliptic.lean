/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.EllipticModCenter
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Elliptic
public import TauCeti.RepresentationTheory.Automorphic.TraceFormula.Geometric
import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Center
import TauCeti.Topology.Instances.Matrix

/-!
# The elliptic part of the trace formula for `GLₙ`

Let `K` be a number field with adele ring `𝔸`. Let `G` be the quotient of `GLₙ(𝔸)` by its centre,
and `Γ` the image of `GLₙ(K)` in `G`, which is a discrete subgroup. For `n ≥ 2` the space `Γ \ G` is
not compact, and for a continuous function `f` of compact support on `G` the kernel
`∑ δ : Γ, f (x⁻¹ δ y)` is in general not integrable over the diagonal. This file shows that the part
of the kernel given by the elliptic elements `δ`, the images of the matrices in `GLₙ(K)` with
irreducible characteristic polynomial, is integrable without truncation. Its integral is the
elliptic part of the geometric side of the trace formula:

`∫_{Γ\G} ∑_{δ elliptic} f (x⁻¹ δ x) dx`
`  = ∑_[γ] c_γ⁻¹ vol ((Γ ∩ H_γ) \ H_γ) ∫_{H_γ\G} f (x⁻¹ γ x) dx`.

The sum runs over the elliptic conjugacy classes of `Γ`. Here `H_γ` is any closed subgroup of the
centralizer `G_γ` of `γ` in `G` such that `Γ ∩ H_γ` has finite index `c_γ` in `Γ ∩ G_γ`. For
instance, `H_γ` may be the image of the centralizer of `g` in `GLₙ(𝔸)`, where `g ∈ GLₙ(K)`
represents `γ`. This can be smaller than `G_γ`, since conjugation by a representative of an element
of `G_γ` may multiply `g` by a scalar `ζ` with `ζ ^ n = 1`.

The reason for the convergence is that the elements `x` with `x⁻¹ δ x` in the support of `f`, for
some elliptic `δ`, lie in `Γ D` for a compact set `D`. So the function that is integrated vanishes
off a set of finite measure, on which it is bounded. For the same reason the volumes are finite, and
only finitely many classes contribute.

A function on `GLₙ(𝔸)` that is compactly supported modulo the centre and transforms under the centre
by a unitary character is not a function on `G`, but its absolute value is. The absolute convergence
for such a function is `Matrix.GeneralLinearGroup.lintegral_tsum_enorm_elliptic_conj_lt_top` for its
absolute value.

## Main results

* `Matrix.GeneralLinearGroup.exists_isCompact_forall_elliptic_mem_range_mapModCenter_mul`: the
  compactness statement.
* `Matrix.GeneralLinearGroup.compactSpace_quotient_subgroupOf_of_elliptic`: for an elliptic `δ`, the
  quotient of its centralizer in `G` by the trace of `Γ` is compact.
* `Matrix.GeneralLinearGroup.finite_setOf_elliptic_exists_conj_mem`: only finitely many elliptic
  classes meet a given compact set.
* `Matrix.GeneralLinearGroup.lintegral_tsum_enorm_elliptic_conj_lt_top`: absolute convergence.
* `Matrix.GeneralLinearGroup.hasSum_orbitalIntegral_integral_tsum_elliptic_conj`: the displayed
  formula.

## References

* H. Jacquet, R. P. Langlands, *Automorphic forms on GL(2)*, Lecture Notes in Math. 114 (1970), §16.
* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005).
-/

public section

open MeasureTheory Measure NumberField Set
open scoped ENNReal NumberField.AdeleRing Pointwise

namespace Matrix.GeneralLinearGroup

open TauCeti

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The image of `GL_ι(K)` in the quotient of `GL_ι(𝔸_K)` by its centre is discrete. -/
instance discreteTopology_range_mapModCenter_adeleRing :
    DiscreteTopology (mapModCenter ι K 𝔸[K]).range :=
  have : DiscreteTopology (algebraMap K 𝔸[K]).range :=
    GlobalNumberFields.discreteTopology_principalSubgroup K
  discreteTopology_range_mapModCenter

/-- **Conjugators of elliptic elements into a compact set are compact modulo `GL_ι(K)`.** Let `Γ` be
the image of `GL_ι(K)` in the quotient `G` of `GL_ι(𝔸_K)` by its centre. For a compact subset `C` of
`G` there is a compact set `D` such that `x ∈ Γ D` whenever `x⁻¹ δ x ∈ C` for some `δ` in an
elliptic conjugacy class of `Γ`. -/
theorem exists_isCompact_forall_elliptic_mem_range_mapModCenter_mul
    {C : Set (GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))} (hC : IsCompact C) :
    ∃ D : Set (GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K])), IsCompact D ∧
      ∀ δ : (mapModCenter ι K 𝔸[K]).range,
        ConjClasses.mk δ ∈ ellipticConjClassesModCenter ι K 𝔸[K] →
        ∀ x : GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]), x⁻¹ * δ * x ∈ C →
          x ∈ ((mapModCenter ι K 𝔸[K]).range :
            Set (GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))) * D := by
  obtain ⟨C', hC', hCC'⟩ := QuotientGroup.exists_isCompact_subset_image_mk hC
  obtain ⟨D, hD, hmem⟩ :=
    exists_isCompact_forall_mem_centerMulRange_mul_of_irreducible_charpoly hC'
  refine ⟨_, hD.image QuotientGroup.continuous_mk, ?_⟩
  rintro ⟨_, γ, rfl⟩ hγ x hx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨c, hc, hcy⟩ := hCC' hx
  have hγ' : Irreducible γ.val.charpoly :=
    mk_rangeRestrict_mem_ellipticConjClassesModCenter_iff.1 hγ
  -- `c = y⁻¹ γ y z` with `z` central
  simp only [mapModCenter_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at hcy
  obtain ⟨z, hz⟩ := center_eq_range_scalar.le (QuotientGroup.eq.1 hcy.symm)
  obtain ⟨g, hg, d, hd, rfl⟩ := hmem y γ z hγ' (by rwa [hz, mul_inv_cancel_left])
  exact ⟨g, map_mk'_centerMulRange.le ⟨g, hg, rfl⟩, d, ⟨d, hd, rfl⟩, rfl⟩

/-- **Centralizers of elliptic elements are compact modulo rational elements.** Let `Γ` be the image
of `GL_ι(K)` in the quotient `G` of `GL_ι(𝔸_K)` by its centre, and let `δ ∈ Γ` be elliptic. For
every closed subgroup `H` of the centralizer of `δ` in `G` whose trace on `Γ` has finite index in
the centralizer of `δ` in `Γ`, the quotient of `H` by `Γ ∩ H` is compact. This applies to the
centralizer itself, with index one. -/
theorem compactSpace_quotient_subgroupOf_of_elliptic {δ : (mapModCenter ι K 𝔸[K]).range}
    (hδ : ConjClasses.mk δ ∈ ellipticConjClassesModCenter ι K 𝔸[K])
    {H : Subgroup (GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))}
    (hH : IsClosed (H : Set (GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))))
    (hHδ : H ≤ Subgroup.centralizer {(δ : GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))})
    [H.IsFiniteRelIndex ((mapModCenter ι K 𝔸[K]).range ⊓ Subgroup.centralizer {(δ : _ ⧸ _)})] :
    CompactSpace (H ⧸ (mapModCenter ι K 𝔸[K]).range.subgroupOf H) := by
  obtain ⟨D, hD, hmem⟩ := exists_isCompact_forall_elliptic_mem_range_mapModCenter_mul
    (isCompact_singleton (x := (δ : GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))))
  refine Subgroup.compactSpace_quotient_subgroupOf_of_le_centralizer_of_subset_mul _
    δ.property hH hHδ hD fun h hh ↦ hmem δ hδ h ?_
  rw [mem_singleton_iff, mul_assoc, ← Subgroup.mem_centralizer_singleton_iff.1 (hHδ hh),
    inv_mul_cancel_left]

/-- **Only finitely many elliptic classes meet a compact set.** Let `C` be a compact subset of the
quotient `G` of `GL_ι(𝔸_K)` by its centre. Only finitely many elliptic conjugacy classes of the
image of `GL_ι(K)` in `G` have an element with a conjugate in `G` that lies in `C`. -/
theorem finite_setOf_elliptic_exists_conj_mem
    {C : Set (GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))} (hC : IsCompact C) :
    {c ∈ ellipticConjClassesModCenter ι K 𝔸[K] | ∃ δ : (mapModCenter ι K 𝔸[K]).range,
      ConjClasses.mk δ = c ∧ ∃ x : GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]),
        x⁻¹ * δ * x ∈ C}.Finite := by
  obtain ⟨D, hD, hmem⟩ := exists_isCompact_forall_elliptic_mem_range_mapModCenter_mul hC
  exact (mapModCenter ι K 𝔸[K]).range.finite_setOf_conjClasses_exists_conj_mem hC hD hmem

section Integral

variable [MeasurableSpace (GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))]
  [BorelSpace (GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))]
  (μ : Measure (GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))) [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] {f : GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]) → E}

/-- **Absolute convergence of the elliptic part of the trace formula.** Let `Γ` be the image of
`GL_ι(K)` in the quotient `G` of `GL_ι(𝔸_K)` by its centre, and let `f` be a continuous function of
compact support on `G`. The sum of `‖f (x⁻¹ δ x)‖` over the elliptic elements `δ` of `Γ` has finite
integral over `Γ \ G`. -/
theorem lintegral_tsum_enorm_elliptic_conj_lt_top (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫⁻ x, ∑' δ : ConjClasses.mk ⁻¹' ellipticConjClassesModCenter ι K 𝔸[K],
      ‖f (x⁻¹ * (δ : (mapModCenter ι K 𝔸[K]).range) * x)‖ₑ
        ∂(mapModCenter ι K 𝔸[K]).range.cutoffMeasure μ < ∞ := by
  obtain ⟨D, hD, hmem⟩ := exists_isCompact_forall_elliptic_mem_range_mapModCenter_mul hc
  exact Subgroup.lintegral_tsum_enorm_conj_lt_top_of_forall_mem_mul _ μ hD
    (fun δ hδ x hx ↦ hmem δ hδ x (subset_tsupport f hx)) hf hc

variable [NormedSpace ℝ E] [SecondCountableTopology E]

/-- **The elliptic part of the trace formula.** Let `Γ` be the image of `GL_ι(K)` in the quotient
`G` of `GL_ι(𝔸_K)` by its centre, and let `f` be continuous of compact support on `G`. Choose a
representative `γ c` of each elliptic conjugacy class `c` of `Γ`, a closed subgroup `H c` of its
centralizer in `G` whose trace on `Γ` has finite index in the centralizer of `γ c` in `Γ`, and a
Haar measure `η c` on `H c`. The integral over `Γ \ G` of the sum of `f (x⁻¹ δ x)` over the elliptic
elements `δ` of `Γ` is the unconditionally convergent sum over `c` of the inverse of this index,
times the volume of `(Γ ∩ H c) \ H c`, times the integral of `f` against the orbital measure of
`γ c` for `H c`. All these volumes are finite, by
`Matrix.GeneralLinearGroup.compactSpace_quotient_subgroupOf_of_elliptic`. -/
theorem hasSum_orbitalIntegral_integral_tsum_elliptic_conj (hf : Continuous f)
    (hc : HasCompactSupport f)
    {γ : ellipticConjClassesModCenter ι K 𝔸[K] → (mapModCenter ι K 𝔸[K]).range}
    (hγ : ∀ c, ConjClasses.mk (γ c) = c)
    {H : ellipticConjClassesModCenter ι K 𝔸[K] →
      Subgroup (GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))}
    (hH : ∀ c, IsClosed (H c : Set (GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))))
    (hHγ : ∀ c, H c ≤ Subgroup.centralizer {(γ c : GL ι 𝔸[K] ⧸ Subgroup.center (GL ι 𝔸[K]))})
    [∀ c, (H c).IsFiniteRelIndex
      ((mapModCenter ι K 𝔸[K]).range ⊓ Subgroup.centralizer {(γ c : _ ⧸ _)})]
    (η : ∀ c, Measure (H c)) [∀ c, (η c).IsHaarMeasure] :
    HasSum (fun c ↦ ((H c).relIndex
        ((mapModCenter ι K 𝔸[K]).range ⊓ Subgroup.centralizer {(γ c : _ ⧸ _)}) : ℝ)⁻¹ •
        (covolume ((mapModCenter ι K 𝔸[K]).range.subgroupOf (H c)) (H c) (η c)).toReal •
          ∫ z, f z ∂μ.orbitalMeasure (η c) (hHγ c))
      (∫ x, ∑' δ : ConjClasses.mk ⁻¹' ellipticConjClassesModCenter ι K 𝔸[K],
        f (x⁻¹ * (δ : (mapModCenter ι K 𝔸[K]).range) * x)
          ∂(mapModCenter ι K 𝔸[K]).range.cutoffMeasure μ) := by
  obtain ⟨D, hD, hmem⟩ := exists_isCompact_forall_elliptic_mem_range_mapModCenter_mul hc
  exact Subgroup.hasSum_orbitalIntegral_integral_tsum_conj_of_forall_mem_mul _ μ hD
    (fun δ hδ x hx ↦ hmem δ hδ x (subset_tsupport f hx)) hf hc hγ hH hHγ η

end Integral

end Matrix.GeneralLinearGroup
