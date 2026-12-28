/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.Topology.LocallyConstant.Distribution.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Dirac distributions and Haar densities

For a Hausdorff weakly locally compact nonarchimedean group and a nontrivial
commutative semiring, `dirac_ne_smul_integral` excludes a locally constant density
against any Haar measure with values in that semiring at a non-isolated point.

## References

* P. Scholze, *Étale cohomology of diamonds*, remark after Proposition 24.2.
-/

public section

open LocallyConstant TopologicalSpace Filter
open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {G A : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [T2Space G] [CommSemiring A] [Nontrivial A]

/-- At a non-isolated point `x`, the Dirac distribution differs from the distribution
given by any locally constant density `φ` against the Haar measure `μ`. -/
theorem dirac_ne_smul_integral (μ : HaarMeasureWithValues A G) {x : G}
    (hx : ¬ IsOpen ({x} : Set G)) (φ : LocallyConstant G A) :
    LocallyConstantDistribution.dirac A x ≠
      φ • (LocallyConstantDistribution.equivLinearMap A G A).symm μ.integral := by
  intro h
  obtain ⟨U, _, hU⟩ := (NonarchimedeanGroup.nhds_hasBasis_isCompact_openSubgroup x).mem_iff.mp
    ((φ.isLocallyConstant.isOpen_fiber (φ x)).mem_nhds (Eq.refl _))
  obtain ⟨g, hg, hg1⟩ : ∃ g ∈ U, g ≠ (1 : G) := by
    by_contra! htriv
    have hbot : U.toSubgroup = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr htriv
    have ho : IsOpen (U.toSubgroup : Set G) := U.isOpen
    have := discreteTopology_of_isOpen_singleton_one (by simpa [hbot] using ho)
    exact hx (isOpen_discrete _)
  have hn : (1 : G) ∈ ({g⁻¹} : Set G)ᶜ := by simpa [eq_comm] using hg1
  obtain ⟨V, hV, hsub⟩ :=
    (NonarchimedeanGroup.nhds_hasBasis_isCompact_openSubgroup (1 : G)).mem_iff.mp
      (inter_mem U.mem_nhds_one (isClosed_singleton.isOpen_compl.mem_nhds hn))
  rw [one_smul] at hsub
  let K : CompactOpens G := ⟨⟨V, hV⟩, V.isOpen⟩
  let f : compactlySupported A G A :=
    ⟨compactOpenIndicator K 1, compactOpenIndicator_mem_compactlySupported K 1⟩
  have hval (a : G) (ha : a ∈ U) :
      f.val ((x * a)⁻¹ • x) = μ K • φ x := by
    let t := compactlySupportedRep A G G A (x * a) f
    have ht : t.val x = μ.integral (compactlySupported.smulLocallyConstant t φ) := by
      simpa only [LocallyConstantDistribution.dirac_apply, LocallyConstantDistribution.smul_apply,
        LocallyConstantDistribution.equivLinearMap_symm_apply] using DFunLike.congr_fun h t
    let w : compactlySupported A G A :=
      ⟨compactOpenIndicator K (φ x), compactOpenIndicator_mem_compactlySupported K (φ x)⟩
    have hp : compactlySupported.smulLocallyConstant t φ =
        compactlySupportedRep A G G A (x * a) w := by
      ext y
      simp only [t, compactlySupported.smulLocallyConstant_apply, compactlySupportedRep_apply_coe,
        f, w]
      by_cases hy : (x * a)⁻¹ • y ∈ K
      · have hyU : y ∈ x • (U : Set G) := by
          have hm : a * ((x * a)⁻¹ * y) ∈ (U : Set G) := U.mul_mem ha (hsub hy).1
          rw [← mul_assoc, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul] at hm
          rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
          exact hm
        have he : φ y = φ x := hU hyU
        simp only [compactOpenIndicator_of_mem hy, one_smul, he]
      · simp only [compactOpenIndicator_of_notMem hy, zero_smul]
    rw [hp, μ.integral_compactlySupportedRep] at ht
    rw [← compactlySupportedRep_apply_coe (x * a) f x, ht]
    exact μ.integral_compactOpenIndicator K (φ x)
  have h1 := hval 1 U.one_mem
  have h0 := hval g hg
  have hK : (1 : G) ∈ K := V.one_mem
  simp only [f, mul_one, smul_eq_mul, inv_mul_cancel, compactOpenIndicator_of_mem hK] at h1
  have hgV : g⁻¹ ∉ K := fun hv ↦ (hsub hv).2 (Set.mem_singleton _)
  simp only [f, smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
    compactOpenIndicator_of_notMem hgV] at h0
  exact one_ne_zero (h1.trans h0.symm)

end TauCeti.HaarMeasureWithValues
