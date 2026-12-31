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

variable {G A : Type*} [Group G] [TopologicalSpace G] [T2Space G] [CommSemiring A]

/-- If `φ` equals `c` on `g • K`, the integral of the translated unit indicator
against `φ` is `μ K • c`. -/
private theorem integral_smulLocallyConstant_compactlySupportedRep_indicator [IsTopologicalGroup G]
    (μ : HaarMeasureWithValues A G) (g : G) (K : CompactOpens G) (φ : LocallyConstant G A)
    (c : A) (hc : ∀ y ∈ g • (K : Set G), φ y = c) :
    μ.integral (compactlySupported.smulLocallyConstant
      (compactlySupportedRep A G G A g
        ⟨compactOpenIndicator K 1, compactOpenIndicator_mem_compactlySupported K 1⟩) φ) =
      μ K • c := by
  let w : compactlySupported A G A :=
    ⟨compactOpenIndicator K c, compactOpenIndicator_mem_compactlySupported K c⟩
  calc
    _ = μ.integral (compactlySupportedRep A G G A g w) := by
      congr 1
      ext y
      simp only [compactlySupported.smulLocallyConstant_apply, compactlySupportedRep_apply_coe, w]
      by_cases hy : g⁻¹ • y ∈ K
      · simp only [compactOpenIndicator_of_mem hy, one_smul,
          hc y (Set.mem_smul_set_iff_inv_smul_mem.mpr hy)]
      · simp only [compactOpenIndicator_of_notMem hy, zero_smul]
    _ = μ K • c := by
      rw [μ.integral_compactlySupportedRep]
      exact μ.integral_compactOpenIndicator K c

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [Nontrivial A]

/-- At a non-isolated point `x`, the Dirac distribution differs from the distribution
given by any locally constant density `φ` against the Haar measure `μ`. -/
theorem dirac_ne_smul_integral (μ : HaarMeasureWithValues A G) {x : G}
    (hx : ¬ IsOpen ({x} : Set G)) (φ : LocallyConstant G A) :
    LocallyConstantDistribution.dirac A x ≠
      φ • (LocallyConstantDistribution.equivLinearMap A G A).symm μ.integral := by
  intro h
  obtain ⟨U, hUc, hU⟩ := (NonarchimedeanGroup.nhds_hasBasis_isCompact_openSubgroup x).mem_iff.mp
    ((φ.isLocallyConstant.isOpen_fiber (φ x)).mem_nhds (Eq.refl _))
  obtain ⟨g, hg, hg1⟩ : ∃ g ∈ U, g ≠ (1 : G) := by
    by_contra! htriv
    have hbot : U.toSubgroup = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr htriv
    have ho : IsOpen (U.toSubgroup : Set G) := U.isOpen
    have := discreteTopology_of_isOpen_singleton_one (by simpa [hbot] using ho)
    exact hx (isOpen_discrete _)
  have hn : (1 : G) ∈ ({g⁻¹} : Set G)ᶜ := by simpa [eq_comm] using hg1
  obtain ⟨V, ⟨hV, hVU⟩, hsub⟩ :=
    (OpenSubgroup.nhds_one_hasBasis_isCompact_and_le hUc).mem_iff.mp
      (isClosed_singleton.isOpen_compl.mem_nhds hn)
  let K := V.toCompactOpens hV
  let f : compactlySupported A G A :=
    ⟨compactOpenIndicator K 1, compactOpenIndicator_mem_compactlySupported K 1⟩
  have hval (a : G) (ha : a ∈ U) :
      f.val ((x * a)⁻¹ • x) = μ K • φ x := by
    let t := compactlySupportedRep A G G A (x * a) f
    have ht : t.val x = μ.integral (compactlySupported.smulLocallyConstant t φ) := by
      simpa only [LocallyConstantDistribution.dirac_apply, LocallyConstantDistribution.smul_apply,
        LocallyConstantDistribution.equivLinearMap_symm_apply] using DFunLike.congr_fun h t
    rw [← compactlySupportedRep_apply_coe (x * a) f x, ht]
    refine integral_smulLocallyConstant_compactlySupportedRep_indicator μ (x * a) K φ (φ x) ?_
    intro y hy
    have hK : (K : Set G) = V := OpenSubgroup.coe_toCompactOpens V hV
    rw [hK] at hy
    have hy' : y ∈ (x * a) • (U : Set G) :=
      Set.mem_smul_set_iff_inv_smul_mem.mpr (hVU (Set.mem_smul_set_iff_inv_smul_mem.mp hy))
    exact hU (by simpa only [mul_smul, smul_coe_set ha] using hy')
  have h1 := hval 1 U.one_mem
  have h0 := hval g hg
  have hK : (1 : G) ∈ K := OpenSubgroup.mem_toCompactOpens.mpr V.one_mem
  simp only [f, mul_one, smul_eq_mul, inv_mul_cancel, compactOpenIndicator_of_mem hK] at h1
  have hgV : g⁻¹ ∉ K := fun hv ↦
    hsub (OpenSubgroup.mem_toCompactOpens.mp hv) (Set.mem_singleton _)
  simp only [f, smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
    compactOpenIndicator_of_notMem hgV] at h0
  exact one_ne_zero (h1.trans h0.symm)

end TauCeti.HaarMeasureWithValues
