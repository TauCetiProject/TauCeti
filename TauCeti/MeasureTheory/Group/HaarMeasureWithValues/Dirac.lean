/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.Topology.LocallyConstant.Distribution.Basic

/-!
# Dirac distributions and Haar densities

On a compact Hausdorff totally separated topological group, a locally constant density
against an invariant integral gives a distribution fixed by an open subgroup. At a
non-isolated point, translating a clopen indicator distinguishes the Dirac distribution
from every such density. The argument works over any nonzero commutative coefficient
ring, including a field of characteristic ℓ.

## References

* P. Scholze, *Étale cohomology of diamonds*, remark after Proposition 24.2.
-/

public section

open LocallyConstant TopologicalSpace

namespace TauCeti.HaarMeasureWithValues

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallySeparatedSpace G] [CommRing A] [Nontrivial A]

/-- At a non-isolated point of a profinite group the Dirac distribution cannot be given
by a locally constant density against a Haar measure. -/
theorem dirac_ne_smul_integral (μ : HaarMeasureWithValues A G) {x : G}
    (hx : ¬ IsOpen ({x} : Set G)) (φ : LocallyConstant G A) :
    LocallyConstantDistribution.dirac A x ≠
      φ • (LocallyConstantDistribution.equivLinearMap A G A).symm μ.integral := by
  intro h
  let ρ := compactlySupportedRep A G G A
  let d : compactlySupported A G A := ⟨φ, by rw [compactlySupported_eq_top]; trivial⟩
  have ho := Representation.IsSmooth.isOpen_stabilizer (ρ := ρ) d
  have htest (f : compactlySupported A G A) :
      f.val x = μ.integral (compactlySupported.smulLocallyConstant f φ) := by
    simpa only [LocallyConstantDistribution.dirac_apply, LocallyConstantDistribution.smul_apply,
      LocallyConstantDistribution.equivLinearMap_symm_apply] using DFunLike.congr_fun h f
  have he : ∀ g ∈ ρ.stabilizer d, g * x = x := by
    intro g hg
    have hφ (y : G) : φ (g⁻¹ • y) = φ y := by
      have hd : ρ g d = d := Representation.mem_stabilizer.mp hg
      exact (compactlySupportedRep_apply_coe g d y).symm.trans
        (DFunLike.congr_fun (congrArg Subtype.val hd) y)
    have hval (f : compactlySupported A G A) : f.val (g⁻¹ • x) = f.val x := by
      have hp : compactlySupported.smulLocallyConstant (ρ g f) φ =
          ρ g (compactlySupported.smulLocallyConstant f φ) := by
        ext y
        simp only [ρ, compactlySupported.smulLocallyConstant_apply,
          compactlySupportedRep_apply_coe, hφ]
      rw [← compactlySupportedRep_apply_coe g f x, htest, hp]
      exact (μ.integral_compactlySupportedRep g _).trans (htest f).symm
    suffices g⁻¹ • x = x from (inv_smul_eq_iff.mp this).symm
    by_contra hne
    obtain ⟨U, hU, hy, hxU⟩ := exists_isClopen_of_totally_separated hne
    let K : CompactOpens G := ⟨⟨U, hU.isClosed.isCompact⟩, hU.isOpen⟩
    let f : compactlySupported A G A :=
      ⟨compactOpenIndicator K 1, compactOpenIndicator_mem_compactlySupported K 1⟩
    exact one_ne_zero ((compactOpenIndicator_of_mem (K := K) hy 1).symm.trans
      ((hval f).trans (compactOpenIndicator_of_notMem (K := K) hxU 1)))
  apply hx
  have himage : (· * x) '' (ρ.stabilizer d : Set G) = {x} := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact Set.mem_singleton_iff.mpr (he g hg)
    · intro hy
      exact ⟨1, (ρ.stabilizer d).one_mem, (one_mul x).trans (Set.mem_singleton_iff.mp hy).symm⟩
  exact himage ▸ isOpenMap_mul_right x _ ho

end TauCeti.HaarMeasureWithValues
