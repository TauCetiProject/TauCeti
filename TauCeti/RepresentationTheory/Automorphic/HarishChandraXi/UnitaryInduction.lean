/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.HarishChandraXi.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Induced.TrivialNormalized
import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Harish-Chandra's `Ξ` function as a matrix coefficient

Let `G` be a unimodular Hausdorff second countable locally compact group with `G = P K`, where `P`
is a locally compact subgroup and `K` a compact subgroup. This file proves that Harish-Chandra's
function `Ξ` (`Subgroup.harishChandraXi`) is the matrix coefficient of the unitary normalized
induction `π` of the trivial character from `P` to `G` (`Subgroup.trivialNormalizedInduction`) at
its `K`-fixed unit vector `e_K` (`Subgroup.trivialNormalizedInductionSphericalVector`).

## Main results

* `Subgroup.inner_trivialNormalizedInductionSphericalVector`: `⟪e_K, π(g) e_K⟫_ℂ = Ξ(g)`.

## References

* [BP15] R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the archimedean case*, arXiv:1506.01452v3, §1.5, pp. 29–30, where `Ξ` is defined as this
  matrix coefficient.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped InnerProductSpace NNReal Pointwise

namespace Subgroup

/-- **Harish-Chandra's `Ξ` function is a matrix coefficient** ([BP15], §1.5, pp. 29–30):
`⟪e_K, π(g) e_K⟫_ℂ = Ξ(g)` for all `g ∈ G`. -/
theorem inner_trivialNormalizedInductionSphericalVector {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (hG : (modularCharacter : G →* ℝ≥0) = 1) (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    ⟪P.trivialNormalizedInductionSphericalVector K,
      P.trivialNormalizedInduction K hG hPK g (P.trivialNormalizedInductionSphericalVector K)⟫_ℂ =
      P.harishChandraXi K g := by
  have hone (m : P.subgroupOf K) (k : ↥K) : (1 : C(↥K, ℂ)) ((m : ↥K) * k) = (1 : C(↥K, ℂ)) k := by
    rw [one_apply, one_apply]
  have he : P.trivialNormalizedInductionSphericalVector K =
      ⟨ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ 1,
        P.toLp_mem_trivialNormalizedInductionSpace K 1 hone⟩ :=
    Subtype.ext (P.coe_trivialNormalizedInductionSphericalVector K)
  rw [Submodule.coe_inner, L2.inner_def, harishChandraXi_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [P.coeFn_trivialNormalizedInduction_apply_toLp K hG hPK g 1 hone,
    ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb ↥K) (𝕜 := ℂ) (1 : C(↥K, ℂ))] with k hπ h1
  obtain ⟨p, l, h⟩ := exists_mul_eq_of_mul_eq_univ hPK ((k : G) * g)
  rw [he, hπ p l h.symm, h1, ← h, P.harishChandraRho_mul K p l.property]
  simp

end Subgroup
