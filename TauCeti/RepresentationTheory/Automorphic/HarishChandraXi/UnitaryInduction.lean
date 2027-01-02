/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.HarishChandraXi.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Induced.NormalizedCharacter

/-!
# Harish-Chandra's `Ξ` function as a matrix coefficient

Let `G` be a Hausdorff second countable locally compact group with `G = P K`, where `P` is a locally
compact subgroup and `K` a compact subgroup. This file expresses the matrix coefficient of the
unitary normalized induction `π` of the trivial character from `P` to `G`
(`Subgroup.normalizedInduction`) at its `K`-fixed unit vector `e_K`
(`Subgroup.normalizedInductionSphericalVector`) by Harish-Chandra's function `Ξ`
(`Subgroup.harishChandraXi`). It is `δ_G^{-1/2} Ξ`, where `δ_G` is the modular character of `G`, so
it is `Ξ` if `G` is unimodular.

## Main results

* `Subgroup.inner_normalizedInduction_one_sphericalVector`:
  `⟪e_K, π(g) e_K⟫_ℂ = δ_G(g)^{-1/2} Ξ(g)`.
* `Subgroup.inner_normalizedInduction_one_sphericalVector_of_modularCharacter_eq_one`:
  `⟪e_K, π(g) e_K⟫_ℂ = Ξ(g)` if `G` is unimodular.

## References

* [BP15] R. Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the archimedean case*, arXiv:1506.01452v3, §1.5, pp. 29–30, where `Ξ` is defined as this
  matrix coefficient.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped InnerProductSpace NNReal Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

/-- The matrix coefficient at `e_K` of the unitary normalized induction `π` of the trivial character
is `⟪e_K, π(g) e_K⟫_ℂ = δ_G(g)^{-1/2} Ξ(g)` for all `g ∈ G`. -/
theorem inner_normalizedInduction_one_sphericalVector
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    ⟪P.normalizedInductionSphericalVector K,
      P.normalizedInduction K 1 (fun _ _ ↦ rfl) hPK g
        (P.normalizedInductionSphericalVector K)⟫_ℂ =
      (√(modularCharacter g : ℝ) : ℂ)⁻¹ * P.harishChandraXi K g := by
  rw [harishChandraXi_def, ← integral_complex_ofReal]
  refine P.inner_normalizedInduction_sphericalVector K 1 (fun _ _ ↦ rfl) hPK
    (F := fun x ↦ (√(P.harishChandraRho K x) : ℂ)) (fun p k ↦ ?_) g
  rw [P.harishChandraRho_mul K p k.property]
  simp

/-- **Harish-Chandra's `Ξ` function is a matrix coefficient** ([BP15], §1.5, pp. 29–30): if `G` is
unimodular, then `⟪e_K, π(g) e_K⟫_ℂ = Ξ(g)` for all `g ∈ G`. -/
theorem inner_normalizedInduction_one_sphericalVector_of_modularCharacter_eq_one
    (hG : (modularCharacter : G →* ℝ≥0) = 1) (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    ⟪P.normalizedInductionSphericalVector K,
      P.normalizedInduction K 1 (fun _ _ ↦ rfl) hPK g
        (P.normalizedInductionSphericalVector K)⟫_ℂ =
      P.harishChandraXi K g := by
  simp [P.inner_normalizedInduction_one_sphericalVector K hPK g, hG]

end Subgroup
