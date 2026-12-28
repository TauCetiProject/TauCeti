/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.CapDuality
public import TauCeti.AlgebraicTopology.Singular.BettiNumber

/-!
# Betti numbers and Euler characteristic of a closed four-manifold

Let `M` be a connected Hausdorff four-manifold with a fundamental class `μ` over a field `k`.
Then `M` is compact (`IsFundamentalClass.compactSpace`), and capping with `μ` followed by field
universal coefficients gives `b₀ = b₄ = 1` and `b₃ = b₁`. If `M` also has finite CW type, its
Euler characteristic is therefore `χ(M) = 2 - 2 * b₁ + b₂`, an identity in the integers.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapters 20–21, pp. 152, 165.
* A. Hatcher, *Algebraic Topology*, Theorem 2.44.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory MonoidalCategory Module

universe u

namespace TauCeti

variable {M E : Type u} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E M] {k : Type u} [Field k]
  {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of k k) 4 : ModuleCat k)}

/-- **The complementary Betti numbers of a closed connected four-manifold.**
For a fundamental class `μ` over a field `k` on a connected Hausdorff four-manifold, the cap
product with `μ` followed by field universal coefficients gives `b₀ = b₄ = 1` and `b₃ = b₁`
for the singular Betti numbers over `k`. Compactness is derived from `μ`. -/
theorem IsFundamentalClass.bettiNumbers_four (hμ : IsFundamentalClass μ)
    (hE : finrank ℝ E = 4) :
    bettiNumber k M 0 = 1 ∧ bettiNumber k M 4 = 1 ∧
      bettiNumber k M 3 = bettiNumber k M 1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have : CompactSpace M := hμ.compactSpace hE
  have := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have h₀ := finrank_singularHomology₀_eq_one (k := k) (TopCat.of M)
  have h₄ := (TopCat.of M).finrank_singularHomology_eq_of_bijective_singularCapLinearMap
    k (p := 0) (q := 4) rfl μ (hμ.bijective_singularCapLinearMap hE rfl)
  have h₃ := (TopCat.of M).finrank_singularHomology_eq_of_bijective_singularCapLinearMap
    k (p := 1) (q := 3) rfl μ (hμ.bijective_singularCapLinearMap hE rfl)
  have hunit : 𝟙_ (ModuleCat k) = ModuleCat.of k k := rfl
  rw [hunit] at h₄ h₃
  refine ⟨?_, ?_, ?_⟩
  · simpa only [bettiNumber_def] using h₀
  · simpa only [bettiNumber_def] using h₄.trans h₀
  · simpa only [bettiNumber_def] using h₃

/-- **Euler characteristic of a closed connected four-manifold.** For a fundamental class `μ`
over a field `k` on a connected Hausdorff four-manifold of finite CW type,
`χ(M) = 2 - 2 * b₁ + b₂`. The equality is in the integers; the Betti numbers are singular
dimensions over `k`. -/
theorem IsFundamentalClass.eulerChar_eq_two_sub_two_mul_bettiNumber_one_add_bettiNumber_two
    [FiniteCWType M] (hμ : IsFundamentalClass μ) (hE : finrank ℝ E = 4) :
    eulerChar M = 2 - 2 * (bettiNumber k M 1 : ℤ) + bettiNumber k M 2 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨h₀, h₄, h₃⟩ := hμ.bettiNumbers_four hE
  rw [eulerChar_eq_sum_range_finrank_singularHomology (E := E) M k, hE]
  simp only [← bettiNumber_def, Finset.sum_range_succ]
  simp [h₀, h₄, h₃]
  ring

end TauCeti
