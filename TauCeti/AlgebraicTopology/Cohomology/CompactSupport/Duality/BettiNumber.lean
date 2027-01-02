/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.CapDuality
public import TauCeti.AlgebraicTopology.Singular.BettiNumber

/-!
# Complementary Betti numbers of a manifold with a fundamental class

Let `M` be a Hausdorff manifold without boundary, charted on a real normed space of dimension `n`,
with a fundamental class `μ ∈ Hₙ(M; k)` over a field `k`. Then `M` is compact, capping with `μ` is
a bijection `Hᵖ(M; k) → H_q(M; k)` for `p + q = n`, and field universal coefficients identify
`Hᵖ(M; k)` with the dual of `Hₚ(M; k)`. Hence `b_q(M; k) = b_p(M; k)`
(`TauCeti.IsFundamentalClass.bettiNumber_eq_of_add_eq`); no connectedness is assumed. If `M` is
connected, then `b₀(M; k) = 1`, so the top Betti number is `bₙ(M; k) = 1`
(`TauCeti.IsFundamentalClass.bettiNumber_eq_one`).

## References

* A. Hatcher, *Algebraic Topology*, Theorem 3.2 and Theorem 3.30.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory MonoidalCategory Module

universe u

namespace TauCeti

variable {M E : Type u} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {k : Type u} [Field k] {n : ℕ}

/-- **Complementary Betti numbers agree on a manifold with a fundamental class.** For a fundamental
class `μ ∈ Hₙ(M; k)` over a field `k` on a Hausdorff `n`-manifold `M`, the singular Betti numbers
over `k` satisfy `b_q = b_p` whenever `p + q = n`. Compactness is derived from `μ`, and `M` need
not be connected. -/
theorem IsFundamentalClass.bettiNumber_eq_of_add_eq
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of k k) n : ModuleCat k)}
    (hμ : IsFundamentalClass μ) (hE : finrank ℝ E = n) {p q : ℕ} (h : p + q = n) :
    bettiNumber k M q = bettiNumber k M p := by
  have : CompactSpace M := hμ.compactSpace hE
  have hq := (TopCat.of M).finrank_singularHomology_eq_of_bijective_singularCapLinearMap
    k h _ (hμ.bijective_singularCapLinearMap hE h)
  have hunit : 𝟙_ (ModuleCat k) = ModuleCat.of k k := rfl
  rw [hunit] at hq
  simpa only [bettiNumber_def] using hq

/-- **The top Betti number of a connected manifold with a fundamental class is one.** For a
fundamental class `μ ∈ Hₙ(M; k)` over a field `k` on a connected Hausdorff `n`-manifold `M`, the
singular Betti number `bₙ(M; k)` is `1`, by duality with `b₀(M; k) = 1`. -/
theorem IsFundamentalClass.bettiNumber_eq_one [ConnectedSpace M]
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of k k) n : ModuleCat k)}
    (hμ : IsFundamentalClass μ) (hE : finrank ℝ E = n) : bettiNumber k M n = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  rw [hμ.bettiNumber_eq_of_add_eq hE (zero_add n), bettiNumber_def]
  exact finrank_singularHomology₀_eq_one (k := k) (TopCat.of M)

end TauCeti
