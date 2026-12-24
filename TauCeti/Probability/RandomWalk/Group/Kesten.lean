/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.DiscreteFoelner
public import TauCeti.Probability.RandomWalk.Group.Cheeger

/-!
# Kesten's amenability criterion

Let `μ` be a symmetric step measure on a group `G` (nonnegative, of total mass `1`, with
`μ g⁻¹ = μ g`) whose support generates `G`. Kesten's criterion says that the return probabilities
`p_n = μ^{*n}(1)` of the walk decay subexponentially, that is, the spectral radius
`ρ(μ) = limsup p_n^(1/n)` is `1`, exactly when `G` is amenable as a discrete group.

The proof chains three equivalences: `ρ(μ) = 1` exactly when the expansion constant `Φ(μ)`
vanishes, by the discrete Cheeger inequalities `1 - √(1 - Φ(μ)²) ≤ 1 - ρ(μ) ≤ Φ(μ)`; `Φ(μ) = 0`
exactly when `G` has Følner sets, since the support of `μ` generates `G`; and a discrete group has
Følner sets exactly when it is amenable. The statements are given for nonnegative symmetric `μ`
of any total mass `m`, with `ρ(μ) = m` in place of `ρ(μ) = 1`.

In particular, whether `ρ(μ)` is the total mass does not depend on the generating symmetric `μ`:
it is a property of the group alone.

## Main results

* `TauCeti.walkSpectralRadius_eq_iff_hasFoelnerSets`: for nonnegative symmetric `μ` with sum `m`
  whose support generates `G`, `ρ(μ) = m` exactly when `G` has Følner sets.
* `TauCeti.walkSpectralRadius_eq_iff_amenable`: the same with amenability of the discrete group
  `G` in place of Følner sets.
* `TauCeti.walkSpectralRadius_eq_one_iff_amenable`: **Kesten's criterion**: for a symmetric step
  measure whose support generates the discrete group `G`, `ρ(μ) = 1` exactly when `G` is amenable.
* `TauCeti.walkSpectralRadius_eq_iff_walkSpectralRadius_eq`: two generating nonnegative symmetric
  step functions attain their total mass as spectral radius together.

## References

* H. Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336–354.
* H. Kesten, *Full Banach mean values on countable groups*, Math. Scand. 7 (1959), 146–156.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 6.7, p. 186, and Notes §6.10, p. 224.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] {μ : G → ℝ}

/-- For nonnegative symmetric `μ` with sum `m` whose support generates the group `G`, the spectral
radius of the walk is its total mass, `ρ(μ) = m`, exactly when `G` has Følner sets. -/
theorem walkSpectralRadius_eq_iff_hasFoelnerSets (h0 : ∀ g, 0 ≤ μ g) {m : ℝ} (hμ : HasSum μ m)
    (hs : ∀ g, μ g⁻¹ = μ g) (hgen : Subgroup.closure (Function.support μ) = ⊤) :
    walkSpectralRadius μ = m ↔ HasFoelnerSets G :=
  (walkSpectralRadius_eq_iff_expansionConst_eq_zero h0 hμ hs).trans
    (expansionConst_eq_zero_iff_hasFoelnerSets μ h0 hμ.summable hgen)

/-- For nonnegative symmetric `μ` with sum `m` whose support generates the discrete group `G`, the
spectral radius of the walk is its total mass, `ρ(μ) = m`, exactly when `G` is amenable. -/
theorem walkSpectralRadius_eq_iff_amenable [TopologicalSpace G] [DiscreteTopology G]
    (h0 : ∀ g, 0 ≤ μ g) {m : ℝ} (hμ : HasSum μ m) (hs : ∀ g, μ g⁻¹ = μ g)
    (hgen : Subgroup.closure (Function.support μ) = ⊤) :
    walkSpectralRadius μ = m ↔ Amenable G :=
  (walkSpectralRadius_eq_iff_hasFoelnerSets h0 hμ hs hgen).trans amenable_iff_hasFoelnerSets.symm

/-- **Kesten's criterion** (Kesten 1959; Lyons–Peres, Notes §6.10). For a symmetric step measure
`μ` whose support generates the discrete group `G`, the spectral radius of the walk is `1`, that
is, the return probabilities decay subexponentially, exactly when `G` is amenable. -/
theorem walkSpectralRadius_eq_one_iff_amenable [TopologicalSpace G] [DiscreteTopology G]
    (μ : G → ℝ) (hμ : IsSymmetricStep μ) (hgen : Subgroup.closure (Function.support μ) = ⊤) :
    walkSpectralRadius μ = 1 ↔ Amenable G :=
  walkSpectralRadius_eq_iff_amenable hμ.nonneg hμ.hasSum hμ.apply_inv hgen

/-- Whether the spectral radius of a walk is its total mass does not depend on the step function:
for nonnegative symmetric `μ` and `ν` with sums `m` and `n` whose supports generate the group `G`,
`ρ(μ) = m` exactly when `ρ(ν) = n`. -/
theorem walkSpectralRadius_eq_iff_walkSpectralRadius_eq {ν : G → ℝ} (hμ0 : ∀ g, 0 ≤ μ g)
    {m : ℝ} (hμ : HasSum μ m) (hμs : ∀ g, μ g⁻¹ = μ g)
    (hμgen : Subgroup.closure (Function.support μ) = ⊤) (hν0 : ∀ g, 0 ≤ ν g) {n : ℝ}
    (hν : HasSum ν n) (hνs : ∀ g, ν g⁻¹ = ν g)
    (hνgen : Subgroup.closure (Function.support ν) = ⊤) :
    walkSpectralRadius μ = m ↔ walkSpectralRadius ν = n :=
  (walkSpectralRadius_eq_iff_hasFoelnerSets hμ0 hμ hμs hμgen).trans
    (walkSpectralRadius_eq_iff_hasFoelnerSets hν0 hν hνs hνgen).symm

end TauCeti
