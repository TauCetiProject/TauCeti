/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Data.Multiset.Rel
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Constant number of roots in a closed set along a connected family

Let `F x` be polynomials of degree `n` over a proper algebraically closed normed field, with
coefficients continuous on a preconnected set `S` of parameters. Suppose that for every `x ∈ S`
each root of `F x` lies in one of two disjoint closed sets `U` and `V`. Then the number of roots
of `F x` in `U`, counted with multiplicity, does not depend on `x ∈ S`.

The proof is the continuity of roots with multiplicity
(`Polynomial.eventually_rel_roots_norm_sub_lt`): near a parameter `x`, the roots of `F y` are
matched one-to-one with those of `F x`, with matched roots close. The roots of `F x` are finitely
many, so a small radius keeps the points of `U ∪ V` near a root of `F x` in the set of that root.
Thus the count is locally constant on `S`, hence constant, as `S` is preconnected.

## Main statements

* `Polynomial.countP_roots_eq_of_isPreconnected`: along a preconnected family of polynomials of
  degree `n` whose roots stay in the union of two disjoint closed sets `U` and `V`, the number of
  roots in `U`, counted with multiplicity, is constant.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  Theorem 3.12 (p. 78), the continuity argument for Gershgorin's count.
-/

public section

open Filter Metric Topology

namespace Polynomial

variable {K : Type*} [NormedField K] [IsAlgClosed K] [ProperSpace K]

/-- **The number of roots in a closed set is constant along a connected family.** Let `F x` be
polynomials of degree `n`, with coefficients continuous at the points of a preconnected set `S`.
If for every `x ∈ S` each root of `F x` lies in one of two disjoint closed sets `U` and `V`, then
`F x₀` and `F x₁` have the same number of roots in `U`, counted with multiplicity, for all
`x₀ x₁ ∈ S`. -/
theorem countP_roots_eq_of_isPreconnected {B : Type*} [TopologicalSpace B]
    {F : B → K[X]} {S : Set B} (hS : IsPreconnected S) {n : ℕ}
    (hF : ∀ x ∈ S, ∀ i ≤ n, ContinuousAt (fun y => (F y).coeff i) x)
    (hdeg : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, (F y).degree = n) {U V : Set K} (hU : IsClosed U)
    (hV : IsClosed V) (hUV : Disjoint U V) (hroots : ∀ x ∈ S, ∀ z ∈ (F x).roots, z ∈ U ∪ V)
    [DecidablePred (· ∈ U)] {x₀ x₁ : B} (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) :
    (F x₀).roots.countP (· ∈ U) = (F x₁).roots.countP (· ∈ U) := by
  classical
  refine hS.constant (f := fun x => (F x).roots.countP (· ∈ U)) (fun x hx => ?_) hx₀ hx₁
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
  -- a radius `r` such that the `r`-disc about a root of `F x` in `U` (in `V`) misses `V` (`U`)
  obtain ⟨r, hr, hball, -⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := (F x).roots.toFinset) (U := fun w => if w ∈ U then Vᶜ else Uᶜ) fun w _ => by
      split_ifs with hwU
      · exact hV.isOpen_compl.mem_nhds (Set.disjoint_left.1 hUV hwU)
      · exact hU.isOpen_compl.mem_nhds hwU
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_rel_roots_norm_sub_lt (hF x hx) (hdeg x hx) hr), self_mem_nhdsWithin]
    with y hy hyS
  refine (hy.countP_eq_countP fun z hz w hw hzw => ?_).symm
  have hwz : w ∈ closedBall z r := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hzw.le
  have hw' := hball z (Multiset.mem_toFinset.2 hz) hwz
  by_cases hzU : z ∈ U
  · rw [ite_eq_left hzU] at hw'
    exact iff_of_true hzU ((hroots y hyS w hw).resolve_right hw')
  · rw [ite_eq_right hzU] at hw'
    exact iff_of_false hzU hw'

end Polynomial
