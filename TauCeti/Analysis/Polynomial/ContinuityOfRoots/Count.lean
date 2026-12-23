/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Data.Multiset.Rel
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Constant number of roots in a set along a connected family

Let `F x` be polynomials of degree `n` over a proper algebraically closed normed field, with
coefficients continuous on a preconnected set `S` of parameters. Let `U` and `V` be sets with
disjoint open neighbourhoods (`SeparatedNhds U V`), such as two disjoint closed sets or two
disjoint open sets. Suppose that for every `x ∈ S` each root of `F x` lies in `U` or in `V`.
Then the number of roots of `F x` in `U`, counted with multiplicity, does not depend on `x ∈ S`.

The proof is the continuity of roots with multiplicity
(`Polynomial.eventually_rel_roots_norm_sub_lt`): near a parameter `x`, the roots of `F y` are
matched one-to-one with those of `F x`, with matched roots close. The roots of `F x` are finitely
many, so a small radius keeps the points of `U ∪ V` near a root of `F x` in the set of that root:
the disc about a root in `U` (in `V`) stays in the open neighbourhood of `U` (of `V`).
Thus the count is locally constant on `S`, hence constant, as `S` is preconnected.

For real polynomials that split over `ℝ` the same holds with sets of reals: the complex roots are
then the real roots, and the preimages of `U` and `V` under the real part have disjoint open
neighbourhoods. This counts the real roots of a real-rooted family on either side of a point that
is a root of no member.

## Main statements

* `Polynomial.countP_roots_eq_of_isPreconnected`: along a preconnected family of polynomials of
  degree `n` whose roots stay in the union of two sets `U` and `V` with disjoint open
  neighbourhoods, the number of roots in `U`, counted with multiplicity, is constant.
* `Polynomial.countP_roots_eq_of_isPreconnected_of_splits`: the same for a family of real
  polynomials that split over `ℝ`, with `U` and `V` sets of reals.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  Theorem 3.12 (p. 78), the continuity argument for Gershgorin's count.
-/

public section

open Filter Metric Topology

namespace Polynomial

variable {K : Type*} [NormedField K] [IsAlgClosed K] [ProperSpace K]

/-- **The number of roots in a set is constant along a connected family.** Let `F x` be
polynomials of degree `n`, with coefficients continuous at the points of a preconnected set `S`.
Let `U` and `V` have disjoint open neighbourhoods, for instance disjoint closed sets or disjoint
open sets. If for every `x ∈ S` each root of `F x` lies in `U` or `V`, then
`F x₀` and `F x₁` have the same number of roots in `U`, counted with multiplicity, for all
`x₀ x₁ ∈ S`. -/
theorem countP_roots_eq_of_isPreconnected {B : Type*} [TopologicalSpace B]
    {F : B → K[X]} {S : Set B} (hS : IsPreconnected S) {n : ℕ}
    (hF : ∀ x ∈ S, ∀ i ≤ n, ContinuousAt (fun y => (F y).coeff i) x)
    (hdeg : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, (F y).degree = n) {U V : Set K} (hUV : SeparatedNhds U V)
    (hroots : ∀ x ∈ S, ∀ z ∈ (F x).roots, z ∈ U ∪ V)
    [DecidablePred (· ∈ U)] {x₀ x₁ : B} (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) :
    (F x₀).roots.countP (· ∈ U) = (F x₁).roots.countP (· ∈ U) := by
  classical
  refine hS.constant (f := fun x => (F x).roots.countP (· ∈ U)) (fun x hx => ?_) hx₀ hx₁
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
  obtain ⟨U', V', hU', hV', hUU', hVV', hUV'⟩ := hUV
  -- a radius `r` such that the `r`-disc about a root of `F x` in `U` (in `V`) stays in `U'` (`V'`)
  obtain ⟨r, hr, hball, -⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := (F x).roots.toFinset) (U := fun w => if w ∈ U then U' else V') fun w hw => by
      split_ifs with hwU
      · exact hU'.mem_nhds (hUU' hwU)
      · exact hV'.mem_nhds <| hVV' <|
          (hroots x hx w (Multiset.mem_toFinset.1 hw)).resolve_left hwU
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
    exact iff_of_true hzU <| ((hroots y hyS w hw).resolve_right fun hwV =>
      Set.disjoint_left.1 hUV' hw' (hVV' hwV))
  · rw [ite_eq_right hzU] at hw'
    exact iff_of_false hzU fun hwU => Set.disjoint_left.1 hUV' (hUU' hwU) hw'

/-- **The number of real roots in a set is constant along a connected real-rooted family.** Let
`F x` be real polynomials of degree `n`, with coefficients continuous at the points of a
preconnected set `S`, that split over `ℝ` for `x ∈ S`. Let `U` and `V` be sets of reals with
disjoint open neighbourhoods. If for every `x ∈ S` each root of `F x` lies in `U` or `V`, then
`F x₀` and `F x₁` have the same number of roots in `U`, counted with multiplicity, for all
`x₀ x₁ ∈ S`. -/
theorem countP_roots_eq_of_isPreconnected_of_splits {B : Type*} [TopologicalSpace B]
    {F : B → ℝ[X]} {S : Set B} (hS : IsPreconnected S) {n : ℕ}
    (hF : ∀ x ∈ S, ∀ i ≤ n, ContinuousAt (fun y => (F y).coeff i) x)
    (hdeg : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, (F y).degree = n) (hsplit : ∀ x ∈ S, (F x).Splits)
    {U V : Set ℝ} (hUV : SeparatedNhds U V) (hroots : ∀ x ∈ S, ∀ z ∈ (F x).roots, z ∈ U ∪ V)
    [DecidablePred (· ∈ U)] {x₀ x₁ : B} (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) :
    (F x₀).roots.countP (· ∈ U) = (F x₁).roots.countP (· ∈ U) := by
  classical
  -- the complex roots of `F x` are its real roots
  have hmap {x : B} (hx : x ∈ S) :
      ((F x).map Complex.ofRealHom).roots = (F x).roots.map Complex.ofRealHom :=
    (hsplit x hx).roots_map _
  have key := countP_roots_eq_of_isPreconnected (F := fun y => (F y).map Complex.ofRealHom)
    (n := n) (U := Complex.re ⁻¹' U) (V := Complex.re ⁻¹' V) hS
    (fun x hx i hi => by
      simp only [coeff_map, Complex.ofRealHom_eq_coe]
      exact Complex.continuous_ofReal.continuousAt.comp (f := fun y => (F y).coeff i)
        (hF x hx i hi))
    (fun x hx => (hdeg x hx).mono fun y hy => by rw [degree_map, hy])
    (hUV.preimage Complex.continuous_re)
    (fun x hx z hz => by
      rw [hmap hx, Multiset.mem_map] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      simpa using hroots x hx r hr) hx₀ hx₁
  rw [hmap hx₀, hmap hx₁, Multiset.countP_map, Multiset.countP_map] at key
  simpa only [← Multiset.countP_eq_card_filter, Set.mem_preimage, Complex.ofRealHom_eq_coe,
    Complex.ofReal_re] using key

end Polynomial
