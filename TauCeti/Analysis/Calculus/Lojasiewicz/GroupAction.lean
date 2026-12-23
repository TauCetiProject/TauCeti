/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Algebra.Order.Group.Indicator
import TauCeti.Topology.Compactness.Compact

/-!
# Łojasiewicz inequalities for invariant functions

Let a compact monoid `G`, such as a compact group, act continuously on a space `M`, and let
`f : M → ℝ` be invariant under `G`. Let `N : M → ℝ` be not increased by the action, such as the
length of the gradient of `f` for a metric preserved by `G`, and let `S` be a closed set meeting
every orbit. If `f` satisfies the Łojasiewicz inequality

`c |f y - f y₀| ^ θ ≤ N y`

near every point `y₀` of `S`, for the points `y` of `S` only, then it satisfies an inequality of
the same form, with the same exponent, near every point of `M`
(`TauCeti.exists_mul_abs_sub_rpow_le_of_forall_exists_smul_mem`).

This reduces Łojasiewicz's inequality for the norm square of the moment map of a compact Lie group
to the case of its maximal torus, where `S` is the set of points at which the moment map,
identified with an element of the Lie algebra, lies in the Lie algebra of the torus.

## The argument

Near `x₀`, a point `x` is moved into `S` by some `g ∈ G`, and `g • x` is close to `g • x₀`, where
the inequality at `g • x₀` applies, when `g` is close to an element `g₀` with `g₀ • x₀ ∈ S`.
Compactness of `G` makes the constants of the finitely many points `g₀` needed uniform. Away from
the elements `g₀` with `g₀ • x₀ ∈ S`, closedness of `S` keeps `g • x` out of `S`, so no constraint
arises there.

## Main results

* `TauCeti.exists_mul_abs_sub_rpow_le_of_forall_exists_smul_mem`: a Łojasiewicz inequality for an
  invariant function on a closed set meeting every orbit holds near every point.

## References

* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical
  Notes 31, Princeton University Press, 1984, Section 3 (reduction of the norm square of a moment
  map to a maximal torus).
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **Łojasiewicz's inequality for an invariant function, from a closed set meeting every orbit.**
Let a compact monoid `G`, such as a compact group, act continuously on `M`, let `f : M → ℝ` be
`G`-invariant, and let `N : M → ℝ` satisfy `N (g • x) ≤ N x`. Let `S` be a closed set meeting
every orbit. If near every `y₀ ∈ S` there is `c > 0` with `c |f y - f y₀| ^ θ ≤ N y` for the
points `y ∈ S` near `y₀`, then near every `x₀ ∈ M` there is `c > 0` with
`c |f x - f x₀| ^ θ ≤ N x` for all `x` near `x₀`. -/
theorem exists_mul_abs_sub_rpow_le_of_forall_exists_smul_mem {G M : Type*} [Monoid G]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]
    {S : Set M} (hS : IsClosed S) (hSG : ∀ x, ∃ g : G, g • x ∈ S) {f N : M → ℝ}
    (hf : ∀ (g : G) x, f (g • x) = f x) (hN : ∀ (g : G) x, N (g • x) ≤ N x) {θ : ℝ}
    (hloc : ∀ y₀ ∈ S, ∃ c > 0, ∀ᶠ y in 𝓝 y₀, y ∈ S → c * |f y - f y₀| ^ θ ≤ N y) (x₀ : M) :
    ∃ c > 0, ∀ᶠ x in 𝓝 x₀, c * |f x - f x₀| ^ θ ≤ N x := by
  -- On `G × M`, put `u (g, x) = |f x - f x₀| ^ θ` where `g • x ∈ S`, and `0` elsewhere.
  set A : Set (G × M) := (fun p ↦ p.1 • p.2) ⁻¹' S
  set u : G × M → ℝ := A.indicator fun p ↦ |f p.2 - f x₀| ^ θ
  have hA : IsClosed A := hS.preimage continuous_smul
  -- `N` is nonnegative: at a point `y` of `S`, the inequality at `y` itself bounds `N y` below by
  -- `0`, and every orbit meets `S`.
  have hN0 (x : M) : 0 ≤ N x := by
    obtain ⟨g, hg⟩ := hSG x
    obtain ⟨c, hc, hev⟩ := hloc _ hg
    exact ((by positivity : (0 : ℝ) ≤ c * |f (g • x) - f (g • x)| ^ θ).trans
      (hev.self_of_nhds hg)).trans (hN g x)
  -- The local bound at a point `p = (g₀, x₀)` of `G × {x₀}`.
  have hlocp (p : G × M) (hp : p ∈ (univ : Set G) ×ˢ {x₀}) :
      ∃ c > 0, ∀ᶠ q in 𝓝 p, c * u q ≤ N q.2 := by
    obtain ⟨g₀, x⟩ := p
    obtain rfl : x = x₀ := hp.2
    by_cases h₀ : g₀ • x ∈ S
    · -- Near `p`, the points `(g, y)` with `g • y ∈ S` satisfy the inequality at `g₀ • x₀`.
      obtain ⟨c, hc, hloc⟩ := hloc _ h₀
      refine ⟨c, hc, ?_⟩
      filter_upwards [(continuous_smul.tendsto (g₀, x)).eventually hloc] with q hq
      by_cases hqA : q ∈ A
      · simp only [u, indicator_of_mem hqA]
        have := hq hqA
        rw [hf, hf] at this
        exact this.trans (hN _ _)
      · simp only [u, indicator_of_notMem hqA, mul_zero]
        exact hN0 _
    · -- Near `p`, no point `(g, y)` has `g • y ∈ S`, as `S` is closed.
      refine ⟨1, one_pos, ?_⟩
      filter_upwards [hA.isOpen_compl.mem_nhds (show (g₀, x) ∉ A from h₀)] with q hq
      simp only [u, indicator_of_notMem hq, mul_zero]
      exact hN0 _
  -- Compactness of `G × {x₀}` makes the bound uniform, and every `x` is moved into `S`.
  obtain ⟨c, hc, hcu⟩ :=
    (isCompact_univ.prod isCompact_singleton).exists_pos_eventually_nhdsSet_mul_le
      (.of_forall fun p ↦ indicator_nonneg (fun _ _ ↦ by positivity) p) hlocp
  refine ⟨c, hc, ?_⟩
  rw [isCompact_univ.nhdsSet_prod_eq isCompact_singleton, nhdsSet_univ, nhdsSet_singleton,
    top_prod, eventually_comap] at hcu
  filter_upwards [hcu] with x hx
  obtain ⟨g, hg⟩ := hSG x
  simpa [u, indicator_of_mem (show (g, x) ∈ A from hg)] using hx (g, x) rfl

end TauCeti
