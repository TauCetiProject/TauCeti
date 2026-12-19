/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothApprox.Relative
public import TauCeti.Geometry.Manifold.Transversality.RelativeTranslate
import TauCeti.Geometry.Manifold.PartitionOfUnity.ZeroSet

/-!
# Transverse smooth approximation on manifolds with corners

Let `D` be a Hausdorff σ-compact smooth manifold over a finite-dimensional real model with
corners `I`, let `j : N → V` be a `C^n` map from a boundaryless Lindelöf manifold into a
finite-dimensional real normed space, and let `f : D → V` be continuous. Suppose that on a closed
set `A ⊆ D` containing the boundary `I.boundary D`, `f` agrees with a map `e` which is smooth and
transverse to `j` on a neighbourhood of `A`. Then `f` is approximated, to within any continuous
positive precision, by a smooth map `g` which is transverse to `j` at every point of `D` and has
the same germ as `e` along `A`
(`Continuous.exists_contMDiff_approx_and_eventuallyEq_and_isTransverseAt`). The smoothness `n`
of `j` must reach the Morse–Sard threshold `dim E + dim F - dim V + 1`. Taking for `A` the
boundary itself, a continuous map `f` which agrees on the boundary with a map `e` that is smooth
and transverse to `j` on a neighbourhood of the boundary is approximated by smooth maps
transverse to `j` that have the same germ as `e` along the boundary; this applies to compact
sources with boundary or corners, such as the interval, the square or the closed disc.

The perturbation is made on the interior of `D`, which is a boundaryless manifold, and the map is
left equal to `e` near `A`; this is why `A` is asked to contain the boundary. Parametric
transversality perturbs a map by `β • p` for a cutoff `β ≥ 0`, and keeps transversality where `β`
vanishes because a zero of `β` is a critical point of `β`. At a boundary point a minimum need not
be a critical point: on `[0, ∞)` the cutoff `β x = x` vanishes at `0` with derivative `1`.

## Implementation notes

Relative smooth approximation (`Continuous.exists_contMDiff_approx_and_eventuallyEq`) gives a
smooth `g₀` within `ε / 2` of `f`, equal to `e` on an open neighbourhood `W` of `A` inside the set
where `e` is transverse to `j`. Choose a closed neighbourhood `C ⊆ W` of `A` and a smooth cutoff
`β ≥ 0`, smaller than `ε / 2`, vanishing exactly on `C`
(`IsClosed.exists_contMDiff_nonneg_lt_and_eq_zero_iff`). The map `g₀` is transverse to `j` at
the zeros of `β`, which lie in `W`. Parametric transversality relative to the zero set of `β`,
applied on the interior `I.interior D`, a second-countable boundaryless manifold modelled on `E`
(`TauCeti.exists_forall_mem_interior_isTransverseAt_relativeTranslate`), gives `p` with
`‖p‖ < 1` for which `g = g₀ + β • p` is transverse to `j` at every interior point. On the
interior of `C`, which contains the boundary, `g = g₀ = e` is transverse to `j` as well.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorems 6.21 (Whitney approximation relative to a closed set) and 6.36
  (transversality homotopy).
-/

public section

open Set Function Filter Module Metric TauCeti
open scoped Manifold ContDiff Topology

variable {E F H G D N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D] [SigmaCompactSpace D] [T2Space D]
  [TopologicalSpace N] [ChartedSpace G N] [LindelofSpace N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Transverse smooth approximation relative to a closed set containing the boundary.** Let
`f : D → V` be continuous, `A ⊆ D` a closed set containing the boundary of `D`, and `e` a map
which is smooth on a neighbourhood `O` of `A`, transverse to the `C^n` map `j : N → V` at every
point of some neighbourhood of `A`, and agrees with `f` on `A`, with `n` at least
`dim E + dim F - dim V + 1`. Then for every continuous
positive precision `ε` there is a smooth `g : D → V` with `dist (g x) (f x) < ε x` for all `x`,
equal to `e` on a neighbourhood of `A`, and transverse to `j` at every point of `D`. -/
theorem Continuous.exists_contMDiff_approx_and_eventuallyEq_and_isTransverseAt
    {f e : D → V} {j : N → V} {ε : D → ℝ} {A O : Set D} {n : ℕ∞ω} [IsManifold J n N]
    (hf : Continuous f) (hε : Continuous ε) (hε_pos : ∀ x, 0 < ε x) (hA : IsClosed A)
    (hAb : I.boundary D ⊆ A) (hO : O ∈ 𝓝ˢ A) (he : CMDiff[O] ∞ e) (hfe : EqOn f e A)
    (het : ∀ᶠ x in 𝓝ˢ A, IsTransverseAt I J e j x) (hj : ContMDiff J 𝓘(ℝ, V) n j)
    (hn : ((finrank ℝ E + finrank ℝ F - finrank ℝ V + 1 : ℕ) : ℕ∞ω) ≤ n) :
    ∃ g : C^∞⟮I, D; 𝓘(ℝ, V), V⟯, (∀ x, dist (g x) (f x) < ε x) ∧ (g : D → V) =ᶠ[𝓝ˢ A] e ∧
      ∀ x, IsTransverseAt I J g j x := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := D)
  -- A smooth approximation `g₀` within `ε / 2` of `f`, equal to `e` on an open `W ⊇ A` on which
  -- `e` is transverse to `j`.
  obtain ⟨g₀, hg₀f, hg₀e⟩ := hf.exists_contMDiff_approx_and_eventuallyEq I (⊤ : ℕ∞)
    (hε.div_const 2) (fun x ↦ half_pos (hε_pos x)) hA hO he hfe
  obtain ⟨W, hWo, hAW, hW⟩ := mem_nhdsSet_iff_exists.1 (hg₀e.and het)
  -- A closed neighbourhood `C = closure u` of `A` inside `W`, and a cutoff vanishing exactly on it.
  obtain ⟨u, huo, hAu, huW⟩ := normal_exists_closure_subset hA hWo hAW
  obtain ⟨β, hβ, hβ_nonneg, hβ_lt, hβ_zero⟩ :=
    isClosed_closure.exists_contMDiff_nonneg_lt_and_eq_zero_iff I (⊤ : ℕ∞) (hε.div_const 2)
      fun x ↦ half_pos (hε_pos x)
  -- On the interior of `D`, `g₀` is transverse to `j` wherever `β` vanishes.
  have : SecondCountableTopology D := by
    have := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H D
  have : IsManifold I (min n ∞) D := .of_le (min_le_right _ _)
  have : IsManifold J (min n ∞) N := .of_le (min_le_left _ _)
  obtain ⟨p, hp, hpt⟩ := exists_forall_mem_interior_isTransverseAt_relativeTranslate
    (g₀.contMDiff.of_le (min_le_right _ _)) (hβ.of_le (min_le_right _ _))
    (hj.of_le (min_le_left _ _)) hβ_nonneg
    (fun x _ hx ↦ (eventuallyEq_of_mem (hWo.mem_nhds (huW ((hβ_zero x).1 hx)))
      fun y hy ↦ (hW hy).1).isTransverseAt_iff.2 (hW (huW ((hβ_zero x).1 hx))).2)
    (le_min hn (by simp)) zero_lt_one
  -- The perturbation `g = g₀ + β • p` agrees with `e` on the open neighbourhood `u` of `A`.
  have hg : CMDiff ∞ (relativeTranslate g₀ β p) := by
    rw [relativeTranslate_def]
    exact g₀.contMDiff.add (hβ.smul contMDiff_const)
  have hge : EqOn (relativeTranslate g₀ β p) e u := fun x hx ↦ by
    rw [relativeTranslate_apply_of_eq_zero p ((hβ_zero x).2 (subset_closure hx))]
    exact (hW (huW (subset_closure hx))).1
  have hdist (x : D) : dist (relativeTranslate g₀ β p x) (f x) < ε x := by
    have hpx : ‖β x • p‖ ≤ β x := by
      rw [norm_smul, Real.norm_of_nonneg (hβ_nonneg x)]
      exact mul_le_of_le_one_right (hβ_nonneg x) hp.le
    calc dist (relativeTranslate g₀ β p x) (f x)
        ≤ dist (relativeTranslate g₀ β p x) (g₀ x) + dist (g₀ x) (f x) := dist_triangle _ _ _
      _ < ε x / 2 + ε x / 2 := by
        rw [relativeTranslate_apply, dist_self_add_left]
        exact add_lt_add_of_le_of_lt (hpx.trans (hβ_lt x).le) (hg₀f x)
      _ = ε x := add_halves _
  -- Interior points are handled on the interior, boundary points by `g = e` near `A`.
  have htr (x : D) : IsTransverseAt I J (relativeTranslate g₀ β p) j x := by
    by_cases hx : x ∈ I.interior D
    · exact hpt x hx
    · have hxu : x ∈ u := hAu (hAb (by rwa [← I.compl_interior]))
      exact (eventuallyEq_of_mem (huo.mem_nhds hxu) hge).isTransverseAt_iff.2
        (hW (huW (subset_closure hxu))).2
  exact ⟨⟨_, hg⟩, hdist, eventuallyEq_of_mem (huo.mem_nhdsSet.2 hAu) hge, htr⟩
