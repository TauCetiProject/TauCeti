/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.AlgebraicTopology.FundamentalGroup.OfCurve
import TauCeti.Geometry.Manifold.SmoothApprox.Basic

/-!
# Smooth representatives of homotopy classes of paths

Every continuous path in a Hausdorff finite-dimensional manifold without boundary points is
homotopic, relative to its endpoints, to the restriction to `[0, 1]` of a smooth curve `ℝ → M`
(`Path.exists_contMDiff_homotopic_ofLine`). In particular every element of the fundamental group is
the class of a smooth loop (`TauCeti.FundamentalGroup.exists_contMDiff_ofCurve_eq`), so an invariant
of homotopy classes which is known on smooth loops, such as the holonomy representation of a flat
connection, is known everywhere.

The path is first slowed down so that it rests near its endpoints. It is then constant, hence
smooth, near `{0, 1}`, and the relative Whitney approximation theorem
(`ContinuousMap.exists_contMDiff_homotopicRel_of_isCompact_closure_range`) replaces it by a smooth
curve without changing the endpoints.

## Main results

* `Path.exists_contMDiff_homotopic_ofLine`: every path is homotopic to a smooth one.
* `TauCeti.FundamentalGroup.exists_contMDiff_ofCurve_eq`: every element of the fundamental group is
  the class of a smooth loop.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.26 (Whitney approximation, relative to a closed set).
-/

public section

open Set Filter
open scoped ContDiff Manifold Topology unitInterval

variable {F G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M] [BoundarylessManifold J M]

variable (J) in
/-- **Smooth representatives of homotopy classes of paths.** Every path in a Hausdorff
finite-dimensional manifold without boundary points is homotopic, relative to its endpoints, to
the restriction to `[0, 1]` of a `C^n` curve defined on `ℝ`, for every `n ≤ ∞`. -/
theorem Path.exists_contMDiff_homotopic_ofLine (n : ℕ∞) {x y : M} (p : Path x y) :
    ∃ (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J n γ) (h₀ : γ 0 = x) (h₁ : γ 1 = y),
      p.Homotopic (Path.ofLine hγ.continuous.continuousOn h₀ h₁) := by
  -- `f` runs through `p` during `[1/3, 2/3]` and rests outside.
  let f : C(ℝ, M) := ⟨fun t ↦ p.extend (3 * t - 1), p.continuous_extend.comp (by fun_prop)⟩
  have hf₀ (t : ℝ) (ht : t < 1 / 3) : f t = x := p.extend_of_le_zero (by linarith)
  have hf₁ (t : ℝ) (ht : 2 / 3 < t) : f t = y := p.extend_of_one_le (by linarith)
  have hr : IsCompact (closure (range f)) := by
    refine (isCompact_range p.continuous).closure_of_subset ?_
    rintro _ ⟨t, rfl⟩
    exact p.extend_range ▸ mem_range_self _
  have hU : Iio (1 / 3 : ℝ) ∪ Ioi (2 / 3) ∈ 𝓝ˢ ({0, 1} : Set ℝ) :=
    (isOpen_Iio.union isOpen_Ioi).mem_nhdsSet.2 <| by
      rintro t (rfl | rfl)
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num)
  have hfU : ContMDiffOn 𝓘(ℝ, ℝ) J n f (Iio (1 / 3 : ℝ) ∪ Ioi (2 / 3)) := by
    rintro t (ht | ht)
    · exact ((contMDiffAt_const (c := x)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Iio.mem_nhds ht) hf₀)).contMDiffWithinAt
    · exact ((contMDiffAt_const (c := y)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioi.mem_nhds ht) hf₁)).contMDiffWithinAt
  obtain ⟨g, hg, ⟨K⟩⟩ := f.exists_contMDiff_homotopicRel_of_isCompact_closure_range n hr
    (toFinite _).isClosed hU hfU
  have hf0 : f 0 = x := hf₀ 0 (by norm_num)
  have hf1 : f 1 = y := hf₁ 1 (by norm_num)
  have hg₀ : g 0 = x := (K.fst_eq_snd (by simp)).symm.trans hf0
  have hg₁ : g 1 = y := (K.fst_eq_snd (by simp)).symm.trans hf1
  refine ⟨g, hg, hg₀, hg₁, ?_⟩
  -- The restriction of `f` to `[0, 1]` is a reparametrization of `p`.
  have h₁ : p.Homotopic (Path.ofLine f.continuous.continuousOn hf0 hf1) := by
    refine ⟨(Path.Homotopy.reparam p (fun t ↦ projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1))
      (continuous_projIcc.comp (by fun_prop)) (projIcc_of_le_left _ (by norm_num))
      (projIcc_of_right_le _ (by norm_num))).cast rfl ?_⟩
    ext t
    rfl
  let i : C(I, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  refine h₁.trans ⟨⟨K.toHomotopy.compContinuousMap i, fun t τ hτ ↦ K.prop t (τ : ℝ) ?_⟩⟩
  rcases hτ with rfl | rfl <;> simp

variable (J) in
/-- **Smooth representatives of the fundamental group.** Every element of the fundamental group of
a Hausdorff finite-dimensional manifold without boundary points is the class of the restriction to
`[0, 1]` of a `C^n` curve, for every `n ≤ ∞`. -/
theorem TauCeti.FundamentalGroup.exists_contMDiff_ofCurve_eq (n : ℕ∞) {x : M}
    (c : _root_.FundamentalGroup M x) :
    ∃ (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J n γ) (h₀ : γ 0 = x) (h₁ : γ 1 = x),
      ofCurve hγ.continuous h₀ h₁ = c := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective c.toPath
  obtain ⟨γ, hγ, h₀, h₁, h⟩ := p.exists_contMDiff_homotopic_ofLine J n
  refine ⟨γ, hγ, h₀, h₁, ?_⟩
  -- The affine reparametrization `τ ↦ γ (0 + τ (1 - 0))` in the loop class of `γ` is trivial.
  have hγ' : ofCurve hγ.continuous h₀ h₁ =
      .fromPath (.mk (Path.ofLine hγ.continuous.continuousOn h₀ h₁)) := by
    rw [ofCurve_eq_fromPath]
    congr 2
    ext τ
    simp [Path.ofLine]
  rw [hγ', ← Path.Homotopic.Quotient.eq.2 h, hp]
