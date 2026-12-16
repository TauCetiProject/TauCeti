/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Uniform approximation by smooth homogeneous symbols

A positively homogeneous function of degree `m` is determined by its values on the unit sphere of
frequencies, and a homogeneous symbol (`TauCeti.HomogeneousSymbol`) is one that is smooth away from
the zero frequency. This file shows that any continuous function on a closed set of positions times
the unit sphere is uniformly approximated there by the coefficient of a homogeneous symbol of any
prescribed degree (`TauCeti.HomogeneousSymbol.exists_forall_dist_coefficient_lt`). So continuous
homogeneous functions, for instance principal symbols that are only continuous, are uniform limits
of smooth ones on compact sets of nonzero frequencies, which is how index arguments replace a
continuous elliptic symbol by a nearby smooth one.

The approximating symbol is the homogeneous extension `TauCeti.HomogeneousSymbol.ofSphere` of a
smooth approximation, given by Mathlib's `Continuous.exists_contDiff_approx` (A. Dedecker and
P. Massot), of a continuous extension to all of `X × E` given by the Tietze extension theorem.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Theorem 6.21 (Whitney
  approximation for functions).
-/

public section

noncomputable section

open Set Metric

namespace TauCeti

namespace HomogeneousSymbol

variable {X E V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- **Uniform approximation by homogeneous symbols.** Let `a` be continuous on `K × S`, where `K` is
a closed set of positions and `S` the unit sphere of frequencies. For every degree `m` and every
`ε > 0` there is a homogeneous symbol `h` of degree `m` whose coefficient is within `ε` of `a` on
`K × S`. -/
theorem exists_forall_dist_coefficient_lt (m : ℝ) {K : Set X} (hK : IsClosed K)
    {a : X × E → V →L[ℂ] W} (ha : ContinuousOn a (K ×ˢ sphere (0 : E) 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h : HomogeneousSymbol X E V W m,
      ∀ x ∈ K, ∀ ξ : E, ‖ξ‖ = 1 → dist (h.coefficient (x, ξ)) (a (x, ξ)) < ε := by
  -- Extend `a` from the closed set `K × S` to a continuous function on `X × E` (Tietze).
  set s := K ×ˢ sphere (0 : E) 1
  obtain ⟨g₀, hg₀⟩ := ContinuousMap.exists_restrict_eq (hK.prod isClosed_sphere)
    ⟨s.domRestrict a, ha.domRestrict⟩
  -- Approximate the extension uniformly by a smooth function.
  obtain ⟨g, hg, hgg₀, -⟩ := g₀.continuous.exists_contDiff_approx ⊤ continuous_const
    fun _ ↦ hε
  refine ⟨ofSphere m g hg.contDiffOn, fun x hx ξ hξ ↦ ?_⟩
  have hmem : (x, ξ) ∈ s := ⟨hx, by simpa using hξ⟩
  have h₀ : g₀ (x, ξ) = a (x, ξ) := DFunLike.congr_fun hg₀ ⟨(x, ξ), hmem⟩
  rw [coefficient_ofSphere_of_norm_eq_one g hg.contDiffOn hξ, ← h₀]
  exact hgg₀ _

end HomogeneousSymbol

end TauCeti
