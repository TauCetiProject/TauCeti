/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure.Integral

/-!
# Symplectic forms on closed manifolds are not exact

Let `M` be a nonempty compact boundaryless manifold of positive dimension. A two-form `σ` on `M`
that is nondegenerate at every point is not exact
(`TauCeti.SmoothTwoForm.IsNondegenerate.notMem_exactForms`). Indeed, nondegeneracy makes the
dimension even, say `2 n` with `n ≠ 0`. If `σ = dα` then its top power `σⁿ = d(α ∧ σⁿ⁻¹)` is
exact, so by Stokes' theorem its integral over `M` vanishes; but `σⁿ` is `n!` times the
symplectic volume form, whose integral against the symplectic orientation is positive.

So a symplectic form `σ` has a nonzero de Rham class, and the second de Rham cohomology of a
nonempty closed symplectic manifold of positive dimension is nontrivial
(`TauCeti.SmoothTwoForm.IsSymplectic.nontrivial_deRhamCohomology_two`). A Kähler form is
symplectic, so a nonempty closed manifold of positive dimension with `H²_dR(M) = 0`, such as
`S¹ × S³`, carries no Kähler structure.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.notMem_exactForms`: a nondegenerate two-form on a
  nonempty compact boundaryless manifold of positive dimension is not exact.
* `TauCeti.SmoothTwoForm.IsSymplectic.nontrivial_deRhamCohomology_two`: such a manifold with a
  symplectic form has nontrivial second de Rham cohomology.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Chapter 3 (the cohomology class of a symplectic form on a closed manifold is
  nonzero, as are its powers).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, (4.7) (the Hopf
  surface is not Kähler since its second Betti number vanishes).
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [Nonempty M]
  {σ : SmoothTwoForm I M}

/-- **A nondegenerate two-form on a closed manifold is not exact.** On a nonempty compact
boundaryless manifold of positive dimension, a two-form that is nondegenerate at every point is not
the exterior derivative of a one-form: the integral of its top power is a positive multiple of the
symplectic volume, while exact top forms integrate to zero. -/
theorem IsNondegenerate.notMem_exactForms [Nontrivial E] (h : σ.IsNondegenerate) :
    σ ∉ exactForms I M 2 := by
  intro hσ
  -- Nondegeneracy makes the positive dimension even: `finrank ℝ E = 2 * (m + 1)`.
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨r, hr⟩ := (h.symplecticFormAt x).even_finrank
  have hpos : 0 < finrank ℝ E := finrank_pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := r) (by
    change finrank ℝ E = r + r at hr
    omega)
  have hn : finrank ℝ E = 2 * (m + 1) := by
    change finrank ℝ E = _ at hr
    omega
  -- The top power `σ ^ (m + 1) = σ ^ m ∧ σ` is exact, since `σ ^ m` is closed and `σ` is exact.
  have hpow : SmoothForm.wedgePow σ (m + 1) ∈ exactForms I M (2 * (m + 1)) := by
    rw [SmoothForm.wedgePow_succ]
    exact SmoothForm.wedge_mem_exactForms_of_right_mem
      (SmoothForm.wedgePow_mem_closedForms (exactForms_le_closedForms I 2 hσ) m) hσ
  have hzero := integralTopForm_eq_zero_of_mem_exactForms (h.volumeOrientation hn) hpow
  rw [wedgePow_eq_factorial_smul_volumeForm, Submodule.coe_smul, integralTopForm_smul] at hzero
  exact (mul_pos (by positivity) (h.integralTopForm_volumeForm_pos hn)).ne' hzero

/-- **A closed symplectic manifold has nontrivial second de Rham cohomology.** On a nonempty compact
boundaryless manifold of positive dimension, the class of a symplectic form is nonzero. -/
theorem IsSymplectic.nontrivial_deRhamCohomology_two [Nontrivial E] (h : σ.IsSymplectic) :
    Nontrivial (deRhamCohomology I M 2) :=
  ⟨⟨deRhamCohomology.mk I 2 ⟨σ, h.isClosed.mem_closedForms⟩, 0, fun h₀ ↦
    h.isNondegenerate.notMem_exactForms ((deRhamCohomology.mk_eq_zero_iff I 2 _).mp h₀)⟩⟩

end SmoothTwoForm

end TauCeti
