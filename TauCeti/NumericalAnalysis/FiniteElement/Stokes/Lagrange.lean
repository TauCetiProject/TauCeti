/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.BoundaryValues
public import TauCeti.NumericalAnalysis.FiniteElement.Stokes.Stability
import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Stokes

/-!
# A nodal obstruction to Stokes stability

At positive degree, an unenriched Lagrange velocity has one free coefficient per component
at each interior node.
For a stable pair, these coefficients must test all independent mean-zero pressure modes.
On one triangle both linear and quadratic velocities have no free coefficients, whereas
continuous affine pressures have two independent mean-zero modes. This explains the role of
the MINI bubbles and the internal edges in the Taylor–Hood condition.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemmas 54.5 and 54.8.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti.SimplicialMesh

variable {d k m : ℕ} {I : Type*} {T : I → SimplicialMesh d}
  {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]

/-- In a stable Lagrange pair of positive degrees the number of pressure nodes cannot
exceed one plus the number of interior velocity nodes times the dimension. -/
theorem card_globalNodes_le_of_isUniformStokesStable (hk : 0 < k) (hm : 0 < m)
    (h : Ω.IsUniformStokesStable (fun j ↦ (T j).lagrangeSubmoduleW1p0 k Ω 2)
      (fun j ↦ (T j).lagrangeSubmoduleW1p m Ω 2))
    (n : I) (hn : (T n).domainOpens = Ω) :
    Nat.card ((T n).globalNodes m) ≤
      1 + d * Nat.card ↥((T n).globalNodes k \ frontier (T n).domain) := by
  subst Ω
  have hc := h.finrank_pressure_le n
  rwa [(T n).finrank_lagrangeSubmoduleW1p hm,
    (T n).finrank_lagrangeSubmoduleW1p0 hk (p := 2) (by simp),
    Fintype.card_fin] at hc

/-- A family containing a single-simplex mesh fails the Stokes inf-sup condition for
continuous pressures of any positive degree and unenriched velocities of degrees one through `d`.
In dimension two this rules out both the equal-order linear and Taylor–Hood pairs. -/
theorem not_isUniformStokesStable_of_numCells_eq_one (hk : 0 < k) (hkd : k ≤ d)
    (hm : 0 < m) (n : I) (hn : (T n).domainOpens = Ω) (hc : (T n).numCells = 1) :
    ¬ Ω.IsUniformStokesStable (fun j ↦ (T j).lagrangeSubmoduleW1p0 k Ω 2)
      (fun j ↦ (T j).lagrangeSubmoduleW1p m Ω 2) := by
  subst Ω
  have : NeZero d := ⟨(hk.trans_le hkd).ne'⟩
  intro h
  obtain ⟨β, hβ, htest⟩ := Opens.isUniformStokesStable_iff.mp h
  apply hkd.not_gt
  apply ((T n).exists_stokes_infSup_iff_of_numCells_eq_one hc k).mp
  refine ⟨β, hβ, fun q hq ↦ htest n q ?_⟩
  exact (T n).lagrangeSubmoduleW1p_le_of_lagrangeSpace_le
    ((T n).lagrangeSpace_mono (Nat.succ_le_iff.mpr hm)) hq

end TauCeti.SimplicialMesh
