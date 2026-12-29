/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.BoundaryValues
public import TauCeti.NumericalAnalysis.FiniteElement.Stokes.Stability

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
  intro h
  have : Subsingleton (Fin (T n).numCells) := Fin.subsingleton_iff_le_one.mpr hc.le
  have hle := card_globalNodes_le_of_isUniformStokesStable hk hm h n hn
  have hb := (T n).globalNodes_subset_frontier_of_subsingleton hk hkd
  simp only [sdiff_eq_empty.mpr hb, Nat.card_of_isEmpty, mul_zero, add_zero] at hle
  have hdim := Submodule.finrank_mono ((T n).lagrangeSpace_mono (Nat.succ_le_iff.mpr hm))
  rw [(T n).finrank_lagrangeSpace 1 one_pos, (T n).finrank_lagrangeSpace m hm] at hdim
  let i : Fin (T n).numCells := ⟨0, by omega⟩
  have hs := (T n).range_node_subset_globalNodes 1 i
  rw [Affine.Simplex.range_node_one] at hs
  have hv := Nat.card_le_card_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)
  rw [Nat.card_range_of_injective ((T n).cell i).independent.injective, Nat.card_fin] at hv
  omega

end TauCeti.SimplicialMesh
