/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.Incidence.UnitDistance
public import TauCeti.Geometry.PolynomialPartitioning.Incidence
import TauCeti.Analysis.Normed.Module.Sphere
import TauCeti.Combinatorics.Incidence.Circles

/-!
# Point-circle incidences and unit distances in the plane

Circles have three degrees of freedom, but circles of one radius have only two. Applying
`Finset.incidences_le_of_hasDegreesOfFreedom` in the two cases gives different exponents.
In particular, taking the unit circles centred at the points gives the bound of Spencer,
Szemerédi and Trotter on the number of ordered pairs at distance one.

## References

* H. Kaplan, J. Matoušek and M. Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, arXiv:1102.5391v1,
  Theorems 1.2 and 4.1 for the incidence bound of Pach and Sharir, and §7 for unit distances.
-/

public section

namespace Finset

open Metric

variable (P : Finset (EuclideanSpace ℝ (Fin 2))) (Γ : Finset (Set (EuclideanSpace ℝ (Fin 2))))

/-- The number of incidences between `m` points and `n` distinct circles in the plane is at
most `217 * (m ^ (3 / 5) * n ^ (4 / 5) + m + n)`. -/
theorem incidences_le_of_sphere
    (hΓ : ∀ γ ∈ Γ, ∃ c r, 0 < r ∧ γ = sphere c r) :
    (incidences P Γ : ℝ) ≤
      217 * ((#P : ℝ) ^ (3 / 5 : ℝ) * (#Γ : ℝ) ^ (4 / 5 : ℝ) + #P + #Γ) := by
  have h := Γ.hasDegreesOfFreedom_three_two_of_sphere (by simp) fun γ hγ ↦ by
    obtain ⟨c, r, _, heq⟩ := hΓ γ hγ
    exact ⟨c, r, heq⟩
  refine (incidences_le_of_hasDegreesOfFreedom h ?_ P).trans_eq (by norm_num)
  intro γ hγ
  obtain ⟨c, r, hr, rfl⟩ := hΓ γ hγ
  exact .circle c hr

/-- For `n` distinct circles of one positive radius in the plane, the incidence bound with
`m` points is `196 * (m ^ (2 / 3) * n ^ (2 / 3) + m + n)`. -/
theorem incidences_le_of_sphere_fixed_radius {r : ℝ} (hr : 0 < r)
    (hΓ : ∀ γ ∈ Γ, ∃ c, γ = sphere c r) :
    (incidences P Γ : ℝ) ≤
      196 * ((#P : ℝ) ^ (2 / 3 : ℝ) * (#Γ : ℝ) ^ (2 / 3 : ℝ) + #P + #Γ) := by
  have h := Γ.hasDegreesOfFreedom_two_two_of_sphere_fixed_radius (by simp) hΓ
  refine (incidences_le_of_hasDegreesOfFreedom h ?_ P).trans_eq (by norm_num)
  intro γ hγ
  obtain ⟨c, rfl⟩ := hΓ γ hγ
  exact .circle c hr

/-- **The unit distance bound of Spencer, Szemerédi and Trotter.** Among `m` points in
the plane there are at most `588 * m ^ (4 / 3)` ordered pairs at distance one. -/
theorem card_unitDistancePairs_le :
    (#P.unitDistancePairs : ℝ) ≤ 588 * (#P : ℝ) ^ (4 / 3 : ℝ) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  have hinj : Set.InjOn (fun c ↦ sphere c 1) (P : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun _ _ _ _ h ↦ ((sphere_eq_sphere_iff one_pos).mp h).1
  rw [card_unitDistancePairs_eq_incidences P hinj]
  refine (incidences_le_of_sphere_fixed_radius P _ one_pos ?_).trans ?_
  · exact forall_mem_image.2 fun c _ ↦ ⟨c, rfl⟩
  have hm : (1 : ℝ) ≤ #P := by exact_mod_cast hP.card_pos
  rw [card_image_of_injOn hinj, ← Real.rpow_add (by positivity)]
  have he : (2 / 3 : ℝ) + 2 / 3 = 4 / 3 := by norm_num
  rw [he]
  linarith [Real.self_le_rpow_of_one_le hm (by norm_num : (1 : ℝ) ≤ 4 / 3)]

end Finset
