/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Basic
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Unital
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.ProjectionClass
public import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.Algebra.Algebra.Unitization

/-!
# The index of a unit in an extension of unital C⋆-algebras

Let `0 → J → A → Q → 0` be an extension of C⋆-algebras in which `A` and `Q` are unital. A unit `u`
of `Q` has a class in `K₁(Q)` (`TauCeti.UnitizationKOne.ofUnits`). If `u` lifts to an element `v` of
`A` such that `1 - v⋆v` and `1 - vv⋆` are projections of `J`, then the index map sends this class to
`[1 - v⋆v] - [1 - vv⋆]` in `K₀(J)` (`TauCeti.UnitizationKOne.coe_indexMap_ofUnits`). This is the
partial isometry formula `TauCeti.UnitizationKOne.coe_unitaryIndex_eq_of_map_eq_one_sub`, stated in
`A` and `Q` themselves instead of their unitizations. In terms of the classes of projections of `J`
defined by `TauCeti.UnitizationKZero.projectionClass` it is
`TauCeti.UnitizationKOne.indexMap_ofUnits`.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Proposition 9.2.4.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Section 8.3.
-/

public section

open Matrix Algebra

namespace TauCeti.UnitizationKOne

variable {J A Q : Type*} [NonUnitalSemiring J] [StarRing J] [Module ℂ J] [IsScalarTower ℂ J J]
  [SMulCommClass ℂ J J] [StarModule ℂ J] [CStarAlgebra A] [CStarAlgebra Q]
  {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q}

/-- **The partial isometry formula for units.** In an extension `0 → J → A → Q → 0` with `A` and `Q`
unital, let `v` be a lift to `A` of a unit `u` of `Q` such that `1 - v⋆v` and `1 - vv⋆` are the
images of projections `f` and `f'` of `J`. Then `δ₁[u] = [f] - [f']`, where the class of a
projection of `J` is that of the `1 × 1` matrix over `J⁺` with this entry. -/
theorem coe_indexMap_ofUnits (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {u : Qˣ} {v : A} (hvu : π v = u) {f f' : J}
    (hf : IsStarProjection f) (hf' : IsStarProjection f') (hfv : ι f = 1 - star v * v)
    (hf'v : ι f' = 1 - v * star v) :
    (indexMap ι π hι hπ h (.ofMul (ofUnits ℂ Q u)) : ProjectionKZero (Unitization ℂ J)) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk
          (diagonal fun _ : Fin 1 ↦ (f : Unitization ℂ J))
          (isStarProjection_diagonal_iff.2 fun _ ↦ hf.inr)) -
        GrothendieckAddGroup.of (ProjectionMonoid.mk
          (diagonal fun _ : Fin 1 ↦ (f' : Unitization ℂ J))
          (isStarProjection_diagonal_iff.2 fun _ ↦ hf'.inr)) := by
  have hπ1 : π 1 = 1 := by
    obtain ⟨a, ha⟩ := hπ 1
    simpa [ha] using (map_mul π 1 a).symm
  have hvs : π (star v) = star (u : Q) := by rw [map_star, hvu]
  -- `v` lifts a unitary, since its defects lie in the ideal
  have hu : star (u : Q) * u = 1 := Eq.symm <| by
    simpa [hfv, hπ1, hvu, hvs, eq_comm (a := (0 : Q)), sub_eq_zero] using h.apply_apply_eq_zero f
  have hu' : (u : Q) * star (u : Q) = 1 := Eq.symm <| by
    simpa [hf'v, hπ1, hvu, hvs, eq_comm (a := (0 : Q)), sub_eq_zero] using h.apply_apply_eq_zero f'
  -- pass to the unitizations by `a ↦ 1 + (a - 1)`, which is `Unitization.oneAddInrSubOne`
  let sA : A →⋆* Unitization ℂ A := Unitization.oneAddInrSubOne
  let sQ : Q →⋆* Unitization ℂ Q := Unitization.oneAddInrSubOne
  have hsub (a : A) : 1 - sA a = ((1 - a : A) : Unitization ℂ A) := by
    simp only [sA, Unitization.oneAddInrSubOne_apply]
    ext <;> simp
  have hsπ (a : A) : Unitization.starMap π (sA a) = sQ (π a) := by
    simp only [sA, sQ, Unitization.oneAddInrSubOne_apply]
    ext <;> simp [hπ1]
  let w : (Unitization ℂ Q)ˣ := Units.map (sQ : Q →* Unitization ℂ Q) u
  have hw : ((GeneralLinearGroup.scalar (Fin 1) w : GL (Fin 1) (Unitization ℂ Q)) :
      Matrix (Fin 1) (Fin 1) (Unitization ℂ Q)) = diagonal fun _ ↦ sQ u := by
    refine Matrix.ext fun i j ↦ ?_
    simp [w, Subsingleton.elim i j]
  have hwu : ((GeneralLinearGroup.scalar (Fin 1) w : GL (Fin 1) (Unitization ℂ Q)) :
      Matrix (Fin 1) (Fin 1) (Unitization ℂ Q)) ∈ unitary _ := by
    rw [hw, Unitary.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose]
    simp [Pi.star_def, ← map_star, ← map_mul, hu, hu']
  rw [indexMap_eq hι hπ h hwu (by
    rw [toMul_ofMul, coe_ofUnits (w := w) (by simp [w, sQ, Unitization.oneAddInrSubOne_apply])])]
  refine coe_unitaryIndex_eq_of_map_eq_one_sub hι hπ h hwu (v := diagonal fun _ ↦ sA v) ?_ _ _ ?_ ?_
  · rw [hw, diagonal_map (map_zero _)]
    simp [hsπ, hvu]
  · rw [diagonal_map (map_zero _), star_eq_conjTranspose, diagonal_conjTranspose]
    simp [Pi.star_def, ← map_star, ← map_mul, ← hsub, hfv, ← diagonal_one, diagonal_sub]
  · rw [diagonal_map (map_zero _), star_eq_conjTranspose, diagonal_conjTranspose]
    simp [Pi.star_def, ← map_star, ← map_mul, ← hsub, hf'v, ← diagonal_one, diagonal_sub]

/-- **The partial isometry formula for units**, in terms of the classes
`TauCeti.UnitizationKZero.projectionClass` of the defect projections of `J`:
`δ₁[u] = [f] - [f']`. -/
theorem indexMap_ofUnits {J : Type*} [NonUnitalRing J] [StarRing J] [Module ℂ J]
    [IsScalarTower ℂ J J] [SMulCommClass ℂ J J] [StarModule ℂ J] {ι : J →⋆ₙₐ[ℂ] A}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (h : Function.Exact ι π) {u : Qˣ}
    {v : A} (hvu : π v = u) {f f' : J} (hf : IsStarProjection f) (hf' : IsStarProjection f')
    (hfv : ι f = 1 - star v * v) (hf'v : ι f' = 1 - v * star v) :
    indexMap ι π hι hπ h (.ofMul (ofUnits ℂ Q u)) =
      UnitizationKZero.projectionClass ℂ hf - UnitizationKZero.projectionClass ℂ hf' :=
  Subtype.ext <| by
    rw [coe_indexMap_ofUnits hι hπ h hvu hf hf' hfv hf'v, AddSubgroupClass.coe_sub,
      UnitizationKZero.coe_projectionClass, UnitizationKZero.coe_projectionClass]

end TauCeti.UnitizationKOne
