/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.Topology.MetricSpace.Pseudo.ULift

/-!
# The closed unit ball of the sup norm and its boundary sphere

The characteristic maps of the cells of a CW complex are defined on the closed unit ball of the
sup norm on `Fin n → ℝ`. This file makes that ball and its boundary sphere a topological pair,
`TauCeti.supBallPair n`, and identifies it with the cube pair `(Iⁿ, ∂Iⁿ)` through the affine
homeomorphism `TauCeti.cubeHomeomorphClosedBall` (`TauCeti.cubeBoundaryPairIsoSupBall`) and with
the Euclidean disk pair `(Dⁿ, Sⁿ⁻¹)` through the radial homeomorphism
`TauCeti.diskHomeomorphClosedBall` (`TauCeti.diskBoundaryPairIsoSupBall`). The latter is defined
as the disk-to-cube isomorphism `TauCeti.diskBoundaryPairIsoCube` followed by the former, so the
three identifications are compatible.

The characteristic maps of the cells are also read on the closed unit ball of the lifted space
`ULift (Fin n → ℝ)`, the domain of the pullbacks of a fibration along them. That ball relative to
its unit sphere, `TauCeti.uliftSupBallPair n`, is identified with `TauCeti.supBallPair n`
(`TauCeti.uliftSupBallPairIsoSupBall`).

## Main definitions

* `TauCeti.supBallPair n`: the closed unit ball of the sup norm on `Fin n → ℝ`, relative to its
  unit sphere.
* `TauCeti.cubeBoundaryPairIsoSupBall n`: `(Iⁿ, ∂Iⁿ) ≅ (Bⁿ_∞, ∂Bⁿ_∞)`, the map `t ↦ 2t - 1` in
  every coordinate.
* `TauCeti.diskBoundaryPairIsoSupBall n`: `(Dⁿ, Sⁿ⁻¹) ≅ (Bⁿ_∞, ∂Bⁿ_∞)`, the radial rescaling.
* `TauCeti.uliftSupBallPair n`: the closed unit ball of the sup norm on `ULift (Fin n → ℝ)`,
  relative to its unit sphere.
* `TauCeti.uliftSupBallPairIsoSupBall n`: its identification with `TauCeti.supBallPair n`.
-/

public section

noncomputable section

open CategoryTheory Metric Set
open scoped unitInterval

universe u

namespace TauCeti

variable (n : ℕ)

/-- The closed unit ball `Bⁿ_∞` of the sup norm on `Fin n → ℝ`, relative to its unit sphere
`∂Bⁿ_∞`, lifted to the universe `u`. It is the domain pair of the characteristic maps of the
`n`-cells of a CW complex. -/
abbrev supBallPair : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (ULift.{u} (closedBall (0 : Fin n → ℝ) 1)))
    {z | ‖(z.down : Fin n → ℝ)‖ = 1}

/-- The affine homeomorphism `TauCeti.cubeHomeomorphClosedBall` carries the boundary of the cube
onto the unit sphere of the sup norm, read on the lifted ambient spaces of the two pairs. -/
private lemma mem_cubeBoundaryPair_iff_mem_supBallPair (z : ULift.{u} (Fin n → I)) :
    z ∈ ULift.down ⁻¹' Cube.boundary (Fin n) ↔
      Homeomorph.ulift.trans ((cubeHomeomorphClosedBall (Fin n)).trans Homeomorph.ulift.symm) z ∈
        {z : ULift.{u} (closedBall (0 : Fin n → ℝ) 1) | ‖(z.down : Fin n → ℝ)‖ = 1} :=
  (norm_cubeHomeomorphClosedBall_eq_one_iff z.down).symm

/-- The affine homeomorphism `TauCeti.cubeHomeomorphClosedBall` of the cube onto the closed unit
ball of the sup norm, `t ↦ 2t - 1` in every coordinate, as an isomorphism of pairs
`(Iⁿ, ∂Iⁿ) ≅ (Bⁿ_∞, ∂Bⁿ_∞)`. -/
def cubeBoundaryPairIsoSupBall : cubeBoundaryPair.{u} n ≅ supBallPair.{u} n :=
  TopPair.ofSubsetIso
    (Homeomorph.ulift.trans ((cubeHomeomorphClosedBall (Fin n)).trans Homeomorph.ulift.symm))
    (mem_cubeBoundaryPair_iff_mem_supBallPair n)

variable {n}

/-- On ambient spaces, `TauCeti.cubeBoundaryPairIsoSupBall` is `TauCeti.cubeHomeomorphClosedBall`.
-/
@[simp]
lemma cubeBoundaryPairIsoSupBall_hom_fst_apply_down (z : (cubeBoundaryPair.{u} n).fst) :
    (TopPair.Hom.fst (cubeBoundaryPairIsoSupBall.{u} n).hom z).down =
      cubeHomeomorphClosedBall (Fin n) z.down := by
  rw [cubeBoundaryPairIsoSupBall, TopPair.ofSubsetIso_hom]
  -- The ambient map of `TopPair.ofSubsetMap` is the given map, read through the universe lifts.
  exact congrArg ULift.down (TopPair.ofSubsetMap_fst_apply _ _ z)

/-- On ambient spaces, the inverse of `TauCeti.cubeBoundaryPairIsoSupBall` is the inverse of
`TauCeti.cubeHomeomorphClosedBall`. -/
@[simp]
lemma cubeBoundaryPairIsoSupBall_inv_fst_apply_down (z : (supBallPair.{u} n).fst) :
    (TopPair.Hom.fst (cubeBoundaryPairIsoSupBall.{u} n).inv z).down =
      (cubeHomeomorphClosedBall (Fin n)).symm z.down := by
  have h := congrArg (fun f : supBallPair.{u} n ⟶ supBallPair.{u} n ↦ (TopPair.Hom.fst f z).down)
    (cubeBoundaryPairIsoSupBall.{u} n).inv_hom_id
  simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    cubeBoundaryPairIsoSupBall_hom_fst_apply_down, TopPair.Hom.fst_id] at h
  exact ((cubeHomeomorphClosedBall (Fin n)).symm_apply_eq.2 h.symm).symm

variable (n)

/-- The radial homeomorphism `TauCeti.diskHomeomorphClosedBall` of the Euclidean disk onto the
closed unit ball of the sup norm, as an isomorphism of pairs `(Dⁿ, Sⁿ⁻¹) ≅ (Bⁿ_∞, ∂Bⁿ_∞)`. It is
`TauCeti.diskBoundaryPairIsoCube` followed by `TauCeti.cubeBoundaryPairIsoSupBall`, and is computed
on points by `TauCeti.diskBoundaryPairIsoSupBall_hom_fst_apply_down` and
`TauCeti.diskBoundaryPairIsoSupBall_inv_fst_apply`. -/
def diskBoundaryPairIsoSupBall : diskBoundaryPair.{u} n ≅ supBallPair.{u} n :=
  diskBoundaryPairIsoCube n ≪≫ cubeBoundaryPairIsoSupBall n

/-- `TauCeti.diskBoundaryPairIsoSupBall` is `TauCeti.diskBoundaryPairIsoCube` followed by
`TauCeti.cubeBoundaryPairIsoSupBall`. -/
lemma diskBoundaryPairIsoSupBall_hom :
    (diskBoundaryPairIsoSupBall.{u} n).hom =
      (diskBoundaryPairIsoCube n).hom ≫ (cubeBoundaryPairIsoSupBall n).hom :=
  (rfl)

variable {n}

-- The two point lemmas below are not `@[simp]`: simp rewrites the source object
-- `(diskBoundaryPair n).fst` of their left-hand sides to `TopCat.disk n` by
-- `TauCeti.diskBoundaryPair_fst`, so they are not in simp-normal form.

/-- On ambient spaces, `TauCeti.diskBoundaryPairIsoSupBall` is the radial homeomorphism
`TauCeti.diskHomeomorphClosedBall`. -/
lemma diskBoundaryPairIsoSupBall_hom_fst_apply_down (z : (diskBoundaryPair.{u} n).fst) :
    (TopPair.Hom.fst (diskBoundaryPairIsoSupBall.{u} n).hom z).down =
      diskHomeomorphClosedBall n z := by
  rw [diskBoundaryPairIsoSupBall_hom, diskBoundaryPairIsoCube_hom]
  simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    cubeBoundaryPairIsoSupBall_hom_fst_apply_down, diskBoundaryPairToCube_fst_apply_down,
    diskHomeomorphCube_apply z, Homeomorph.apply_symm_apply]

/-- On ambient spaces, the inverse of `TauCeti.diskBoundaryPairIsoSupBall` is the inverse of the
radial homeomorphism `TauCeti.diskHomeomorphClosedBall`. -/
lemma diskBoundaryPairIsoSupBall_inv_fst_apply (z : (supBallPair.{u} n).fst) :
    (TopPair.Hom.fst (diskBoundaryPairIsoSupBall.{u} n).inv z : TopCat.disk.{u} n) =
      (diskHomeomorphClosedBall n).symm z.down := by
  have h := congrArg (fun f : supBallPair.{u} n ⟶ supBallPair.{u} n ↦ (TopPair.Hom.fst f z).down)
    (diskBoundaryPairIsoSupBall.{u} n).inv_hom_id
  simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    diskBoundaryPairIsoSupBall_hom_fst_apply_down, TopPair.Hom.fst_id] at h
  exact ((diskHomeomorphClosedBall n).symm_apply_eq.2 h.symm).symm

variable (n)

/-- The closed unit ball of the sup norm on the lifted space `ULift (Fin n → ℝ)`, relative to its
unit sphere. The boundary sphere is written as its own preimage under the identity of the ball, the
form of the base pair in `TauCeti.TopCat.serreDiskFiberClassMap`. -/
abbrev uliftSupBallPair : TopPair.{u} :=
  TopPair.ofSubset ((𝟙 (TopCat.of (closedBall (0 : ULift.{u} (Fin n → ℝ)) 1))) ⁻¹'
    {x | (x : ULift.{u} (Fin n → ℝ)) ∈ sphere (0 : ULift.{u} (Fin n → ℝ)) 1})

/-- The closed unit ball of the sup norm on `ULift (Fin n → ℝ)` is the lift of the closed unit ball
of the sup norm on `Fin n → ℝ`, as an isomorphism of pairs. -/
def uliftSupBallPairIsoSupBall : uliftSupBallPair.{u} n ≅ supBallPair.{u} n :=
  TopPair.ofSubsetIso
    ((Homeomorph.uliftClosedBall (0 : ULift.{u} (Fin n → ℝ)) 1).trans Homeomorph.ulift.symm)
    fun x ↦ by
      rw [mem_preimage, ConcreteCategory.id_apply, mem_ofPred_eq, mem_sphere_zero_iff_norm,
        ← ULift.norm_down, ← Homeomorph.coe_uliftClosedBall_apply, Homeomorph.trans_apply]
      -- `Homeomorph.ulift.symm` is `ULift.up` by definition; Mathlib states no lemma for it.
      exact Iff.rfl

variable {n}

/-- On ambient spaces, `TauCeti.uliftSupBallPairIsoSupBall` keeps the point of `Fin n → ℝ`. -/
lemma uliftSupBallPairIsoSupBall_hom_fst_apply_down (x : (uliftSupBallPair.{u} n).fst) :
    ((TopPair.Hom.fst (uliftSupBallPairIsoSupBall n).hom x).down : Fin n → ℝ) = x.val.down := by
  rw [uliftSupBallPairIsoSupBall, TopPair.ofSubsetIso_hom]
  -- The ambient map of `TopPair.ofSubsetMap` is the given homeomorphism, read through the lift.
  exact (congrArg (fun z : ULift.{u} (closedBall (0 : Fin n → ℝ) 1) ↦ (z.down : Fin n → ℝ))
    (TopPair.ofSubsetMap_fst_apply _ _ x)).trans (Homeomorph.coe_uliftClosedBall_apply 0 1 x)

/-- On ambient spaces, the inverse of `TauCeti.uliftSupBallPairIsoSupBall` keeps the point of
`Fin n → ℝ`. -/
lemma uliftSupBallPairIsoSupBall_inv_fst_apply_down (z : (supBallPair.{u} n).fst) :
    ((TopPair.Hom.fst (uliftSupBallPairIsoSupBall n).inv z).val.down : Fin n → ℝ) = z.down := by
  have h := congrArg (fun f : supBallPair.{u} n ⟶ supBallPair.{u} n ↦
      ((TopPair.Hom.fst f z).down : Fin n → ℝ)) (uliftSupBallPairIsoSupBall.{u} n).inv_hom_id
  simpa only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    uliftSupBallPairIsoSupBall_hom_fst_apply_down, TopPair.Hom.fst_id, ConcreteCategory.id_apply]
    using h

end TauCeti
