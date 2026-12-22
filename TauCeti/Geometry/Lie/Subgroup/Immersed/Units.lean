/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Geometry.Lie.Subgroup.Immersed.LieAlgebra
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The Lie algebra of an arbitrary subgroup of the units of an algebra

For a subgroup `G` of the units of a finite-dimensional real normed algebra `R`, the set
`G.linearLieAlgebra` of the `x` with `exp (t • x) ∈ G` for every real `t` is a Lie subalgebra of
`R`, whether or not `G` is closed: it is the carrier of `G.linearLieSubalgebra`
(`Subgroup.mem_linearLieSubalgebra_iff_mem_linearLieAlgebra`). For closed `G` this is
`Subgroup.mem_linearLieSubalgebra_iff`; the general case is
`TauCeti.Lie.mem_lieSubalgebraOfSubgroup_iff` read in the coordinates of `R`, after replacing `R`
by an isomorphic algebra of real matrices.
-/

public section

open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

/-- `Subgroup.mem_linearLieSubalgebra_iff_mem_linearLieAlgebra` in the universe of `ℝ`. -/
private theorem mem_linearLieSubalgebra_iff_of_type {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] (G : Subgroup Rˣ) {x : R} :
    x ∈ G.linearLieSubalgebra ↔ x ∈ G.linearLieAlgebra := by
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  have : ProperSpace R := FiniteDimensional.proper_real R
  have : SecondCountableTopology Rˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  rw [mem_linearLieSubalgebra, mem_linearLieAlgebra_iff,
    ← TauCeti.Lie.forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff]
  simp only [map_smul]
  exact TauCeti.Lie.mem_lieSubalgebraOfSubgroup_iff (I := 𝓘(ℝ, R)) G

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

/-- Isomorphisms of algebras respect the exponential lines in a subgroup. -/
private theorem mem_linearLieAlgebra_comap_iff {S : Type*} [NormedRing S] [NormedAlgebra ℝ S]
    [FiniteDimensional ℝ S] (e : S ≃ₐ[ℝ] R) (G : Subgroup Rˣ) {y : S} :
    y ∈ (G.comap (Units.map (e : S →* R))).linearLieAlgebra ↔ e y ∈ G.linearLieAlgebra := by
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hexp (t : ℝ) :
      Units.map (e : S →* R) (TauCeti.expUnit (t • y)) = TauCeti.expUnit (t • e y) := by
    refine Units.ext ?_
    rw [Units.coe_map, TauCeti.expUnit_coe, TauCeti.expUnit_coe, ← map_smul]
    exact NormedSpace.map_exp e he _
  simp only [mem_linearLieAlgebra_iff, mem_comap, hexp]

/-- For every subgroup `G` of the units, closed or not, `x` lies in the Lie algebra of `G` exactly
when `exp (t • x) ∈ G` for every real `t`. -/
theorem mem_linearLieSubalgebra_iff_mem_linearLieAlgebra (G : Subgroup Rˣ) {x : R} :
    x ∈ G.linearLieSubalgebra ↔ x ∈ G.linearLieAlgebra := by
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  -- `R` is isomorphic to an algebra of real matrices, which lies in the universe of `ℝ`.
  let S := (Algebra.leftMulMatrix (Module.finBasis ℝ R)).range
  let e : S ≃ₐ[ℝ] R := (AlgEquiv.ofInjective (Algebra.leftMulMatrix (Module.finBasis ℝ R))
    (Algebra.leftMulMatrix_injective _)).symm
  let L := (G.comap (Units.map (e : S →* R))).linearLieSubalgebra
  have hL {y : R} : e.symm y ∈ L ↔ y ∈ G.linearLieAlgebra := by
    rw [mem_linearLieSubalgebra_iff_of_type, mem_linearLieAlgebra_comap_iff, e.apply_symm_apply]
  constructor
  · intro hx
    let A : LieSubalgebra ℝ R :=
      { carrier := G.linearLieAlgebra
        add_mem' hx hy := hL.1 (by rw [map_add]; exact L.add_mem (hL.2 hx) (hL.2 hy))
        zero_mem' := zero_mem_linearLieAlgebra
        smul_mem' c x hx := hL.1 (by rw [map_smul]; exact L.smul_mem c (hL.2 hx))
        lie_mem' {x y} hx hy := hL.1 (by
          have h : e.symm ⁅x, y⁆ = ⁅e.symm x, e.symm y⁆ := by
            rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
            rfl
          rw [h]
          exact L.lie_mem (hL.2 hx) (hL.2 hy)) }
    have hA : TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) G ≤
        A.comap (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).toLieHom := by
      refine TauCeti.Lie.lieSubalgebraOfSubgroup_le_iff.2 fun X hX ↦ ?_
      refine mem_linearLieAlgebra_iff.2
        ((TauCeti.Lie.forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff G _).1 fun t ↦ ?_)
      have h : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm
          (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R) X) = X := LieEquiv.symm_apply_apply _ X
      rw [map_smul]
      exact h.symm ▸ hX t
    have h := hA (mem_linearLieSubalgebra.1 hx)
    rwa [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply] at h
  · intro hx
    refine mem_linearLieSubalgebra.2 (TauCeti.Lie.mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ ?_)
    rw [← map_smul]
    exact (TauCeti.Lie.forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff G x).2
      (mem_linearLieAlgebra_iff.1 hx) t

/-- For every subgroup `G` of the units, closed or not, the Lie algebra of `G` consists of the `x`
whose exponential line lies in `G`. -/
theorem mem_linearLieSubalgebra_iff_forall_expUnit (G : Subgroup Rˣ) {x : R} :
    x ∈ G.linearLieSubalgebra ↔ ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G :=
  (G.mem_linearLieSubalgebra_iff_mem_linearLieAlgebra).trans mem_linearLieAlgebra_iff

end Subgroup
