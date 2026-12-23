/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The Lie algebra of a linear Lie group in algebra coordinates

Let `R` be a finite-dimensional real normed algebra and `G` a subgroup of `Rˣ` which is a Lie group
for its subspace topology, for example a closed subgroup with the Lie group structure of the
closed-subgroup theorem. The differential of the inclusion `G → Rˣ` is a homomorphism of Lie
algebras `Subgroup.lieInclusion` from the Lie algebra of `G` to `R`, characterized by
`exp (dι X) = exp X` (`Subgroup.exp_lieInclusion`). It is injective, and its image is
`Subgroup.linearLieSubalgebra`, the set of `x : R` with `exp (t x) ∈ G` for all real `t`, so it
identifies the intrinsic Lie algebra of `G` with this Lie algebra of elements of `R`
(`Subgroup.linearLieEquiv`). Under this identification `Ad g` is conjugation by `g`
(`Subgroup.lieInclusion_Ad`).

The smooth structure of `G` is not assumed to be compatible with that of `Rˣ`, since continuous
homomorphisms of Lie groups are smooth.
-/

public section

noncomputable section

open scoped ContDiff Manifold

attribute [local instance] TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace Subgroup

open TauCeti TauCeti.Lie

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Subgroup Rˣ) [ChartedSpace H G] [LieGroup I ∞ G]

local instance finiteDimensionalCompleteSpaceInclusion : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

omit [LieGroup I ∞ G] in
include I in
/-- A subgroup of the units of a finite-dimensional algebra which is a manifold for its subspace
topology, for example a Lie group, is closed. -/
theorem isClosed_of_chartedSpace : IsClosed (G : Set Rˣ) := by
  have := I.locallyCompactSpace
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  exact G.isClosed_of_weaklyLocallyCompactSpace

/-- The differential of the inclusion of `G` in the units of `R`, as a homomorphism from the Lie
algebra of `G` to `R`. -/
def lieInclusion : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ R :=
  (unitsLieAlgebraLieEquiv (R := R)).toLieHom.comp
    (ContinuousMonoidHom.lieMap
      ({ G.subtype with continuous_toFun := continuous_subtypeVal } : G →ₜ* Rˣ))

variable {I G}

/-- `exp (dι X) = exp X`, for the exponential of `R` on the left and that of `G` on the right. -/
theorem exp_lieInclusion [T2Space G] [BoundarylessManifold I G]
    (X : LeftInvariantDerivation I G) :
    NormedSpace.exp (G.lieInclusion I X) = ((lieExp X : G) : Rˣ) := by
  have h := congrArg Units.val (ContinuousMonoidHom.map_lieExp (I' := 𝓘(ℝ, R))
    ({ G.subtype with continuous_toFun := continuous_subtypeVal } : G →ₜ* Rˣ) X)
  rw [lieExp_eq_expUnit, expUnit_coe] at h
  rw [lieInclusion, LieHom.comp_apply, LieEquiv.coe_toLieHom, unitsLieAlgebraLieEquiv_apply]
  exact h.symm

/-- `exp (t dι X) = exp (t X)`. -/
theorem exp_smul_lieInclusion [T2Space G] [BoundarylessManifold I G] (t : ℝ)
    (X : LeftInvariantDerivation I G) :
    NormedSpace.exp (t • G.lieInclusion I X) = ((lieExp (t • X) : G) : Rˣ) := by
  rw [← exp_lieInclusion, map_smul]

/-- The differential of the inclusion of `G` in `Rˣ` is injective. -/
theorem lieInclusion_injective : Function.Injective (G.lieInclusion I) := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  refine (injective_iff_map_eq_zero (G.lieInclusion I)).2 fun X hX ↦ ?_
  apply oneParameterSubgroup_injective (I := I) (G := G)
  ext t
  rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply,
    ← exp_smul_lieInclusion, ← exp_smul_lieInclusion, hX, map_zero]

/-- The image of the differential of the inclusion lies in the Lie algebra of `G` in `R`. -/
theorem lieInclusion_mem_linearLieSubalgebra (X : LeftInvariantDerivation I G) :
    G.lieInclusion I X ∈ G.linearLieSubalgebra := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  exact (mem_linearLieSubalgebra_iff (G.isClosed_of_chartedSpace I)).2
    (mem_linearLieAlgebra_iff_forall_exp.2 fun t ↦
      ⟨_, (lieExp (t • X)).property, (exp_smul_lieInclusion t X).symm⟩)

/-- **The Lie algebra of `G` in `R` is the image of the differential of the inclusion.** -/
@[simp]
theorem range_lieInclusion : (G.lieInclusion I).range = G.linearLieSubalgebra := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨X, rfl⟩
    exact lieInclusion_mem_linearLieSubalgebra X
  · rw [mem_linearLieSubalgebra_iff (G.isClosed_of_chartedSpace I), mem_linearLieAlgebra_iff] at hx
    -- the line `t ↦ exp (t x)` is a one-parameter subgroup of `G`
    let φ : Multiplicative ℝ →ₜ* G :=
      { (expUnitHom x : Multiplicative ℝ →* Rˣ).codRestrict G fun t ↦
          (congrArg (· ∈ G) (expUnitHom_apply x t)).mpr (hx t.toAdd) with
        continuous_toFun := (expUnitHom x).continuous_toFun.subtype_mk _ }
    obtain ⟨X, hX, -⟩ := existsUnique_eq_oneParameterSubgroup (I := I) φ
    refine ⟨X, eq_of_forall_exp_smul_eq fun t ↦ ?_⟩
    have h := DFunLike.congr_fun hX (Multiplicative.ofAdd t)
    rw [oneParameterSubgroup_apply] at h
    refine (exp_smul_lieInclusion t X).trans ?_
    rw [← h, ← expUnit_coe]
    exact congrArg Units.val (expUnitHom_apply x (Multiplicative.ofAdd t))

variable (I G) in
/-- **The intrinsic Lie algebra of a linear Lie group `G ≤ Rˣ` is its Lie algebra in `R`**, through
the differential of the inclusion. -/
def linearLieEquiv : LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ G.linearLieSubalgebra :=
  (LieEquiv.ofInjective (G.lieInclusion I) lieInclusion_injective).trans
    (LieEquiv.ofEq _ _ (congrArg _ range_lieInclusion))

@[simp]
theorem coe_linearLieEquiv_apply (X : LeftInvariantDerivation I G) :
    (G.linearLieEquiv I X : R) = G.lieInclusion I X :=
  (rfl)

@[simp]
theorem lieInclusion_linearLieEquiv_symm (x : G.linearLieSubalgebra) :
    G.lieInclusion I ((G.linearLieEquiv I).symm x) = x := by
  rw [← coe_linearLieEquiv_apply, LieEquiv.apply_symm_apply]

/-- **In algebra coordinates `Ad g` is conjugation by `g`.** -/
theorem lieInclusion_Ad (g : G) (X : LeftInvariantDerivation I G) :
    G.lieInclusion I (Ad (I := I) g X) =
      ((g : Rˣ) : R) * G.lieInclusion I X * (((g : Rˣ)⁻¹ : Rˣ) : R) := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  refine eq_of_forall_exp_smul_eq fun t ↦ ?_
  rw [exp_smul_lieInclusion, ← map_smul (Ad (I := I) g), ← conj_lieExp, ← smul_mul_assoc,
    ← mul_smul_comm, NormedSpace.exp_units_conj, exp_smul_lieInclusion]
  simp only [coe_mul, coe_inv, Units.val_mul]

end Subgroup
