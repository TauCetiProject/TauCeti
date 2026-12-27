/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Units.LieMap
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# The Lie algebra of a linear Lie group in algebra coordinates

Let `R` be a finite-dimensional real normed algebra and `G` a subgroup of `Rˣ` which is a Lie group
for its subspace topology, for example a closed subgroup with the Lie group structure of the
closed-subgroup theorem. The differential of the inclusion `G → Rˣ` is a homomorphism of Lie
algebras `Subgroup.lieInclusion` from the Lie algebra of `G` to `R`, characterized by
`exp (dι X) = exp X` (`Subgroup.coe_lieExp`, and
`ContinuousMonoidHom.unitsLieMap_apply_eq_of_lieExp` for uniqueness). It is injective, and its
image is `Subgroup.linearLieSubalgebra`, the set of `x : R` with `exp (t x) ∈ G` for all real `t`,
so it identifies the intrinsic Lie algebra of `G` with this Lie algebra of elements of `R`
(`Subgroup.linearLieEquiv`). Under this identification `Ad g` is conjugation by `g`
(`Subgroup.lieInclusion_Ad`).

`Subgroup.lieInclusion` is the case of the inclusion in `ContinuousMonoidHom.unitsLieMap`, the
differential of a continuous homomorphism from a Lie group to `Rˣ`. The smooth structure of `G` is
not assumed to be compatible with that of `Rˣ`, since continuous homomorphisms of Lie groups are
smooth; in particular, the inclusion `G → R` itself is smooth
(`Subgroup.contMDiff_unitsVal_subtypeVal`).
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
  {H : Type*} [TopologicalSpace H]

local instance finiteDimensionalCompleteSpaceInclusion : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

/-- The inclusion in `R` of a subgroup of `Rˣ` is smooth, for every Lie group structure on the
subgroup with its subspace topology. -/
theorem contMDiff_unitsVal_subtypeVal (G : Subgroup Rˣ) (I : ModelWithCorners ℝ E H)
    [ChartedSpace H G] [LieGroup I ∞ G] :
    ContMDiff I 𝓘(ℝ, R) ∞ fun g : G ↦ ((g : Rˣ) : R) :=
  (Units.contMDiff_val (𝕜 := ℝ)).comp
    (contMDiff_of_continuous_monoidHom G.subtype continuous_subtypeVal)

variable (I : ModelWithCorners ℝ E H) (G : Subgroup Rˣ) [ChartedSpace H G] [LieGroup I ∞ G]

/-- The differential of the inclusion of `G` in the units of `R`, as a homomorphism from the Lie
algebra of `G` to `R`. -/
def lieInclusion : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ R :=
  (ContinuousMonoidHom.subgroupSubtype G).unitsLieMap I

/-- `lieInclusion` is `ContinuousMonoidHom.unitsLieMap` of the inclusion of `G` in `Rˣ`. -/
theorem lieInclusion_eq_unitsLieMap :
    G.lieInclusion I = (ContinuousMonoidHom.subgroupSubtype G).unitsLieMap I :=
  (rfl)

variable {I G}

/-- `lieInclusion` is the Lie map of the inclusion of `G` in `Rˣ`, read in `R`. -/
theorem lieInclusion_apply (X : LeftInvariantDerivation I G) :
    G.lieInclusion I X = unitsLieAlgebraEquiv
      (ContinuousMonoidHom.lieMap (ContinuousMonoidHom.subgroupSubtype G) X) :=
  ContinuousMonoidHom.unitsLieMap_apply _ X

/-- **The exponential of `G` in `R` is the exponential of `R`**: `exp X = exp (dι X)`, for the
exponential of `G` on the left and that of `R` on the right. -/
@[simp]
theorem coe_lieExp (X : LeftInvariantDerivation I G) :
    (((lieExp X : G) : Rˣ) : R) = NormedSpace.exp (G.lieInclusion I X) :=
  (ContinuousMonoidHom.exp_unitsLieMap (ContinuousMonoidHom.subgroupSubtype G) X).symm

/-- The differential of the inclusion of `G` in `Rˣ` is injective. -/
theorem lieInclusion_injective : Function.Injective (G.lieInclusion I) := by
  have : DiscreteTopology (ContinuousMonoidHom.subgroupSubtype G).ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).2 Subtype.val_injective]
    infer_instance
  exact ContinuousMonoidHom.unitsLieMap_injective_of_discreteTopology_ker _

/-- **The Lie algebra of `G` in `R` is the image of the differential of the inclusion.** -/
@[simp]
theorem range_lieInclusion : (G.lieInclusion I).range = G.linearLieSubalgebra := by
  rw [linearLieSubalgebra_eq_map, ← range_lieMap_subgroupSubtype (I := I)]
  ext x
  simp only [LieHom.mem_range, LieSubalgebra.mem_map, lieInclusion_apply, exists_exists_eq_and,
    LieEquiv.coe_toLieHom, unitsLieAlgebraLieEquiv_apply]

/-- The image of the differential of the inclusion lies in the Lie algebra of `G` in `R`. -/
theorem lieInclusion_mem_linearLieSubalgebra (X : LeftInvariantDerivation I G) :
    G.lieInclusion I X ∈ G.linearLieSubalgebra :=
  range_lieInclusion (I := I) (G := G) ▸ (G.lieInclusion I).mem_range_self X

variable (I G) in
/-- **The intrinsic Lie algebra of a linear Lie group `G ≤ Rˣ` is its Lie algebra in `R`**, through
the differential of the inclusion. -/
def linearLieEquiv : LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ G.linearLieSubalgebra :=
  (LieEquiv.ofInjective (G.lieInclusion I) lieInclusion_injective).trans
    (LieEquiv.ofEq _ _ (congrArg _ range_lieInclusion))

@[simp]
theorem coe_linearLieEquiv_apply (X : LeftInvariantDerivation I G) :
    (G.linearLieEquiv I X : R) = G.lieInclusion I X := by
  rw [linearLieEquiv, LieEquiv.trans_apply, LieEquiv.ofEq_apply, LieEquiv.ofInjective_apply]

@[simp]
theorem lieInclusion_linearLieEquiv_symm (x : G.linearLieSubalgebra) :
    G.lieInclusion I ((G.linearLieEquiv I).symm x) = x := by
  rw [← coe_linearLieEquiv_apply, LieEquiv.apply_symm_apply]

/-- **In algebra coordinates `Ad g` is conjugation by `g`.** -/
@[simp]
theorem lieInclusion_Ad (g : G) (X : LeftInvariantDerivation I G) :
    G.lieInclusion I (Ad (I := I) g X) =
      ((g : Rˣ) : R) * G.lieInclusion I X * (((g : Rˣ)⁻¹ : Rˣ) : R) :=
  ContinuousMonoidHom.unitsLieMap_Ad _ g X

end Subgroup
