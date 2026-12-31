/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HomogeneousChart.Basic
public import TauCeti.Algebra.Lie.SemiDirect.ExtendScalars

/-!
# The action of a Lie algebra on sections over a chart of a homogeneous space

Let `g ∈ G(B)` be a chart of the homogeneous space `P \ G` for a Lie subalgebra `𝔭` of the Lie
algebra `𝔤` of `G` (`LieSubalgebra.IsHomogeneousChart`), with vector fields `D_x` and corrections
`c(x) ∈ B ⊗ 𝔭`. A representation `V` of `𝔭` gives an action of `𝔤` on `B ⊗ V`, by
`T_x = D_x ⊗ 1 + c(x)`; it is the action of `𝔤` on the sections over the chart of the homogeneous
bundle of `V`. A character `χ` of `𝔭` gives an action on `B` by the first-order differential
operators `T_x f = D_x f + χ_B(c(x)) f`.

For `P` the opposite Borel subgroup and `χ` a weight, this is the action of `𝔤` by first-order
differential operators on the functions of the big cell with its Cartan correction, which underlies
the Wakimoto modules.

## Main definitions

* `LieSubalgebra.IsHomogeneousChart.sectionRep`: the action of `𝔤` on `B ⊗ V`.
* `LieSubalgebra.IsHomogeneousChart.characterRep`: the action of `𝔤` on `B` by first-order
  operators.

## Main results

* `LieSubalgebra.IsHomogeneousChart.sectionRep_smul`: `T_x (b • m) = b • T_x m + D_x b • m`.
* `LieSubalgebra.IsHomogeneousChart.characterRep_apply_one`: the value of `T_x` at `1` is the
  correction.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §5.2.
-/

public section

open scoped TensorProduct
open TauCeti LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieSubalgebra.IsHomogeneousChart

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [CommRing B] [Algebra R B]
  {𝔭 : LieSubalgebra R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  {g : WithConv (H →ₐ[R] B)} (hg : IsHomogeneousChart 𝔭 g)

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

section Module

variable (V : Type*) [AddCommGroup V] [Module R V] [LieRingModule 𝔭 V] [LieModule R 𝔭 V]

/-- **The action of `𝔤` on the sections over a chart** of the homogeneous bundle of a
representation `V` of `𝔭`: `x` acts on `B ⊗ V` by `T_x = D_x ⊗ 1 + c(x)`. -/
noncomputable def sectionRep : 𝔤 →ₗ⁅R⁆ Module.End R (B ⊗[R] V) :=
  (Lie.Derivation.extendScalarsRep R B 𝔭 V).comp hg.toSemiDirectSum

@[simp]
theorem sectionRep_apply (x : 𝔤) (m : B ⊗[R] V) :
    hg.sectionRep V x m =
      ⁅hg.correction x, m⁆ + (hg.vectorField x : B →ₗ[R] B).rTensor V m := by
  rw [sectionRep, LieHom.comp_apply, Lie.Derivation.extendScalarsRep_apply, toSemiDirectSum_left,
    toSemiDirectSum_right]

/-- The operators `T_x` are first-order: `T_x (b • m) = b • T_x m + D_x b • m`. -/
theorem sectionRep_smul (x : 𝔤) (b : B) (m : B ⊗[R] V) :
    hg.sectionRep V x (b • m) = b • hg.sectionRep V x m + hg.vectorField x b • m := by
  have h : (hg.vectorField x : B →ₗ[R] B).rTensor V (b • m) =
      b • (hg.vectorField x : B →ₗ[R] B).rTensor V m + hg.vectorField x b • m := by
    induction m with
    | add m m' h h' => simp only [smul_add, map_add, h, h']; abel
    | tmul b' v => simp [TensorProduct.smul_tmul', TensorProduct.add_tmul, mul_comm]
  rw [sectionRep_apply, sectionRep_apply, h, lie_smul b (hg.correction x) m, smul_add,
    add_assoc]

end Module

/-- **The action of `𝔤` on the functions of a chart by first-order differential operators**,
corrected by a character `χ` of `𝔭`: `x` acts by `T_x f = D_x f + χ_B(c(x)) f`. -/
noncomputable def characterRep (χ : LieCharacter R 𝔭) : 𝔤 →ₗ⁅R⁆ Module.End R B :=
  (χ.extendScalarsRep).comp hg.toSemiDirectSum

@[simp]
theorem characterRep_apply (χ : LieCharacter R 𝔭) (x : 𝔤) (f : B) :
    hg.characterRep χ x f =
      χ.baseChange B (hg.correction x) * f + hg.vectorField x f := by
  rw [characterRep, LieHom.comp_apply, LieCharacter.extendScalarsRep_apply, toSemiDirectSum_left,
    toSemiDirectSum_right]

/-- The value at `1` of the operator of `x` is the correction of `x`, evaluated on `χ`. -/
theorem characterRep_apply_one (χ : LieCharacter R 𝔭) (x : 𝔤) :
    hg.characterRep χ x 1 = χ.baseChange B (hg.correction x) := by
  simp

end LieSubalgebra.IsHomogeneousChart
