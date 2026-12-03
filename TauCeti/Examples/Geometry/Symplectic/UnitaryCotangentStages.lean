/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.ReducedSpace
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Determinant

/-!
# Examples: the first stage of reducing `T*U(n)` by `U(n)` through `SU(n)`

The unitary group `U(n)` acts on its cotangent bundle `T*U(n)` by the cotangent lift of left
multiplication, and so does its normal subgroup `SU(n)`, the kernel of the determinant
`det : U(n) → U(1)`. Reduction in stages first reduces `T*U(n)` by `SU(n)` at zero. This file
identifies that first stage:

`T*U(n) //₀ SU(n) ≅ T*U(1)`,

by a diffeomorphism sending the orbit of a covector `p` at `g` in the zero level of the `SU(n)`
moment map to the covector `p'` at `det g` with `p = p' ∘ d(det)_g`, pulling the canonical
symplectic form of `T*U(1)` back to the reduced symplectic form and the Liouville form of `T*U(1)`
back to the descended Liouville form of `T*U(n)`
(`TauCeti.Examples.UnitaryCotangentStages.exists_diffeomorph_reducedSpace_specialUnitaryGroup`).
For `n = 2` the reduced space has dimension `8 - 2 · 3 = 2`.

The cotangent moment map of `SU(n)` is coadjoint equivariant and every value is regular, since
`SU(n)` acts freely on `U(n)`
(`TauCeti.Examples.UnitaryCotangentStages.isEquivariantMomentMap_specialUnitaryGroup`,
`TauCeti.Examples.UnitaryCotangentStages.differential_momentMap_specialUnitaryGroup_surjective`).
The determinant is a surjective submersion whose fibres are the `SU(n)`-orbits
(`Matrix.UnitaryGroup.isSubmersion_detCircle`, `Matrix.UnitaryGroup.detCircle_eq_detCircle_iff`),
so cotangent reduction at zero along a submersion presenting the orbit space
(`TauCeti.CotangentBundle.exists_diffeomorph_quotientMk_eq_reductionMap`) applies with the circle
`U(1)` in place of the homogeneous space `U(n) ⧸ SU(n)`.

## References

* Jerrold Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor Ratiu,
  *Hamiltonian Reduction by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 2
  (cotangent bundle reduction at zero) and Chapter 5 (reduction by a normal subgroup).
-/

public section

noncomputable section

open Function Manifold Module Matrix
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Examples.UnitaryCotangentStages

open CotangentBundle

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The cotangent lift of the action of `SU(n)` on `U(n)` by left multiplication is Hamiltonian,
with the cotangent moment map `⟨μ(g, p), ξ⟩ = p(ξ_U(n)(g))`. -/
theorem isEquivariantMomentMap_specialUnitaryGroup :
    (symplecticForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).IsEquivariantMomentMap
      (momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)) :=
  isEquivariantMomentMap_momentMap

/-- Every value of the moment map of `SU(n)` on `T*U(n)` is regular, since `SU(n)` acts freely on
`U(n)`. -/
theorem differential_momentMap_specialUnitaryGroup_surjective
    (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :
    Surjective ((isEquivariantMomentMap_specialUnitaryGroup n).differential z) :=
  differential_momentMap_surjective (isEquivariantMomentMap_specialUnitaryGroup n) z

/-! ### The action of the coadjoint stabilizer on the zero level

Instance search for the action of the coadjoint stabilizer of `0` on the zero level tries the
actions of the ambient matrices first and exhausts its budget on these large types, so the
action and its freeness are supplied directly. -/

/-- The coadjoint stabilizer of `0` acts on the zero level by restricting the action of `SU(n)`. -/
scoped instance (priority := high) : SMul ((Lie.coadjointRepresentation ℝ
      (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
    ((isEquivariantMomentMap_specialUnitaryGroup n).levelSubMulAction 0) :=
  @SubMulAction.instSMulSubtypeMem _ _ Subgroup.instMulActionSubtypeMem.toSMul
    ((isEquivariantMomentMap_specialUnitaryGroup n).levelSubMulAction 0)

/-- The coadjoint stabilizer of `0` acts on the zero level by restricting the action of `SU(n)`. -/
scoped instance (priority := high) : MulAction ((Lie.coadjointRepresentation ℝ
      (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
    ((isEquivariantMomentMap_specialUnitaryGroup n).levelSubMulAction 0) :=
  SubMulAction.mulAction _

/-- The coadjoint stabilizer of `0` acts freely on the zero level. -/
scoped instance : IsCancelSMul ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
      (specialUnitaryGroup n ℂ)).stabilizer 0)
    ((isEquivariantMomentMap_specialUnitaryGroup n).levelSubMulAction 0) where
  left_cancel' a z z' h := Subtype.ext (IsCancelSMul.left_cancel (a : specialUnitaryGroup n ℂ)
    (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) z'
    ((@SubMulAction.val_smul _ _ Subgroup.instMulActionSubtypeMem.toSMul _ a z).symm.trans
      ((congrArg Subtype.val h).trans
        (@SubMulAction.val_smul _ _ Subgroup.instMulActionSubtypeMem.toSMul _ a z'))))
  right_cancel' a b z h := Subtype.ext (IsCancelSMul.right_cancel (a : specialUnitaryGroup n ℂ)
    (b : specialUnitaryGroup n ℂ)
    (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ))
    ((@SubMulAction.val_smul _ _ Subgroup.instMulActionSubtypeMem.toSMul _ a z).symm.trans
      ((congrArg Subtype.val h).trans
        (@SubMulAction.val_smul _ _ Subgroup.instMulActionSubtypeMem.toSMul _ b z))))

/-! ### The first stage -/

/-- **The first stage of reducing `T*U(n)` by `U(n)` in stages: `T*U(n) //₀ SU(n) ≅ T*U(1)`.**
For a nonempty index type, the Marsden–Weinstein–Meyer reduced space `μ⁻¹(0) / SU(n)` of the
cotangent bundle of `U(n)` by `SU(n)` at zero, with the atlas built from any Lie group structure
`d` on the coadjoint stabilizer of `0`, is diffeomorphic to the cotangent bundle of the circle
`U(1)`. For every form `η` with `π^* η = i^* ω` (the reduced symplectic form), there is a
diffeomorphism `Φ` that

* sends the orbit of a covector `p` at `g` in the zero level to the covector `p'` at `det g` with
  `p = p' ∘ d(det)_g` (`TauCeti.CotangentBundle.reductionMap` along the determinant);
* pulls the canonical symplectic form of `T*U(1)` back to `η`;
* pulls the Liouville form of `T*U(1)` back to a form whose pullback to the zero level is the
  restriction of the Liouville form of `T*U(n)`.

The statement is that of `TauCeti.CotangentBundle.exists_diffeomorph_quotientMk_eq_reductionMap`
for the determinant. It is taken from that instance (`type_of%`), since elaborating the restated
signature for these large types exceeds the default heartbeat budget. -/
theorem exists_diffeomorph_reducedSpace_specialUnitaryGroup [Nonempty n] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (d : Lie.EmbeddedLieSubgroupData (specialUnitaryGroup.model n ℂ)
      ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
        (specialUnitaryGroup n ℂ)).stabilizer 0) F) :
    type_of% (exists_diffeomorph_quotientMk_eq_reductionMap
      (isEquivariantMomentMap_specialUnitaryGroup n)
      (fun z _ ↦ differential_momentMap_specialUnitaryGroup_surjective z) rfl d
      UnitaryGroup.isSubmersion_detCircle UnitaryGroup.detCircle_surjective
      fun _ _ ↦ UnitaryGroup.detCircle_eq_detCircle_iff) :=
  exists_diffeomorph_quotientMk_eq_reductionMap (isEquivariantMomentMap_specialUnitaryGroup n)
    (fun z _ ↦ differential_momentMap_specialUnitaryGroup_surjective z) rfl d
    UnitaryGroup.isSubmersion_detCircle UnitaryGroup.detCircle_surjective
    fun _ _ ↦ UnitaryGroup.detCircle_eq_detCircle_iff

end TauCeti.Examples.UnitaryCotangentStages
