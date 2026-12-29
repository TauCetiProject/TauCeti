/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import TauCeti.Algebra.Lie.Derivation.Center
public import TauCeti.Algebra.Lie.Derivation.Continuous
public import TauCeti.Algebra.Lie.Quotient

/-!
# The action of continuous outer derivations on the center

Restriction of an associative-algebra derivation to the center kills inner derivations.
Consequently the continuous outer derivations act on the center by ordinary commutative
algebra derivations. This is the canonical action used to read the infinitesimal motion of a
central character from an outer class, without choosing its representative.

`ContinuousOuterDerivation.restrictCenter` is a Lie algebra homomorphism, so its action respects
commutators as well as addition and scalars. Each resulting derivation of the center is
continuous. For each central element, evaluation is also continuous in the outer class with
its quotient topology. No separation assumption on the quotient is needed: the construction
uses the actual image of inner derivations, not its closure.

This anchor is linear over the center and satisfies the Lie–Rinehart coefficient identity
`⁅D, z • E⁆ = z • ⁅D, E⁆ + restrictCenter R A D z • E`, so the continuous outer derivations form a
Lie–Rinehart algebra over the center (`ContinuousOuterDerivation.instLieRinehartAlgebraCenter`).
These identities allow central coefficients in infinitesimal module deformations; they do
not assert that derivations are linear over the center. For a morphism `θ` of Lie–Rinehart algebras
to the continuous outer derivations, a derivation which represents `θ x` acts on the image of the
coefficient algebra through the anchor of `x` (`LieRinehartAlgebra.Hom.restrictCenter_of_mkQ_eq`).

The construction combines `derivationLieAlgebra.restrictCenter`, the quotient by the actual
inner image, and the universal property `LieIdeal.liftQ`.

## References

* N. Jacobson, *Lie Algebras* (1962), Chapter I, §2, for restriction to the center.
* E. Frenkel, *Langlands Correspondence for Loop Groups* (2007), for the action of outer
  derivations on central characters in the critical-level setting.
* G. S. Rinehart, *Differential forms on general commutative algebras*, Transactions of the
  American Mathematical Society 108 (1963), 195–222.
-/

public section

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousConstSMul R A]

open Topology

namespace continuousDerivationLieAlgebra

variable {R A}

/-- The restriction to the center of a continuous derivation is continuous. -/
@[fun_prop]
theorem continuous_restrictCenter (D : continuousDerivationLieAlgebra R A) :
    Continuous (derivationLieAlgebra.restrictCenter R A (D : derivationLieAlgebra R A)) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  simpa only [Function.comp_def, derivationLieAlgebra.coe_restrictCenter_apply] using
    (continuous D).comp continuous_subtypeVal

/-- Evaluation of the restricted derivation is continuous in the topology of pointwise
convergence on continuous derivations. -/
@[fun_prop]
theorem continuous_restrictCenter_apply (z : Subalgebra.center R A) :
    Continuous fun D : continuousDerivationLieAlgebra R A =>
      derivationLieAlgebra.restrictCenter R A (D : derivationLieAlgebra R A) z := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  simpa only [Function.comp_def, derivationLieAlgebra.coe_restrictCenter_apply] using
    continuous_apply (R := R) (z : A)

end continuousDerivationLieAlgebra

variable [SeparatelyContinuousMul A]

namespace ContinuousOuterDerivation

/-- Continuous outer derivations act on the center by ordinary derivations. Inner derivations
vanish on the center, so restriction descends through their actual image. -/
def restrictCenter : ContinuousOuterDerivation R A →ₗ⁅R⁆
    Derivation R (Subalgebra.center R A) (Subalgebra.center R A) :=
  (continuousInnerDerivation R : A →ₗ⁅R⁆ continuousDerivationLieAlgebra R A).idealRange.liftQ
    ((derivationLieAlgebra.restrictCenter R A).comp
      (continuousDerivationLieAlgebra R A).incl) (by
      intro D hD
      obtain ⟨b, rfl⟩ := mem_continuousInnerDerivation_idealRange_iff.mp hD
      simpa only [LieHom.mem_ker, LieHom.comp_apply, LieSubalgebra.coe_incl,
        coe_continuousInnerDerivation] using
          derivationLieAlgebra.restrictCenter_innerDerivation (R := R) b)

variable {R A}

/-- Restricting an outer class to the center is restriction of any continuous representative. -/
@[simp↓]
theorem restrictCenter_mkQ (D : continuousDerivationLieAlgebra R A) :
    restrictCenter R A (LieIdeal.mkQ _ D) =
      derivationLieAlgebra.restrictCenter R A (D : derivationLieAlgebra R A) := by
  unfold restrictCenter
  exact LieHom.congr_fun (LieIdeal.liftQ_mkQ _ _ _) D

/-- The derivation of the center defined by an outer class is continuous. -/
@[fun_prop]
theorem continuous_restrictCenter (D : ContinuousOuterDerivation R A) :
    Continuous (restrictCenter R A D) := by
  obtain ⟨D, rfl⟩ := LieIdeal.surjective_mkQ
    (continuousInnerDerivation R : A →ₗ⁅R⁆ continuousDerivationLieAlgebra R A).idealRange D
  rw [restrictCenter_mkQ]
  exact continuousDerivationLieAlgebra.continuous_restrictCenter D

/-- At each central element, the action depends continuously on the outer class. This uses
the quotient topology, not a Hausdorff quotient or the closure of the inner image. -/
@[fun_prop]
theorem continuous_restrictCenter_apply (z : Subalgebra.center R A) :
    Continuous fun D : ContinuousOuterDerivation R A => restrictCenter R A D z := by
  apply (LieIdeal.isOpenQuotientMap_mkQ
    (continuousInnerDerivation R : A →ₗ⁅R⁆ continuousDerivationLieAlgebra R A).idealRange
      ).isQuotientMap.continuous_iff.mpr
  simpa only [Function.comp_def, restrictCenter_mkQ] using
    continuousDerivationLieAlgebra.continuous_restrictCenter_apply (R := R) z

/-- The anchor on outer derivations is linear over the center. -/
@[simp]
theorem restrictCenter_center_smul (z : Subalgebra.center R A)
    (D : ContinuousOuterDerivation R A) :
    restrictCenter R A (z • D) = z • restrictCenter R A D := by
  obtain ⟨D, rfl⟩ := LieIdeal.surjective_mkQ
    (continuousInnerDerivation R : A →ₗ⁅R⁆ continuousDerivationLieAlgebra R A).idealRange D
  rw [← mkQ_center_smul, restrictCenter_mkQ, restrictCenter_mkQ]
  exact derivationLieAlgebra.restrictCenter_center_smul z _

/-- The Lie–Rinehart identity descends to the quotient by the actual inner image. -/
theorem lie_center_smul (D E : ContinuousOuterDerivation R A) (z : Subalgebra.center R A) :
    ⁅D, z • E⁆ = z • ⁅D, E⁆ + restrictCenter R A D z • E := by
  obtain ⟨D, rfl⟩ := LieIdeal.surjective_mkQ
    (continuousInnerDerivation R : A →ₗ⁅R⁆ continuousDerivationLieAlgebra R A).idealRange D
  obtain ⟨E, rfl⟩ := LieIdeal.surjective_mkQ
    (continuousInnerDerivation R : A →ₗ⁅R⁆ continuousDerivationLieAlgebra R A).idealRange E
  simpa only [map_add, mkQ_center_smul, LieHom.map_lie, restrictCenter_mkQ] using
    congrArg (LieIdeal.mkQ (continuousInnerDerivation R :
      A →ₗ⁅R⁆ continuousDerivationLieAlgebra R A).idealRange)
      (continuousDerivationLieAlgebra.lie_center_smul D E z)

-- The additive group of the center is spelled out through its commutative ring structure, as in
-- the statement of `LieRinehartRing`; instance search would find the one of a subalgebra.
/-- Continuous outer derivations act on the center through `restrictCenter`. -/
instance instLieRingModuleCenter :
    @LieRingModule (ContinuousOuterDerivation R A) (Subalgebra.center R A) _
      CommRing.toRing.toAddCommGroup :=
  LieRingModule.compLieHom _ (restrictCenter R A)

/-- The action of an outer derivation on the center is given by `restrictCenter`. -/
@[simp]
theorem lie_center_apply (D : ContinuousOuterDerivation R A) (z : Subalgebra.center R A) :
    ⁅D, z⁆ = restrictCenter R A D z :=
  (rfl)

/-- The brackets and scalar multiplications of the center and the continuous outer derivations
satisfy the Lie–Rinehart identities. -/
instance instLieRinehartRingCenter :
    LieRinehartRing (Subalgebra.center R A) (ContinuousOuterDerivation R A) where
  lie_smul_eq_mul' z w D := by simp
  leibniz_mul_right' D z w := by simp [mul_comm w]
  leibniz_smul_right' D E z := by rw [lie_center_smul, lie_center_apply]

/-- **Continuous outer derivations form a Lie–Rinehart algebra over the center**, with anchor the
restriction to the center. -/
instance instLieRinehartAlgebraCenter :
    LieRinehartAlgebra R (Subalgebra.center R A) (ContinuousOuterDerivation R A) where
  smul_assoc r z D := by
    obtain ⟨D, rfl⟩ := LieIdeal.surjective_mkQ _ D
    rw [← mkQ_center_smul, ← mkQ_center_smul, ← map_smul]
    congr 1
    ext a
    simp
  smul_lie r D z := by simp
  lie_smul r D z := by simp

/-- The anchor of the Lie–Rinehart algebra of continuous outer derivations is the restriction to
the center. -/
@[simp]
theorem anchor_apply_eq_restrictCenter (D : ContinuousOuterDerivation R A) :
    LieRinehartAlgebra.anchor R (Subalgebra.center R A) (ContinuousOuterDerivation R A) D =
      restrictCenter R A D := by
  ext z
  simp

end ContinuousOuterDerivation

end TauCeti

namespace LieRinehartAlgebra.Hom

open TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Let `θ` be a morphism of Lie–Rinehart algebras to the continuous outer derivations of `A`, over
a homomorphism `σ` to the center. A continuous derivation of `A` which represents `θ x` acts on the
central elements `σ f` through the action of `x` on `f`. -/
theorem restrictCenter_of_mkQ_eq {R A C T : Type*} [CommRing R] [Ring A] [Algebra R A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]
    [SeparatelyContinuousMul A] [CommRing C] [Algebra R C] [LieRing T] [Module C T]
    [LieRingModule T C] [LieAlgebra R T] {σ : C →ₐ[R] Subalgebra.center R A}
    {θ : LieRinehartAlgebra.Hom σ T (ContinuousOuterDerivation R A)} {x : T}
    {D : continuousDerivationLieAlgebra R A}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation R A) = θ x) (f : C) :
    derivationLieAlgebra.restrictCenter R A D (σ f) = σ ⁅x, f⁆ := by
  rw [← ContinuousOuterDerivation.restrictCenter_mkQ, hD, θ.apply_lie,
    ContinuousOuterDerivation.lie_center_apply]

end LieRinehartAlgebra.Hom
