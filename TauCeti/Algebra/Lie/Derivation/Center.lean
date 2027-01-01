/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Restricting associative-algebra derivations to the center

Every derivation of an associative algebra preserves its center. Restriction is a Lie algebra
homomorphism to the ordinary derivations of the commutative center, and inner derivations are
in its kernel. Thus an outer derivation has a well-defined action on central characters.
Derivations also form a module over the center by pointwise multiplication of their values.

## References

* N. Jacobson, *Lie Algebras* (1962), Chapter I, §2.
-/

public section

namespace TauCeti.derivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Derivations of an associative algebra preserve its center. -/
theorem map_mem_center (D : derivationLieAlgebra R A) {z : A}
    (hz : z ∈ Subalgebra.center R A) :
    (D : Module.End R A) z ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro a
  have h := congrArg (D : Module.End R A) (hz a)
  simp only [leibniz] at h
  rw [hz ((D : Module.End R A) a), add_comm ((D : Module.End R A) z * a)] at h
  exact add_left_cancel h

variable (R A) in
/-- Restriction to the center, as a homomorphism of Lie algebras. -/
def restrictCenter : derivationLieAlgebra R A →ₗ⁅R⁆
    Derivation R (Subalgebra.center R A) (Subalgebra.center R A) where
  toFun D :=
    { toLinearMap :=
        { toFun z := ⟨(D : Module.End R A) z, map_mem_center D z.property⟩
          map_add' x y := Subtype.ext (map_add (D : Module.End R A) (x : A) (y : A))
          map_smul' r x := Subtype.ext (map_smul (D : Module.End R A) r (x : A)) }
      map_one_eq_zero' := Subtype.ext (apply_one_eq_zero D)
      leibniz' x y := Subtype.ext <| by
        dsimp
        rw [leibniz, Subalgebra.mem_center_iff.mp y.property ((D : Module.End R A) x),
          add_comm] }
  map_add' D E := by ext z; rfl
  map_smul' r D := by ext z; rfl
  map_lie' {D E} := by ext z; rfl

/-- Restriction evaluates by applying the original derivation. -/
@[simp]
theorem coe_restrictCenter_apply (D : derivationLieAlgebra R A) (z : Subalgebra.center R A) :
    (restrictCenter R A D z : A) = (D : Module.End R A) z :=
  (rfl)

/-- Inner derivations vanish on the center. -/
@[simp]
theorem restrictCenter_innerDerivation (b : A) :
    restrictCenter R A (innerDerivation R b) = 0 := by
  ext z
  simp only [coe_restrictCenter_apply, coe_innerDerivation, LieAlgebra.ad_apply,
    Ring.lie_def, _root_.zero_apply, ZeroMemClass.coe_zero]
  exact sub_eq_zero.mpr (Subalgebra.mem_center_iff.mp z.property b)

/-- The restriction to the center does not change when an inner derivation is added. -/
theorem restrictCenter_add_innerDerivation (D : derivationLieAlgebra R A) (b : A) :
    restrictCenter R A (D + innerDerivation R b) = restrictCenter R A D := by
  rw [map_add, restrictCenter_innerDerivation, add_zero]

/-- Central multiplication of the values of a derivation is again a derivation. -/
instance instSMulCenter : SMul (Subalgebra.center R A) (derivationLieAlgebra R A) where
  smul z D := ⟨(z : A) • (D : Module.End R A), mem_derivationLieAlgebra.mpr fun a b => by
    simp only [LinearMap.smul_apply, leibniz, smul_eq_mul, mul_add]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, ← Subalgebra.mem_center_iff.mp z.property a, mul_assoc]⟩

/-- The center acts on derivations by pointwise multiplication. -/
@[simp]
theorem center_smul_apply (z : Subalgebra.center R A) (D : derivationLieAlgebra R A) (a : A) :
    ((z • D : derivationLieAlgebra R A) : Module.End R A) a = (z : A) * (D : Module.End R A) a :=
  (rfl)

/-- Derivations are a module over the center, even when they are not center-linear. -/
instance instModuleCenter : Module (Subalgebra.center R A) (derivationLieAlgebra R A) := by
  letI : Module (Subalgebra.center R A) (Module.End R A) :=
    Module.compHom (Module.End R A) (Subalgebra.center R A).val.toRingHom
  exact Function.Injective.module _
    (derivationLieAlgebra R A).toSubmodule.subtype.toAddMonoidHom
    Subtype.val_injective (fun _ _ => rfl)

/-- Multiplying an inner derivation by a central element gives an actual inner derivation. -/
@[simp]
theorem center_smul_innerDerivation (z : Subalgebra.center R A) (b : A) :
    z • innerDerivation R b = innerDerivation R ((z : A) * b) := by
  ext a
  simp only [center_smul_apply, coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
  simp only [mul_sub, ← mul_assoc, Subalgebra.mem_center_iff.mp z.property a]

/-- The bracket is a derivation in a central coefficient, with anchor given by restriction
of the first derivation to the center. In particular it is not generally center-bilinear. -/
theorem lie_center_smul (D E : derivationLieAlgebra R A) (z : Subalgebra.center R A) :
    ⁅D, z • E⁆ = z • ⁅D, E⁆ + restrictCenter R A D z • E := by
  apply Subtype.ext
  ext a
  simp [LieSubalgebra.coe_bracket, Ring.lie_def, mul_apply_eq_comp,
    center_smul_apply, leibniz, mul_sub]
  abel

/-- Restriction to the center respects central multiplication. -/
@[simp]
theorem restrictCenter_center_smul (z : Subalgebra.center R A) (D : derivationLieAlgebra R A) :
    restrictCenter R A (z • D) = z • restrictCenter R A D := by
  ext w
  rfl

end TauCeti.derivationLieAlgebra
