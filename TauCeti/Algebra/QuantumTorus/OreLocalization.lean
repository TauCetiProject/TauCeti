/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Bar
public import TauCeti.Algebra.Group.UniqueProds.TorsionFree
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Ore
public import TauCeti.RingTheory.OreLocalization.Ring

/-!
# Bar on the skew field of a quantum torus

For a quantum torus over a domain with a torsion-free exponent group, a compatible scalar
automorphism defines a bar anti-automorphism of the Ore skew field.
-/

public section

open nonZeroDivisors OreLocalization

namespace TauCeti.QuantumTorus

variable {R L : Type*} [CommRing R] [IsDomain R] [AddCommGroup L] [Module.IsTorsionFree ℤ L]
  {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L}

local notation "T" => QuantumTorus R L u Λ
local notation "F" => OreLocalization T⁰ T

variable (u Λ)

/-- The canonical bar anti-automorphism on the skew field of fractions of
`QuantumTorus R L u Λ`. -/
noncomputable def oreBarRingEquiv (σ : R ≃+* R)
    (hσu : BarCondition σ u Λ) : F ≃+* Fᵐᵒᵖ :=
  (QuantumTorus.barRingEquiv σ hσu).oreLocalizationOp
    (QuantumTorus.barRingEquiv σ hσu).unop_mem_nonZeroDivisors_iff

/-- The unopped bar map on the skew field of fractions of `QuantumTorus R L u Λ`. -/
noncomputable def oreBar (σ : R ≃+* R)
    (hσu : BarCondition σ u Λ) (x : F) : F :=
  MulOpposite.unop (oreBarRingEquiv u Λ σ hσu x)

variable {u Λ} {σ : R ≃+* R} (hσu : QuantumTorus.BarCondition σ u Λ)

theorem oreBar_def (x : F) :
    oreBar u Λ σ hσu x = MulOpposite.unop (oreBarRingEquiv u Λ σ hσu x) :=
  (rfl)

@[simp]
theorem op_oreBar (x : F) :
    MulOpposite.op (oreBar u Λ σ hσu x) = oreBarRingEquiv u Λ σ hσu x :=
  MulOpposite.op_unop _

/-- The bar sends a left fraction to a right fraction of the barred numerator and denominator. -/
theorem oreBar_oreDiv (f : QuantumTorus R L u Λ) (s : T⁰) :
    oreBar u Λ σ hσu (f /ₒ s) =
      (QuantumTorus.bar σ.toRingHom hσu f /ₒ 1) *
        (1 /ₒ (⟨QuantumTorus.bar σ.toRingHom hσu s, by
          simpa only [barRingEquiv_apply, MulOpposite.unop_op] using
            ((QuantumTorus.barRingEquiv σ hσu).unop_mem_nonZeroDivisors_iff s).mpr s.property⟩ :
          T⁰)) := by
  simpa only [oreBar, oreBarRingEquiv, barRingEquiv_apply, MulOpposite.unop_op] using
    congrArg MulOpposite.unop (RingEquiv.oreLocalizationOp_oreDiv (barRingEquiv σ hσu)
      (barRingEquiv σ hσu).unop_mem_nonZeroDivisors_iff f s)

@[simp]
theorem oreBarRingEquiv_oreDiv_one (f : QuantumTorus R L u Λ) :
    oreBarRingEquiv u Λ σ hσu (f /ₒ 1) =
      MulOpposite.op (QuantumTorus.bar σ.toRingHom hσu f /ₒ 1) := by
  rw [oreBarRingEquiv, RingEquiv.oreLocalizationOp_oreDiv_one,
    QuantumTorus.barRingEquiv_apply, MulOpposite.unop_op]

@[simp]
theorem oreBar_oreDiv_one (f : QuantumTorus R L u Λ) :
    oreBar u Λ σ hσu (f /ₒ 1) = QuantumTorus.bar σ.toRingHom hσu f /ₒ 1 := by
  rw [oreBar_def, oreBarRingEquiv_oreDiv_one, MulOpposite.unop_op]

@[simp]
theorem oreBar_algebraMap (r : R) :
    oreBar u Λ σ hσu (algebraMap R F r) = algebraMap R F (σ r) := by
  have h (t : R) : algebraMap R F t = algebraMap R T t /ₒ 1 := by
    rw [← numeratorHom_apply, ← numeratorAlgHom_apply R (S := T⁰)]
    exact ((numeratorAlgHom R (S := T⁰)).commutes t).symm
  rw [h r, oreBar_oreDiv_one, QuantumTorus.bar_algebraMap (σ := σ.toRingHom) hσu r]
  exact (h (σ r)).symm

@[simp]
theorem oreBarRingEquiv_algebraMap (r : R) :
    oreBarRingEquiv u Λ σ hσu (algebraMap R F r) = algebraMap R Fᵐᵒᵖ (σ r) := by
  rw [← op_oreBar, oreBar_algebraMap, MulOpposite.algebraMap_apply]

@[simp]
theorem oreBar_one : oreBar u Λ σ hσu 1 = 1 :=
  congrArg MulOpposite.unop (oreBarRingEquiv u Λ σ hσu).map_one

@[simp]
theorem oreBar_zero : oreBar u Λ σ hσu 0 = 0 :=
  congrArg MulOpposite.unop (oreBarRingEquiv u Λ σ hσu).map_zero

@[simp]
theorem oreBar_mul (x y : F) :
    oreBar u Λ σ hσu (x * y) = oreBar u Λ σ hσu y * oreBar u Λ σ hσu x := by
  simp only [oreBar_def, map_mul, MulOpposite.unop_mul]

@[simp]
theorem oreBar_smul (r : R) (x : F) :
    oreBar u Λ σ hσu (r • x) = σ r • oreBar u Λ σ hσu x := by
  rw [Algebra.smul_def, oreBar_mul, oreBar_algebraMap, ← Algebra.commutes, ← Algebra.smul_def]

@[simp]
theorem oreBar_add (x y : F) :
    oreBar u Λ σ hσu (x + y) = oreBar u Λ σ hσu x + oreBar u Λ σ hσu y :=
  congrArg MulOpposite.unop ((oreBarRingEquiv u Λ σ hσu).map_add x y)

/-- The extension of a bar followed by the extension of a bar along an inverse scalar map
is the identity. -/
theorem oreBar_oreBar_of_comp {τ : R ≃+* R} (hτu : BarCondition τ u Λ)
    (hcomp : ∀ r, τ (σ r) = r) (x : F) :
    oreBar u Λ τ hτu (oreBar u Λ σ hσu x) = x := by
  refine RingEquiv.unop_oreLocalizationOp_unop_oreLocalizationOp
    (barRingEquiv σ hσu) (barRingEquiv τ hτu)
    (barRingEquiv σ hσu).unop_mem_nonZeroDivisors_iff
    (barRingEquiv τ hτu).unop_mem_nonZeroDivisors_iff ?_ x
  intro f
  simp only [barRingEquiv_apply, MulOpposite.unop_op]
  exact bar_bar_of_comp (σ := σ.toRingHom) (τ := τ.toRingHom) hσu hτu hcomp f

/-- The fraction bar squares to the identity when the scalar automorphism does. -/
@[simp]
theorem oreBar_oreBar (hσ : Function.Involutive σ) (x : F) :
    oreBar u Λ σ hσu (oreBar u Λ σ hσu x) = x :=
  oreBar_oreBar_of_comp hσu hσu hσ x

/-- The inverse fraction bar is the unopped bar for the inverse scalar automorphism. -/
@[simp]
theorem oreBarRingEquiv_symm_apply (x : Fᵐᵒᵖ) :
    (oreBarRingEquiv u Λ σ hσu).symm x =
      oreBar u Λ σ.symm (barCondition_symm hσu) (MulOpposite.unop x) := by
  apply (oreBarRingEquiv u Λ σ hσu).injective
  rw [RingEquiv.apply_symm_apply, ← op_oreBar]
  have h := oreBar_oreBar_of_comp (QuantumTorus.barCondition_symm hσu) hσu
    σ.apply_symm_apply (MulOpposite.unop x)
  exact ((congrArg MulOpposite.op h).trans (MulOpposite.op_unop x)).symm

end TauCeti.QuantumTorus
