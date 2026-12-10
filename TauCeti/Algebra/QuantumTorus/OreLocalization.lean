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

The bar anti-automorphism extends to the Ore skew field of a quantum torus over a domain.
-/

public section

open nonZeroDivisors OreLocalization

namespace TauCeti.QuantumTorus

variable {R L : Type*} [CommRing R] [IsDomain R] [AddCommGroup L] [Module.IsTorsionFree ℤ L]
  {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L}

/-- The canonical bar anti-automorphism on the skew field of fractions of
`QuantumTorus R L u Λ`. -/
noncomputable def oreBarRingEquiv (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ) :
    OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ) ≃+*
      (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ))ᵐᵒᵖ :=
  OreLocalization.ringEquivOp (QuantumTorus.barRingEquiv σ hσu)
    (QuantumTorus.barRingEquiv σ hσu).unop_mem_nonZeroDivisors_iff

/-- The unopped bar map on the skew field of fractions of `QuantumTorus R L u Λ`. -/
noncomputable def oreBar (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u Λ)
    (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ) :=
  MulOpposite.unop (oreBarRingEquiv u Λ σ hσu x)

variable {σ : R ≃+* R} (hσu : QuantumTorus.BarCondition σ u Λ)

theorem oreBar_def (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    oreBar u Λ σ hσu x = MulOpposite.unop (oreBarRingEquiv u Λ σ hσu x) :=
  (rfl)

@[simp]
theorem op_oreBar (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    MulOpposite.op (oreBar u Λ σ hσu x) = oreBarRingEquiv u Λ σ hσu x :=
  MulOpposite.op_unop _

/-- The bar sends a left fraction to a right fraction of the barred numerator and denominator. -/
theorem oreBar_oreDiv (f : QuantumTorus R L u Λ) (s : (QuantumTorus R L u Λ)⁰) :
    oreBar u Λ σ hσu (f /ₒ s) =
      (QuantumTorus.bar σ.toRingHom hσu f /ₒ 1) *
        (1 /ₒ (⟨QuantumTorus.bar σ.toRingHom hσu s, by
          simpa only [barRingEquiv_apply, MulOpposite.unop_op] using
            ((QuantumTorus.barRingEquiv σ hσu).unop_mem_nonZeroDivisors_iff s).2 s.property⟩ :
          (QuantumTorus R L u Λ)⁰)) := by
  simpa only [oreBar, oreBarRingEquiv, barRingEquiv_apply, MulOpposite.unop_op] using
    congrArg MulOpposite.unop (OreLocalization.ringEquivOp_oreDiv (barRingEquiv σ hσu)
      (barRingEquiv σ hσu).unop_mem_nonZeroDivisors_iff f s)

/-- The bundled fraction bar sends a left fraction to the opposite of the barred right fraction. -/
theorem oreBarRingEquiv_oreDiv (f : QuantumTorus R L u Λ) (s : (QuantumTorus R L u Λ)⁰) :
    oreBarRingEquiv u Λ σ hσu (f /ₒ s) =
      MulOpposite.op ((QuantumTorus.bar σ.toRingHom hσu f /ₒ 1) *
        (1 /ₒ (⟨QuantumTorus.bar σ.toRingHom hσu s, by
          simpa only [barRingEquiv_apply, MulOpposite.unop_op] using
            ((QuantumTorus.barRingEquiv σ hσu).unop_mem_nonZeroDivisors_iff s).2 s.property⟩ :
          (QuantumTorus R L u Λ)⁰))) :=
  (op_oreBar hσu _).symm.trans (congrArg MulOpposite.op (oreBar_oreDiv hσu f s))

@[simp]
theorem oreBarRingEquiv_oreDiv_one (f : QuantumTorus R L u Λ) :
    oreBarRingEquiv u Λ σ hσu (f /ₒ 1) =
      MulOpposite.op (QuantumTorus.bar σ.toRingHom hσu f /ₒ 1) := by
  rw [oreBarRingEquiv, OreLocalization.ringEquivOp_oreDiv_one,
    QuantumTorus.barRingEquiv_apply, MulOpposite.unop_op]

@[simp]
theorem oreBar_oreDiv_one (f : QuantumTorus R L u Λ) :
    oreBar u Λ σ hσu (f /ₒ 1) = QuantumTorus.bar σ.toRingHom hσu f /ₒ 1 := by
  rw [oreBar_def, oreBarRingEquiv_oreDiv_one, MulOpposite.unop_op]

@[simp]
theorem oreBar_algebraMap (r : R) :
    oreBar u Λ σ hσu (algebraMap R
        (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) r) =
      algebraMap R (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) (σ r) := by
  have h : ∀ t : R,
      algebraMap R (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) t =
        algebraMap R (QuantumTorus R L u Λ) t /ₒ 1 := fun t ↦ by
    rw [← numeratorHom_apply, ← numeratorAlgHom_apply R (S := (QuantumTorus R L u Λ)⁰)]
    exact ((numeratorAlgHom R (S := (QuantumTorus R L u Λ)⁰)).commutes t).symm
  rw [h r, oreBar_oreDiv_one, QuantumTorus.bar_algebraMap (σ := σ.toRingHom) hσu r]
  exact (h (σ r)).symm

@[simp]
theorem oreBarRingEquiv_algebraMap (r : R) :
    oreBarRingEquiv u Λ σ hσu (algebraMap R
        (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) r) =
      algebraMap R (OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ))ᵐᵒᵖ (σ r) := by
  rw [← op_oreBar, oreBar_algebraMap, MulOpposite.algebraMap_apply]

@[simp]
theorem oreBar_one : oreBar u Λ σ hσu 1 = 1 :=
  congrArg MulOpposite.unop (oreBarRingEquiv u Λ σ hσu).map_one

@[simp]
theorem oreBar_zero : oreBar u Λ σ hσu 0 = 0 :=
  congrArg MulOpposite.unop (oreBarRingEquiv u Λ σ hσu).map_zero

@[simp]
theorem oreBar_mul
    (x y : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    oreBar u Λ σ hσu (x * y) = oreBar u Λ σ hσu y * oreBar u Λ σ hσu x := by
  rw [oreBar_def, (oreBarRingEquiv u Λ σ hσu).map_mul x y, MulOpposite.unop_mul]
  rfl

@[simp]
theorem oreBar_add
    (x y : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    oreBar u Λ σ hσu (x + y) = oreBar u Λ σ hσu x + oreBar u Λ σ hσu y :=
  congrArg MulOpposite.unop ((oreBarRingEquiv u Λ σ hσu).map_add x y)

/-- The extension of a bar followed by the extension of a bar along an inverse scalar map
is the identity. -/
theorem oreBar_oreBar_of_comp {τ : R ≃+* R} (hτu : BarCondition τ u Λ)
    (hcomp : ∀ r, τ (σ r) = r)
    (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    oreBar u Λ τ hτu (oreBar u Λ σ hσu x) = x := by
  refine OreLocalization.unop_ringEquivOp_unop_ringEquivOp
    (barRingEquiv σ hσu) (barRingEquiv τ hτu)
    (barRingEquiv σ hσu).unop_mem_nonZeroDivisors_iff
    (barRingEquiv τ hτu).unop_mem_nonZeroDivisors_iff ?_ x
  intro f
  simp only [barRingEquiv_apply, MulOpposite.unop_op]
  exact bar_bar_of_comp (σ := σ.toRingHom) (τ := τ.toRingHom) hσu hτu hcomp f

/-- The fraction bar squares to the identity when the scalar automorphism does. -/
@[simp]
theorem oreBar_oreBar (hσ : Function.Involutive σ)
    (x : OreLocalization (QuantumTorus R L u Λ)⁰ (QuantumTorus R L u Λ)) :
    oreBar u Λ σ hσu (oreBar u Λ σ hσu x) = x :=
  oreBar_oreBar_of_comp hσu hσu hσ x

end TauCeti.QuantumTorus
