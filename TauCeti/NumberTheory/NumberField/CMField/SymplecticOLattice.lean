/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.StarOrder
public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.RingTheory.IntegralOrder.Star.IntegralClosure
public import TauCeti.RingTheory.Semisimple.Trace.Reduced
import TauCeti.NumberTheory.NumberField.CMField.Trace

/-!
# Symplectic lattices over the ring of integers of a CM field

Let `F` be a CM field with ring of integers `𝓞 F` and complex conjugation `x ↦ star x`. Complex
conjugation is a positive involution of the `ℚ`-algebra `F`, and `𝓞 F` is a star-order in `F`, the
star-order `TauCeti.StarOrder.integralClosure F` of integral elements. PEL data are stated for
star-orders, whose elements are elements of the ambient algebra, while lattices over number fields
are usually modules over the type `𝓞 F`. This file passes from the second to the first.

## Main definitions

* `TauCeti.StarOrder.integralClosureEquiv`: the star-order of integral elements is `𝓞 F`.
* `TauCeti.SymplecticOLattice.ofRingOfIntegers`: a symplectic `𝓞 F`-lattice as a symplectic lattice
  over the star-order of integral elements of `F`.

## Main results

* `NumberField.IsCMField.semisimpleReducedTrace_mul_star_pos`: complex conjugation is a positive
  involution, `Trd_{F/ℚ}(x star x) > 0` for `x ≠ 0`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1.
-/

public section

noncomputable section

open NumberField

variable {F : Type*} [Field F] [NumberField F] [IsCMField F]

/-- **Complex conjugation is a positive involution of a CM field**, for the reduced trace of the
semisimple `ℚ`-algebra `F`. -/
theorem NumberField.IsCMField.semisimpleReducedTrace_mul_star_pos {x : F} (hx : x ≠ 0) :
    0 < TauCeti.Algebra.semisimpleReducedTrace ℚ F (x * star x) := by
  rw [TauCeti.Algebra.semisimpleReducedTrace_eq_trace]
  exact trace_mul_star_pos hx

namespace TauCeti

/-! ### The ring of integers as a star-order -/

namespace StarOrder

/-- **The star-order of integral elements of a CM field is its ring of integers**, with complex
conjugation as involution. -/
def integralClosureEquiv : StarOrder.integralClosure F ≃⋆+* 𝓞 F where
  toFun a := ⟨a, (mem_integralClosure_iff ℤ F).mpr (mem_integralClosure.mp a.property)⟩
  invFun b := ⟨b, mem_integralClosure.mpr b.isIntegral_coe⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' a := RingOfIntegers.ext <|
    -- both sides have the underlying element `star a` of `F`
    (IsCMField.coe_star_ringOfIntegers (K := F) ⟨a, _⟩).symm

@[simp]
theorem coe_integralClosureEquiv (a : StarOrder.integralClosure F) :
    (integralClosureEquiv a : F) = a :=
  (rfl)

@[simp]
theorem coe_integralClosureEquiv_symm (b : 𝓞 F) : ((integralClosureEquiv.symm b :
    StarOrder.integralClosure F) : F) = b :=
  (rfl)

/-- On an `F`-module, the star-order of integral elements acts as the ring of integers. -/
@[simp]
theorem integralClosureEquiv_smul {V : Type*} [AddCommGroup V] [Module F V] [Module (𝓞 F) V]
    [IsScalarTower (𝓞 F) F V] (a : StarOrder.integralClosure F) (x : V) :
    integralClosureEquiv a • x = a • x :=
  -- the star-order acts by restriction of the action of `F`
  (algebraMap_smul F (integralClosureEquiv a) x).symm

end StarOrder

/-! ### Lattices -/

namespace SymplecticOLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module F V] [Module (𝓞 F) V]
  [IsScalarTower (𝓞 F) F V]

variable (L : SymplecticOLattice (𝓞 F) V)

/-- **A symplectic lattice over the ring of integers of a CM field** as a symplectic lattice over
the star-order of integral elements of `F`, with the same vectors and pairing. -/
def ofRingOfIntegers : SymplecticOLattice (StarOrder.integralClosure F) V where
  toSubmodule :=
    { L.toSubmodule.toAddSubgroup with
      smul_mem' := fun a x hx ↦ by
        rw [← StarOrder.integralClosureEquiv_smul]
        exact L.toSubmodule.smul_mem _ hx }
  isFullLattice := L.isFullLattice
  pairing := L.pairing
  isAlt := L.isAlt
  nondegenerate := L.nondegenerate
  integral := L.integral
  adjoint a x y := by
    rw [← StarOrder.integralClosureEquiv_smul, ← StarOrder.integralClosureEquiv_smul, L.adjoint,
      map_star]

@[simp]
theorem mem_ofRingOfIntegers {x : V} : x ∈ L.ofRingOfIntegers.toSubmodule ↔ x ∈ L.toSubmodule :=
  Iff.rfl

@[simp]
theorem pairing_ofRingOfIntegers : L.ofRingOfIntegers.pairing = L.pairing :=
  (rfl)

@[simp]
theorem lattice_ofRingOfIntegers : L.ofRingOfIntegers.lattice = L.lattice := by
  ext x
  simp

@[simp]
theorem mem_dual_ofRingOfIntegers {x : V} : x ∈ L.ofRingOfIntegers.dual ↔ x ∈ L.dual := by
  simp [mem_dual]

/-- Passing to the star-order of integral elements preserves the dual index. -/
@[simp]
theorem dualIndex_ofRingOfIntegers : L.ofRingOfIntegers.dualIndex = L.dualIndex :=
  L.dualIndex_congr _ L.lattice_ofRingOfIntegers L.pairing_ofRingOfIntegers

end SymplecticOLattice

end TauCeti
