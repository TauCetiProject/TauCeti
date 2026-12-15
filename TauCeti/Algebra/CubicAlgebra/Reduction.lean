/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CubicAlgebra.Basic
public import Mathlib.RingTheory.ZMod
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.Operations

/-!
# Reduction of cubic algebras

The Delone–Faddeev construction commutes with reduction of coefficients. In particular,
`Cubic.CubicAlgebra.quotientSpanNatEquiv` identifies the reduction of an integral cubic ring
modulo any natural number with the cubic algebra of the reduced form. This allows one to
compute the special fibre from the binary form, even at primes dividing its discriminant.

See M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and
second order terms*, §§2 and 4.
-/

public section

namespace Cubic.CubicAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : Cubic R)

/-- The kernel of the coefficient map is the extension of the kernel on scalars. -/
theorem ker_mapRingHom :
    RingHom.ker (mapRingHom φ P) = (RingHom.ker φ).map (algebraMap R P.CubicAlgebra) := by
  ext x
  rw [Ideal.mem_map_algebraMap_iff, (basis P).mem_smul_top_iff]
  simp [RingHom.mem_ker, CubicAlgebra.ext_iff, Fin.forall_fin_succ]

/-- Reduction along a surjective map of coefficient rings. -/
noncomputable def quotientEquivMap (hφ : Function.Surjective φ) :
    P.CubicAlgebra ⧸ (RingHom.ker φ).map (algebraMap R P.CubicAlgebra) ≃+*
      (P.map φ).CubicAlgebra :=
  (Ideal.quotEquivOfEq (ker_mapRingHom φ P).symm).trans
    (RingHom.quotientKerEquivOfSurjective (mapRingHom_surjective φ hφ))

@[simp]
theorem quotientEquivMap_mk (hφ : Function.Surjective φ) (x : P.CubicAlgebra) :
    quotientEquivMap φ P hφ (Ideal.Quotient.mk _ x) = mapRingHom φ P x := by
  simp [quotientEquivMap, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

variable (F : Cubic ℤ) (n : ℕ)

/-- Reduction of the integral cubic ring modulo `n` is the cubic algebra of the form
over `ZMod n`. This also applies to nonprimitive forms and composite moduli. -/
noncomputable def quotientSpanNatEquiv :
    F.CubicAlgebra ⧸ Ideal.span {(n : F.CubicAlgebra)} ≃+*
      (F.map (Int.castRingHom (ZMod n))).CubicAlgebra :=
  (Ideal.quotEquivOfEq (by rw [ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    map_natCast])).trans (quotientEquivMap _ F ZMod.intCast_surjective)

@[simp]
theorem quotientSpanNatEquiv_mk (x : F.CubicAlgebra) :
    quotientSpanNatEquiv F n (Ideal.Quotient.mk _ x) =
      mapRingHom (Int.castRingHom (ZMod n)) F x := by
  rw [quotientSpanNatEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, quotientEquivMap_mk]

end Cubic.CubicAlgebra
