/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-!
# Right comodule algebras

The predicate `TauCeti.IsRightComoduleAlgebra` expresses that a given `TauCeti.Comodule`
coaction preserves the unit and multiplication of the tensor-product algebra.
The trivial coaction satisfies it by `TauCeti.IsRightComoduleAlgebra.trivial`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R C A : Type*} [CommSemiring R] [Semiring C] [Semiring A] [Algebra R A]

variable [Algebra R C] in
/-- A given right `Comodule` is a right comodule algebra if its coaction preserves the
unit and multiplication in the tensor-product algebra `A ⊗[R] C`. The algebra and coalgebra
structures on `C` need not form a bialgebra to state this condition. -/
structure IsRightComoduleAlgebra [Coalgebra R C] (c : Comodule R C A) : Prop where
  /-- The coaction preserves the unit. -/
  coact_one : c.coact 1 = 1
  /-- The coaction preserves multiplication. -/
  coact_mul (a b : A) : c.coact (a * b) = c.coact a * c.coact b

/-- The coaction of a right comodule algebra, bundled as an algebra homomorphism. -/
def IsRightComoduleAlgebra.toAlgHom [Algebra R C] [Coalgebra R C]
    {c : Comodule R C A} (h : IsRightComoduleAlgebra c) : A →ₐ[R] A ⊗[R] C :=
  AlgHom.ofLinearMap c.coact h.coact_one h.coact_mul

/-- The algebra homomorphism associated to a right comodule algebra acts by its coaction. -/
@[simp] theorem IsRightComoduleAlgebra.toAlgHom_apply [Algebra R C] [Coalgebra R C]
    {c : Comodule R C A} (h : IsRightComoduleAlgebra c) (a : A) :
    h.toAlgHom a = c.coact a := by
  simpa only [IsRightComoduleAlgebra.toAlgHom, AlgHom.toLinearMap_apply] using
    DFunLike.congr_fun (AlgHom.toLinearMap_ofLinearMap c.coact h.coact_one h.coact_mul) a

/-- The trivial right `Comodule.trivial` coaction over a bialgebra preserves unit and
multiplication. -/
theorem IsRightComoduleAlgebra.trivial [Bialgebra R C] :
    IsRightComoduleAlgebra (Comodule.trivial (R := R) (C := C) (M := A)) := by
  let ι : A →ₐ[R] A ⊗[R] C := Algebra.TensorProduct.includeLeft
  have h (a : A) : (Comodule.trivial (R := R) (C := C) (M := A)).coact a = ι a := by
    exact (Comodule.trivial_coact_apply (R := R) (C := C) a).trans
      (Algebra.TensorProduct.includeLeft_apply a).symm
  exact ⟨(h 1).trans (map_one ι), fun a b ↦ by
    simpa only [h] using map_mul ι a b⟩

end TauCeti
