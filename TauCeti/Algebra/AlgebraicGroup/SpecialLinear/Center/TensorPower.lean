/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarPoint
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic

/-!
# The centre of `SLₙ` on tensor powers of the standard representation

Let `V = Rⁿ` be the standard representation of `SLₙ` over a commutative ring `R`. A scalar matrix
`ζ` with `ζⁿ = 1` acts on `V^⊗a` by `ζ ^ a`. For the universal `n`-th root of unity, the generator
of the group algebra of `ℤ/n`, this shows that there are no nonzero morphisms of representations
from `V^⊗a` to `V^⊗b` unless `a` and `b` are congruent modulo `n`. This holds over every commutative
ring, also if `n` is zero in it.

## Main declarations

* `TauCeti.SpecialLinear.endOfPoint_rootsOfUnityScalarPoints`: the action of the scalar matrix of a
  root of unity on the standard representation.
* `TauCeti.SpecialLinear.tensorPow_hom_eq_zero`: the vanishing of morphisms between tensor powers.
-/

public section

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

attribute [local instance] standardComodule

variable {R : Type u} [CommRing R]

/-- The scalar matrix attached to a root of unity acts on the standard representation by this root
of unity. -/
theorem endOfPoint_rootsOfUnityScalarPoints (n : ℕ) {A : Type*} [CommRing A] [Algebra R A]
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    Comodule.endOfPoint (Fin n → R) (rootsOfUnityScalarPoints n f).ofConv =
      ((RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) n f : Aˣ) : A) • LinearMap.id :=
  endOfPoint_eq_smul_id (coe_pointsMulEquiv_rootsOfUnityScalarPoints n f)

/-- **Morphisms between tensor powers of the standard representation of `SLₙ` vanish** unless the
exponents are congruent modulo `n`. -/
theorem tensorPow_hom_eq_zero {n a b : ℕ} (hab : ¬ a ≡ b [MOD n])
    (f : tensorPow (FGComoduleCat.of (Fin n → R) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) a ⟶
      tensorPow (FGComoduleCat.of (Fin n → R)) b) : f = 0 := by
  -- The universal root of unity, in the group algebra of `ℤ/n`.
  let g := rootsOfUnityScalarPoints (R := R) n
    (toConv (AlgHom.id R (MonoidAlgebra R (Multiplicative (ZMod n)))))
  have hg : Comodule.endOfPoint (Fin n → R) g.ofConv =
      MonoidAlgebra.single (RootsOfUnityGroup.generator n) (1 : R) • LinearMap.id := by
    rw [endOfPoint_rootsOfUnityScalarPoints, RootsOfUnityGroup.pointsMulEquiv_apply, ofConv_toConv,
      AlgHom.id_apply]
  have hne : RootsOfUnityGroup.generator n ^ b ≠ RootsOfUnityGroup.generator n ^ a := fun h ↦ by
    rw [RootsOfUnityGroup.generator, ← ofAdd_nsmul, ← ofAdd_nsmul, nsmul_one, nsmul_one] at h
    exact hab ((ZMod.natCast_eq_natCast_iff _ _ _).mp (Multiplicative.ofAdd.injective h)).symm
  refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
  have h := f.hom.tmul_apply_eq_tmul_apply (FGComoduleCat.endOfPoint_tensorPow_eq_smul_id _ hg a)
    (FGComoduleCat.endOfPoint_tensorPow_eq_smul_id _ hg b) v
  rw [MonoidAlgebra.single_pow, MonoidAlgebra.single_pow, one_pow, one_pow] at h
  -- Compare the coefficients at the `a`-th power of the generator.
  have h' := congrArg (fun t ↦ TensorProduct.lid R _
    ((Comodule.monoidCoeff R _ (RootsOfUnityGroup.generator n ^ a)).rTensor _ t)) h
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Comodule.monoidCoeff_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, one_smul,
    zero_smul] at h'
  rw [FGComoduleCat.zero_apply]
  exact h'

end TauCeti.SpecialLinear
