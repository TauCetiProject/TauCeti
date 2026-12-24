/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ScalarPoint
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor

/-!
# The centre of `SLₙ` on tensor powers of the standard representation

Let `V = Rⁿ` be the standard representation of `SLₙ` over a commutative ring `R`. A scalar matrix
`ζ` with `ζⁿ = 1` acts on `V^⊗a` by `ζ ^ a`. For the universal `n`-th root of unity, the generator
of the group algebra of `ℤ/n`, this shows that there are no nonzero morphisms of representations
from `V^⊗a` to `V^⊗b` unless `a` and `b` are congruent modulo `n`. This holds over every commutative
ring, also if `n` is zero in it.

## Main declarations

* `TauCeti.SpecialLinear.endOfPoint_eq_smul_id`: the action of a scalar matrix on the standard
  representation.
* `TauCeti.SpecialLinear.tensorPow_hom_eq_zero`: the vanishing of morphisms between tensor powers.
-/

public section

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

attribute [local instance] standardComodule

variable {R : Type u} [CommRing R]

/-- A point of `SLₙ` whose matrix is the scalar matrix `c` acts on the standard representation by
`c`. -/
theorem endOfPoint_eq_smul_id {n : ℕ} {A : Type*} [CommRing A] [Algebra R A]
    {g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)} {c : A}
    (hg : (pointsMulEquiv (R := R) (A := A) n g : Matrix (Fin n) (Fin n) A) =
      Matrix.scalar (Fin n) c) :
    Comodule.endOfPoint (Fin n → R) g.ofConv = c • LinearMap.id := by
  have h := piScalarRight_comp_endOfPoint R n g
  rw [Matrix.GeneralLinearGroup.coe_toLin, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hg,
    Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← Matrix.toLin'_apply', map_smul,
    Matrix.toLin'_apply', Matrix.mulVecLin_one, LinearMap.smul_comp, LinearMap.id_comp] at h
  refine (LinearMap.cancel_left (LinearEquiv.injective
    (TensorProduct.piScalarRight R A A (Fin n)))).mp ?_
  rw [LinearMap.comp_smul, LinearMap.comp_id]
  exact h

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
  -- The coefficient at the `a`-th power of the generator.
  let φ : MonoidAlgebra R (Multiplicative (ZMod n)) →ₗ[R] R :=
    FunLike.evalLinearMap R (Multiplicative (ZMod n) →₀ R) (RootsOfUnityGroup.generator n ^ a) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have hφ (c : ℕ) : φ (MonoidAlgebra.single (RootsOfUnityGroup.generator n ^ c) 1) =
      Finsupp.single (RootsOfUnityGroup.generator n ^ c) 1 (RootsOfUnityGroup.generator n ^ a) := by
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, FunLike.evalLinearMap_apply]
  have hne : RootsOfUnityGroup.generator n ^ b ≠ RootsOfUnityGroup.generator n ^ a := fun h ↦ by
    rw [RootsOfUnityGroup.generator, ← ofAdd_nsmul, ← ofAdd_nsmul, nsmul_one, nsmul_one] at h
    exact hab ((ZMod.natCast_eq_natCast_iff _ _ _).mp (Multiplicative.ofAdd.injective h)).symm
  refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
  have h := f.hom.tmul_apply_eq_tmul_apply (FGComoduleCat.endOfPoint_tensorPow_eq_smul_id _ hg a)
    (FGComoduleCat.endOfPoint_tensorPow_eq_smul_id _ hg b) v
  rw [MonoidAlgebra.single_pow, MonoidAlgebra.single_pow, one_pow, one_pow] at h
  have h' := congrArg (fun t ↦ TensorProduct.lid R _ (φ.rTensor _ t)) h
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hφ, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne.symm, one_smul, zero_smul] at h'
  exact h'

end TauCeti.SpecialLinear
