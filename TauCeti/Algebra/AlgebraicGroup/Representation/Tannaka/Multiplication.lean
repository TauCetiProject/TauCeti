/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.LocalFunctional
public import TauCeti.Algebra.Coalgebra.Subcomodule.Multiplication

/-!
# Multiplicativity of Tannakian local functionals

Let `H` be a bialgebra over a commutative semiring `k`, let `A` be a commutative `k`-algebra,
and let `η` be a tensor automorphism of scalar extension on finitely generated `H`-comodules.
The functional extracted from `η` on a finite subcomodule of the regular comodule is compatible
with multiplication.

More precisely, if finite regular subcomodules `N` and `P` have all their pairwise products in a
third finite regular subcomodule `Q`, then

```text
g_{η,Q}(n * p) = g_{η,N}(n) * g_{η,P}(p).
```

The proof applies naturality to the corestricted regular-comodule multiplication
`Subcomodule.mulHom` and applies the tensor law for `η` to `1 ⊗ n` and `1 ⊗ p`.
Evaluation by the counit turns multiplication in the regular comodule into multiplication in
`A`. The multiplicativity of the local functionals is the multiplication law of the algebra map
that reconstructs an `A`-valued point from a tensor automorphism in
`TauCeti.Tannaka.fgPointTensorIsoEquiv`. The reconstruction on finite projective comodules,
`TauCeti.Tannaka.projectivePointTensorIsoEquiv`, reuses the counit evaluation lemma
`TauCeti.Tannaka.counitEvaluation_mul`.

## Main declarations

* `TauCeti.Tannaka.regularMulHom`: multiplication of two finite regular subcomodules, corestricted
  to a finite regular subcomodule containing their products and packaged in `FGComoduleCat`.
* `TauCeti.Tannaka.counitEvaluation_mul`: counit evaluation is compatible with the multiplication
  of regular subcomodules.
* `TauCeti.Tannaka.localFunctional_mul`: the extracted local functionals preserve these products.

## References

* J. S. Milne, *Algebraic Groups* (2017), section 9.4.
* `Mathlib/RepresentationTheory/Tannaka.lean`: `mulRepHom` and
  `map_mul_toRightFDRepComp` supply the formal pattern of a categorical multiplication morphism
  followed by naturality and the monoidal tensor law, adapted here to comodules.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.Tannaka

universe u v w

attribute [local instance] Comodule.tensor

section RegularMulHom

variable (k H : Type u) [CommSemiring k] [Semiring H] [Bialgebra k H] [Module.Flat k H]

/-- Multiplication of two finite regular subcomodules, corestricted to a finite regular
subcomodule containing all their pairwise products. -/
noncomputable def regularMulHom
    (N P Q : Subcomodule.finiteSubcomodules (R := k) (C := H) (M := H))
    (h : ∀ (n : N.val) (p : P.val), (n : H) * (p : H) ∈ Q.val) :
    finiteRegularObject k H N ⊗ finiteRegularObject k H P ⟶ finiteRegularObject k H Q := by
  letI : Module.Finite k N.val := Subcomodule.mem_finiteSubcomodules.mp N.property
  letI : Module.Finite k P.val := Subcomodule.mem_finiteSubcomodules.mp P.property
  letI : Module.Finite k Q.val := Subcomodule.mem_finiteSubcomodules.mp Q.property
  exact FGComoduleCat.ofHom (Subcomodule.mulHom N.val P.val Q.val h)

/-- The linear map underlying corestricted multiplication of finite regular subcomodules is the
one underlying `Subcomodule.mulHom`. -/
@[simp]
theorem regularMulHom_toLinearMap
    (N P Q : Subcomodule.finiteSubcomodules (R := k) (C := H) (M := H))
    (h : ∀ (n : N.val) (p : P.val), (n : H) * (p : H) ∈ Q.val) :
    (regularMulHom k H N P Q h).hom.toLinearMap =
      (Subcomodule.mulHom N.val P.val Q.val h).toLinearMap := by
  rfl

end RegularMulHom

section CounitEvaluation

variable (k : Type u) [CommSemiring k]
variable (H : Type v) [Semiring H] [Bialgebra k H] [Module.Flat k H]
variable (A : Type w) [CommSemiring A] [Algebra k A]

/-- Counit evaluation is multiplicative: evaluating after the scalar extension of the
multiplication `N ⊗ P → Q` of regular subcomodules gives the product of the two evaluations. -/
theorem counitEvaluation_mul
    (N P Q : Subcomodule k H H)
    (h : ∀ (n : N) (p : P), (n : H) * (p : H) ∈ Q)
    (x : A ⊗[k] N) (y : A ⊗[k] P) :
    counitEvaluation k H A Q
        ((Subcomodule.mulHom N P Q h).toLinearMap.baseChange A
          ((TensorProduct.AlgebraTensorModule.distribBaseChange k A N P).symm
            (x ⊗ₜ[A] y))) =
      counitEvaluation k H A N x * counitEvaluation k H A P y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, hx, hx', map_add, add_mul]
  | tmul a n =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, hy, hy', map_add, mul_add]
      | tmul b p =>
          rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
            LinearMap.baseChange_tmul]
          have hcoe : (Subcomodule.mulHom N P Q h).toLinearMap (n ⊗ₜ[k] p) =
              Subcomodule.mulHom N P Q h (n ⊗ₜ[k] p) :=
            congrFun (Comodule.Hom.coe_toLinearMap (Subcomodule.mulHom N P Q h)) _
          rw [hcoe]
          rw [counitEvaluation_tmul, counitEvaluation_tmul, counitEvaluation_tmul]
          have hmul : ((Subcomodule.mulHom N P Q h (n ⊗ₜ[k] p) : Q) : H) =
              (n : H) * (p : H) := by
            exact Subcomodule.mulHom_tmul N P Q h n p
          rw [hmul]
          rw [Bialgebra.counit_mul, map_mul]
          ring

end CounitEvaluation

section LocalMultiplicativity

variable (k H A : Type u) [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Module.Flat k H] [CommSemiring A] [Algebra k A]

/-- Local functionals extracted from a tensor automorphism preserve products whenever the
products of the two source subcomodules lie in the chosen target subcomodule. -/
@[simp high]
theorem localFunctional_mul
    (η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A))
    (N P Q : Subcomodule.finiteSubcomodules (R := k) (C := H) (M := H))
    (h : ∀ (n : N.val) (p : P.val), (n : H) * (p : H) ∈ Q.val)
    (n : N.val) (p : P.val) :
    localFunctional k H A η Q ⟨(n : H) * (p : H), h n p⟩ =
      localFunctional k H A η N n * localFunctional k H A η P p := by
  let _ : Module.Finite k N.val := Subcomodule.mem_finiteSubcomodules.mp N.property
  let _ : Module.Finite k P.val := Subcomodule.mem_finiteSubcomodules.mp P.property
  let _ : Module.Finite k Q.val := Subcomodule.mem_finiteSubcomodules.mp Q.property
  let q : Q.val := ⟨(n : H) * (p : H), h n p⟩
  have hq : (regularMulHom k H N P Q h).hom.toLinearMap (n ⊗ₜ[k] p) = q := by
    rw [regularMulHom_toLinearMap]
    apply Subtype.ext
    exact Subcomodule.mulHom_tmul N.val P.val Q.val h n p
  have hnat := LinearMap.congr_fun
    (scalarExtensionComponent_natural k H A η (regularMulHom k H N P Q h))
      (1 ⊗ₜ[k] (n ⊗ₜ[k] p))
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at hnat
  rw [hq] at hnat
  have htensor := scalarExtensionComponent_tensor k H A η
    (finiteRegularObject k H N) (finiteRegularObject k H P)
      (1 ⊗ₜ[k] n) (1 ⊗ₜ[k] p)
  rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul] at htensor
  rw [localFunctional_apply, localFunctional_apply, localFunctional_apply]
  rw [← hnat, htensor, regularMulHom_toLinearMap]
  exact counitEvaluation_mul k H A N.val P.val Q.val h _ _

end LocalMultiplicativity

end TauCeti.Tannaka
