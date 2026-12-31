/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Monoidal
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular

/-!
# Local functionals from tensor automorphisms

Let `H` be a bialgebra over a commutative semiring `k`, and let `A` be a commutative
`k`-algebra. A tensor automorphism `η` of scalar extension on the finitely generated
`H`-comodules acts, in particular, on every finite subcomodule `N` of the regular comodule `H`.
Applying that component to `1 ⊗ n` and then applying the counit to the `N`-factor gives a linear
functional

```text
g_{η,N} : N → A.
```

Naturality of `η` under inclusions of finite subcomodules makes these functionals compatible.
They therefore form exactly the local data needed to reconstruct one linear map `H → A` from
the directed union of the finite subcomodules. `TauCeti.Tannaka.globalFunctional` glues them, and
the compatibility of `η` with tensor products and the unit gives the algebra-map laws.

## Main declarations

* `TauCeti.Tannaka.counitEvaluation`: counit evaluation after scalar extension on a regular
  subcomodule.
* `TauCeti.Tannaka.counitEvaluation_baseChange`: counit evaluation after the scalar extension of a
  linear map.
* `TauCeti.Tannaka.localFunctional`: the functional extracted from one finite subcomodule.
* `TauCeti.Tannaka.localFunctional_eq_comp_inclusion`: compatibility under inclusion.
* `TauCeti.Tannaka.localFunctional_fgPointTensorIso`: a point recovers its restriction to every
  finite subcomodule.

## References

* J. S. Milne, *Algebraic Groups* (2017), §9.4.
* `Mathlib/RepresentationTheory/Tannaka.lean`: the naturality and monoidal-transport pattern is
  adapted here from the proof of `map_mul_toRightFDRepComp`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.Tannaka

universe u v w

section FiniteRegularObject

variable (k H : Type u) [CommSemiring k] [Semiring H] [Bialgebra k H] [Module.Flat k H]

/-- A finite subcomodule of the regular comodule, bundled as an object of the finite comodule
category. -/
noncomputable abbrev finiteRegularObject
    (N : Subcomodule.finiteSubcomodules (R := k) (C := H) (M := H)) :
    FGComoduleCat.{u, u, u} k H :=
  ⟨ComoduleCat.of k H N.val, Subcomodule.mem_finiteSubcomodules.mp N.property⟩

end FiniteRegularObject

section CounitEvaluation

variable (k : Type u) [CommSemiring k]
variable (H : Type v) [AddCommMonoid H] [Module k H] [Coalgebra k H]
variable (A : Type w) [CommSemiring A] [Algebra k A]

/-- Evaluation after scalar extension by applying the counit on a regular subcomodule. -/
noncomputable def counitEvaluation (N : Subcomodule k H H) : A ⊗[k] N →ₗ[A] A :=
  TauCeti.Module.Dual.baseChangeEvaluation (R := k) (M := N) (A := A)
    (1 ⊗ₜ[k] ((Coalgebra.counit (R := k) (A := H)).comp
      (SMulMemClass.subtype N)))

/-- Counit evaluation on a pure scalar-extension tensor. -/
@[simp]
theorem counitEvaluation_tmul (N : Subcomodule k H H) (a : A) (n : N) :
    counitEvaluation k H A N (a ⊗ₜ[k] n) =
      a * algebraMap k A (Coalgebra.counit (R := k) (A := H) (n : H)) := by
  simp [counitEvaluation]

/-- Counit evaluation is the base change of the counit restricted to the regular
subcomodule. -/
theorem counitEvaluation_apply (N : Subcomodule k H H) (z : A ⊗[k] N) :
    counitEvaluation k H A N z =
      (TensorProduct.AlgebraTensorModule.rid k A A)
        (((Coalgebra.counit (R := k) (A := H)).comp
          (SMulMemClass.subtype N)).baseChange A z) := by
  simp only [counitEvaluation, TauCeti.Module.Dual.baseChangeEvaluation_one_tmul,
    Module.Dual.baseChange,
    LinearMap.compRight_apply, LinearMap.baseChangeHom_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_toLinearMap]

/-- Counit evaluation after the scalar extension of a linear map `q` into a regular subcomodule is
the scalar extension of the functional `ε ∘ q`. -/
theorem counitEvaluation_baseChange {M : Type*} [AddCommMonoid M] [Module k M]
    (N : Subcomodule k H H) (q : M →ₗ[k] N) (z : A ⊗[k] M) :
    counitEvaluation k H A N (q.baseChange A z) =
      Module.Dual.baseChange A (Coalgebra.counit ∘ₗ SMulMemClass.subtype N ∘ₗ q) z := by
  rw [counitEvaluation, Module.Dual.baseChangeEvaluation_one_tmul_baseChange,
    TauCeti.Module.Dual.baseChangeEvaluation_one_tmul, LinearMap.comp_assoc]

end CounitEvaluation

section LocalFunctional

variable (k H A : Type u) [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Module.Flat k H] [CommSemiring A] [Algebra k A]

/-- The linear functional on a finite subcomodule of the regular comodule extracted from a
tensor automorphism. It applies the automorphism to `1 ⊗ n` and then evaluates the regular
coordinate by the counit. -/
noncomputable def localFunctional
    (η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A))
    (N : Subcomodule.finiteSubcomodules (R := k) (C := H) (M := H)) :
    N.val →ₗ[k] A := by
  let _ : Module.Finite k N.val := Subcomodule.mem_finiteSubcomodules.mp N.property
  exact ((counitEvaluation k H A N.val).restrictScalars k).comp <|
    ((scalarExtensionComponent k H A η
      (finiteRegularObject k H N)).restrictScalars k).comp
      (TensorProduct.mk k A N.val (1 : A))

/-- Evaluation formula for the functional extracted from a finite regular subcomodule. -/
theorem localFunctional_apply
    (η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A))
    (N : Subcomodule.finiteSubcomodules (R := k) (C := H) (M := H)) (n : N.val) :
    localFunctional k H A η N n =
      counitEvaluation k H A N.val
        (scalarExtensionComponent k H A η (finiteRegularObject k H N) (1 ⊗ₜ[k] n)) :=
  by
    unfold localFunctional
    rfl

/-- The local functionals extracted from a tensor automorphism agree under inclusion of finite
subcomodules. -/
theorem localFunctional_eq_comp_inclusion
    (η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A))
    (N Q : Subcomodule.finiteSubcomodules (R := k) (C := H) (M := H))
    (hNQ : N.val ≤ Q.val) :
    localFunctional k H A η N =
      (localFunctional k H A η Q).comp (Submodule.inclusion hNQ) := by
  apply LinearMap.ext
  intro n
  rw [LinearMap.comp_apply, localFunctional_apply, localFunctional_apply]
  let : Module.Finite k N.val := Subcomodule.mem_finiteSubcomodules.mp N.property
  let : Module.Finite k Q.val := Subcomodule.mem_finiteSubcomodules.mp Q.property
  have happ := LinearMap.congr_fun
    (scalarExtensionComponent_natural k H A η
      (FGComoduleCat.ofHom (Subcomodule.inclusion hNQ))) (1 ⊗ₜ[k] n)
  simp only [FGComoduleCat.ofHom_hom, Subcomodule.inclusion_toLinearMap, LinearMap.comp_apply,
    LinearMap.baseChange_tmul] at happ
  rw [← happ]
  have hcounit (x : A ⊗[k] N.val) :
      counitEvaluation k H A Q.val ((Submodule.inclusion hNQ).baseChange A x) =
        counitEvaluation k H A N.val x := by
    rw [counitEvaluation_baseChange, counitEvaluation,
      TauCeti.Module.Dual.baseChangeEvaluation_one_tmul]
    exact congrArg (fun f ↦ Module.Dual.baseChange A (Coalgebra.counit ∘ₗ f) x)
      (Submodule.subtype_comp_inclusion N.val.toSubmodule Q.val.toSubmodule hNQ)
  -- The underlying module of `finiteRegularObject k H N` is `N.val` by definition.
  exact (hcounit _).symm

end LocalFunctional

section Point

variable (k H A : Type u) [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Module.Flat k H]
  [CommSemiring A] [Algebra k A]

/-- For a tensor automorphism induced by an algebra-valued point `g`, the local functional is
the restriction of `g` to the chosen finite subcomodule of the regular comodule. -/
@[simp]
theorem localFunctional_fgPointTensorIso
    (g : WithConv (H →ₐ[k] A))
    (N : Subcomodule.finiteSubcomodules (R := k) (C := H) (M := H)) (n : N.val) :
    localFunctional k H A (fgPointTensorIso k H A g) N n = g.ofConv n := by
  rw [← fgPointTensorIsoHom_apply]
  rw [localFunctional_apply, fgPointTensorIsoHom_apply,
    scalarExtensionComponent_fgPointTensorIso]
  rw [Comodule.pointsAction_toLinearMap]
  unfold counitEvaluation
  let φ : Module.Dual k N.val :=
    (Coalgebra.counit (R := k) (A := H)).comp (SMulMemClass.subtype N.val)
  have hcoeff : Comodule.matrixCoefficient (R := k) (C := H) φ n = (n : H) := by
    simpa only [φ] using Comodule.matrixCoefficient_counit_comp_subtype
      (R := k) (C := H) N.val n
  simpa only [φ, one_mul, hcoeff] using
    Comodule.baseChangeEvaluation_endOfPoint_tmul g.ofConv (1 : A) (1 : A) φ n

end Point

end TauCeti.Tannaka
