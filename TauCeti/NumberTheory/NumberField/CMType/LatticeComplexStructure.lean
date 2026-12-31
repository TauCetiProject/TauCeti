/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Action
public import TauCeti.Geometry.Hodge.Realification
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.NumberTheory.NumberField.CMType.RealTensor
public import TauCeti.RingTheory.IsTensorProduct.Pushout
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# The complex structure of a CM type on a module over an order

Let `E` be a finite reduced `ℚ`-algebra with a CM type `Φ`, and let `O` be a ring with
`E = ℚ ⊗ O`, such as the ring of integers of a CM field. The type `Φ` makes `ℝ ⊗[ℚ] E = ℝ ⊗[ℤ] O`
into a `ℂ`-algebra (`TauCeti.CMType.complexScalarHom`): under the coordinates
`ℝ ⊗[ℚ] E ≃ ℂ^Φ` the complex numbers act diagonally. The realification `ℝ ⊗[ℤ] M` of any `O`-module
`M` is a module over this algebra, and therefore has a complex structure `J`, multiplication by `i`.

The complex structure commutes with the action of `O`, is natural for `O`-linear maps, and changes
sign when `Φ` is replaced by the conjugate type.

## Main definitions

* `TauCeti.CMType.latticeScalarHom`: the action of `ℂ` on `ℝ ⊗[ℤ] M` defined by a CM type.
* `TauCeti.CMType.latticeComplexStructure`: the complex structure on `ℝ ⊗[ℤ] M` defined by a CM
  type.

## Main results

* `TauCeti.CMType.isComplexLinearMap_latticeComplexStructure`: `O`-linear maps are complex linear.
* `TauCeti.CMType.commute_latticeComplexStructure_baseChangeToModuleEnd`: the complex structure
  commutes with the action of `O`.
* `TauCeti.CMType.commute_latticeComplexStructure`: more generally, it commutes with every
  endomorphism of `ℝ ⊗[ℤ] M` which commutes with the action of `O`.
* `TauCeti.CMType.latticeComplexStructure_star`: the conjugate type gives the opposite complex
  structure.
* `TauCeti.CMType.equivOfCompatibleSMul_latticeScalarHom`: for `M = E` the action of `ℂ` is
  multiplication by `TauCeti.CMType.complexScalarHom`.

## References

* J. S. Milne, *Complex Multiplication*, §2 and §3.
* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §4.3.
-/

public section

open _root_.Complex
open scoped TensorProduct ComplexConjugate

namespace TauCeti.CMType

variable {E : Type*} [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E] [IsReduced E]
  (O : Type*) [CommRing O] [Algebra O E] [Algebra.IsPushout ℤ ℚ O E]
  (M : Type*) [AddCommGroup M] [Module O M]

/-- The action of `ℂ` on the realification `ℝ ⊗[ℤ] M` of an `O`-module `M` defined by a CM type
`Φ`: the complex number `z` acts as the element of `ℝ ⊗[ℤ] O = ℝ ⊗[ℚ] E` with all coordinates in
`ℂ^Φ` equal to `z`. -/
noncomputable def latticeScalarHom (Φ : CMType E) : ℂ →ₐ[ℝ] Module.End ℝ (Hodge.Realification M) :=
  (baseChangeLsmul ℤ ℝ O M).comp
    ((Algebra.IsPushout.baseChangeEquiv ℤ ℚ ℝ E).symm.toAlgHom.comp Φ.complexScalarHom)

/-- The defining formula of the action of `ℂ`. -/
theorem latticeScalarHom_apply (Φ : CMType E) (z : ℂ) :
    Φ.latticeScalarHom O M z =
      baseChangeLsmul ℤ ℝ O M
        ((Algebra.IsPushout.baseChangeEquiv ℤ ℚ ℝ E).symm (Φ.complexScalarHom z)) :=
  (rfl)

/-- The complex structure on the realification `ℝ ⊗[ℤ] M` of an `O`-module `M` defined by a CM type
`Φ`: multiplication by `i` for the action `TauCeti.CMType.latticeScalarHom`. -/
noncomputable def latticeComplexStructure (Φ : CMType E) :
    AlmostComplexStructure (Hodge.Realification M) :=
  .ofLinearMap (Φ.latticeScalarHom O M I) fun v ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, I_mul_I, map_neg, map_one, LinearMap.neg_apply,
      one_apply_eq_self]

theorem latticeComplexStructure_toLinearMap (Φ : CMType E) :
    (Φ.latticeComplexStructure O M).toLinearMap = Φ.latticeScalarHom O M I :=
  LinearMap.ext fun _ ↦ AlmostComplexStructure.ofLinearMap_apply ..

/-- The conjugate CM type gives the conjugate action of `ℂ`. -/
theorem latticeScalarHom_star (Φ : CMType E) (z : ℂ) :
    (star Φ).latticeScalarHom O M z = Φ.latticeScalarHom O M (conj z) := by
  rw [latticeScalarHom_apply, latticeScalarHom_apply, complexScalarHom_star]

/-- The conjugate CM type gives the opposite complex structure. -/
@[simp]
theorem latticeComplexStructure_star (Φ : CMType E) :
    (star Φ).latticeComplexStructure O M = -Φ.latticeComplexStructure O M := by
  ext v
  simp [latticeComplexStructure_toLinearMap, latticeScalarHom_star]

/-- The complex structure of a CM type commutes with the action of `O`. -/
theorem commute_latticeComplexStructure_baseChangeToModuleEnd (Φ : CMType E) (a : O) :
    Commute (Φ.latticeComplexStructure O M).toLinearMap (baseChangeToModuleEnd ℤ ℝ O M a) := by
  rw [latticeComplexStructure_toLinearMap, latticeScalarHom_apply, ← baseChangeLsmul_one_tmul]
  exact (Commute.all _ _).map (baseChangeLsmul ℤ ℝ O M)

variable {O M}

/-- The realification of an `O`-linear map is complex linear for the complex structures of a CM
type. -/
theorem isComplexLinearMap_latticeComplexStructure (Φ : CMType E) {N : Type*} [AddCommGroup N]
    [Module O N] (f : M →ₗ[O] N) :
    IsComplexLinearMap (Φ.latticeComplexStructure O M) (Φ.latticeComplexStructure O N)
      ((f.restrictScalars ℤ).baseChange ℝ) := by
  rw [isComplexLinearMap_iff_apply]
  intro v
  rw [latticeComplexStructure_toLinearMap, latticeComplexStructure_toLinearMap,
    latticeScalarHom_apply, latticeScalarHom_apply]
  exact baseChange_baseChangeLsmul f _ v

/-- A real endomorphism of `ℝ ⊗[ℤ] M` which commutes with the action of `O` commutes with the
complex structure of a CM type. -/
theorem commute_latticeComplexStructure (Φ : CMType E)
    {T : Module.End ℝ (Hodge.Realification M)}
    (hT : ∀ a : O, Commute T (baseChangeToModuleEnd ℤ ℝ O M a)) :
    Commute T (Φ.latticeComplexStructure O M).toLinearMap := by
  rw [latticeComplexStructure_toLinearMap, latticeScalarHom_apply]
  exact commute_baseChangeLsmul hT _

/-- On the realification `ℝ ⊗[ℤ] E = ℝ ⊗[ℚ] E` of `E` itself, the action of `ℂ` defined by a CM type
is multiplication by the diagonal complex scalars. -/
theorem equivOfCompatibleSMul_latticeScalarHom (Φ : CMType E) (z : ℂ) (u : ℝ ⊗[ℤ] E) :
    TensorProduct.equivOfCompatibleSMul ℚ ℤ ℝ ℝ E (Φ.latticeScalarHom O E z u) =
      Φ.complexScalarHom z * TensorProduct.equivOfCompatibleSMul ℚ ℤ ℝ ℝ E u := by
  have key (w : ℝ ⊗[ℤ] O) : TensorProduct.equivOfCompatibleSMul ℚ ℤ ℝ ℝ E
      (baseChangeLsmul ℤ ℝ O E w u) =
        Algebra.IsPushout.baseChangeEquiv ℤ ℚ ℝ E w *
          TensorProduct.equivOfCompatibleSMul ℚ ℤ ℝ ℝ E u := by
    induction w with
    | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw', add_mul]
    | tmul r a =>
      induction u with
      | add u u' hu hu' => simp only [map_add, hu, hu', mul_add]
      | tmul t x => simp [Algebra.smul_def]
  simpa [latticeScalarHom_apply] using key ((Algebra.IsPushout.baseChangeEquiv ℤ ℚ ℝ E).symm _)

end TauCeti.CMType
