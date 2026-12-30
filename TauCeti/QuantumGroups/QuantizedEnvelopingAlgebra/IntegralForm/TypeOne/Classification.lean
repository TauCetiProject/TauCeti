/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Simple.Classes
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Simple
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.FiniteType
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Dominance

/-!
# Classification of the finite-dimensional simple type-1 modules

Let `k` be a field and `q ∈ kˣ` arbitrary, so that roots of unity are included. The weight of a
highest-weight vector in a type-1 module with finitely many weights is dominant
(`IsHighestWeightVector.isDominant`). Hence every simple type-1 module with finitely many weights,
in particular every finite-dimensional one, is isomorphic to `L(λ)` for exactly one dominant weight
`λ`.

So the isomorphism classes of simple objects of `Rep_q(G)` correspond to the dominant weights `λ`
for which `L(λ)` is finite-dimensional. For a Cartan datum of finite type these are all the dominant
weights, because `Δ(λ)` is then finite-dimensional (`finite_weylModule`).

## Main definitions

* `TypeOneModuleCat.simpleClassesEquiv`: the dominant weights `λ` with `L(λ)` finite-dimensional
  correspond to the isomorphism classes of simple objects of `Rep_q(G)`.
* `TypeOneModuleCat.simpleClassesEquivOfIsFiniteType`: in finite type, all dominant weights do.

## Main results

* `SatisfiesWeightLaws.existsUnique_nonempty_linearEquiv_simpleModule`: a simple type-1 module with
  finitely many weights is isomorphic to `L(λ)` for exactly one dominant `λ`.
* `TypeOneModuleCat.existsUnique_nonempty_linearEquiv_simpleModule`: the same for a simple object of
  `Rep_q(G)`.
* `TypeOneModuleCat.simpleClassesEquiv_apply`,
  `TypeOneModuleCat.simpleClassesEquiv_symm_classOf_simpleObject`: the weight `λ` corresponds to the
  class of the object `L(λ)`.
* `TypeOneModuleCat.simpleClassesEquiv_eq_classOf_iff`: the weight `λ` corresponds to the class of
  `M` exactly when `M ≅ L(λ)`.

All are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104 (1991),
  1--59: Corollary 6.2 and Proposition 6.3.
-/

public section

open CategoryTheory LaurentPolynomial _root_.Module

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

section Module

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] [DecidableEq X] {G : InternalGrading k M X}

/-- **A simple type-1 module with only finitely many weights is isomorphic to `L(λ)` for exactly one
dominant weight `λ`**, over every field and at every `q ∈ kˣ`. For a finite-dimensional module the
finiteness of the set of weights is `InternalGrading.finite_piece_ne_bot`. -/
theorem SatisfiesWeightLaws.existsUnique_nonempty_linearEquiv_simpleModule
    [IsSimpleModule (IntegralFormBaseChange D k) M] (h : SatisfiesWeightLaws D M G.piece)
    (hfin : {μ | G.piece μ ≠ ⊥}.Finite) :
    ∃! lam, D.IsDominant lam ∧
      Nonempty (M ≃ₗ[IntegralFormBaseChange D k] simpleModule D k lam) := by
  have := IsSimpleModule.nontrivial (IntegralFormBaseChange D k) M
  obtain ⟨lam, m, hm⟩ := h.exists_isHighestWeightVector hfin
  have hlam := hm.isDominant h hfin
  obtain ⟨e, -, -⟩ := hm.existsUnique_linearEquiv_simpleModule hlam h
  exact ⟨lam, ⟨hlam, ⟨e⟩⟩, fun mu ⟨_, ⟨f⟩⟩ =>
    ((nonempty_simpleModule_linearEquiv_iff k hlam).mp ⟨e.symm.trans f⟩).symm⟩

end Module

noncomputable section Category

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] {D : CartanDatum ι X Y} {k : Type u} [Field k] [Algebra ℤ[T;T⁻¹] k]

namespace TypeOneModuleCat

/-- **A simple object of `Rep_q(G)` is isomorphic to `L(λ)` for exactly one dominant weight
`λ`.** -/
theorem existsUnique_nonempty_linearEquiv_simpleModule (M : TypeOneModuleCat D k) [Simple M] :
    ∃! lam, D.IsDominant lam ∧
      Nonempty (M.obj ≃ₗ[IntegralFormBaseChange D k] simpleModule D k lam) :=
  have := (simple_iff_isSimpleModule M).mp inferInstance
  M.satisfiesWeightLaws_grading.existsUnique_nonempty_linearEquiv_simpleModule
    M.grading.finite_piece_ne_bot

variable (D k) in
/-- **Classification of the simple objects of `Rep_q(G)`**: the dominant weights `λ` for which
`L(λ)` is finite-dimensional correspond to the isomorphism classes of simple objects, `λ` to the
class of `L(λ)`. This holds over every field and at every `q ∈ kˣ`. -/
def simpleClassesEquiv :
    {lam : X // D.IsDominant lam ∧ Module.Finite k (simpleModule D k lam)} ≃
      SimpleClasses (TypeOneModuleCat D k) :=
  have (x : {lam : X // D.IsDominant lam ∧ Module.Finite k (simpleModule D k lam)}) :
    Module.Finite k (simpleModule D k (x : X)) := x.property.2
  have (x : {lam : X // D.IsDominant lam ∧ Module.Finite k (simpleModule D k lam)}) :
    Simple (simpleObject D k (x : X)) := simple_simpleObject k x.property.1
  SimpleClasses.equivOfFamily (fun x => simpleObject D k (x : X))
    (fun M _ => by
      obtain ⟨lam, ⟨hlam, ⟨e⟩⟩, -⟩ := M.existsUnique_nonempty_linearEquiv_simpleModule
      have hfin : Module.Finite k (simpleModule D k lam) :=
        Module.Finite.equiv (e.restrictScalars k)
      exact ⟨⟨lam, hlam, hfin⟩,
        (nonempty_iso_iff _ _).mpr ⟨e.trans (simpleObjectEquiv D k lam).symm⟩⟩)
    (fun x _ hxy => Subtype.ext ((nonempty_simpleObject_iso_iff k x.property.1).mp hxy))

/-- The weight `λ` corresponds to the isomorphism class of the object `L(λ)`. -/
@[simp]
theorem simpleClassesEquiv_apply
    (x : {lam : X // D.IsDominant lam ∧ Module.Finite k (simpleModule D k lam)}) :
    simpleClassesEquiv D k x =
      haveI := x.property.2
      haveI := simple_simpleObject k x.property.1
      SimpleClasses.classOf (simpleObject D k (x : X)) := by
  rw [simpleClassesEquiv, SimpleClasses.equivOfFamily_apply]

/-- The isomorphism class of the object `L(λ)` corresponds to the weight `λ`. -/
@[simp]
theorem simpleClassesEquiv_symm_classOf_simpleObject {lam : X}
    [Module.Finite k (simpleModule D k lam)] [Simple (simpleObject D k lam)]
    (hlam : D.IsDominant lam) :
    (simpleClassesEquiv D k).symm (SimpleClasses.classOf (simpleObject D k lam)) =
      ⟨lam, hlam, inferInstance⟩ := by
  rw [Equiv.symm_apply_eq, simpleClassesEquiv_apply]

/-- The weight `λ` corresponds to the isomorphism class of `M` exactly when `M ≅ L(λ)`. -/
theorem simpleClassesEquiv_eq_classOf_iff
    {x : {lam : X // D.IsDominant lam ∧ Module.Finite k (simpleModule D k lam)}}
    {M : TypeOneModuleCat D k} [Simple M] :
    simpleClassesEquiv D k x = SimpleClasses.classOf M ↔
      Nonempty (M.obj ≃ₗ[IntegralFormBaseChange D k] simpleModule D k (x : X)) := by
  have := x.property.2
  have := simple_simpleObject k x.property.1
  rw [simpleClassesEquiv_apply, SimpleClasses.classOf_eq_iff_nonempty_iso, nonempty_iso_iff]
  exact ⟨Nonempty.map fun e => e.symm.trans (simpleObjectEquiv D k x),
    Nonempty.map fun e => (simpleObjectEquiv D k x).trans e.symm⟩

section FiniteType

variable [Fintype ι]

variable (k) in
/-- **Classification of the simple objects of `Rep_q(G)` in finite type**: the dominant weights
correspond to the isomorphism classes of simple objects, `λ` to the class of `L(λ)`. This holds over
every field and at every `q ∈ kˣ`. -/
def simpleClassesEquivOfIsFiniteType (hD : D.IsFiniteType) :
    {lam : X // D.IsDominant lam} ≃ SimpleClasses (TypeOneModuleCat D k) :=
  (Equiv.subtypeEquivRight fun lam =>
    have := finite_weylModule k hD lam
    ⟨fun hlam => ⟨hlam, inferInstance⟩, And.left⟩).trans (simpleClassesEquiv D k)

/-- In finite type, the dominant weight `λ` corresponds to the isomorphism class of the object
`L(λ)`. -/
@[simp]
theorem simpleClassesEquivOfIsFiniteType_apply (hD : D.IsFiniteType)
    (x : {lam : X // D.IsDominant lam}) :
    simpleClassesEquivOfIsFiniteType k hD x =
      haveI := finite_weylModule k hD (x : X)
      haveI := simple_simpleObject k x.property
      SimpleClasses.classOf (simpleObject D k (x : X)) := by
  rw [simpleClassesEquivOfIsFiniteType, Equiv.trans_apply]
  exact simpleClassesEquiv_apply _

/-- In finite type, the isomorphism class of the object `L(λ)` corresponds to the dominant weight
`λ`. -/
@[simp]
theorem simpleClassesEquivOfIsFiniteType_symm_classOf_simpleObject (hD : D.IsFiniteType) {lam : X}
    [Module.Finite k (simpleModule D k lam)] [Simple (simpleObject D k lam)]
    (hlam : D.IsDominant lam) :
    (simpleClassesEquivOfIsFiniteType k hD).symm (SimpleClasses.classOf (simpleObject D k lam)) =
      ⟨lam, hlam⟩ := by
  rw [Equiv.symm_apply_eq, simpleClassesEquivOfIsFiniteType_apply]

/-- In finite type, the dominant weight `λ` corresponds to the isomorphism class of `M` exactly when
`M ≅ L(λ)`. -/
theorem simpleClassesEquivOfIsFiniteType_eq_classOf_iff (hD : D.IsFiniteType)
    {x : {lam : X // D.IsDominant lam}} {M : TypeOneModuleCat D k} [Simple M] :
    simpleClassesEquivOfIsFiniteType k hD x = SimpleClasses.classOf M ↔
      Nonempty (M.obj ≃ₗ[IntegralFormBaseChange D k] simpleModule D k (x : X)) := by
  rw [simpleClassesEquivOfIsFiniteType, Equiv.trans_apply, simpleClassesEquiv_eq_classOf_iff,
    Equiv.subtypeEquivRight_apply_coe]

end FiniteType

end TypeOneModuleCat

end Category

end QuantizedEnvelopingAlgebra

end TauCeti
