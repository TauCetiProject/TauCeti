/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.BaseChange
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Descent of group-like elements

A group-like element `a` of a coalgebra gives the group-like element `1 ⊗ a` of every scalar
extension. Conversely, being group-like can be checked after faithfully flat extension of scalars.
This allows a character whose coefficients lie in a smaller field to be regarded as a character over
that field. When the coalgebra itself is flat, it is enough that the extension `R → K` of scalars is
injective. This applies to a flat model over a domain `R` and its generic fibre over the fraction
field `K`, which is in general not faithfully flat over `R`.

The file also records when distinct group-like elements stay linearly independent after base change.

## Main results

* `IsGroupLikeElem.one_tmul`: base change of a group-like element.
* `TauCeti.isGroupLikeElem_of_one_tmul`: descent when `R → K` and `C ⊗ C → K ⊗ (C ⊗ C)` are
  injective.
* `TauCeti.isGroupLikeElem_one_tmul_iff`: descent along a faithfully flat extension.
* `TauCeti.isGroupLikeElem_one_tmul_iff_of_flat`: descent for a flat coalgebra along an injective
  map of rings.
* `TauCeti.injective_lTensor_linearCombination_groupLikeVal`: group-like elements that stay distinct
  after an extension of scalars to a field stay linearly independent.
-/

public section

open scoped TensorProduct

/-- A group-like element `a` of an `R`-coalgebra gives the group-like element `1 ⊗ a` of its scalar
extension to any commutative `R`-algebra. -/
theorem IsGroupLikeElem.one_tmul {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] {a : C} (ha : IsGroupLikeElem R a) (K : Type*) [CommSemiring K] [Algebra R K] :
    IsGroupLikeElem K ((1 : K) ⊗ₜ[R] a) where
  counit_eq_one := by simp [ha.counit_eq_one]
  comul_eq_tmul_self := by simp [TensorProduct.comul_tmul, ha.comul_eq_tmul_self]

namespace TauCeti

variable {R K C : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup C] [Module R C]
  [Coalgebra R C]

/-- Group-likeness descends along `R → K` as soon as `R → K` and `C ⊗ C → K ⊗ (C ⊗ C)` are
injective. -/
theorem isGroupLikeElem_of_one_tmul [FaithfulSMul R K]
    (hinj : Function.Injective (TensorProduct.mk R K (C ⊗[R] C) 1)) {x : C}
    (hx : IsGroupLikeElem K ((1 : K) ⊗ₜ[R] x)) : IsGroupLikeElem R x where
  counit_eq_one := by
    apply FaithfulSMul.algebraMap_injective R K
    simpa [Algebra.smul_def] using hx.counit_eq_one
  comul_eq_tmul_self := by
    apply hinj
    apply (TensorProduct.AlgebraTensorModule.distribBaseChange R K C C).injective
    simpa only [Coalgebra.baseChange_comul_tmul, TensorProduct.mk_apply,
      TensorProduct.AlgebraTensorModule.distribBaseChange_tmul] using hx.comul_eq_tmul_self

/-- An element of a coalgebra is group-like if and only if it is group-like after faithfully
flat extension of scalars. -/
@[simp]
theorem isGroupLikeElem_one_tmul_iff [Module.FaithfullyFlat R K] (x : C) :
    IsGroupLikeElem K ((1 : K) ⊗ₜ[R] x) ↔ IsGroupLikeElem R x :=
  ⟨isGroupLikeElem_of_one_tmul (Module.FaithfullyFlat.tensorProduct_mk_injective _),
    fun hx ↦ hx.one_tmul K⟩

/-- An element of a flat coalgebra is group-like if and only if it is group-like after extension
of scalars along an injective map of rings. -/
@[simp]
theorem isGroupLikeElem_one_tmul_iff_of_flat [FaithfulSMul R K] [Module.Flat R C] (x : C) :
    IsGroupLikeElem K ((1 : K) ⊗ₜ[R] x) ↔ IsGroupLikeElem R x :=
  ⟨isGroupLikeElem_of_one_tmul (Module.Flat.tensorProduct_mk_injective (R := R) (S := K) _),
    fun hx ↦ hx.one_tmul K⟩

/-- **Characters stay linearly independent after base change.** Let `K` be a domain such that
`K ⊗[R] C` is torsion-free, for instance a field. If the group-like elements of `C` stay distinct in
`K ⊗[R] C`, then the linear map from the free module on them to `C` is injective after extension of
scalars to `K`. -/
theorem injective_lTensor_linearCombination_groupLikeVal [IsDomain K]
    [Module.IsTorsionFree K (K ⊗[R] C)]
    (h : Function.Injective fun g : GroupLike R C ↦ (1 : K) ⊗ₜ[R] g.val) :
    Function.Injective
      ((Finsupp.linearCombination R (GroupLike.val (R := R) (A := C))).lTensor K) := by
  classical
  have hli : LinearIndependent K fun g : GroupLike R C ↦ (1 : K) ⊗ₜ[R] g.val :=
    (linearIndep_groupLikeVal (R := K) (A := K ⊗[R] C)).comp
      (fun g : GroupLike R C ↦ ⟨_, g.isGroupLikeElem_val.one_tmul K⟩) fun _ _ hgh ↦
        h (congrArg GroupLike.val hgh)
  rw [LinearIndependent, ← LinearMap.coe_restrictScalars R, Finsupp.linearCombination_one_tmul,
    LinearMap.coe_comp] at hli
  exact (Function.Injective.of_comp_iff' _ (LinearEquiv.bijective _)).1 hli

end TauCeti
