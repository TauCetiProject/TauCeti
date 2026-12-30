/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.Repartition.Basic

import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField

/-!
# The adele ring of an algebraic function field

The **adele ring** of an algebraic function field `F / k` is the restricted product

`𝔸_F = ∏'_P F_P`

of the completions `F_P` at all places `P` of `F / k`, with respect to their valuation rings
`𝒪_P`: an adele is a family of completed functions, all but finitely many of which are integral.
There is no distinguished set of infinite places, so all places enter in the same way. This is the
additive counterpart of the idele group `TauCeti.IdeleGroup k F`, and the ring over which the
adelic points of an algebraic group over `F` are formed.

The adeles differ from the repartitions `TauCeti.repartitionSpace k F`, whose entries lie in `F`
itself and which carry no topology, and from the finite adeles of a Dedekind model of `F`, which
forget the places outside an affine chart.

The restricted-product topology makes `𝔸_F` a Hausdorff topological ring. It is locally compact when
the residue fields are finite, in particular when `F / k` is a function field over a finite field.

## Main definitions

* `TauCeti.AdeleRing k F`: the adele ring of `F / k`, a topological ring and a `k`-algebra.
* `TauCeti.AdeleRing.ofRepartition`: the `k`-linear map `A_F → 𝔸_F` completing each entry of a
  repartition.
* `TauCeti.AdeleRing.diagonal`: the diagonal embedding `F → 𝔸_F`, as a map of `k`-algebras.
* `TauCeti.AdeleRing.principalAdeles`: its image, as a `k`-subspace of `𝔸_F`.

## Main results

* `TauCeti.AdeleRing.locallyCompactSpace`: the adele ring of a function field over a finite field
  is locally compact.
* `TauCeti.AdeleRing.diagonal_injective` and `TauCeti.AdeleRing.ofRepartition_injective`.

## References

* A. Weil, *Basic Number Theory*, Chapter IV, §1.
* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §14.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Section I.5 (repartitions).
-/

public section
noncomputable section

namespace TauCeti

open Filter
open scoped RestrictedProduct

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- **The adele ring** `𝔸_F = ∏'_P F_P` of `F / k`: families of elements of the completions at the
places of `F / k` that lie in the completed valuation ring at all but finitely many places. -/
abbrev AdeleRing : Type _ :=
  Πʳ (P : Place k F), [P.Completion, P.completionPlace.integers]

namespace AdeleRing

/-- The valuation rings of the completions are open, so the restricted-product topology makes
`𝔸_F` a topological ring. -/
instance fact_isOpen_integers :
    Fact (∀ P : Place k F, IsOpen (P.completionPlace.integers : Set P.Completion)) :=
  ⟨fun P ↦ P.isOpen_completionPlace_integers⟩

/-- The additive group of the adele ring, read off its ring structure. Instance search otherwise
finds the restricted product of additive groups, which is not identified with the additive group
underlying the `k`-algebra structure at instance transparency; quotients of `k`-subspaces of `𝔸_F`
then do not elaborate. -/
instance instAddCommGroup : AddCommGroup (AdeleRing k F) := Ring.toAddCommGroup

/-- The constants act on the adeles entrywise; they are integral at every place. -/
instance instAlgebra : Algebra k (AdeleRing k F) where
  smul c a := RestrictedProduct.mk (fun P ↦ c • a P) <|
    (RestrictedProduct.eventually _ _ a).mono fun P hP ↦ by
      rw [SetLike.mem_coe, Algebra.smul_def]
      exact mul_mem (P.completionPlace.algebraMap_mem_integers c) hP
  algebraMap :=
    { toFun c := RestrictedProduct.mk (fun P ↦ algebraMap k P.Completion c) <|
        .of_forall fun P ↦ P.completionPlace.algebraMap_mem_integers c
      map_one' := by ext P; simp
      map_mul' c d := by ext P; simp
      map_zero' := by ext P; simp
      map_add' c d := by ext P; simp }
  commutes' _ _ := mul_comm _ _
  smul_def' c a := RestrictedProduct.ext _ _ fun P ↦ Algebra.smul_def c (a P)

variable {k F}

@[simp]
theorem smul_apply (c : k) (a : AdeleRing k F) (P : Place k F) : (c • a) P = c • a P := (rfl)

@[simp]
theorem algebraMap_apply (c : k) (P : Place k F) :
    algebraMap k (AdeleRing k F) c P = algebraMap k P.Completion c := (rfl)

/-- **The adele ring is locally compact** when every residue field is finite. -/
instance instLocallyCompactSpace [∀ P : Place k F, Finite P.ResidueField] :
    LocallyCompactSpace (AdeleRing k F) :=
  RestrictedProduct.locallyCompactSpace_of_addGroup
    (hBcompact := .of_forall fun P ↦ P.isCompact_completionPlace_integers)

/-- **The adele ring of a function field over a finite field is locally compact.** -/
theorem locallyCompactSpace [Finite k] (hF : IsFunctionField k F) :
    LocallyCompactSpace (AdeleRing k F) :=
  have (P : Place k F) : Finite P.ResidueField :=
    have := P.finiteDimensional_residueField hF
    Module.finite_of_finite k
  inferInstance

/-! ### Repartitions as adeles -/

variable (k F) in
/-- The adele of a repartition: each entry, a function in `F`, is read in the completion at its
place. -/
def ofRepartition : repartitionSpace k F →ₗ[k] AdeleRing k F where
  toFun b := RestrictedProduct.mk (fun P ↦ P.completionEmbedding (b.val P)) <|
    (mem_repartitionSpace_iff.mp b.property).mono fun P hP ↦ by
      simpa [Place.mem_integers_iff] using hP
  map_add' b c := by ext P; simp
  map_smul' c b := by ext P; simp

@[simp]
theorem ofRepartition_apply (b : repartitionSpace k F) (P : Place k F) :
    ofRepartition k F b P = P.completionEmbedding (b.val P) := (rfl)

/-- A repartition is determined by its adele. -/
theorem ofRepartition_injective : Function.Injective (ofRepartition k F) := fun b c h ↦
  Subtype.ext <| funext fun P ↦ P.completionEmbedding.injective <| by
    simpa using congrArg (fun a : AdeleRing k F ↦ a P) h

/-! ### Principal adeles -/

/-- **The diagonal embedding** `F → 𝔸_F`, sending a function to the family of its images in all
completions, its *principal adele*. It needs `F / k` to be a function field, because a function
must have finitely many poles. -/
def diagonal (hF : IsFunctionField k F) : F →ₐ[k] AdeleRing k F where
  toFun f := ofRepartition k F ⟨Function.const _ f, const_mem_repartitionSpace hF f⟩
  map_one' := by ext P; simp
  map_mul' f g := by ext P; simp
  map_zero' := by ext P; simp
  map_add' f g := by ext P; simp
  commutes' c := by ext P; simp

variable (hF : IsFunctionField k F)

@[simp]
theorem diagonal_apply (f : F) (P : Place k F) : diagonal hF f P = P.completionEmbedding f := (rfl)

/-- The adele of a constant repartition is the principal adele of its value. -/
@[simp]
theorem ofRepartition_const (f : F) :
    ofRepartition k F ⟨Function.const _ f, const_mem_repartitionSpace hF f⟩ = diagonal hF f :=
  (rfl)

/-- The diagonal embedding of a function field in its adele ring is injective. -/
theorem diagonal_injective : Function.Injective (diagonal hF) := fun f g h ↦ by
  obtain ⟨P⟩ := Place.nonempty hF
  exact P.completionEmbedding.injective <| by
    simpa using congrArg (fun a : AdeleRing k F ↦ a P) h

/-- The *principal adeles*: the diagonal copy of `F` in `𝔸_F`, as a `k`-subspace. -/
def principalAdeles : Submodule k (AdeleRing k F) :=
  LinearMap.range (diagonal hF).toLinearMap

@[simp]
theorem mem_principalAdeles_iff {a : AdeleRing k F} :
    a ∈ principalAdeles hF ↔ ∃ f : F, diagonal hF f = a := Iff.rfl

theorem diagonal_mem_principalAdeles (f : F) : diagonal hF f ∈ principalAdeles hF := ⟨f, rfl⟩

/-- The adele of a repartition is principal exactly when the repartition is constant. -/
theorem ofRepartition_mem_principalAdeles_iff {b : repartitionSpace k F} :
    ofRepartition k F b ∈ principalAdeles hF ↔ b.val ∈ diagonalRepartitions k F := by
  rw [mem_principalAdeles_iff, mem_diagonalRepartitions_iff]
  refine exists_congr fun f ↦ ?_
  rw [← ofRepartition_const, ofRepartition_injective.eq_iff, Subtype.ext_iff]

end AdeleRing

end TauCeti
