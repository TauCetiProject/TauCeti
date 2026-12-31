/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.TensorProduct.JointEigenspace
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Intertwining.DirectSum
public import TauCeti.RepresentationTheory.Subrepresentation.GenEigenspace
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
public import TauCeti.RingTheory.TensorProduct.FactorIdempotent
import TauCeti.Algebra.Algebra.Epi
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.RepresentationTheory.BaseChange.AbsoluteSimplicity
import TauCeti.RepresentationTheory.BaseChange.AsModule
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.Intertwining.EndCenter
import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.RingTheory.Etale.EmbeddingEigenspace

/-!
# Decomposing a scalar extension along the endomorphism field

Let `ρ` be a representation of a monoid `G` on a `k`-module `V`, and let a commutative `k`-algebra
`E` act on `V` by equivariant endomorphisms, through `α : E →ₐ[k] IntertwiningMap ρ ρ`. For a
commutative `k`-algebra `L` and a `k`-algebra map `φ : E → L`, the vectors of `L ⊗[k] V` on which
every `e : E` acts as the scalar `φ e` form a subrepresentation
`ρ.baseChangeJointEigenspace α φ` of `L ⊗[k] ρ`.

If the prime spectrum of `L` is preconnected, for instance if `L` is a domain, and `L ⊗[k] E` is a
finite product of copies of `L`, for instance if `E` is a finite separable extension of a field `k`
and `L` is a separably closed field, then `L ⊗[k] ρ` is the direct sum of these subrepresentations
over all `φ`.

An individual joint eigenspace is a direct summand as soon as the evaluation `L ⊗[k] E → L` at `φ`
is the projection onto a direct factor (`AlgHom.IsBaseChangeFactor`). This holds for every `φ` in
the situation above, and also for every `φ` and every `L` if `E` is a finite separable extension of
a field `k`. The projection onto the summand is multiplication by the idempotent of the factor, and
the summand is the scalar extension along `φ` of `ρ`, regarded as a representation over `E` through
`α`.

Suppose moreover that `ρ` is irreducible over a field `k`, that `L` is a field, and that `E` is a
field consisting of all the endomorphisms of `ρ`. Then the joint eigenspaces at such `φ` stay
irreducible under every field extension of `L`, and are pairwise not isomorphic. No finiteness is
assumed of `V` or `G`, so this applies to irreducible admissible representations of `p`-adic groups
over a finite field, whose endomorphism rings are finite fields.

## Implementation notes

The joint eigenspaces are the subrepresentations `Representation.iInfGenEigenspaceSubrepresentation`
of the operators `L ⊗ α e`. For the `E`-module structure on `V` given by `α`, they are the joint
eigenspaces of `L ⊗[k] V` for the action `TauCeti.CentralBaseChange.module` of `L ⊗[k] E`
(`Representation.toSubmodule_baseChangeJointEigenspace`), and the decomposition is
`TauCeti.Algebra.IsFiniteSplit.isInternal_jointEigenspace_liftEquivRight`, which rests on
`AlgEquiv.isInternal_jointEigenspace_evalAlgHom_comp`.

The comparison with the scalar extension along `φ` is Mathlib's canonical map
`TensorProduct.mapOfCompatibleSMul`, from `L ⊗[k] V` to `L ⊗[E] V`. Its kernel is the kernel of the
idempotent of the factor (`AlgHom.factorIdempotent_smul_eq_zero_iff`).

The irreducibility comes from
`Representation.IsIrreducible.isIrreducible_baseChange_of_restrictScalars`. Here irreducibility
under every field extension is not the predicate `Representation.IsAbsolutelyIrreducible`, which
requires the space to be finite-dimensional. For the summands not to be isomorphic, one extends an
intertwining map between the summands at `φ` and `ψ` to an endomorphism of `L ⊗[k] ρ`. By
`Representation.IntertwiningMap.comp_baseChange_eq_baseChange_comp` it commutes with `E`, which acts
by `φ` on the source and by `ψ` on the target. So `φ e - ψ e` kills the image, and for an
isomorphism it kills the source, on which `L` acts faithfully. The cited lemma needs `L` to be
projective over `k`. If `E` is a field, this holds after replacing `k` by its residue field at the
kernel of `k → E`, which changes neither `L ⊗[k] V` nor the endomorphisms of `ρ`.

## Main definitions

* `Representation.baseChangeJointEigenspace`: the subrepresentation of `L ⊗[k] ρ` on which `E` acts
  through `φ`.
* `Representation.baseChangeJointEigenspaceProjection`: the equivariant projection onto the joint
  eigenspace at `φ`, if the evaluation at `φ` is the projection onto a direct factor.
* `Representation.directSumBaseChangeJointEigenspaceEquiv`: `L ⊗[k] ρ` is the direct sum of the
  joint eigenspaces, if the prime spectrum of `L` is preconnected and `L ⊗[k] E` is a finite product
  of copies of `L`.
* `Representation.baseChangeJointEigenspaceEquivBaseChange`: the joint eigenspace at the structure
  map `φ : E → L` is `L ⊗[E] ρ`, if `E` acts on `V` through `α` and `φ.IsBaseChangeFactor`.

## Main results

* `Representation.toSubmodule_baseChangeJointEigenspace`: if `E` acts on `V` through `α`, the
  underlying submodule of the joint eigenspace at `φ` is the joint eigenspace of the
  `L ⊗[k] E`-module `L ⊗[k] V` at the evaluation `L ⊗[k] E → L`.
* `Representation.coe_baseChangeJointEigenspaceProjection`: the projection is the action of the
  idempotent `AlgHom.factorIdempotent` of `L ⊗[k] E`.
* `Representation.isInternal_baseChangeJointEigenspace`: the joint eigenspaces form an internal
  direct sum, if the prime spectrum of `L` is preconnected and `L ⊗[k] E` is a finite product of
  copies of `L`.
* `Representation.intertwiningMap_apply_mem_baseChangeJointEigenspace`: an intertwining map from the
  joint eigenspace at `φ` to `L ⊗[k] ρ` takes values in that eigenspace, if `E` is central in the
  endomorphisms of `ρ`, `L` is projective over `k`, and `φ.IsBaseChangeFactor`.
* `Representation.intertwiningMap_baseChangeJointEigenspace_eq_zero`: there are no nonzero
  intertwining maps from the joint eigenspace at `φ` to the one at `ψ ≠ φ`, if `E` is central in the
  endomorphisms of `ρ`, `L` is projective over `k` with preconnected prime spectrum, and
  `φ.IsBaseChangeFactor`.
* `Representation.faithfulSMul_baseChangeJointEigenspace` and
  `Representation.nontrivial_baseChangeJointEigenspace`: if `V` is nonzero, `E` is a field and
  `φ.IsBaseChangeFactor`, then `L` acts faithfully on the joint eigenspace at `φ`, which is
  therefore nonzero if `L` is.
* `Representation.nonempty_equiv_baseChangeJointEigenspace_iff`: if `V` is nonzero, `E` is a field
  that is central in the endomorphisms of `ρ`, and `φ.IsBaseChangeFactor`, the joint eigenspace at
  `φ` is isomorphic to the one at `ψ` only if `φ = ψ`.
* `Representation.IsIrreducible.isIrreducible_baseChange_baseChangeJointEigenspace`: if `ρ` is
  irreducible with endomorphism field `E` and `φ.IsBaseChangeFactor`, the joint eigenspace at `φ`
  stays irreducible under every field extension.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, Lemme 1.7, p. 12.
-/

public section

open scoped TensorProduct DirectSum

open Algebra.TensorProduct (liftEquivRight)

namespace Representation

section Defs

variable {k E L G V : Type*} [CommRing k] [Semiring E] [Algebra k E] [CommRing L] [Algebra k L]
  [Monoid G] [AddCommGroup V] [Module k V]

/-- The **joint eigenspace** of `L ⊗[k] ρ` at a `k`-algebra map `φ : E → L`, for a `k`-algebra
`E` acting on `ρ` through `α`: the subrepresentation of the vectors on which every `e : E` acts as
the scalar `φ e`. -/
def baseChangeJointEigenspace (ρ : Representation k G V) (α : E →ₐ[k] IntertwiningMap ρ ρ)
    (φ : E →ₐ[k] L) : Subrepresentation (baseChange L ρ) :=
  (baseChange L ρ).iInfGenEigenspaceSubrepresentation
    (S := fun e ↦ (α e).toLinearMap.baseChange L)
    (fun e g ↦ (α e).toLinearMap_baseChange L ▸ ((α e).baseChange L).isIntertwining' g) φ fun _ ↦ 1

/-- A vector lies in the joint eigenspace at `φ` if and only if every `e : E` acts on it as the
scalar `φ e`. -/
@[simp]
theorem mem_baseChangeJointEigenspace {ρ : Representation k G V}
    {α : E →ₐ[k] IntertwiningMap ρ ρ} {φ : E →ₐ[k] L} {x : L ⊗[k] V} :
    x ∈ ρ.baseChangeJointEigenspace α φ ↔ ∀ e, (α e).toLinearMap.baseChange L x = φ e • x := by
  simp [baseChangeJointEigenspace]

end Defs

attribute [local instance low] TauCeti.CentralBaseChange.module

section Module

/-! ### The action of the extended algebra

Here `V` is an `E`-module, and `α` is its action. -/

variable {k E L G V : Type*} [CommRing k] [CommRing E] [Algebra k E] [CommRing L] [Algebra k L]
  [Monoid G] [AddCommGroup V] [Module k V] [Module E V] [IsScalarTower k E V]
  {ρ : Representation k G V} {α : E →ₐ[k] IntertwiningMap ρ ρ} {φ : E →ₐ[k] L}

private theorem baseChange_apply_eq_smul (hα : ∀ e v, α e v = e • v) (e : E) (x : L ⊗[k] V) :
    (α e).toLinearMap.baseChange L x = ((1 : L) ⊗ₜ[k] e) • x := by
  have h : (α e).toLinearMap = Algebra.lsmul k k V e := LinearMap.ext (hα e)
  rw [TauCeti.CentralBaseChange.one_tmul_smul, h]

/-- **The joint eigenspace of `L ⊗[k] ρ` at `φ` is a joint eigenspace of `L ⊗[k] V` as a module over
`L ⊗[k] E`.** Here `E` acts on `V` through `α`, and `L ⊗[k] E` acts on `L ⊗[k] V` by
`TauCeti.CentralBaseChange.module`. The eigenvalues are given by the evaluation `L ⊗[k] E → L` at
`φ`. -/
theorem toSubmodule_baseChangeJointEigenspace (hα : ∀ e v, α e v = e • v)
    (φ : E →ₐ[k] L) : (ρ.baseChangeJointEigenspace α φ).toSubmodule =
      (liftEquivRight k L E L φ).jointEigenspace L (L ⊗[k] V) := by
  ext x
  rw [Subrepresentation.mem_toSubmodule, mem_baseChangeJointEigenspace,
    AlgHom.mem_jointEigenspace_liftEquivRight_iff]
  simp only [baseChange_apply_eq_smul hα]

/-- On the joint eigenspace at `φ`, an element of `L ⊗[k] E` acts by its value at `φ`. -/
private theorem smul_eq_of_mem (hα : ∀ e v, α e v = e • v) {x : L ⊗[k] V}
    (hx : x ∈ ρ.baseChangeJointEigenspace α φ) (t : L ⊗[k] E) :
    t • x = liftEquivRight k L E L φ t • x := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_baseChangeJointEigenspace hα] at hx
  exact AlgHom.mem_jointEigenspace _ |>.1 hx t

variable [φ.IsBaseChangeFactor]

private theorem factorIdempotent_smul_mem (hα : ∀ e v, α e v = e • v) (x : L ⊗[k] V) :
    φ.factorIdempotent • x ∈ ρ.baseChangeJointEigenspace α φ :=
  mem_baseChangeJointEigenspace.2 fun e ↦ by
    rw [baseChange_apply_eq_smul hα, ← mul_smul, φ.one_tmul_mul_factorIdempotent, smul_assoc]

end Module

section Projection

variable {k E L G V : Type*} [CommRing k] [CommRing E] [Algebra k E] [CommRing L] [Algebra k L]
  [Monoid G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
  (α : E →ₐ[k] IntertwiningMap ρ ρ) (φ : E →ₐ[k] L) [φ.IsBaseChangeFactor]

/-- **The projection of `L ⊗[k] ρ` onto the joint eigenspace at `φ`**, if the evaluation
`L ⊗[k] E → L` at `φ` is the projection onto a direct factor. It is the action of the idempotent of
that factor. -/
noncomputable def baseChangeJointEigenspaceProjection :
    IntertwiningMap (baseChange L ρ) (ρ.baseChangeJointEigenspace α φ).toRepresentation :=
  letI : Module E V := Module.compHom V α.toRingHom
  haveI : IsScalarTower k E V := α.isScalarTower_compHom
  { toLinearMap := (TauCeti.CentralBaseChange.lsmul k L E V φ.factorIdempotent).codRestrict _
      (factorIdempotent_smul_mem (α := α) fun _ _ ↦ rfl)
    isIntertwining' g := LinearMap.ext fun x ↦ Subtype.ext <|
      ρ.centralBaseChange_lsmul_baseChange_apply
        (fun e v ↦ ((α e).isIntertwining _ _ g v).symm) φ.factorIdempotent x }

variable {ρ α φ}

/-- **The projection is the action of the idempotent.** For any `E`-module structure on `V` given by
`α`, the projection onto the joint eigenspace at `φ` is the action of `φ.factorIdempotent` on
`L ⊗[k] V`. -/
theorem coe_baseChangeJointEigenspaceProjection [inst : Module E V] [IsScalarTower k E V]
    (hα : ∀ e v, α e v = e • v) (x : L ⊗[k] V) :
    (ρ.baseChangeJointEigenspaceProjection α φ x : L ⊗[k] V) =
      TauCeti.CentralBaseChange.lsmul k L E V φ.factorIdempotent x := by
  obtain rfl : inst = Module.compHom V α.toRingHom := Module.ext' _ _ fun e v ↦ (hα e v).symm
  rfl

/-- The projection is the identity on the joint eigenspace. -/
@[simp]
theorem baseChangeJointEigenspaceProjection_apply_coe
    (x : (ρ.baseChangeJointEigenspace α φ).toSubmodule) :
    ρ.baseChangeJointEigenspaceProjection α φ (x : L ⊗[k] V) = x := by
  let : Module E V := Module.compHom V α.toRingHom
  have : IsScalarTower k E V := α.isScalarTower_compHom
  refine Subtype.ext ?_
  rw [coe_baseChangeJointEigenspaceProjection fun _ _ ↦ rfl, ← TauCeti.CentralBaseChange.smul_def,
    smul_eq_of_mem (fun _ _ ↦ rfl) x.property, φ.liftEquivRight_factorIdempotent, one_smul]

/-- The projection onto the joint eigenspace is surjective. -/
theorem baseChangeJointEigenspaceProjection_surjective :
    Function.Surjective (ρ.baseChangeJointEigenspaceProjection α φ) :=
  fun x ↦ ⟨x, baseChangeJointEigenspaceProjection_apply_coe x⟩

/-- If the prime spectrum of `L` is preconnected, for instance if `L` is a domain, the projection
onto the joint eigenspace at `φ` vanishes on the joint eigenspace at every `ψ ≠ φ`. -/
@[simp]
theorem baseChangeJointEigenspaceProjection_apply_coe_of_ne [PreconnectedSpace (PrimeSpectrum L)]
    {ψ : E →ₐ[k] L} (h : φ ≠ ψ) (x : (ρ.baseChangeJointEigenspace α ψ).toSubmodule) :
    ρ.baseChangeJointEigenspaceProjection α φ (x : L ⊗[k] V) = 0 := by
  let : Module E V := Module.compHom V α.toRingHom
  have : IsScalarTower k E V := α.isScalarTower_compHom
  refine Subtype.ext ?_
  rw [coe_baseChangeJointEigenspaceProjection fun _ _ ↦ rfl, ← TauCeti.CentralBaseChange.smul_def,
    smul_eq_of_mem (fun _ _ ↦ rfl) x.property, AlgHom.liftEquivRight_factorIdempotent_of_ne h,
    zero_smul, ZeroMemClass.coe_zero]

/-- An intertwining map from the joint eigenspace at `φ` to `L ⊗[k] ρ` takes values in that
eigenspace if the scalar extensions of the `α e` are central. -/
private theorem intertwiningMap_apply_mem_of_forall_comp_eq
    (hα : ∀ (F : IntertwiningMap (baseChange L ρ) (baseChange L ρ)) (e : E),
      F.comp ((α e).baseChange L) = ((α e).baseChange L).comp F)
    (f : IntertwiningMap (ρ.baseChangeJointEigenspace α φ).toRepresentation (baseChange L ρ))
    (x : (ρ.baseChangeJointEigenspace α φ).toSubmodule) :
    f x ∈ ρ.baseChangeJointEigenspace α φ := by
  -- Extended by zero, `f` commutes with `E`.
  let F := f.comp (ρ.baseChangeJointEigenspaceProjection α φ)
  have hF : F x = f x := by simp [F]
  refine mem_baseChangeJointEigenspace.2 fun e ↦ ?_
  have h : F ((α e).toLinearMap.baseChange L x) = (α e).toLinearMap.baseChange L (F x) := by
    simpa [IntertwiningMap.coe_baseChange, LinearMap.baseChange_eq_lTensor] using
      congr($(hα F e) (x : L ⊗[k] V))
  rw [← hF, ← h, mem_baseChangeJointEigenspace.1 x.property, map_smul]

/-- **Every intertwining map from the joint eigenspace at `φ` to `L ⊗[k] ρ` takes values in that
eigenspace**, if `L` is projective over `k`, the evaluation `L ⊗[k] E → L` at `φ` is the projection
onto a direct factor, and `E` commutes with all the endomorphisms of `ρ`. -/
theorem intertwiningMap_apply_mem_baseChangeJointEigenspace [Module.Projective k L]
    (hα : ∀ (f : IntertwiningMap ρ ρ) (e : E), Commute f (α e))
    (f : IntertwiningMap (ρ.baseChangeJointEigenspace α φ).toRepresentation (baseChange L ρ))
    (x : (ρ.baseChangeJointEigenspace α φ).toSubmodule) :
    f x ∈ ρ.baseChangeJointEigenspace α φ :=
  intertwiningMap_apply_mem_of_forall_comp_eq
    (fun F e ↦ IntertwiningMap.comp_baseChange_eq_baseChange_comp (fun f ↦ (hα f e).eq) F) f x

/-- **There are no nonzero intertwining maps between the joint eigenspaces at `φ ≠ ψ`**, if `L` is
projective over `k` with preconnected prime spectrum, for instance a domain that is free over `k`,
the evaluation `L ⊗[k] E → L` at `φ` is the projection onto a direct factor, and `E` commutes with
all the endomorphisms of `ρ`. The condition on `φ` holds in particular if `L ⊗[k] E` is a finite
product of copies of `L`. -/
theorem intertwiningMap_baseChangeJointEigenspace_eq_zero [PreconnectedSpace (PrimeSpectrum L)]
    [Module.Projective k L]
    (hα : ∀ (f : IntertwiningMap ρ ρ) (e : E), Commute f (α e)) {ψ : E →ₐ[k] L} (hφψ : φ ≠ ψ)
    (f : IntertwiningMap (ρ.baseChangeJointEigenspace α φ).toRepresentation
      (ρ.baseChangeJointEigenspace α ψ).toRepresentation) : f = 0 := by
  -- The values of `f` lie in both joint eigenspaces.
  refine IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
  have hmem : (f x : L ⊗[k] V) ∈ ρ.baseChangeJointEigenspace α φ := by
    simpa using intertwiningMap_apply_mem_baseChangeJointEigenspace hα
      ((ρ.baseChangeJointEigenspace α ψ).subtype.comp f) x
  have h := baseChangeJointEigenspaceProjection_apply_coe
    (⟨f x, hmem⟩ : (ρ.baseChangeJointEigenspace α φ).toSubmodule)
  rw [baseChangeJointEigenspaceProjection_apply_coe_of_ne hφψ] at h
  exact Subtype.ext congr(($h.symm : L ⊗[k] V))

end Projection

section Split

open TauCeti.Algebra.IsFiniteSplit

variable {k E L G V : Type*} [CommRing k] [CommRing E] [Algebra k E] [CommRing L]
  [PreconnectedSpace (PrimeSpectrum L)] [Algebra k L] [Monoid G] [AddCommGroup V] [Module k V]
  [Algebra.IsFiniteSplit L (L ⊗[k] E)]
  (ρ : Representation k G V) (α : E →ₐ[k] IntertwiningMap ρ ρ)

/-- **The joint eigenspaces decompose the scalar extension.** If the prime spectrum of `L` is
preconnected, for instance if `L` is a domain, and `L ⊗[k] E` is a finite product of copies of `L`,
then `L ⊗[k] V` is the internal direct sum of the joint eigenspaces at the `k`-algebra maps
`E → L`. -/
theorem isInternal_baseChangeJointEigenspace [DecidableEq (E →ₐ[k] L)] :
    DirectSum.IsInternal fun φ : E →ₐ[k] L ↦ (ρ.baseChangeJointEigenspace α φ).toSubmodule := by
  let : Module E V := Module.compHom V α.toRingHom
  have : IsScalarTower k E V := α.isScalarTower_compHom
  simp only [toSubmodule_baseChangeJointEigenspace (α := α) fun _ _ ↦ rfl]
  exact TauCeti.Algebra.IsFiniteSplit.isInternal_jointEigenspace_liftEquivRight
    (K := k) (Ω := L) (A := E) (T := L) (M := L ⊗[k] V)

omit [PreconnectedSpace (PrimeSpectrum L)] [Algebra.IsFiniteSplit L (L ⊗[k] E)] in
private theorem toLinearMap_directSumToModule_subtype [DecidableEq (E →ₐ[k] L)] :
    (IntertwiningMap.directSumToModule fun φ : E →ₐ[k] L ↦
      (ρ.baseChangeJointEigenspace α φ).subtype).toLinearMap =
        DirectSum.coeLinearMap fun φ : E →ₐ[k] L ↦ (ρ.baseChangeJointEigenspace α φ).toSubmodule :=
  DirectSum.linearMap_ext L fun φ ↦ LinearMap.ext fun x ↦ by simp

/-- If the prime spectrum of `L` is preconnected, for instance if `L` is a domain, and `L ⊗[k] E` is
a finite product of copies of `L`, the direct sum of the joint eigenspaces is equivalent to
`L ⊗[k] ρ`, by the sum of the inclusions. -/
noncomputable def directSumBaseChangeJointEigenspaceEquiv [DecidableEq (E →ₐ[k] L)] :
    (directSum fun φ : E →ₐ[k] L ↦ (ρ.baseChangeJointEigenspace α φ).toRepresentation).Equiv
      (baseChange L ρ) :=
  (IntertwiningMap.directSumToModule fun φ : E →ₐ[k] L ↦
    (ρ.baseChangeJointEigenspace α φ).subtype).ofBijective <| by
      rw [← IntertwiningMap.coe_toLinearMap, toLinearMap_directSumToModule_subtype]
      exact ρ.isInternal_baseChangeJointEigenspace α

/-- The equivalence with the direct sum is the sum of the inclusions, on arbitrary vectors. On a
single summand this is `Representation.directSumBaseChangeJointEigenspaceEquiv_lof`, which is the
`simp` lemma. -/
theorem directSumBaseChangeJointEigenspaceEquiv_apply [DecidableEq (E →ₐ[k] L)]
    (y : ⨁ φ : E →ₐ[k] L, (ρ.baseChangeJointEigenspace α φ).toSubmodule) :
    ρ.directSumBaseChangeJointEigenspaceEquiv α y =
      DirectSum.coeLinearMap (fun φ ↦ (ρ.baseChangeJointEigenspace α φ).toSubmodule) y := by
  rw [directSumBaseChangeJointEigenspaceEquiv, IntertwiningMap.coe_ofBijective,
    ← IntertwiningMap.coe_toLinearMap, toLinearMap_directSumToModule_subtype]

/-- The equivalence with the direct sum is the inclusion on each joint eigenspace. -/
@[simp]
theorem directSumBaseChangeJointEigenspaceEquiv_lof [DecidableEq (E →ₐ[k] L)] (φ : E →ₐ[k] L)
    (x : (ρ.baseChangeJointEigenspace α φ).toSubmodule) :
    ρ.directSumBaseChangeJointEigenspaceEquiv α (DirectSum.lof L (E →ₐ[k] L)
      (fun φ ↦ (ρ.baseChangeJointEigenspace α φ).toSubmodule) φ x) = (x : L ⊗[k] V) := by
  rw [directSumBaseChangeJointEigenspaceEquiv, IntertwiningMap.coe_ofBijective]
  simp

/-- The component at `φ` of a vector of `L ⊗[k] V` is its projection onto the joint eigenspace at
`φ`. -/
@[simp]
theorem directSumBaseChangeJointEigenspaceEquiv_symm_apply [DecidableEq (E →ₐ[k] L)]
    (x : L ⊗[k] V) (φ : E →ₐ[k] L) :
    (ρ.directSumBaseChangeJointEigenspaceEquiv α).symm x φ =
      ρ.baseChangeJointEigenspaceProjection α φ x := by
  let : Module E V := Module.compHom V α.toRingHom
  have : IsScalarTower k E V := α.isScalarTower_compHom
  -- Generalize the summands, to replace them by the joint eigenspaces of the module `L ⊗[k] V`.
  have h (P : (E →ₐ[k] L) → Submodule L (L ⊗[k] V))
      (hP : P = fun ψ ↦ (liftEquivRight k L E L
        ((IsScalarTower.toAlgHom k L L).comp ψ)).jointEigenspace L (L ⊗[k] V))
      (y : ⨁ ψ, P ψ) : (y φ : L ⊗[k] V) = φ.factorIdempotent • DirectSum.coeLinearMap P y := by
    subst hP
    have hy := coe_ofBijective_coeLinearMap_symm_apply_jointEigenspace_liftEquivRight
      (T := L) (DirectSum.coeLinearMap _ y) φ
    rw [tensorProductEquivPiBaseChange_self, AlgHom.tensorProductEquivPi_symm_single_one] at hy
    exact Eq.trans (congrArg (fun z ↦ (z φ : L ⊗[k] V))
      (LinearEquiv.ofBijective_symm_apply_apply _ y).symm) hy
  refine Subtype.ext ?_
  rw [coe_baseChangeJointEigenspaceProjection fun _ _ ↦ rfl, ← TauCeti.CentralBaseChange.smul_def,
    h _ (funext <| toSubmodule_baseChangeJointEigenspace fun _ _ ↦ rfl),
    ← directSumBaseChangeJointEigenspaceEquiv_apply, Equiv.apply_symm_apply]

end Split

section Twist

variable {k E L G V : Type*} [CommRing k] [CommRing E] [Algebra k E] [CommRing L] [Algebra k L]
  [Monoid G] [AddCommGroup V] [Module k V] [Module E V] [IsScalarTower k E V] [Algebra E L]
  [IsScalarTower k E L]

variable (ρ : Representation k G V) (α : E →ₐ[k] IntertwiningMap ρ ρ) (σ : Representation E G V)

variable (k L) in
/-- The canonical map `L ⊗[k] V → L ⊗[E] V` as an intertwining map out of the scalar extension of
`ρ`, for `ρ` the restriction of `σ`. -/
private def baseChangeRestrictScalarsMapOfEq {ρ : Representation k G V}
    (hσ : σ.restrictScalars k = ρ) : IntertwiningMap (baseChange L ρ) (baseChange L σ) where
  toLinearMap := (baseChangeRestrictScalarsMap k L σ).toLinearMap
  isIntertwining' := hσ ▸ (baseChangeRestrictScalarsMap k L σ).isIntertwining'

private theorem baseChangeRestrictScalarsMapOfEq_apply (hσ : σ.restrictScalars k = ρ)
    (x : L ⊗[k] V) :
    baseChangeRestrictScalarsMapOfEq k L σ hσ x =
      TensorProduct.mapOfCompatibleSMul E k L L V x := by
  rw [← toLinearMap_baseChangeRestrictScalarsMap σ]
  rfl

private theorem baseChangeRestrictScalarsMapOfEq_surjective (hσ : σ.restrictScalars k = ρ) :
    Function.Surjective (baseChangeRestrictScalarsMapOfEq k L σ hσ) := fun y ↦
  (TensorProduct.mapOfCompatibleSMul_surjective E k L L V y).imp fun x hx ↦
    (baseChangeRestrictScalarsMapOfEq_apply ρ σ hσ x).trans hx

variable [(IsScalarTower.toAlgHom k E L).IsBaseChangeFactor]

variable {ρ α} in
/-- The projection onto the joint eigenspace at the structure map and the canonical map to
`L ⊗[E] V` have the same kernel. -/
private theorem ker_baseChangeJointEigenspaceProjection (hα : ∀ e v, α e v = e • v)
    (hσ : σ.restrictScalars k = ρ) :
    (ρ.baseChangeJointEigenspaceProjection α (IsScalarTower.toAlgHom k E L)).ker =
      (baseChangeRestrictScalarsMapOfEq k L σ hσ).ker := by
  refine SetLike.ext fun x ↦ ?_
  rw [IntertwiningMap.mem_ker, IntertwiningMap.mem_ker, baseChangeRestrictScalarsMapOfEq_apply,
    ← AlgHom.factorIdempotent_smul_eq_zero_iff, TauCeti.CentralBaseChange.smul_def,
    ← coe_baseChangeJointEigenspaceProjection hα, ZeroMemClass.coe_eq_zero]

/-- **The joint eigenspace at the structure map is a scalar extension.** Let `σ` be a representation
over a commutative `k`-algebra `E` with restriction `ρ` to `k`, let `α` be the action of `E` on `ρ`
by scalar multiplication, `α e v = e • v`, and let `L` be a commutative `E`-algebra such that the
evaluation `L ⊗[k] E → L` is the projection onto a direct factor. Then the joint eigenspace of
`L ⊗[k] ρ` at the structure map `E → L` is equivalent to `L ⊗[E] σ`, by the canonical map
`a ⊗ v ↦ a ⊗ v`.

For any `k`-algebra map `φ : E → L`, this describes the joint eigenspace at `φ` when `L` is made
an `E`-algebra through `φ`. -/
noncomputable def baseChangeJointEigenspaceEquivBaseChange (hα : ∀ e v, α e v = e • v)
    (hσ : σ.restrictScalars k = ρ) :
    (ρ.baseChangeJointEigenspace α (IsScalarTower.toAlgHom k E L)).toRepresentation.Equiv
      (baseChange L σ) :=
  IntertwiningMap.equivOfSurjectiveOfKerEq
    (W := (ρ.baseChangeJointEigenspace α (IsScalarTower.toAlgHom k E L)).toSubmodule)
    (ρ.baseChangeJointEigenspaceProjection α (IsScalarTower.toAlgHom k E L))
    (baseChangeRestrictScalarsMapOfEq k L σ hσ)
    baseChangeJointEigenspaceProjection_surjective
    (baseChangeRestrictScalarsMapOfEq_surjective ρ σ hσ)
    (ker_baseChangeJointEigenspaceProjection σ hα hσ)

/-- The equivalence of a joint eigenspace with a scalar extension is the restriction of the
canonical map `L ⊗[k] V → L ⊗[E] V`. -/
@[simp]
theorem baseChangeJointEigenspaceEquivBaseChange_apply (hα : ∀ e v, α e v = e • v)
    (hσ : σ.restrictScalars k = ρ)
    (x : (ρ.baseChangeJointEigenspace α (IsScalarTower.toAlgHom k E L)).toSubmodule) :
    ρ.baseChangeJointEigenspaceEquivBaseChange α σ hα hσ x =
      TensorProduct.mapOfCompatibleSMul E k L L V x := by
  conv_lhs => rw [← baseChangeJointEigenspaceProjection_apply_coe x]
  rw [baseChangeJointEigenspaceEquivBaseChange, IntertwiningMap.equivOfSurjectiveOfKerEq_apply,
    baseChangeRestrictScalarsMapOfEq_apply]

/-- The inverse of the equivalence of a joint eigenspace with a scalar extension sends the canonical
image of `x : L ⊗[k] V` to the projection of `x` onto the joint eigenspace. -/
@[simp]
theorem baseChangeJointEigenspaceEquivBaseChange_symm_mapOfCompatibleSMul
    (hα : ∀ e v, α e v = e • v) (hσ : σ.restrictScalars k = ρ) (x : L ⊗[k] V) :
    (ρ.baseChangeJointEigenspaceEquivBaseChange α σ hα hσ).symm
        (TensorProduct.mapOfCompatibleSMul E k L L V x) =
      ρ.baseChangeJointEigenspaceProjection α (IsScalarTower.toAlgHom k E L) x := by
  rw [baseChangeJointEigenspaceEquivBaseChange, ← baseChangeRestrictScalarsMapOfEq_apply ρ σ hσ]
  exact IntertwiningMap.equivOfSurjectiveOfKerEq_symm_apply _ _ _ _ _ x

/-- The inverse of the equivalence of a joint eigenspace with a scalar extension sends `a ⊗ v` to
the projection of `a ⊗ v` onto the joint eigenspace. -/
@[simp]
theorem baseChangeJointEigenspaceEquivBaseChange_symm_tmul (hα : ∀ e v, α e v = e • v)
    (hσ : σ.restrictScalars k = ρ) (a : L) (v : V) :
    (ρ.baseChangeJointEigenspaceEquivBaseChange α σ hα hσ).symm (a ⊗ₜ[E] v) =
      ρ.baseChangeJointEigenspaceProjection α (IsScalarTower.toAlgHom k E L) (a ⊗ₜ[k] v) := by
  rw [← TensorProduct.mapOfCompatibleSMul_tmul E k L L V a v,
    baseChangeJointEigenspaceEquivBaseChange_symm_mapOfCompatibleSMul]

end Twist

section Isomorphic

variable {k E L G V : Type*} [CommRing k] [Field E] [Algebra k E] [CommRing L] [Algebra k L]
  [Monoid G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
  {α : E →ₐ[k] IntertwiningMap ρ ρ}

/-- **The coefficient ring acts faithfully on a joint eigenspace**, if `V` is nonzero, `E` is a
field and the evaluation `L ⊗[k] E → L` at `φ` is the projection onto a direct factor: the joint
eigenspace at `φ` maps onto the scalar extension of `V` along `φ`, which is a nonzero free
`L`-module. -/
theorem faithfulSMul_baseChangeJointEigenspace [Nontrivial V] (φ : E →ₐ[k] L)
    [hφ : φ.IsBaseChangeFactor] : FaithfulSMul L (ρ.baseChangeJointEigenspace α φ).toSubmodule := by
  cases subsingleton_or_nontrivial L
  · exact ⟨fun _ ↦ Subsingleton.elim _ _⟩
  let : Module E V := Module.compHom V α.toRingHom
  have : IsScalarTower k E V := α.isScalarTower_compHom
  let : Algebra E L := φ.toRingHom.toAlgebra
  have : IsScalarTower k E L := IsScalarTower.of_algHom φ
  -- The structure map `E → L` is `φ` by definition.
  have : (IsScalarTower.toAlgHom k E L).IsBaseChangeFactor := hφ
  refine ⟨fun {a b} hab ↦ eq_of_smul_eq_smul (α := L ⊗[E] V) fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := TensorProduct.mapOfCompatibleSMul_surjective E k L L V y
  have h := congrArg Subtype.val
    (hab ⟨_, factorIdempotent_smul_mem (φ := φ) (α := α) (fun _ _ ↦ rfl) x⟩)
  rw [← sub_eq_zero, ← map_smul, ← map_smul, ← map_sub, ← AlgHom.factorIdempotent_smul_eq_zero_iff,
    smul_sub, sub_eq_zero, smul_comm, smul_comm _ b]
  exact h

/-- **The joint eigenspace at `φ` is nonzero**, if `V` and `L` are, `E` is a field and the
evaluation `L ⊗[k] E → L` at `φ` is the projection onto a direct factor. Neither irreducibility of
`ρ` nor splitting of `L ⊗[k] E` is needed. -/
theorem nontrivial_baseChangeJointEigenspace [Nontrivial V] [Nontrivial L]
    (φ : E →ₐ[k] L) [φ.IsBaseChangeFactor] :
    Nontrivial (ρ.baseChangeJointEigenspace α φ).toSubmodule := by
  have := faithfulSMul_baseChangeJointEigenspace (ρ := ρ) (α := α) φ
  by_contra h
  have := not_nontrivial_iff_subsingleton.1 h
  exact zero_ne_one (eq_of_smul_eq_smul (α := (ρ.baseChangeJointEigenspace α φ).toSubmodule)
    fun _ ↦ Subsingleton.elim ((0 : L) • _) _)

/-- If `k` acts on `L` and `V` through a field `K` for which `k → K` is an epimorphism of rings, the
scalar extension to `L` of a central endomorphism of `ρ` is central, although `L` need not be
projective over `k`. -/
private theorem comp_baseChange_eq_baseChange_comp_of_isEpi (K : Type*) [Field K] [Algebra k K]
    [Algebra.IsEpi k K] [Algebra K L] [IsScalarTower k K L] [Module K V] [IsScalarTower k K V]
    {c : IntertwiningMap ρ ρ} (hc : ∀ f : IntertwiningMap ρ ρ, f.comp c = c.comp f)
    (F : IntertwiningMap (baseChange L ρ) (baseChange L ρ)) :
    F.comp (c.baseChange L) = (c.baseChange L).comp F := by
  -- Every `k`-linear map between `K`-modules is `K`-linear, so `ρ` is the restriction of a
  -- representation `σ` over `K`, and `L ⊗[k] V = L ⊗[K] V`.
  have : LinearMap.CompatibleSMul V V K k := ⟨Algebra.IsEpi.linearMap_map_smul⟩
  have := Algebra.IsEpi.tensorProduct_compatibleSMul k K L V
  obtain ⟨σ, rfl⟩ : ∃ σ : Representation K G V, σ.restrictScalars k = ρ :=
    ⟨ρ.restrictScalars K, by ext; simp⟩
  obtain ⟨d, rfl⟩ : ∃ d : IntertwiningMap σ σ, d.restrictScalars k = c :=
    ⟨⟨c.toLinearMap.restrictScalars K, fun g ↦ LinearMap.ext fun v ↦ by
      simpa using c.isIntertwining _ _ g v⟩, DFunLike.ext _ _ fun v ↦ by simp⟩
  -- Transport `F` to `L ⊗[K] V`, where `L` is free over `K`.
  let ε : (baseChange L (σ.restrictScalars k)).Equiv (baseChange L σ) :=
    (baseChangeRestrictScalarsMap k L σ).ofBijective <| by
      rw [← IntertwiningMap.coe_toLinearMap, toLinearMap_baseChangeRestrictScalarsMap]
      exact (TensorProduct.equivOfCompatibleSMul K k L L V).bijective
  have hε (x : L ⊗[k] V) : ε ((d.restrictScalars k).baseChange L x) = d.baseChange L (ε x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a v => simp [ε]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := IntertwiningMap.comp_baseChange_eq_baseChange_comp (c := d) (d := d)
    (fun f ↦ DFunLike.ext _ _ fun v ↦ by simpa using congr($(hc (f.restrictScalars k)) v))
    ((ε.toIntertwiningMap.comp F).comp ε.symm.toIntertwiningMap)
  refine DFunLike.ext _ _ fun x ↦ ε.toLinearEquiv.injective ?_
  simpa [← hε] using congr($h (ε x))

/-- If `E` is a field that is central in the endomorphisms of `ρ` and maps to `L`, then its action
on `L ⊗[k] V` is central in the endomorphisms of `L ⊗[k] ρ`, for every commutative ring `k`. -/
private theorem comp_baseChange_eq_baseChange_comp_of_field
    (hα : ∀ (f : IntertwiningMap ρ ρ) (e : E), Commute f (α e)) (φ : E →ₐ[k] L)
    (F : IntertwiningMap (baseChange L ρ) (baseChange L ρ)) (e : E) :
    F.comp ((α e).baseChange L) = ((α e).baseChange L).comp F := by
  -- The structure map `k → E` factors through the residue field `K` at its kernel.
  let p := RingHom.ker (algebraMap k E)
  have : p.IsPrime := RingHom.ker_isPrime _
  let K := p.ResidueField
  let ι : K →ₐ[k] E := Ideal.ResidueField.liftₐ p (Algebra.ofId k E) le_rfl fun x hx ↦
    IsUnit.mk0 _ hx
  have : Algebra.IsEpi (Localization.AtPrime p) K :=
    Algebra.isEpi_of_surjective_algebraMap _ _ IsLocalRing.residue_surjective
  have : Algebra.IsEpi k K := .trans k (Localization.AtPrime p) K
  let : Module K V := Module.compHom V (α.comp ι).toRingHom
  have : IsScalarTower k K V := (α.comp ι).isScalarTower_compHom
  let : Algebra K L := (φ.comp ι).toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algHom (φ.comp ι)
  exact comp_baseChange_eq_baseChange_comp_of_isEpi K (fun f ↦ (hα f e).eq) F

/-- **Different joint eigenspaces are not isomorphic**, if `V` is nonzero, `E` is a field commuting
with all the endomorphisms of `ρ`, and the evaluation `L ⊗[k] E → L` at `φ` is the projection onto
a direct factor, for instance because `k` is a field and `E` is finite and separable over `k`. Here
`L` is any commutative algebra over the commutative ring `k`, not necessarily projective. If its
prime spectrum is not preconnected, there can be nonzero intertwining maps between different joint
eigenspaces, but no isomorphisms. This applies to an irreducible `ρ` over a field and the centre `E`
of its endomorphism ring. -/
theorem nonempty_equiv_baseChangeJointEigenspace_iff [Nontrivial V]
    (hα : ∀ (f : IntertwiningMap ρ ρ) (e : E), Commute f (α e)) {φ ψ : E →ₐ[k] L}
    [hφ : φ.IsBaseChangeFactor] :
    Nonempty ((ρ.baseChangeJointEigenspace α φ).toRepresentation.Equiv
      (ρ.baseChangeJointEigenspace α ψ).toRepresentation) ↔ φ = ψ := by
  refine ⟨fun ⟨f⟩ ↦ AlgHom.ext fun e ↦ ?_, fun h ↦ h ▸ ⟨.refl _⟩⟩
  have := faithfulSMul_baseChangeJointEigenspace (ρ := ρ) (α := α) φ
  refine eq_of_smul_eq_smul (α := (ρ.baseChangeJointEigenspace α φ).toSubmodule) fun x ↦
    f.toLinearEquiv.injective (Subtype.ext ?_)
  -- The vector `f x` lies in both joint eigenspaces, so `e` acts on it as `φ e` and as `ψ e`.
  have hmem : (f x : L ⊗[k] V) ∈ ρ.baseChangeJointEigenspace α φ := by
    simpa using intertwiningMap_apply_mem_of_forall_comp_eq
      (comp_baseChange_eq_baseChange_comp_of_field hα φ)
      ((ρ.baseChangeJointEigenspace α ψ).subtype.comp f.toIntertwiningMap) x
  simpa using (mem_baseChangeJointEigenspace.1 hmem e).symm.trans
    (mem_baseChangeJointEigenspace.1 (f x).property e)

end Isomorphic

section Irreducible

variable {k E L G V : Type*} [Field k] [Field E] [Algebra k E] [Field L] [Algebra k L]
  [Monoid G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
  {α : E →ₐ[k] IntertwiningMap ρ ρ}

/-- The irreducibility of the field extensions of the joint eigenspace at the structure map
`E → L`. -/
private theorem IsIrreducible.isIrreducible_baseChange_baseChangeJointEigenspace_toAlgHom
    [Algebra E L] [IsScalarTower k E L] [(IsScalarTower.toAlgHom k E L).IsBaseChangeFactor]
    (hρ : ρ.IsIrreducible) (hα : Function.Surjective α) (L' : Type*) [Field L'] [Algebra L L'] :
    (baseChange L' (ρ.baseChangeJointEigenspace α
      (IsScalarTower.toAlgHom k E L)).toRepresentation).IsIrreducible := by
  -- As `α` is surjective, its values are central. So `E` acts on `V` through the centre of the
  -- endomorphism ring, and on `L'` through `L`.
  let β : E →ₐ[k] Subalgebra.center k (IntertwiningMap ρ ρ) :=
    α.codRestrict _ fun e ↦ Subalgebra.mem_center_iff.2 fun f ↦ by
      obtain ⟨e', rfl⟩ := hα f
      rw [← map_mul, mul_comm, map_mul]
  let : Module E V := Module.compHom V β.toRingHom
  have hsmul (e : E) (v : V) : α e v = e • v := rfl
  have : IsScalarTower k E V := β.isScalarTower_compHom
  have : LinearMap.CompatibleSMul V V E (Subalgebra.center k (IntertwiningMap ρ ρ)) :=
    .of_compHom (σ := β.toRingHom) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  let σ : Representation E G V := ρ.overEndCenter.restrictScalars E
  have hσ : σ.restrictScalars k = ρ := by ext; simp [σ]
  let : Algebra E L' := ((algebraMap L L').comp (algebraMap E L)).toAlgebra
  have : IsScalarTower E L L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine Equiv.isIrreducible ((baseChangeTowerEquiv σ).symm.trans
    ((ρ.baseChangeJointEigenspaceEquivBaseChange α σ hsmul hσ).baseChange L').symm) ?_
  refine IsIrreducible.isIrreducible_baseChange_of_restrictScalars (k := k) (hσ ▸ hρ) ?_ L'
  rw [hσ]
  exact fun f ↦ (hα f).imp fun e he v ↦ by rw [← hsmul, he]

/-- **The joint eigenspaces stay irreducible under field extensions.** If `ρ` is irreducible, `E` is
the field of all its endomorphisms, and the evaluation `L ⊗[k] E → L` at `φ` is the projection onto
a direct factor, for instance because `L ⊗[k] E` is a finite product of copies of `L` or because `E`
is finite and separable over `k`, then `L' ⊗[L] W` is irreducible for the joint eigenspace `W` of `L
⊗[k] ρ` at `φ` and every field extension `L'` of `L`. -/
theorem IsIrreducible.isIrreducible_baseChange_baseChangeJointEigenspace (hρ : ρ.IsIrreducible)
    (hα : Function.Surjective α) (φ : E →ₐ[k] L) [hφ : φ.IsBaseChangeFactor] (L' : Type*)
    [Field L'] [Algebra L L'] :
    (baseChange L' (ρ.baseChangeJointEigenspace α φ).toRepresentation).IsIrreducible := by
  let : Algebra E L := φ.toRingHom.toAlgebra
  have : IsScalarTower k E L := IsScalarTower.of_algHom φ
  -- The structure map `E → L` is `φ` by definition.
  have : (IsScalarTower.toAlgHom k E L).IsBaseChangeFactor := hφ
  exact hρ.isIrreducible_baseChange_baseChangeJointEigenspace_toAlgHom (L := L) hα L'

/-- **The joint eigenspaces are irreducible**, if `ρ` is irreducible, `E` is the field of all its
endomorphisms, and the evaluation `L ⊗[k] E → L` at `φ` is the projection onto a direct factor, for
instance because `L ⊗[k] E` is a finite product of copies of `L`. -/
theorem IsIrreducible.isIrreducible_baseChangeJointEigenspace (hρ : ρ.IsIrreducible)
    (hα : Function.Surjective α) (φ : E →ₐ[k] L) [φ.IsBaseChangeFactor] :
    IsIrreducible (V := (ρ.baseChangeJointEigenspace α φ).toSubmodule)
      (ρ.baseChangeJointEigenspace α φ).toRepresentation :=
  (baseChangeSelfEquiv _).isIrreducible
    (hρ.isIrreducible_baseChange_baseChangeJointEigenspace hα φ L)

end Irreducible

end Representation
