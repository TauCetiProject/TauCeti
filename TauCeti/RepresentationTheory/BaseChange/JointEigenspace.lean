/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Intertwining.DirectSum
public import TauCeti.RepresentationTheory.Subrepresentation.GenEigenspace
public import TauCeti.RingTheory.TensorProduct.FactorIdempotent
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.Eigenspace.TensorProduct.JointEigenspace
import TauCeti.RepresentationTheory.BaseChange.AbsoluteSimplicity
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.Intertwining.EndModule
import TauCeti.RingTheory.Etale.EmbeddingEigenspace
import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
import TauCeti.RingTheory.TensorProduct.PartitionQuotient

/-!
# Decomposing a scalar extension along the endomorphism field

Let `ρ` be a representation of a monoid `G` on a `k`-module `V`, and let a commutative `k`-algebra
`E` act on `V` by equivariant endomorphisms, through `α : E →ₐ[k] IntertwiningMap ρ ρ`. For a
commutative `k`-algebra `L` and a `k`-algebra map `φ : E → L`, the vectors of `L ⊗[k] V` on which
every `e : E` acts as the scalar `φ e` form a subrepresentation
`ρ.baseChangeJointEigenspace α φ` of `L ⊗[k] ρ`.

If `L` is a domain and `L ⊗[k] E` is a finite product of copies of `L`, for instance if `E` is a
finite separable extension of a field `k` and `L` is a separably closed field, then `L ⊗[k] ρ` is
the direct sum of these subrepresentations over all `φ`.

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
eigenspaces of `L ⊗[k] V` for the action `TauCeti.CentralBaseChange.module` of `L ⊗[k] E`, and the
decomposition is `TauCeti.Algebra.IsFiniteSplit.isInternal_jointEigenspace_liftEquivRight`, which
rests on `AlgEquiv.isInternal_jointEigenspace_evalAlgHom_comp`.

The comparison with the scalar extension along `φ` is Mathlib's canonical map
`TensorProduct.mapOfCompatibleSMul`, from `L ⊗[k] V` to `L ⊗[E] V`. Its kernel is computed by
`TauCeti.embeddingKernel_eq_ker`.

The irreducibility comes from
`Representation.IsIrreducible.isIrreducible_baseChange_of_restrictScalars`. Here irreducibility
under every field extension is not the predicate `Representation.IsAbsolutelyIrreducible`, which
requires the space to be finite-dimensional. For the summands not to be isomorphic, one extends an
intertwining map between the summands at `φ` and `ψ` to an endomorphism of `L ⊗[k] ρ`. By
`Representation.IntertwiningMap.comp_baseChange_eq_baseChange_comp` it commutes with `E`, which acts
by `φ` on the source and by `ψ` on the target.

## Main definitions

* `Representation.baseChangeJointEigenspace`: the subrepresentation of `L ⊗[k] ρ` on which `E` acts
  through `φ`.
* `Representation.baseChangeJointEigenspaceProjection`: the equivariant projection onto the joint
  eigenspace at `φ`, if the evaluation at `φ` is the projection onto a direct factor.
* `Representation.directSumBaseChangeJointEigenspaceEquiv`: `L ⊗[k] ρ` is the direct sum of the
  joint eigenspaces, if `L ⊗[k] E` is a finite product of copies of the domain `L`.
* `Representation.baseChangeJointEigenspaceEquivBaseChange`: the joint eigenspace at the structure
  map `E → L` is `L ⊗[E] ρ`, if `E` acts on `V` through `α`.

## Main results

* `Representation.isInternal_baseChangeJointEigenspace`: the joint eigenspaces form an internal
  direct sum, if `L ⊗[k] E` is a finite product of copies of the domain `L`.
* `Representation.intertwiningMap_baseChangeJointEigenspace_eq_zero`: there are no nonzero
  intertwining maps from the joint eigenspace at `φ` to the one at `ψ ≠ φ`, if `E` is central in the
  endomorphisms of `ρ`, `L` is a domain that is free over `k`, and the evaluation at `φ` is the
  projection onto a direct factor.
* `Representation.IsIrreducible.isIrreducible_baseChange_baseChangeJointEigenspace`: the joint
  eigenspaces stay irreducible under every field extension, if `ρ` is irreducible with endomorphism
  field `E`.
* `Representation.IsIrreducible.nonempty_equiv_baseChangeJointEigenspace_iff`: they are then
  pairwise not isomorphic.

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

private theorem toSubmodule_baseChangeJointEigenspace (hα : ∀ e v, α e v = e • v)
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

/-- The action of `L ⊗[k] E` commutes with the group. -/
private theorem smul_baseChange_apply (hα : ∀ e v, α e v = e • v) (t : L ⊗[k] E) (g : G)
    (x : L ⊗[k] V) : t • baseChange L ρ g x = baseChange L ρ g (t • x) := by
  let f : V →ₗ[E] V :=
    { __ := (ρ g).toAddMonoidHom
      map_smul' e v := by simpa [hα] using ((α e).isIntertwining _ _ g v).symm }
  have hf : f.restrictScalars k = ρ g := rfl
  have h (y : L ⊗[k] V) : baseChange L ρ g y = TauCeti.CentralBaseChange.map L f y := by
    rw [baseChange_apply, ← hf, TauCeti.CentralBaseChange.coe_map, LinearMap.baseChange_eq_lTensor]
  rw [h, h, map_smul]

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
      smul_baseChange_apply (α := α) (fun _ _ ↦ rfl) φ.factorIdempotent g x }

variable {ρ α φ}

/-- For any `E`-module structure on `V` given by `α`, the projection is the action of the
idempotent. -/
private theorem coe_baseChangeJointEigenspaceProjection [inst : Module E V] [IsScalarTower k E V]
    (hα : ∀ e v, α e v = e • v) (x : L ⊗[k] V) :
    (ρ.baseChangeJointEigenspaceProjection α φ x : L ⊗[k] V) = φ.factorIdempotent • x := by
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
  rw [coe_baseChangeJointEigenspaceProjection fun _ _ ↦ rfl, smul_eq_of_mem (fun _ _ ↦ rfl)
    x.property, φ.liftEquivRight_factorIdempotent, one_smul]

/-- Over a domain, the projection onto the joint eigenspace at `φ` vanishes on the joint eigenspace
at every `ψ ≠ φ`. -/
theorem baseChangeJointEigenspaceProjection_apply_coe_of_ne [IsDomain L] {ψ : E →ₐ[k] L}
    (h : φ ≠ ψ) (x : (ρ.baseChangeJointEigenspace α ψ).toSubmodule) :
    ρ.baseChangeJointEigenspaceProjection α φ (x : L ⊗[k] V) = 0 := by
  let : Module E V := Module.compHom V α.toRingHom
  have : IsScalarTower k E V := α.isScalarTower_compHom
  refine Subtype.ext ?_
  rw [coe_baseChangeJointEigenspaceProjection fun _ _ ↦ rfl, smul_eq_of_mem (fun _ _ ↦ rfl)
    x.property, AlgHom.liftEquivRight_factorIdempotent_of_ne h, zero_smul]
  rfl

/-- **There are no nonzero intertwining maps between the joint eigenspaces at `φ ≠ ψ`**, if `L` is a
domain that is free over `k`, the evaluation `L ⊗[k] E → L` at `φ` is the projection onto a direct
factor, and `E` commutes with all the endomorphisms of `ρ`. The condition on `φ` holds in particular
if `L ⊗[k] E` is a finite product of copies of `L`. -/
theorem intertwiningMap_baseChangeJointEigenspace_eq_zero [IsDomain L] [Module.Free k L]
    (hα : ∀ (f : IntertwiningMap ρ ρ) (e : E), Commute f (α e)) {ψ : E →ₐ[k] L} (hφψ : φ ≠ ψ)
    (f : IntertwiningMap (ρ.baseChangeJointEigenspace α φ).toRepresentation
      (ρ.baseChangeJointEigenspace α ψ).toRepresentation) : f = 0 := by
  -- Extended by zero, `f` commutes with `E`, so its values lie in both joint eigenspaces.
  let F := (ρ.baseChangeJointEigenspace α ψ).subtype.comp
    (f.comp (ρ.baseChangeJointEigenspaceProjection α φ))
  have hF (x : (ρ.baseChangeJointEigenspace α φ).toSubmodule) : F x = f x := by simp [F]
  refine IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
  have hmem : (f x : L ⊗[k] V) ∈ ρ.baseChangeJointEigenspace α φ := by
    refine mem_baseChangeJointEigenspace.2 fun e ↦ ?_
    have h : F ((α e).toLinearMap.baseChange L x) = (α e).toLinearMap.baseChange L (F x) := by
      have hc := F.comp_baseChange_eq_baseChange_comp (c := α e) (d := α e) fun f ↦ (hα f e).eq
      simpa [IntertwiningMap.coe_baseChange, LinearMap.baseChange_eq_lTensor] using
        congr($hc (x : L ⊗[k] V))
    rw [← hF, ← h, mem_baseChangeJointEigenspace.1 x.property, map_smul]
  have h := baseChangeJointEigenspaceProjection_apply_coe
    (⟨f x, hmem⟩ : (ρ.baseChangeJointEigenspace α φ).toSubmodule)
  rw [baseChangeJointEigenspaceProjection_apply_coe_of_ne hφψ] at h
  exact Subtype.ext congr(($h.symm : L ⊗[k] V))

end Projection

section Split

variable {k E L G V : Type*} [CommRing k] [CommRing E] [Algebra k E] [CommRing L] [IsDomain L]
  [Algebra k L] [Monoid G] [AddCommGroup V] [Module k V] [Algebra.IsFiniteSplit L (L ⊗[k] E)]
  (ρ : Representation k G V) (α : E →ₐ[k] IntertwiningMap ρ ρ)

/-- **The joint eigenspaces decompose the scalar extension.** If `L` is a domain and `L ⊗[k] E` is a
finite product of copies of `L`, then `L ⊗[k] V` is the internal direct sum of the joint eigenspaces
at the `k`-algebra maps `E → L`. -/
theorem isInternal_baseChangeJointEigenspace [DecidableEq (E →ₐ[k] L)] :
    DirectSum.IsInternal fun φ : E →ₐ[k] L ↦ (ρ.baseChangeJointEigenspace α φ).toSubmodule := by
  let : Module E V := Module.compHom V α.toRingHom
  have : IsScalarTower k E V := α.isScalarTower_compHom
  simp only [toSubmodule_baseChangeJointEigenspace (α := α) fun _ _ ↦ rfl]
  exact TauCeti.Algebra.IsFiniteSplit.isInternal_jointEigenspace_liftEquivRight
    (K := k) (Ω := L) (A := E) (T := L) (M := L ⊗[k] V)

/-- If `L` is a domain and `L ⊗[k] E` is a finite product of copies of `L`, the direct sum of the
joint eigenspaces is equivalent to `L ⊗[k] ρ`, by the sum of the inclusions. -/
noncomputable def directSumBaseChangeJointEigenspaceEquiv [DecidableEq (E →ₐ[k] L)] :
    (directSum fun φ : E →ₐ[k] L ↦ (ρ.baseChangeJointEigenspace α φ).toRepresentation).Equiv
      (baseChange L ρ) :=
  (IntertwiningMap.directSumToModule fun φ : E →ₐ[k] L ↦
    (ρ.baseChangeJointEigenspace α φ).subtype).ofBijective <| by
      have h : (IntertwiningMap.directSumToModule fun φ : E →ₐ[k] L ↦
          (ρ.baseChangeJointEigenspace α φ).subtype).toLinearMap =
          DirectSum.coeLinearMap fun φ : E →ₐ[k] L ↦
            (ρ.baseChangeJointEigenspace α φ).toSubmodule :=
        DirectSum.linearMap_ext L fun φ ↦ LinearMap.ext fun x ↦ by simp
      rw [← IntertwiningMap.coe_toLinearMap, h]
      exact ρ.isInternal_baseChangeJointEigenspace α

/-- The equivalence with the direct sum is the inclusion on each joint eigenspace. -/
@[simp]
theorem directSumBaseChangeJointEigenspaceEquiv_lof [DecidableEq (E →ₐ[k] L)] (φ : E →ₐ[k] L)
    (x : (ρ.baseChangeJointEigenspace α φ).toSubmodule) :
    ρ.directSumBaseChangeJointEigenspaceEquiv α (DirectSum.lof L (E →ₐ[k] L)
      (fun φ ↦ (ρ.baseChangeJointEigenspace α φ).toSubmodule) φ x) = (x : L ⊗[k] V) :=
  (IntertwiningMap.directSumToModule_lof
    (fun φ : E →ₐ[k] L ↦ (ρ.baseChangeJointEigenspace α φ).subtype) φ x).trans <| by simp

/-- The component at `φ` of a vector of `L ⊗[k] V` is its projection onto the joint eigenspace at
`φ`. -/
@[simp]
theorem directSumBaseChangeJointEigenspaceEquiv_symm_apply [DecidableEq (E →ₐ[k] L)]
    (x : L ⊗[k] V) (φ : E →ₐ[k] L) :
    (ρ.directSumBaseChangeJointEigenspaceEquiv α).symm x φ =
      ρ.baseChangeJointEigenspaceProjection α φ x := by
  obtain ⟨y, rfl⟩ : ∃ y, ρ.directSumBaseChangeJointEigenspaceEquiv α y = x :=
    ⟨_, Equiv.apply_symm_apply _ x⟩
  rw [Equiv.symm_apply_apply]
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y z hy hz => rw [DirectSum.add_apply, hy, hz, map_add, map_add]
  | of ψ y =>
    rw [← DirectSum.lof_eq_of L, directSumBaseChangeJointEigenspaceEquiv_lof]
    by_cases h : φ = ψ
    · subst h
      rw [DirectSum.lof_apply, baseChangeJointEigenspaceProjection_apply_coe]
    · rw [baseChangeJointEigenspaceProjection_apply_coe_of_ne h, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ h]

end Split

section Twist

variable {k E L G V : Type*} [CommRing k] [CommRing E] [Algebra k E] [CommRing L] [Algebra k L]
  [Monoid G] [AddCommGroup V] [Module k V] [Module E V] [IsScalarTower k E V] [Algebra E L]
  [IsScalarTower k E L]

/-- The map `L ⊗[k] V → L ⊗[E] V` turns the action of `L ⊗[k] E` into its value at the structure
map `E → L`. -/
private theorem mapOfCompatibleSMul_smul (t : L ⊗[k] E) (x : L ⊗[k] V) :
    TensorProduct.mapOfCompatibleSMul E k L L V (t • x) =
      liftEquivRight k L E L (IsScalarTower.toAlgHom k E L) t •
        TensorProduct.mapOfCompatibleSMul E k L L V x := by
  induction t with
  | add t u ht hu => simp only [add_smul, map_add, ht, hu]
  | tmul a e =>
    induction x with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul b v => simp [TensorProduct.smul_tmul', Algebra.smul_def, mul_assoc,
        mul_left_comm]

variable (ρ : Representation k G V) (α : E →ₐ[k] IntertwiningMap ρ ρ) (σ : Representation E G V)

variable (L) in
/-- The canonical map `L ⊗[k] V → L ⊗[E] V`, restricted to the joint eigenspace at the structure
map. -/
private noncomputable def baseChangeJointEigenspaceToBaseChange (hσ : σ.restrictScalars k = ρ) :
    IntertwiningMap
      (ρ.baseChangeJointEigenspace α (IsScalarTower.toAlgHom k E L)).toRepresentation
      (baseChange L σ) :=
  IntertwiningMap.comp
    { toLinearMap := TensorProduct.mapOfCompatibleSMul E k L L V
      isIntertwining' := hσ ▸ fun g ↦ by
        simpa using (baseChangeRestrictScalarsMap k L σ).isIntertwining' g }
    (ρ.baseChangeJointEigenspace α (IsScalarTower.toAlgHom k E L)).subtype

private theorem baseChangeJointEigenspaceToBaseChange_apply (hσ : σ.restrictScalars k = ρ)
    (x : (ρ.baseChangeJointEigenspace α (IsScalarTower.toAlgHom k E L)).toSubmodule) :
    ρ.baseChangeJointEigenspaceToBaseChange L α σ hσ x =
      TensorProduct.mapOfCompatibleSMul E k L L V x := by
  rw [baseChangeJointEigenspaceToBaseChange, IntertwiningMap.comp_apply,
    Subrepresentation.coe_subtype]
  rfl

variable [(IsScalarTower.toAlgHom k E L).IsBaseChangeFactor]

/-- A vector of `L ⊗[k] V` with zero image in `L ⊗[E] V` is killed by the idempotent at the
structure map `E → L`. -/
private theorem factorIdempotent_smul_eq_zero {x : L ⊗[k] V}
    (hx : TensorProduct.mapOfCompatibleSMul E k L L V x = 0) :
    (IsScalarTower.toAlgHom k E L).factorIdempotent • x = 0 := by
  rw [← LinearMap.mem_ker, ← TauCeti.embeddingKernel_eq_ker] at hx
  suffices h : TauCeti.embeddingKernel V (IsScalarTower.toAlgHom k E L) ≤ LinearMap.ker
      (TauCeti.CentralBaseChange.lsmul k L E V (IsScalarTower.toAlgHom k E L).factorIdempotent) from
    LinearMap.mem_ker.1 (h hx)
  refine TauCeti.embeddingKernel_le_iff.2 fun e v ↦ ?_
  -- The idempotent is balanced over `E`, so it kills the generators.
  have h₁ : (1 : L) ⊗ₜ[k] (e • v) = ((1 : L) ⊗ₜ[k] e) • ((1 : L) ⊗ₜ[k] v) := by simp
  have h₂ : IsScalarTower.toAlgHom k E L e ⊗ₜ[k] v =
      IsScalarTower.toAlgHom k E L e • ((1 : L) ⊗ₜ[k] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [LinearMap.mem_ker, ← TauCeti.CentralBaseChange.smul_def, smul_sub, h₁, h₂, ← mul_smul,
    mul_comm, AlgHom.one_tmul_mul_factorIdempotent, smul_assoc, smul_comm, sub_self]

variable {α} in
private theorem baseChangeJointEigenspaceToBaseChange_bijective (hα : ∀ e v, α e v = e • v)
    (hσ : σ.restrictScalars k = ρ) :
    Function.Bijective (ρ.baseChangeJointEigenspaceToBaseChange L α σ hσ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · rw [baseChangeJointEigenspaceToBaseChange_apply] at hx
    have h := factorIdempotent_smul_eq_zero hx
    rwa [smul_eq_of_mem hα x.property, AlgHom.liftEquivRight_factorIdempotent, one_smul] at h
  · obtain ⟨x, rfl⟩ := TensorProduct.mapOfCompatibleSMul_surjective E k L L V y
    refine ⟨⟨_, factorIdempotent_smul_mem hα x⟩, ?_⟩
    rw [baseChangeJointEigenspaceToBaseChange_apply, mapOfCompatibleSMul_smul,
      AlgHom.liftEquivRight_factorIdempotent, one_smul]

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
  (ρ.baseChangeJointEigenspaceToBaseChange L α σ hσ).ofBijective
    (ρ.baseChangeJointEigenspaceToBaseChange_bijective σ hα hσ)

/-- The equivalence of a joint eigenspace with a scalar extension is the restriction of the
canonical map `L ⊗[k] V → L ⊗[E] V`. -/
@[simp]
theorem baseChangeJointEigenspaceEquivBaseChange_apply (hα : ∀ e v, α e v = e • v)
    (hσ : σ.restrictScalars k = ρ)
    (x : (ρ.baseChangeJointEigenspace α (IsScalarTower.toAlgHom k E L)).toSubmodule) :
    ρ.baseChangeJointEigenspaceEquivBaseChange α σ hα hσ x =
      TensorProduct.mapOfCompatibleSMul E k L L V x := by
  rw [baseChangeJointEigenspaceEquivBaseChange,
    ← baseChangeJointEigenspaceToBaseChange_apply ρ α σ hσ]
  exact congrFun (IntertwiningMap.coe_ofBijective _ _ _ _) x

/-- The inverse of the equivalence of a joint eigenspace with a scalar extension sends the canonical
image of `x : L ⊗[k] V` to the projection of `x` onto the joint eigenspace. -/
theorem baseChangeJointEigenspaceEquivBaseChange_symm_mapOfCompatibleSMul
    (hα : ∀ e v, α e v = e • v) (hσ : σ.restrictScalars k = ρ) (x : L ⊗[k] V) :
    (ρ.baseChangeJointEigenspaceEquivBaseChange α σ hα hσ).symm
        (TensorProduct.mapOfCompatibleSMul E k L L V x) =
      ρ.baseChangeJointEigenspaceProjection α (IsScalarTower.toAlgHom k E L) x := by
  have h : ρ.baseChangeJointEigenspaceEquivBaseChange α σ hα hσ
      (ρ.baseChangeJointEigenspaceProjection α (IsScalarTower.toAlgHom k E L) x) =
        TensorProduct.mapOfCompatibleSMul E k L L V x := by
    rw [baseChangeJointEigenspaceEquivBaseChange_apply, coe_baseChangeJointEigenspaceProjection hα,
      mapOfCompatibleSMul_smul, AlgHom.liftEquivRight_factorIdempotent, one_smul]
  rw [← h, Equiv.symm_apply_apply]

/-- The inverse of the equivalence of a joint eigenspace with a scalar extension sends `a ⊗ v` to
the projection of `a ⊗ v` onto the joint eigenspace. -/
@[simp]
theorem baseChangeJointEigenspaceEquivBaseChange_symm_tmul (hα : ∀ e v, α e v = e • v)
    (hσ : σ.restrictScalars k = ρ) (a : L) (v : V) :
    (ρ.baseChangeJointEigenspaceEquivBaseChange α σ hα hσ).symm (a ⊗ₜ[E] v) =
      ρ.baseChangeJointEigenspaceProjection α (IsScalarTower.toAlgHom k E L) (a ⊗ₜ[k] v) :=
  ρ.baseChangeJointEigenspaceEquivBaseChange_symm_mapOfCompatibleSMul α σ hα hσ (a ⊗ₜ[k] v)

end Twist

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
  -- `E` acts on `V` through `α`, and on `L'` through `L`.
  let : Module E V := Module.compHom V α.toRingHom
  have hsmul (e : E) (v : V) : α e v = e • v := rfl
  have : IsScalarTower k E V := α.isScalarTower_compHom
  have : LinearMap.CompatibleSMul V V E (IntertwiningMap ρ ρ) :=
    .of_compHom (σ := α.toRingHom) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  let σ : Representation E G V := ρ.overEnd.restrictScalars E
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
    (hα : Function.Surjective α) (φ : E →ₐ[k] L) [hφ : φ.IsBaseChangeFactor] (L' : Type*) [Field L']
    [Algebra L L'] :
    (baseChange L' (ρ.baseChangeJointEigenspace α φ).toRepresentation).IsIrreducible :=
  let _ : Algebra E L := φ.toRingHom.toAlgebra
  have : IsScalarTower k E L := IsScalarTower.of_algHom φ
  have : (IsScalarTower.toAlgHom k E L).IsBaseChangeFactor := hφ
  hρ.isIrreducible_baseChange_baseChangeJointEigenspace_toAlgHom hα L'

/-- **The joint eigenspaces are irreducible**, if `ρ` is irreducible, `E` is the field of all its
endomorphisms, and the evaluation `L ⊗[k] E → L` at `φ` is the projection onto a direct factor, for
instance because `L ⊗[k] E` is a finite product of copies of `L`. -/
theorem IsIrreducible.isIrreducible_baseChangeJointEigenspace (hρ : ρ.IsIrreducible)
    (hα : Function.Surjective α) (φ : E →ₐ[k] L) [φ.IsBaseChangeFactor] :
    IsIrreducible (V := (ρ.baseChangeJointEigenspace α φ).toSubmodule)
      (ρ.baseChangeJointEigenspace α φ).toRepresentation :=
  (baseChangeSelfEquiv _).isIrreducible
    (hρ.isIrreducible_baseChange_baseChangeJointEigenspace hα φ L)

/-- **Different joint eigenspaces are not isomorphic**, if `ρ` is irreducible, `E` is the field of
all its endomorphisms, and the evaluation `L ⊗[k] E → L` at `φ` is the projection onto a direct
factor, for instance because `L ⊗[k] E` is a finite product of copies of `L`. -/
theorem IsIrreducible.nonempty_equiv_baseChangeJointEigenspace_iff (hρ : ρ.IsIrreducible)
    (hα : Function.Surjective α) {φ ψ : E →ₐ[k] L} [φ.IsBaseChangeFactor] :
    Nonempty ((ρ.baseChangeJointEigenspace α φ).toRepresentation.Equiv
      (ρ.baseChangeJointEigenspace α ψ).toRepresentation) ↔ φ = ψ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨.refl _⟩⟩
  by_contra h
  have := (hρ.isIrreducible_baseChangeJointEigenspace hα φ).nontrivial
  have he := intertwiningMap_baseChangeJointEigenspace_eq_zero (α := α) (fun f e ↦ by
    obtain ⟨e', rfl⟩ := hα f
    exact (Commute.all e' e).map α) h e.toIntertwiningMap
  obtain ⟨x, hx⟩ := exists_ne (0 : (ρ.baseChangeJointEigenspace α φ).toSubmodule)
  exact hx (e.toLinearEquiv.map_eq_zero_iff.1 congr($he x))

end Irreducible

end Representation
