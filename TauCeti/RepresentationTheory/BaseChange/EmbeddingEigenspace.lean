/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Intertwining.DirectSum
public import TauCeti.RepresentationTheory.Intertwining.EndModule
public import TauCeti.RingTheory.TotallySplit
import TauCeti.RepresentationTheory.BaseChange.AbsoluteSimplicity
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RingTheory.Etale.EmbeddingEigenspace

/-!
# Decomposing a scalar extension along the endomorphism field

Let `ρ` be a representation of a monoid `G` on a `k`-module `V`, and let a commutative `k`-algebra
`E` act on `V` by equivariant endomorphisms, through `α : E →ₐ[k] IntertwiningMap ρ ρ`. For a field
`L` over `k` and a `k`-algebra map `φ : E → L`, the vectors of `L ⊗[k] V` on which every `e : E`
acts as the scalar `φ e` form a subrepresentation `Representation.embeddingEigenspace α φ` of
`L ⊗[k] ρ`.

If `L ⊗[k] E` is a finite product of copies of `L`, for instance if `E` is a finite separable
extension of `k` and `L` is separably closed, then `L ⊗[k] ρ` is the direct sum of these
subrepresentations over all `φ`, and the summand at `φ` is the scalar extension of `ρ`,
regarded as a representation over `E`, along `φ`.

Suppose moreover that `ρ` is irreducible over a field `k` and that `E` is a field consisting of all
the endomorphisms of `ρ`. Then the summands are absolutely irreducible and pairwise not isomorphic.
No finiteness is assumed of `V` or `G`, so this applies to irreducible admissible representations
of `p`-adic groups over a finite field, whose endomorphism rings are finite fields.

The absolute irreducibility comes from
`Representation.IsIrreducible.isIrreducible_baseChange_of_restrictScalars`. For the summands not to
be isomorphic, one extends an intertwining map between the summands at `φ` and `ψ` to an
endomorphism of `L ⊗[k] ρ`. It is an `L`-linear combination of scalar extensions of endomorphisms of
`ρ`, so it commutes with `E`, which acts by `φ` on the source and by `ψ` on the target.

## Main definitions

* `Representation.embeddingEigenspace`: the subrepresentation of `L ⊗[k] ρ` on which `E` acts
  through `φ`.
* `Representation.directSumEmbeddingEigenspaceEquiv`: `L ⊗[k] ρ` is the direct sum of the embedding
  eigenspaces.
* `Representation.embeddingEigenspaceEquivBaseChange`: the embedding eigenspace at the structure map
  `E → L` is `L ⊗[E] ρ`.

## Main results

* `Representation.isInternal_embeddingEigenspace`: the embedding eigenspaces form an internal direct
  sum.
* `Representation.intertwiningMap_embeddingEigenspace_eq_zero`: there are no nonzero intertwining
  maps between different embedding eigenspaces, if `E` is central in the endomorphisms of `ρ`.
* `Representation.IsIrreducible.isIrreducible_baseChange_embeddingEigenspace`: the embedding
  eigenspaces are absolutely irreducible, if `ρ` is irreducible with endomorphism field `E`.
* `Representation.IsIrreducible.nonempty_equiv_embeddingEigenspace_iff`: they are then pairwise not
  isomorphic.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, Lemme 1.7, p. 12.
-/

public section

open scoped MonoidAlgebra TensorProduct DirectSum

open TauCeti.Algebra.IsFiniteSplit (tensorProductEquivPi tensorProductEquivPi_tmul)

namespace Representation

section Defs

variable {k E L G V : Type*} [CommRing k] [Semiring E] [Algebra k E] [CommRing L] [Algebra k L]
  [Monoid G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- The scalar extension of an equivariant endomorphism commutes with the group. -/
private theorem baseChange_toLinearMap_apply_baseChange_apply (f : IntertwiningMap ρ ρ) (g : G)
    (x : L ⊗[k] V) :
    f.toLinearMap.baseChange L (baseChange L ρ g x) =
      baseChange L ρ g (f.toLinearMap.baseChange L x) := by
  simpa only [← IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_baseChange] using
    (f.baseChange L).isIntertwining _ _ g x

/-- The **embedding eigenspace** of `L ⊗[k] ρ` at a `k`-algebra map `φ : E → L`, for a `k`-algebra
`E` acting on `ρ` through `α`: the subrepresentation of the vectors on which every `e : E` acts as
the scalar `φ e`. -/
def embeddingEigenspace (α : E →ₐ[k] IntertwiningMap ρ ρ) (φ : E →ₐ[k] L) :
    Subrepresentation (baseChange L ρ) where
  toSubmodule := ⨅ e, Module.End.eigenspace ((α e).toLinearMap.baseChange L) (φ e)
  apply_mem_toSubmodule g x hx := by
    simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hx ⊢
    exact fun e ↦ by rw [baseChange_toLinearMap_apply_baseChange_apply, hx e, map_smul]

/-- A vector lies in the embedding eigenspace at `φ` if and only if every `e : E` acts on it as the
scalar `φ e`. -/
@[simp]
theorem mem_embeddingEigenspace {α : E →ₐ[k] IntertwiningMap ρ ρ} {φ : E →ₐ[k] L}
    {x : L ⊗[k] V} :
    x ∈ embeddingEigenspace α φ ↔ ∀ e, (α e).toLinearMap.baseChange L x = φ e • x := by
  simp [← Subrepresentation.mem_toSubmodule, embeddingEigenspace, Submodule.mem_iInf]

/-- The action of `L ⊗[k] E` on `L ⊗[k] V` by `L`-linear operators, `a ⊗ e` acting by
`a • (L ⊗ α e)`. -/
private noncomputable def tensorAction (L : Type*) [CommRing L] [Algebra k L]
    (α : E →ₐ[k] IntertwiningMap ρ ρ) :
    L ⊗[k] E →ₐ[L] Module.End L (L ⊗[k] V) :=
  Algebra.TensorProduct.lift (Algebra.ofId L _)
    ((Module.End.baseChangeHom k L V).comp ((Algebra.lsmul k k V).comp α))
    fun a _ ↦ Algebra.commutes a _

private theorem tensorAction_tmul (α : E →ₐ[k] IntertwiningMap ρ ρ) (a : L) (e : E)
    (x : L ⊗[k] V) :
    tensorAction L α (a ⊗ₜ e) x = a • (α e).toLinearMap.baseChange L x :=
  rfl

/-- The operators of `L ⊗[k] E` commute with the group. -/
private theorem tensorAction_baseChange_apply (α : E →ₐ[k] IntertwiningMap ρ ρ) (t : L ⊗[k] E)
    (g : G) (x : L ⊗[k] V) :
    tensorAction L α t (baseChange L ρ g x) = baseChange L ρ g (tensorAction L α t x) := by
  induction t with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]
  | tmul a e =>
    rw [tensorAction_tmul, tensorAction_tmul, baseChange_toLinearMap_apply_baseChange_apply,
      map_smul]

end Defs

section Split

variable {k E L G V : Type*} [CommRing k] [CommRing E] [Algebra k E] [Field L] [Algebra k L]
  [Monoid G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
  [Algebra.IsFiniteSplit L (L ⊗[k] E)] (α : E →ₐ[k] IntertwiningMap ρ ρ)

/-- On the embedding eigenspace at `φ`, an element of `L ⊗[k] E` acts by its coordinate at `φ`. -/
private theorem tensorAction_apply_of_mem {α : E →ₐ[k] IntertwiningMap ρ ρ} {φ : E →ₐ[k] L}
    {x : L ⊗[k] V} (hx : x ∈ embeddingEigenspace α φ) (t : L ⊗[k] E) :
    tensorAction L α t x = tensorProductEquivPi k L E t φ • x := by
  induction t with
  | add t u ht hu => simp [ht, hu, add_smul]
  | tmul a e =>
    rw [tensorAction_tmul, mem_embeddingEigenspace.1 hx, tensorProductEquivPi_tmul, mul_smul]

variable (k E L) in
/-- The coordinate idempotent of `L ⊗[k] E` at `φ : E → L`. -/
private noncomputable def coordIdempotent (φ : E →ₐ[k] L) : L ⊗[k] E :=
  open scoped Classical in (tensorProductEquivPi k L E).symm (Pi.single φ 1)

private theorem tensorProductEquivPi_coordIdempotent (φ : E →ₐ[k] L) :
    tensorProductEquivPi k L E (coordIdempotent k E L φ) φ = 1 := by
  simp [coordIdempotent]

/-- The coordinate idempotent at `φ` maps `L ⊗[k] V` into the eigenspace at `φ`. -/
private theorem tensorAction_coordIdempotent_mem (φ : E →ₐ[k] L) (x : L ⊗[k] V) :
    tensorAction L α (coordIdempotent k E L φ) x ∈ embeddingEigenspace α φ := by
  classical
  refine mem_embeddingEigenspace.2 fun e ↦ ?_
  have h : (1 : L) ⊗ₜ[k] e * coordIdempotent k E L φ = φ e • coordIdempotent k E L φ := by
    refine (tensorProductEquivPi k L E).injective (funext fun ψ ↦ ?_)
    obtain rfl | hψ := eq_or_ne ψ φ <;> simp [coordIdempotent, *]
  rw [← one_smul L ((α e).toLinearMap.baseChange L _), ← tensorAction_tmul, ← mul_apply_eq_comp,
    ← map_mul, h, map_smul, LinearMap.smul_apply]

/-- The projection of `L ⊗[k] V` onto the embedding eigenspace at `φ`. -/
private noncomputable def embeddingProjection (φ : E →ₐ[k] L) :
    IntertwiningMap (baseChange L ρ) (embeddingEigenspace α φ).toRepresentation where
  toLinearMap := (tensorAction L α (coordIdempotent k E L φ)).codRestrict _
    (tensorAction_coordIdempotent_mem α φ)
  isIntertwining' g := LinearMap.ext fun x ↦ Subtype.ext <|
    tensorAction_baseChange_apply α _ g x

private theorem embeddingProjection_apply_coe (φ : E →ₐ[k] L)
    (x : (embeddingEigenspace α φ).toSubmodule) :
    embeddingProjection α φ (x : L ⊗[k] V) = x :=
  Subtype.ext <| (tensorAction_apply_of_mem x.property _).trans <| by
    rw [tensorProductEquivPi_coordIdempotent, one_smul]

/-- **The embedding eigenspaces decompose the scalar extension.** If `L ⊗[k] E` is a finite product
of copies of `L`, then `L ⊗[k] V` is the internal direct sum of the embedding eigenspaces at the
`k`-algebra maps `E → L`. -/
theorem isInternal_embeddingEigenspace [DecidableEq (E →ₐ[k] L)] :
    DirectSum.IsInternal fun φ : E →ₐ[k] L ↦ (embeddingEigenspace α φ).toSubmodule := by
  let _ : Module (L ⊗[k] E) (L ⊗[k] V) := Module.compHom _ (tensorAction L α).toRingHom
  have : IsScalarTower L (L ⊗[k] E) (L ⊗[k] V) :=
    ⟨fun a t x ↦ LinearMap.congr_fun (map_smul (tensorAction L α) a t) x⟩
  convert TauCeti.Algebra.IsFiniteSplit.isInternal_jointEigenspace_liftEquivRight
    (K := k) (Ω := L) (A := E) (T := L) (M := L ⊗[k] V) using 2 with φ
  ext x
  rw [AlgHom.mem_jointEigenspace, Subrepresentation.mem_toSubmodule]
  -- The scalar action of `t` is `tensorAction L α t`, by definition of the module structure.
  refine ⟨fun hx t ↦ (tensorAction_apply_of_mem hx t).trans ?_, fun hx ↦
    mem_embeddingEigenspace.2 fun e ↦ ?_⟩
  · congr 1
    induction t with
    | add t u ht hu => simp [ht, hu]
    | tmul a e => simp
  · simpa [tensorAction_tmul] using
      (show tensorAction L α (1 ⊗ₜ e) x = _ from hx (1 ⊗ₜ e))

/-- The direct sum of the embedding eigenspaces is equivalent to `L ⊗[k] ρ`, by the sum of the
inclusions. -/
noncomputable def directSumEmbeddingEigenspaceEquiv [DecidableEq (E →ₐ[k] L)] :
    (directSum fun φ : E →ₐ[k] L ↦ (embeddingEigenspace α φ).toRepresentation).Equiv
      (baseChange L ρ) :=
  .mk (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun φ : E →ₐ[k] L ↦
    (embeddingEigenspace α φ).toSubmodule) (isInternal_embeddingEigenspace α)) fun g ↦ by
    have h := (IntertwiningMap.directSumToModule
      fun φ : E →ₐ[k] L ↦ (embeddingEigenspace α φ).subtype).isIntertwining' g
    simp only [IntertwiningMap.directSumToModule_toLinearMap,
      Subrepresentation.toLinearMap_subtype] at h
    exact h

/-- The equivalence with the direct sum is the inclusion on each embedding eigenspace. -/
@[simp]
theorem directSumEmbeddingEigenspaceEquiv_lof [DecidableEq (E →ₐ[k] L)] (φ : E →ₐ[k] L)
    (x : (embeddingEigenspace α φ).toSubmodule) :
    directSumEmbeddingEigenspaceEquiv α (DirectSum.lof L (E →ₐ[k] L)
      (fun φ ↦ (embeddingEigenspace α φ).toSubmodule) φ x) = (x : L ⊗[k] V) :=
  DirectSum.coeLinearMap_lof
    (fun φ : E →ₐ[k] L ↦ (embeddingEigenspace α φ).toSubmodule) φ x

/-- **There are no nonzero intertwining maps between different embedding eigenspaces**, if `ρ` is
finitely generated over `k[G]` and `E` commutes with all the endomorphisms of `ρ`. -/
theorem intertwiningMap_embeddingEigenspace_eq_zero [Module.Free k L]
    [Module.Finite k[G] ρ.asModule] (hα : ∀ (f : IntertwiningMap ρ ρ) (e : E), Commute f (α e))
    {φ ψ : E →ₐ[k] L} (hφψ : φ ≠ ψ)
    (f : IntertwiningMap (embeddingEigenspace α φ).toRepresentation
      (embeddingEigenspace α ψ).toRepresentation) : f = 0 := by
  -- Every endomorphism of `L ⊗ V` is an `L`-combination of base changes, so it commutes with `E`.
  have hcomm (F : IntertwiningMap (baseChange L ρ) (baseChange L ρ)) (e : E) (x : L ⊗[k] V) :
      F ((α e).toLinearMap.baseChange L x) = (α e).toLinearMap.baseChange L (F x) := by
    obtain ⟨y, rfl⟩ := (intertwiningMapBaseChangeEquivOfFree ρ ρ).surjective F
    induction y with
    | add y z hy hz => simp [hy, hz]
    | tmul a h =>
      have hh : (h.toLinearMap ∘ₗ (α e).toLinearMap).baseChange L x =
          ((α e).toLinearMap ∘ₗ h.toLinearMap).baseChange L x :=
        congr(($(hα h e)).toLinearMap.baseChange L x)
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
        LinearMap.comp_apply] at hh
      simp only [intertwiningMapBaseChangeEquivOfFree_tmul, ← IntertwiningMap.toLinearMap_apply,
        IntertwiningMap.toLinearMap_smul, IntertwiningMap.toLinearMap_baseChange,
        LinearMap.smul_apply, hh, map_smul]
  obtain ⟨e, he⟩ := DFunLike.ne_iff.1 hφψ
  refine IntertwiningMap.ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
  have h := hcomm ((embeddingEigenspace α ψ).subtype.comp (f.comp (embeddingProjection α φ))) e x
  rw [mem_embeddingEigenspace.1 x.property] at h
  simp only [IntertwiningMap.comp_apply, map_smul, embeddingProjection_apply_coe,
    Subrepresentation.coe_subtype] at h
  rw [mem_embeddingEigenspace.1 (f x).property] at h
  exact (smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 h))).resolve_left (sub_ne_zero.2 he)

end Split

section Twist

variable {k E L G V : Type*} [CommRing k] [CommRing E] [Algebra k E] [Field L] [Algebra k L]
  [Monoid G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
  [Algebra.IsFiniteSplit L (L ⊗[k] E)]
  [Module E V] [IsScalarTower k E V] [Algebra E L] [IsScalarTower k E L]
  (α : E →ₐ[k] IntertwiningMap ρ ρ) (σ : Representation E G V)

/-- The map `L ⊗[k] V → L ⊗[E] V` turns the action of `L ⊗[k] E` into its coordinate at the
structure map `E → L`. -/
private theorem mapOfCompatibleSMul_tensorAction (hα : ∀ e v, α e v = e • v) (t : L ⊗[k] E)
    (x : L ⊗[k] V) :
    TensorProduct.mapOfCompatibleSMul E k L L V (tensorAction L α t x) =
      tensorProductEquivPi k L E t (IsScalarTower.toAlgHom k E L) •
        TensorProduct.mapOfCompatibleSMul E k L L V x := by
  induction t with
  | add t u ht hu => simp [ht, hu, add_smul]
  | tmul a e =>
    rw [tensorAction_tmul, map_smul, tensorProductEquivPi_tmul, mul_smul]
    congr 1
    induction x with
    | add x y hx hy => simp [hx, hy]
    | tmul b v => simp [hα, TensorProduct.smul_tmul']

/-- A vector of `L ⊗[k] V` with zero image in `L ⊗[E] V` is killed by the coordinate idempotent at
the structure map `E → L`. -/
private theorem tensorAction_coordIdempotent_eq_zero (hα : ∀ e v, α e v = e • v) {x : L ⊗[k] V}
    (hx : TensorProduct.mapOfCompatibleSMul E k L L V x = 0) :
    tensorAction L α (coordIdempotent k E L (IsScalarTower.toAlgHom k E L)) x = 0 := by
  set ε := coordIdempotent k E L (IsScalarTower.toAlgHom k E L)
  -- The operator of the idempotent is balanced over `E`, so it factors through `L ⊗[E] V`.
  let s : L ⊗[E] V →+ L ⊗[k] V := TensorProduct.liftAddHom
    ((tensorAction L α ε).toAddMonoidHom.compHom.comp
      (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk k L V).toAddMonoidHom)) fun e a v ↦ by
    have h := tensorAction_apply_of_mem
      (tensorAction_coordIdempotent_mem α (IsScalarTower.toAlgHom k E L) (a ⊗ₜ v)) (1 ⊗ₜ e)
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, ← map_smul,
      tensorAction_tmul] at h
    simpa [hα, TensorProduct.smul_tmul', Algebra.smul_def] using h.symm
  have hs (y : L ⊗[k] V) :
      s (TensorProduct.mapOfCompatibleSMul E k L L V y) = tensorAction L α ε y := by
    induction y with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul a v => rfl
  rw [← hs, hx, map_zero]

omit [Algebra.IsFiniteSplit L (L ⊗[k] E)] in
/-- The map `L ⊗[k] V → L ⊗[E] V` is equivariant. -/
private theorem mapOfCompatibleSMul_baseChange_restrictScalars {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module k V] [Module E V] [IsScalarTower k E V] (σ : Representation E G V)
    (g : G) (x : L ⊗[k] V) :
    TensorProduct.mapOfCompatibleSMul E k L L V (baseChange L (σ.restrictScalars k) g x) =
      baseChange L σ g (TensorProduct.mapOfCompatibleSMul E k L L V x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v => simp

/-- **The embedding eigenspace at the structure map is a scalar extension.** Let `σ` be a
representation over a commutative `k`-algebra `E`, with restriction `ρ` to `k`, and let `L` be a
field over `E` such that `L ⊗[k] E` is a finite product of copies of `L`. Then the embedding
eigenspace of `L ⊗[k] ρ` at the structure map `E → L` is equivalent to `L ⊗[E] σ`, by the canonical
map `a ⊗ v ↦ a ⊗ v`.

For any `k`-algebra map `φ : E → L`, this describes the eigenspace at `φ` when `L` is made
an `E`-algebra through `φ`. -/
noncomputable def embeddingEigenspaceEquivBaseChange (hα : ∀ e v, α e v = e • v)
    (hσ : σ.restrictScalars k = ρ) :
    (embeddingEigenspace α (IsScalarTower.toAlgHom k E L)).toRepresentation.Equiv
      (baseChange L σ) :=
  .mk (LinearEquiv.ofBijective ((TensorProduct.mapOfCompatibleSMul E k L L V).comp
      (embeddingEigenspace α (IsScalarTower.toAlgHom k E L)).toSubmodule.subtype) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · have h := tensorAction_coordIdempotent_eq_zero α hα hx
      rwa [Submodule.subtype_apply, tensorAction_apply_of_mem x.property,
        tensorProductEquivPi_coordIdempotent, one_smul] at h
    · obtain ⟨x, rfl⟩ := TensorProduct.mapOfCompatibleSMul_surjective E k L L V y
      refine ⟨⟨_, tensorAction_coordIdempotent_mem α (IsScalarTower.toAlgHom k E L) x⟩, ?_⟩
      exact (mapOfCompatibleSMul_tensorAction α hα _ x).trans <| by
        rw [tensorProductEquivPi_coordIdempotent, one_smul]) fun g ↦ by
    subst hσ
    exact LinearMap.ext fun x ↦
      mapOfCompatibleSMul_baseChange_restrictScalars (k := k) σ g (x : L ⊗[k] V)

/-- The equivalence of an embedding eigenspace with a scalar extension is the restriction of the
canonical map `L ⊗[k] V → L ⊗[E] V`. -/
@[simp]
theorem embeddingEigenspaceEquivBaseChange_apply (hα : ∀ e v, α e v = e • v)
    (hσ : σ.restrictScalars k = ρ)
    (x : (embeddingEigenspace α (IsScalarTower.toAlgHom k E L)).toSubmodule) :
    embeddingEigenspaceEquivBaseChange α σ hα hσ x =
      TensorProduct.mapOfCompatibleSMul E k L L V x :=
  (rfl)

end Twist

section Irreducible

variable {k E L G V : Type*} [Field k] [Field E] [Algebra k E] [Field L] [Algebra k L]
  [Monoid G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
  [Algebra.IsFiniteSplit L (L ⊗[k] E)] {α : E →ₐ[k] IntertwiningMap ρ ρ}

/-- The absolute irreducibility of the embedding eigenspace at the structure map `E → L`. -/
private theorem IsIrreducible.isIrreducible_baseChange_embeddingEigenspace_toAlgHom [Algebra E L]
    [IsScalarTower k E L] (hρ : ρ.IsIrreducible) (hα : Function.Surjective α) (L' : Type*)
    [Field L'] [Algebra L L'] :
    (baseChange L'
      (embeddingEigenspace α (IsScalarTower.toAlgHom k E L)).toRepresentation).IsIrreducible := by
  -- `E` acts on `V` through `α`, and on `L'` through `L`.
  let _ : Module E V := Module.compHom V (α : E →+* IntertwiningMap ρ ρ)
  have hsmul (e : E) (v : V) : α e v = e • v := rfl
  have : IsScalarTower k E V := ⟨fun c e v ↦ by simp [← hsmul]⟩
  have : LinearMap.CompatibleSMul V V E (IntertwiningMap ρ ρ) := ⟨fun f e v ↦ f.map_smul (α e) v⟩
  let σ : Representation E G V := ρ.overEnd.restrictScalars E
  have hσ : σ.restrictScalars k = ρ := by ext; simp [σ]
  let _ : Algebra E L' := ((algebraMap L L').comp (algebraMap E L)).toAlgebra
  have : IsScalarTower E L L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine Equiv.isIrreducible ((baseChangeTowerEquiv σ).symm.trans
    ((embeddingEigenspaceEquivBaseChange α σ hsmul hσ).baseChange L').symm) ?_
  refine IsIrreducible.isIrreducible_baseChange_of_restrictScalars (k := k) (hσ ▸ hρ) ?_ L'
  rw [hσ]
  exact fun f ↦ (hα f).imp fun e he v ↦ by rw [← hsmul, he]

/-- **The embedding eigenspaces are absolutely irreducible.** If `ρ` is irreducible and `E` is the
field of all its endomorphisms, then every scalar extension of every embedding eigenspace of
`L ⊗[k] ρ` is irreducible. -/
theorem IsIrreducible.isIrreducible_baseChange_embeddingEigenspace (hρ : ρ.IsIrreducible)
    (hα : Function.Surjective α) (φ : E →ₐ[k] L) (L' : Type*) [Field L'] [Algebra L L'] :
    (baseChange L' (embeddingEigenspace α φ).toRepresentation).IsIrreducible :=
  let _ : Algebra E L := φ.toRingHom.toAlgebra
  have : IsScalarTower k E L := IsScalarTower.of_algHom φ
  hρ.isIrreducible_baseChange_embeddingEigenspace_toAlgHom hα L'

/-- **The embedding eigenspaces are irreducible**, if `ρ` is irreducible and `E` is the field of all
its endomorphisms. -/
theorem IsIrreducible.isIrreducible_embeddingEigenspace (hρ : ρ.IsIrreducible)
    (hα : Function.Surjective α) (φ : E →ₐ[k] L) :
    IsIrreducible (V := (embeddingEigenspace α φ).toSubmodule)
      (embeddingEigenspace α φ).toRepresentation :=
  (baseChangeSelfEquiv _).isIrreducible
    (hρ.isIrreducible_baseChange_embeddingEigenspace hα φ L)

/-- **Different embedding eigenspaces are not isomorphic**, if `ρ` is irreducible and `E` is the
field of all its endomorphisms. -/
theorem IsIrreducible.nonempty_equiv_embeddingEigenspace_iff (hρ : ρ.IsIrreducible)
    (hα : Function.Surjective α) {φ ψ : E →ₐ[k] L} :
    Nonempty ((embeddingEigenspace α φ).toRepresentation.Equiv
      (embeddingEigenspace α ψ).toRepresentation) ↔ φ = ψ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨.refl _⟩⟩
  by_contra h
  have := (hρ.isIrreducible_embeddingEigenspace hα φ).nontrivial
  have he := intertwiningMap_embeddingEigenspace_eq_zero (α := α) (fun f e ↦ by
    obtain ⟨e', rfl⟩ := hα f
    exact (Commute.all e' e).map α) h e.toIntertwiningMap
  obtain ⟨x, hx⟩ := exists_ne (0 : (embeddingEigenspace α φ).toSubmodule)
  exact hx (e.toLinearEquiv.map_eq_zero_iff.1 congr($he x))

end Irreducible

end Representation
