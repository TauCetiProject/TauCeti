/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Hom
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
import TauCeti.RepresentationTheory.BaseChange.Invariants
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants.FiniteImage

/-!
# Inertia invariants of local Galois representations

Let `K` be a nonarchimedean local field with absolute Galois group `G_K` and inertia subgroup
`I_K`, and let `ρ` be a continuous representation of `G_K` on a module `M` over a commutative ring
`A`. As `I_K` is normal, `G_K` acts on the inertia invariants `M^{I_K}`, through an unramified
representation.

## Main definitions

* `TauCeti.ContinuousRep.inertiaInvariants`: the submodule fixed by inertia.
* `TauCeti.ContinuousRep.inertiaInvariantsRep`: the representation of `G_K` on it.
* `TauCeti.ContinuousRep.Hom.inertiaInvariantsMap`: the map of inertia invariants induced by a
  morphism of representations.
* `TauCeti.ContinuousRep.Iso.inertiaInvariantsEquiv`: an isomorphism of representations identifies
  the inertia invariants.
* `TauCeti.ContinuousRep.inertiaInvariantsBaseChangeEquiv`: the equivalence
  `B ⊗ M^{I_K} ≃ (B ⊗ M)^{I_K}` for an `A`-algebra `B` that is free as a module.

## Main results

* `TauCeti.ContinuousRep.isUnramified_inertiaInvariantsRep`: the inertia invariants are unramified.
* `TauCeti.ContinuousRep.inertiaInvariants_eq_top_iff`: a representation is unramified if and only
  if inertia fixes every vector.
* `TauCeti.ContinuousRep.Hom.inertiaInvariantsMap_inertiaInvariantsRep`: the map of inertia
  invariants induced by a morphism commutes with the action of `G_K`.
* `TauCeti.ContinuousRep.Hom.inertiaInvariantsMap_exact`: taking inertia invariants is left exact.
* `TauCeti.ContinuousRep.Hom.inertiaInvariantsMap_surjective_of_isUnit_ncard`: a surjective morphism
  is surjective on inertia invariants when inertia acts on the source through a finite set of
  operators of invertible cardinality.
* `TauCeti.ContinuousRep.inertiaInvariants_twist`: unramified twists keep the inertia invariants.
* `TauCeti.ContinuousRep.inertiaInvariantsBaseChangeEquiv_inertiaInvariantsRep_baseChange`: the
  equivalence of extended inertia invariants commutes with the action of `G_K`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.ContinuousRep

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M]
  [AddCommGroup N] [Module A N] [TopologicalSpace N]
  (ρ : ContinuousRep (Field.absoluteGaloisGroup K) A M)
  {σ : ContinuousRep (Field.absoluteGaloisGroup K) A N}

/-- The submodule `M^{I_K}` of vectors fixed by the inertia subgroup. -/
def inertiaInvariants : Submodule A M :=
  Representation.invariants (ρ.toRepresentation.comp (inertiaSubgroup K).subtype)

/-- The definition of the inertia invariants, as the invariants of the restriction to inertia. -/
theorem inertiaInvariants_def : ρ.inertiaInvariants =
    Representation.invariants (ρ.toRepresentation.comp (inertiaSubgroup K).subtype) :=
  (rfl)

variable {ρ} in
/-- A vector lies in `ρ.inertiaInvariants` exactly when inertia fixes it. -/
@[simp]
theorem mem_inertiaInvariants_iff {x : M} :
    x ∈ ρ.inertiaInvariants ↔ ∀ τ ∈ inertiaSubgroup K, ρ τ x = x := by
  rw [inertiaInvariants_def, Representation.mem_invariants]
  exact ⟨fun h τ hτ ↦ h ⟨τ, hτ⟩, fun h τ ↦ h τ τ.property⟩

/-- The whole Galois group preserves the inertia invariants, as inertia is normal. -/
theorem apply_mem_inertiaInvariants (g : Field.absoluteGaloisGroup K) {x : M}
    (hx : x ∈ ρ.inertiaInvariants) : ρ g x ∈ ρ.inertiaInvariants := by
  rw [inertiaInvariants_def] at hx ⊢
  exact Representation.le_comap_invariants ρ.toRepresentation (inertiaSubgroup K) g hx

/-- The continuous representation of `G_K` on the inertia invariants `M^{I_K}`. -/
def inertiaInvariantsRep :
    ContinuousRep (Field.absoluteGaloisGroup K) A ρ.inertiaInvariants :=
  ρ.subrepresentation ρ.inertiaInvariants fun g _ ↦ ρ.apply_mem_inertiaInvariants g

/-- The action on the inertia invariants is the restriction of the action on `M`. -/
@[simp]
theorem coe_inertiaInvariantsRep_apply (g : Field.absoluteGaloisGroup K)
    (x : ρ.inertiaInvariants) : (ρ.inertiaInvariantsRep g x : M) = ρ g x :=
  ρ.coe_subrepresentation_apply _ _ g x

/-- The representation on the inertia invariants is unramified. -/
theorem isUnramified_inertiaInvariantsRep : ρ.inertiaInvariantsRep.IsUnramified :=
  isUnramified_iff.2 fun τ hτ ↦ LinearMap.ext fun x ↦ Subtype.ext <|
    (ρ.coe_inertiaInvariantsRep_apply τ x).trans (mem_inertiaInvariants_iff.1 x.property τ hτ)

variable {ρ}

/-- A representation is unramified exactly when every vector is fixed by inertia. -/
theorem inertiaInvariants_eq_top_iff : ρ.inertiaInvariants = ⊤ ↔ ρ.IsUnramified := by
  simp only [Submodule.eq_top_iff', mem_inertiaInvariants_iff, isUnramified_iff,
    LinearMap.ext_iff, one_apply_eq_self]
  exact ⟨fun h τ hτ x ↦ h x τ hτ, fun h x τ hτ ↦ h τ hτ x⟩

/-- The linear map of inertia invariants induced by a morphism of representations. -/
def Hom.inertiaInvariantsMap (f : Hom ρ σ) : ρ.inertiaInvariants →ₗ[A] σ.inertiaInvariants :=
  (f.toIntertwiningMap.res (inertiaSubgroup K).subtype).invariantsMap

/-- The map of inertia invariants is the restriction of the morphism. -/
@[simp]
theorem Hom.coe_inertiaInvariantsMap_apply (f : Hom ρ σ) (x : ρ.inertiaInvariants) :
    (f.inertiaInvariantsMap x : N) = f x :=
  -- The inertia invariants are by definition the invariants of the restriction to inertia.
  (Representation.IntertwiningMap.coe_invariantsMap_apply
    (f.toIntertwiningMap.res (inertiaSubgroup K).subtype) x).trans <| by
      rw [Representation.IntertwiningMap.coe_res, coe_toIntertwiningMap]

/-- The identity induces the identity on inertia invariants. -/
@[simp]
theorem Hom.inertiaInvariantsMap_id : (id ρ).inertiaInvariantsMap = .id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [coe_inertiaInvariantsMap_apply, id_apply, LinearMap.id_apply]

/-- The map of inertia invariants of a composite is the composite of the maps. -/
@[simp]
theorem Hom.inertiaInvariantsMap_comp {P : Type*} [AddCommGroup P] [Module A P]
    [TopologicalSpace P] {τ : ContinuousRep (Field.absoluteGaloisGroup K) A P}
    (g : Hom σ τ) (f : Hom ρ σ) :
    (g.comp f).inertiaInvariantsMap = g.inertiaInvariantsMap ∘ₗ f.inertiaInvariantsMap :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, coe_inertiaInvariantsMap_apply, comp_apply]

/-- **The map of inertia invariants is equivariant** for the action of `G_K`. -/
theorem Hom.inertiaInvariantsMap_inertiaInvariantsRep (f : Hom ρ σ)
    (g : Field.absoluteGaloisGroup K) (x : ρ.inertiaInvariants) :
    f.inertiaInvariantsMap (ρ.inertiaInvariantsRep g x) =
      σ.inertiaInvariantsRep g (f.inertiaInvariantsMap x) :=
  Subtype.ext <| by
    simp only [coe_inertiaInvariantsMap_apply, coe_inertiaInvariantsRep_apply, f.isIntertwining]

/-- An injective morphism is injective on inertia invariants. -/
theorem Hom.inertiaInvariantsMap_injective (f : Hom ρ σ) (hf : Function.Injective f) :
    Function.Injective f.inertiaInvariantsMap :=
  Representation.IntertwiningMap.invariantsMap_injective _ <| by
    rwa [Representation.IntertwiningMap.coe_res, coe_toIntertwiningMap]

/-- **Inertia invariants are left exact.** An exact sequence `0 → M' → M → N` of representations
stays exact on inertia invariants. -/
theorem Hom.inertiaInvariantsMap_exact {M' : Type*} [AddCommGroup M'] [Module A M']
    [TopologicalSpace M'] {ρ' : ContinuousRep (Field.absoluteGaloisGroup K) A M'}
    (f : Hom ρ' ρ) (g : Hom ρ σ) (hf : Function.Injective f) (hfg : Function.Exact f g) :
    Function.Exact f.inertiaInvariantsMap g.inertiaInvariantsMap :=
  Representation.IntertwiningMap.invariantsMap_exact _ _
    (by rwa [Representation.IntertwiningMap.coe_res, coe_toIntertwiningMap])
    (by rwa [Representation.IntertwiningMap.coe_res, Representation.IntertwiningMap.coe_res,
      coe_toIntertwiningMap, coe_toIntertwiningMap])

/-- **Inertia invariants lift when inertia acts through finitely many operators.** If inertia acts
on `M` through a finite set of operators whose cardinality is invertible in `A`, then a surjective
morphism `M → N` is surjective on inertia invariants. -/
theorem Hom.inertiaInvariantsMap_surjective_of_isUnit_ncard (f : Hom ρ σ)
    (hf : Function.Surjective f)
    (h : IsUnit ((ρ '' (inertiaSubgroup K : Set (Field.absoluteGaloisGroup K))).ncard : A)) :
    Function.Surjective f.inertiaInvariantsMap := by
  refine Representation.IntertwiningMap.invariantsMap_surjective_of_isUnit_ncard_range _ ?_ ?_
  · rwa [Representation.IntertwiningMap.coe_res, coe_toIntertwiningMap]
  · rwa [MonoidHom.coe_comp, Set.range_comp, Subgroup.coe_subtype, Subtype.range_coe]

/-- The linear equivalence of inertia invariants given by an isomorphism of representations. -/
def Iso.inertiaInvariantsEquiv (e : Iso ρ σ) : ρ.inertiaInvariants ≃ₗ[A] σ.inertiaInvariants :=
  (e.toRepresentationEquiv.res (inertiaSubgroup K).subtype).invariantsLinearEquiv

/-- The equivalence of inertia invariants is the restriction of the isomorphism. -/
@[simp]
theorem Iso.coe_inertiaInvariantsEquiv_apply (e : Iso ρ σ) (x : ρ.inertiaInvariants) :
    (e.inertiaInvariantsEquiv x : N) = e x :=
  -- The inertia invariants are by definition the invariants of the restriction to inertia.
  (Representation.Equiv.coe_invariantsLinearEquiv_apply
    (e.toRepresentationEquiv.res (inertiaSubgroup K).subtype) x).trans <| by
      rw [Representation.Equiv.res_apply, coe_toRepresentationEquiv]

/-- The equivalence of inertia invariants given by an isomorphism is the map induced by its
underlying morphism. -/
@[simp]
theorem Iso.toLinearMap_inertiaInvariantsEquiv (e : Iso ρ σ) :
    e.inertiaInvariantsEquiv.toLinearMap = e.toHom.inertiaInvariantsMap :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [LinearEquiv.coe_toLinearMap, e.coe_inertiaInvariantsEquiv_apply,
      Hom.coe_inertiaInvariantsMap_apply, e.toHom_apply]

/-- **The equivalence of inertia invariants is equivariant** for the action of `G_K`. -/
theorem Iso.inertiaInvariantsEquiv_inertiaInvariantsRep (e : Iso ρ σ)
    (g : Field.absoluteGaloisGroup K) (x : ρ.inertiaInvariants) :
    e.inertiaInvariantsEquiv (ρ.inertiaInvariantsRep g x) =
      σ.inertiaInvariantsRep g (e.inertiaInvariantsEquiv x) := by
  simpa only [← e.toLinearMap_inertiaInvariantsEquiv, LinearEquiv.coe_toLinearMap] using
    e.toHom.inertiaInvariantsMap_inertiaInvariantsRep g x

/-- The identity isomorphism induces the identity on inertia invariants. -/
@[simp]
theorem Iso.inertiaInvariantsEquiv_refl : (refl ρ).inertiaInvariantsEquiv = .refl A _ :=
  LinearEquiv.toLinearMap_injective <| by
    rw [toLinearMap_inertiaInvariantsEquiv, toHom_refl, Hom.inertiaInvariantsMap_id,
      LinearEquiv.refl_toLinearMap]

/-- The equivalence of inertia invariants of a composite is the composite of the equivalences. -/
@[simp]
theorem Iso.inertiaInvariantsEquiv_trans {P : Type*} [AddCommGroup P] [Module A P]
    [TopologicalSpace P] {τ : ContinuousRep (Field.absoluteGaloisGroup K) A P}
    (e : Iso ρ σ) (e' : Iso σ τ) :
    (e.trans e').inertiaInvariantsEquiv =
      e.inertiaInvariantsEquiv.trans e'.inertiaInvariantsEquiv :=
  LinearEquiv.toLinearMap_injective <| by
    rw [LinearEquiv.coe_trans, toLinearMap_inertiaInvariantsEquiv,
      toLinearMap_inertiaInvariantsEquiv, toLinearMap_inertiaInvariantsEquiv, toHom_trans,
      Hom.inertiaInvariantsMap_comp]

/-- The inverse isomorphism induces the inverse equivalence of inertia invariants. -/
@[simp]
theorem Iso.inertiaInvariantsEquiv_symm (e : Iso ρ σ) :
    e.symm.inertiaInvariantsEquiv = e.inertiaInvariantsEquiv.symm :=
  LinearEquiv.ext fun x ↦ e.inertiaInvariantsEquiv.injective <| Subtype.ext <| by
    rw [LinearEquiv.apply_symm_apply, coe_inertiaInvariantsEquiv_apply,
      coe_inertiaInvariantsEquiv_apply, apply_symm_apply]

/-- An unramified twist does not change the inertia invariants. -/
theorem inertiaInvariants_twist [TopologicalSpace A] [ContinuousSMul A M]
    {χ : Field.absoluteGaloisGroup K →ₜ* Aˣ} (hχ : ∀ τ ∈ inertiaSubgroup K, χ τ = 1) :
    (ρ.twist χ).inertiaInvariants = ρ.inertiaInvariants := by
  ext x
  simp only [mem_inertiaInvariants_iff, twist_apply]
  exact forall₂_congr fun τ hτ ↦ by rw [hχ τ hτ, Units.val_one, one_smul]

section BaseChange

variable [TopologicalSpace A] [IsModuleTopology A M] [Module.Finite A M]
  (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B]
  [Module.Free A B] [ContinuousSMul A B] [TopologicalSpace (B ⊗[A] M)]
  [IsModuleTopology B (B ⊗[A] M)]

variable (ρ) in
/-- **Extension of scalars of inertia invariants.** If `B` is free as an `A`-module, then
`B ⊗ M^{I_K}` is the module of inertia invariants of `B ⊗ M`. -/
def inertiaInvariantsBaseChangeEquiv :
    B ⊗[A] ρ.inertiaInvariants ≃ₗ[B] (ρ.baseChange B).inertiaInvariants :=
  (LinearEquiv.baseChange A B _ _ (.ofEq _ _ ρ.inertiaInvariants_def)).trans <|
    (Representation.invariantsBaseChangeEquivOfFree _).trans <| .ofEq _ _ <| by
      rw [inertiaInvariants_def, toRepresentation_baseChange, Representation.baseChange_comp]

/-- The equivalence `B ⊗ M^{I_K} ≃ (B ⊗ M)^{I_K}` is the scalar extension of the inclusion of
`M^{I_K}`. -/
@[simp]
theorem coe_inertiaInvariantsBaseChangeEquiv_apply (x : B ⊗[A] ρ.inertiaInvariants) :
    (ρ.inertiaInvariantsBaseChangeEquiv B x : B ⊗[A] M) =
      ρ.inertiaInvariants.subtype.lTensor B x := by
  induction x using TensorProduct.inductionOn with
  | tmul b x => simp [inertiaInvariantsBaseChangeEquiv]
  | add x y hx hy => rw [map_add, Submodule.coe_add, hx, hy, map_add]

/-- The equivalence `B ⊗ M^{I_K} ≃ (B ⊗ M)^{I_K}` commutes with the action of `G_K`. -/
theorem inertiaInvariantsBaseChangeEquiv_inertiaInvariantsRep_baseChange
    (g : Field.absoluteGaloisGroup K) (x : B ⊗[A] ρ.inertiaInvariants) :
    ρ.inertiaInvariantsBaseChangeEquiv B ((ρ.inertiaInvariantsRep g).baseChange B x) =
      (ρ.baseChange B).inertiaInvariantsRep g (ρ.inertiaInvariantsBaseChangeEquiv B x) := by
  refine Subtype.ext ?_
  rw [coe_inertiaInvariantsRep_apply, coe_inertiaInvariantsBaseChangeEquiv_apply,
    coe_inertiaInvariantsBaseChangeEquiv_apply, baseChange_apply]
  induction x using TensorProduct.inductionOn with
  | tmul b x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end BaseChange

end TauCeti.ContinuousRep
