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

/-!
# Inertia invariants of local Galois representations

Let `K` be a nonarchimedean local field with absolute Galois group `G_K` and inertia subgroup
`I_K`, and let `ρ` be a continuous representation of `G_K` on a module `M` over a commutative ring
`A`. As `I_K` is normal, `G_K` acts on the inertia invariants `M^{I_K}`, through an unramified
representation.

## Main definitions

* `TauCeti.ContinuousRep.inertiaInvariants`: the submodule fixed by inertia.
* `TauCeti.ContinuousRep.inertiaInvariantsRep`: the representation of `G_K` on it.
* `TauCeti.ContinuousRep.Iso.inertiaInvariantsEquiv`: an isomorphism of representations identifies
  the inertia invariants.
* `TauCeti.ContinuousRep.inertiaInvariantsBaseChangeEquiv`: the equivalence
  `B ⊗ M^{I_K} ≃ (B ⊗ M)^{I_K}` for an `A`-algebra `B` that is free as a module.

## Main results

* `TauCeti.ContinuousRep.isUnramified_inertiaInvariantsRep`: the inertia invariants are unramified.
* `TauCeti.ContinuousRep.inertiaInvariants_eq_top_iff`: a representation is unramified if and only
  if inertia fixes every vector.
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

/-- A morphism of representations sends inertia invariants to inertia invariants. -/
theorem Hom.apply_mem_inertiaInvariants (f : Hom ρ σ) {x : M} (hx : x ∈ ρ.inertiaInvariants) :
    f x ∈ σ.inertiaInvariants := by
  rw [mem_inertiaInvariants_iff] at hx ⊢
  intro τ hτ
  rw [← f.isIntertwining, hx τ hτ]

/-- An isomorphism of representations identifies their inertia invariants. -/
theorem Iso.apply_mem_inertiaInvariants_iff (e : Iso ρ σ) {x : M} :
    e x ∈ σ.inertiaInvariants ↔ x ∈ ρ.inertiaInvariants := by
  simp only [mem_inertiaInvariants_iff, ← e.isIntertwining, EmbeddingLike.apply_eq_iff_eq]

/-- The linear equivalence of inertia invariants given by an isomorphism of representations. -/
def Iso.inertiaInvariantsEquiv (e : Iso ρ σ) : ρ.inertiaInvariants ≃ₗ[A] σ.inertiaInvariants :=
  e.toContinuousLinearEquiv.toLinearEquiv.ofSubmodules _ _ <| Submodule.ext fun y ↦ by
    rw [Submodule.mem_map_equiv, ← e.apply_mem_inertiaInvariants_iff,
      ← e.coe_toContinuousLinearEquiv, ← ContinuousLinearEquiv.coe_toLinearEquiv,
      LinearEquiv.apply_symm_apply]

/-- The equivalence of inertia invariants is the restriction of the isomorphism. -/
@[simp]
theorem Iso.coe_inertiaInvariantsEquiv_apply (e : Iso ρ σ) (x : ρ.inertiaInvariants) :
    (e.inertiaInvariantsEquiv x : N) = e x := by
  rw [inertiaInvariantsEquiv, LinearEquiv.ofSubmodules_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, e.coe_toContinuousLinearEquiv]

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
