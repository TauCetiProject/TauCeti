/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.CategoryTheory.Preadditive.RingAction

/-!
# Scalar actions on derived morphisms

A semiring acting on a cochain complex acts by postcomposition on the morphisms into
its shifts in the derived category. Equivariant maps induce linear maps, and equivariant
quasi-isomorphisms induce linear equivalences.
-/

public section

universe w

namespace RingHom

open CategoryTheory Functor DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
  {R : Type*} [Semiring R] {K L : CochainComplex C ℤ}
  (ρ : R →+* End K) (Z : DerivedCategory C) (n : ℤ)

/-- An action on a complex acts on shifted derived morphisms by postcomposition. -/
noncomputable def derivedHomAction : R →+* AddMonoid.End (Z ⟶ (Q.obj K)⟦n⟧) :=
  let S := (Q (C := C)) ⋙ shiftFunctor _ n
  (Module.toAddMonoidEnd (End (S.obj K)) (Z ⟶ S.obj K)).comp ((S.mapEndRingHom K).comp ρ)

/-- The induced action is postcomposition by the shifted derived endomorphism. -/
@[simp]
theorem derivedHomAction_apply (r : R) (x : Z ⟶ (Q.obj K)⟦n⟧) :
    ρ.derivedHomAction Z n r x = x ≫ (Q.map (ρ r).asHom)⟦n⟧' := by
  let S := (Q (C := C)) ⋙ shiftFunctor _ n
  rw [derivedHomAction, RingHom.comp_apply, RingHom.comp_apply]
  refine (Module.toAddMonoidEnd_apply_apply (End (S.obj K)) (Z ⟶ S.obj K)
    (S.mapEndRingHom K (ρ r)) x).trans ?_
  rw [End.smul_right, Functor.mapEndRingHom_apply_asHom]
  exact congrArg (fun y ↦ x ≫ y) (Functor.comp_map _ _ _)

/-- The module structure on shifted derived morphisms induced by an action on the complex. -/
noncomputable abbrev derivedHomModule : Module R (Z ⟶ (Q.obj K)⟦n⟧) :=
  Module.compHom _ (ρ.derivedHomAction Z n)

/-- Scalar multiplication on shifted derived morphisms is postcomposition. -/
@[simp]
theorem derivedHom_smul (r : R) (x : Z ⟶ (Q.obj K)⟦n⟧) :
    letI := ρ.derivedHomModule Z n
    r • x = x ≫ (Q.map (ρ r).asHom)⟦n⟧' := ρ.derivedHomAction_apply Z n r x

/-- An equivariant map of complexes gives a linear map of shifted derived morphism groups. -/
noncomputable def derivedHomLinearMap (σ : R →+* End L) (f : K ⟶ L)
    (hf : f ∈ ρ.equivariantHom σ) :
    letI := ρ.derivedHomModule Z n
    letI := σ.derivedHomModule Z n
    (Z ⟶ (Q.obj K)⟦n⟧) →ₗ[R] (Z ⟶ (Q.obj L)⟦n⟧) :=
  letI := ρ.derivedHomModule Z n
  letI := σ.derivedHomModule Z n
  { toFun := fun x ↦ x ≫ (Q.map f)⟦n⟧'
    map_add' := fun x y ↦ Preadditive.add_comp _ _ _ x y _
    map_smul' := fun r x ↦ by
      simp only [RingHom.id_apply, derivedHom_smul]
      let S := (Q (C := C)) ⋙ shiftFunctor _ n
      have h := S.map_mem_equivariantHom hf
      have hr := (RingHom.mem_equivariantHom_iff.mp h) r
      simp only [RingHom.comp_apply, Functor.mapEndRingHom_apply_asHom] at hr
      exact (Category.assoc _ _ _).trans ((congrArg (fun t ↦ x ≫ t) hr).trans
        (Category.assoc _ _ _).symm) }

@[simp]
theorem derivedHomLinearMap_apply (σ : R →+* End L) (f : K ⟶ L)
    (hf : f ∈ ρ.equivariantHom σ) (x : Z ⟶ (Q.obj K)⟦n⟧) :
    ρ.derivedHomLinearMap Z n σ f hf x = x ≫ (Q.map f)⟦n⟧' := by
  unfold derivedHomLinearMap
  rfl

/-- An equivariant quasi-isomorphism induces a linear equivalence on shifted derived morphisms. -/
noncomputable def derivedHomLinearEquiv (σ : R →+* End L) (f : K ⟶ L)
    (hf : f ∈ ρ.equivariantHom σ) [QuasiIso f] :
    letI := ρ.derivedHomModule Z n
    letI := σ.derivedHomModule Z n
    (Z ⟶ (Q.obj K)⟦n⟧) ≃ₗ[R] (Z ⟶ (Q.obj L)⟦n⟧) := by
  letI := ρ.derivedHomModule Z n
  letI := σ.derivedHomModule Z n
  refine LinearEquiv.ofBijective (ρ.derivedHomLinearMap Z n σ f hf) ?_
  have : IsIso (Q.map f) := (isIso_Q_map_iff_quasiIso C f).2 inferInstance
  exact (asIso ((Q.map f)⟦n⟧')).homToEquiv.bijective

/-- The forward map of the derived equivalence is the induced linear map. -/
@[simp]
theorem derivedHomLinearEquiv_apply (σ : R →+* End L) (f : K ⟶ L)
    (hf : f ∈ ρ.equivariantHom σ) [QuasiIso f] (x : Z ⟶ (Q.obj K)⟦n⟧) :
    ρ.derivedHomLinearEquiv Z n σ f hf x = ρ.derivedHomLinearMap Z n σ f hf x := by
  unfold derivedHomLinearEquiv
  exact LinearEquiv.ofBijective_apply _ _

end RingHom
