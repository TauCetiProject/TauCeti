/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Basic

/-!
# Change of bimodule generators in relative quadratic presentations

An equivariant linear map carrying degree-two relations to relations induces a map of
quadratic algebras under the base. An invertible change of generators identifying the
two relation spaces induces an algebra equivalence.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 06 (`06-direct-left-quadratic-dual.patch`,
Git tree `d66d6bb4e5d6d32f0975552067654e80128a4989`).
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.RelativeQuadraticAlgebra

universe v uS uV uW

variable {k : Type v} {S : Type uS} {V : Type uV} {W : Type uW}
  [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module S W] [Module Sᵐᵒᵖ W]
  [IsScalarTower k S W] [IsScalarTower k Sᵐᵒᵖ W] [SMulCommClass S Sᵐᵒᵖ W]
  (R : Relations k S V) (Q : Relations k S W)

section Map

variable (f : V →ₗ[k] W) (hl : ∀ (s : S) v, f (s • v) = s • f v)
  (hr : ∀ (s : S) v, f (op s • v) = op s • f v)
  (h : ∀ z ∈ R, BalancedTensorProduct.map f f hr hl z ∈ Q)

/-- The quotient homomorphism induced by an equivariant change of generators. -/
def mapGenerators : RelativeQuadraticAlgebra R →ₐ[k] RelativeQuadraticAlgebra Q := by
  let g := (ι Q).comp f
  have gl (s : S) (v : V) : g (s • v) = base Q s * g v := by simp [g, hl]
  have gr (s : S) (v : V) : g (op s • v) = g v * base Q s := by simp [g, hr]
  apply lift R (base Q) g gl gr
  intro z hz
  have he :
      eval₂ (base Q) g gl gr =
        (eval₂ (base Q) (ι Q) (ι_smul Q) (ι_op_smul Q)).comp
          (BalancedTensorProduct.map f f hr hl) :=
    BalancedTensorProduct.hom_ext fun v w ↦ by simp [g]
  rw [he, LinearMap.comp_apply]
  exact eval₂_eq_zero_of_hom Q _ _ _ _ (AlgHom.id k _) (fun _ ↦ rfl) (fun _ ↦ rfl) (h z hz)

/-- The induced homomorphism fixes the specified copy of the base. -/
@[simp]
theorem mapGenerators_base (s : S) : mapGenerators R Q f hl hr h (base R s) = base Q s := by
  unfold mapGenerators
  apply lift_base

/-- The induced homomorphism applies the generator map to a degree-one class. -/
@[simp]
theorem mapGenerators_ι (v : V) : mapGenerators R Q f hl hr h (ι R v) = ι Q (f v) := by
  unfold mapGenerators
  apply lift_ι

end Map

variable (e : V ≃ₗ[k] W) (hl : ∀ (s : S) v, e (s • v) = s • e v)
  (hr : ∀ (s : S) v, e (op s • v) = op s • e v)
  (h : ∀ z, BalancedTensorProduct.congr e e hr hl z ∈ Q ↔ z ∈ R)

/-- A change of generators identifying the relation spaces induces an equivalence of
quadratic algebras under the base. -/
def congrGenerators : RelativeQuadraticAlgebra R ≃ₐ[k] RelativeQuadraticAlgebra Q := by
  have il (s : S) (w : W) : e.symm (s • w) = s • e.symm w := e.injective (by simp [hl])
  have ir (s : S) (w : W) : e.symm (op s • w) = op s • e.symm w := e.injective (by simp [hr])
  let t := BalancedTensorProduct.congr e e hr hl
  have hf (z) (hz : z ∈ R) : BalancedTensorProduct.map e.toLinearMap e.toLinearMap hr hl z ∈ Q :=
    (BalancedTensorProduct.congr_apply e e hr hl z) ▸ (h z).2 hz
  have he : BalancedTensorProduct.map e.symm.toLinearMap e.symm.toLinearMap ir il =
      t.symm.toLinearMap :=
    BalancedTensorProduct.hom_ext fun v w ↦ by simp [t]
  have hg (z) (hz : z ∈ Q) :
      BalancedTensorProduct.map e.symm.toLinearMap e.symm.toLinearMap ir il z ∈ R := by
    rw [he, LinearEquiv.coe_toLinearMap]
    exact (h (t.symm z)).1 ((t.apply_symm_apply z).symm ▸ hz)
  apply AlgEquiv.ofAlgHom (mapGenerators R Q e.toLinearMap hl hr hf)
    (mapGenerators Q R e.symm.toLinearMap il ir hg)
  · apply hom_ext Q <;> simp
  · apply hom_ext R <;> simp

/-- The induced equivalence fixes the specified copy of the base. -/
@[simp]
theorem congrGenerators_base (s : S) : congrGenerators R Q e hl hr h (base R s) = base Q s := by
  unfold congrGenerators
  exact mapGenerators_base ..

/-- The induced equivalence applies the change of generators to a degree-one class. -/
@[simp]
theorem congrGenerators_ι (v : V) : congrGenerators R Q e hl hr h (ι R v) = ι Q (e v) := by
  unfold congrGenerators
  exact mapGenerators_ι ..

end TauCeti.RelativeQuadraticAlgebra
