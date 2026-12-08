/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.MapBase

/-!
# Maps of relative quadratic presentations over different base algebras

A map on the base and a compatible map on the generators induce a map of quadratic
quotients when they carry relations to relations. Simultaneous equivalences identifying
the relation subbimodules give an equivalence of the presentations.

Adapted from stage 10 of the unpublished `DGAInfinity-11.1-remaining-milestones`
formalisation, Git tree `f7de1d35fcd0a6f2f1e400fa35db1af8b3be6e0f`.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.RelativeQuadraticAlgebra

variable {k S B V W : Type*} [CommRing k] [Ring S] [Ring B] [Algebra k S] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]
  (R : Relations k S V) (P : Relations k B W)

section Map

variable (b : S →ₐ[k] B) (f : V →ₗ[k] W)
  (hl : ∀ (s : S) v, f (s • v) = b s • f v)
  (hr : ∀ (s : S) v, f (op s • v) = op (b s) • f v)
  (h : ∀ z ∈ R, BalancedTensorProduct.mapBase b.toRingHom f f hr hl z ∈ P)

/-- Maps on the base and generators carrying relations to relations induce a quotient map. -/
def mapBase : RelativeQuadraticAlgebra R →ₐ[k] RelativeQuadraticAlgebra P := by
  let g := (ι P).comp f
  let j := (base P).comp b
  have gl (s : S) (v : V) : g (s • v) = j s * g v := by simp [g, hl, j]
  have gr (s : S) (v : V) : g (op s • v) = g v * j s := by simp [g, hr, j]
  apply lift R j g gl gr
  intro z hz
  have he : eval₂ j g gl gr =
      (eval₂ (base P) (ι P) (ι_smul P) (ι_op_smul P)).comp
        (BalancedTensorProduct.mapBase b.toRingHom f f hr hl) :=
    BalancedTensorProduct.hom_ext fun v w ↦ by simp [g]
  rw [he, LinearMap.comp_apply]
  exact eval₂_eq_zero_of_hom P _ _ _ _ (AlgHom.id k _) (fun _ ↦ rfl) (fun _ ↦ rfl) (h z hz)

/-- The induced quotient map acts on the base by the specified algebra map. -/
@[simp]
theorem mapBase_base (s : S) : mapBase R P b f hl hr h (base R s) = base P (b s) := by
  unfold mapBase
  apply lift_base

/-- The induced quotient map applies the specified generator map. -/
@[simp]
theorem mapBase_ι (v : V) : mapBase R P b f hl hr h (ι R v) = ι P (f v) := by
  unfold mapBase
  apply lift_ι

end Map

variable (b : S ≃ₐ[k] B) (e : V ≃ₗ[k] W)
  (hl : ∀ (s : S) v, e (s • v) = b s • e v)
  (hr : ∀ (s : S) v, e (op s • v) = op (b s) • e v)
  (h : ∀ z, BalancedTensorProduct.congrBase b.toRingEquiv e e hr hl z ∈ P ↔ z ∈ R)

/-- Equivalent bases and generators identifying the relations give equivalent presentations. -/
def congrBase : RelativeQuadraticAlgebra R ≃ₐ[k] RelativeQuadraticAlgebra P := by
  let c := BalancedTensorProduct.congrBase b.toRingEquiv e e hr hl
  have il (s : B) (w : W) : e.symm (s • w) = b.symm s • e.symm w := e.injective (by simp [hl])
  have ir (s : B) (w : W) : e.symm (op s • w) = op (b.symm s) • e.symm w :=
    e.injective (by simp [hr])
  have hf (z) (hz : z ∈ R) :
      BalancedTensorProduct.mapBase b.toRingHom e.toLinearMap e.toLinearMap hr hl z ∈ P :=
    (BalancedTensorProduct.congrBase_apply b.toRingEquiv e e hr hl z) ▸ (h z).2 hz
  have he : BalancedTensorProduct.mapBase b.symm.toRingHom e.symm.toLinearMap
      e.symm.toLinearMap ir il = c.symm.toLinearMap :=
    BalancedTensorProduct.hom_ext fun v w ↦ by simp [c]
  have hg (z) (hz : z ∈ P) :
      BalancedTensorProduct.mapBase b.symm.toRingHom e.symm.toLinearMap e.symm.toLinearMap
        ir il z ∈ R := by
    rw [he, LinearEquiv.coe_toLinearMap]
    exact (h (c.symm z)).1 ((c.apply_symm_apply z).symm ▸ hz)
  apply AlgEquiv.ofAlgHom (mapBase R P b.toAlgHom e.toLinearMap hl hr hf)
    (mapBase P R b.symm.toAlgHom e.symm.toLinearMap il ir hg)
  · apply hom_ext P
    · intro s
      change mapBase _ _ _ _ _ _ _ (mapBase _ _ _ _ _ _ _ _) = _
      rw [mapBase_base P R b.symm.toAlgHom e.symm.toLinearMap il ir hg,
        mapBase_base R P b.toAlgHom e.toLinearMap hl hr hf]
      simp
    · intro v
      change mapBase _ _ _ _ _ _ _ (mapBase _ _ _ _ _ _ _ _) = _
      rw [mapBase_ι P R b.symm.toAlgHom e.symm.toLinearMap il ir hg,
        mapBase_ι R P b.toAlgHom e.toLinearMap hl hr hf]
      simp
  · apply hom_ext R
    · intro s
      change mapBase _ _ _ _ _ _ _ (mapBase _ _ _ _ _ _ _ _) = _
      rw [mapBase_base R P b.toAlgHom e.toLinearMap hl hr hf,
        mapBase_base P R b.symm.toAlgHom e.symm.toLinearMap il ir hg]
      simp
    · intro v
      change mapBase _ _ _ _ _ _ _ (mapBase _ _ _ _ _ _ _ _) = _
      rw [mapBase_ι R P b.toAlgHom e.toLinearMap hl hr hf,
        mapBase_ι P R b.symm.toAlgHom e.symm.toLinearMap il ir hg]
      simp

/-- The presentation equivalence acts on the base by the specified algebra equivalence. -/
@[simp]
theorem congrBase_base (s : S) : congrBase R P b e hl hr h (base R s) = base P (b s) := by
  unfold congrBase
  exact mapBase_base ..

/-- The presentation equivalence applies the specified change of generators. -/
@[simp]
theorem congrBase_ι (v : V) : congrBase R P b e hl hr h (ι R v) = ι P (e v) := by
  unfold congrBase
  exact mapBase_ι ..

end TauCeti.RelativeQuadraticAlgebra
