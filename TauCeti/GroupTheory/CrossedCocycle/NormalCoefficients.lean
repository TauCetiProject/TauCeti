/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Subgroup
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
public import TauCeti.GroupTheory.CrossedCocycle.Continuous

import Mathlib.Tactic.Group

/-!
# Homomorphisms with the same image modulo a normal subgroup

Let `E` be a group, `K` a normal subgroup of `E` and `φ : Γ →* E` a homomorphism from a monoid.
The homomorphisms `ψ : Γ →* E` with the same composite with `E → E ⧸ K` as `φ` are exactly the
homomorphisms with `ψ γ * (φ γ)⁻¹ ∈ K` for all `γ`. Such a `ψ` is the same as a crossed cocycle
`γ ↦ ψ γ * (φ γ)⁻¹` of `Γ` with values in `K`, for the action of `Γ` on `K` by conjugation through
`φ`. This describes the lifts of a fixed map `Γ → E ⧸ K` to homomorphisms into `E` in terms of
crossed cocycles. Gauge by `k ∈ K` is conjugation of `ψ` by `k`, and for a continuous `φ` the
continuous homomorphisms are the continuous crossed cocycles.

## Main definitions

* `MonoidHom.continuousLiftEquiv` classifies the continuous lifts of a prescribed
  homomorphism along any group homomorphism once one continuous lift is given.

* `Subgroup.liftEquiv`: crossed cocycles for conjugation through `φ` with values
  in `K` are the homomorphisms `ψ : Γ →* E` that agree with `φ` modulo `K`.

## Main results

* `Subgroup.mk'_comp_eq_mk'_comp_iff`: two homomorphisms agree modulo
  a normal subgroup `K` exactly
  when `ψ γ * (φ γ)⁻¹ ∈ K` for all `γ`.
* `Subgroup.coe_liftEquiv_apply` and
  `Subgroup.coe_liftEquiv_symm_apply`: the two directions of `liftEquiv`.
* `Subgroup.coe_liftEquiv_one`: the unit crossed cocycle corresponds to `φ` itself.
* `Subgroup.coe_liftEquiv_smul`: gauge by `k` is conjugation by `k`.
* `Subgroup.continuous_liftEquiv_iff`: for a continuous `φ`, the homomorphism is
  continuous exactly when the crossed cocycle is.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, §I.5.
-/

public section

open TauCeti TauCeti.CrossedCocycle


namespace Subgroup

/-- A continuous family of conjugations acts continuously on each element of a normal subgroup. -/
theorem continuous_conjNormal_comp {E X : Type*} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [TopologicalSpace X] (K : Subgroup E) [K.Normal]
    (f : X → E) (hf : Continuous f) (k : K) :
    Continuous fun x ↦ (MulAut.conjNormal : E →* MulAut K) (f x) k := by
  apply continuous_induced_rng.2
  refine ((hf.mul (continuous_const (y := (k : E)))).mul hf.inv).congr ?_
  intro x
  simp only [Function.comp_apply, MulAut.conjNormal_apply, Pi.mul_apply, Pi.inv_apply]

variable {Γ E : Type*} [Monoid Γ] [Group E] (K : Subgroup E) [K.Normal]
variable (φ : Γ →* E)

/-- The homomorphisms `ψ : Γ →* E` that agree with `φ` modulo the normal subgroup `K` are
equivalent to the crossed cocycles of `Γ` with values in `K` for the action by conjugation through
`φ`. A crossed cocycle `c` gives `γ ↦ c γ * φ γ`, and `ψ` gives `γ ↦ ψ γ * (φ γ)⁻¹`. -/
def liftEquiv :
    CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ) ≃
      {ψ : Γ →* E // (QuotientGroup.mk' K).comp ψ = (QuotientGroup.mk' K).comp φ} where
  toFun c :=
    ⟨MonoidHom.mk' (fun γ ↦ ((c γ : K) : E) * φ γ) fun γ δ ↦ by
        simp only [c.apply_mul, Subgroup.coe_mul, map_mul, MonoidHom.comp_apply,
          MulAut.conjNormal_apply]
        group,
      (mk'_comp_eq_mk'_comp_iff K).2 fun γ ↦ by simp⟩
  invFun s :=
    ⟨fun γ ↦ ⟨s.val γ * (φ γ)⁻¹,
      (mk'_comp_eq_mk'_comp_iff K).1 s.property γ⟩, fun γ δ ↦
      Subtype.ext <| by
        simp only [Subgroup.coe_mul, map_mul, MonoidHom.comp_apply,
          MulAut.conjNormal_apply, mul_inv_rev]
        group⟩
  left_inv c := CrossedCocycle.ext fun γ ↦ Subtype.ext (mul_inv_cancel_right _ _)
  right_inv s := Subtype.ext (MonoidHom.ext fun γ ↦ inv_mul_cancel_right _ _)

/-- The homomorphism attached to a crossed cocycle `c` is `γ ↦ c γ * φ γ`. -/
@[simp]
theorem coe_liftEquiv_apply
    (c : CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ)) (γ : Γ) :
    (liftEquiv K φ c).val γ = ((c γ : K) : E) * φ γ :=
  (rfl)

/-- The crossed cocycle attached to a homomorphism `ψ` that agrees with `φ` modulo `K` is
`γ ↦ ψ γ * (φ γ)⁻¹`. -/
@[simp]
theorem coe_liftEquiv_symm_apply
    (ψ : {ψ : Γ →* E // (QuotientGroup.mk' K).comp ψ = (QuotientGroup.mk' K).comp φ}) (γ : Γ) :
    ((((liftEquiv K φ).symm ψ) γ : K) : E) = ψ.val γ * (φ γ)⁻¹ :=
  (rfl)

/-- The unit crossed cocycle corresponds to `φ` itself. -/
@[simp]
theorem coe_liftEquiv_one : (liftEquiv K φ 1).val = φ :=
  MonoidHom.ext fun γ ↦ by
    rw [coe_liftEquiv_apply, CrossedCocycle.one_apply, Subgroup.coe_one, one_mul]

/-- Gauge of the crossed cocycle by `k ∈ K` is conjugation of the homomorphism by `k`. -/
theorem coe_liftEquiv_smul (k : K)
    (c : CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ)) :
    (liftEquiv K φ (k • c)).val = (MulAut.conj (k : E)).toMonoidHom.comp (liftEquiv K φ c).val :=
  MonoidHom.ext fun γ ↦ by
    simp only [coe_liftEquiv_apply, CrossedCocycle.smul_apply, Subgroup.coe_mul,
      Subgroup.coe_inv, MonoidHom.comp_apply, MulAut.conjNormal_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

/-- For a continuous `φ`, the homomorphism attached to a crossed cocycle is continuous exactly when
the crossed cocycle is continuous. -/
theorem continuous_liftEquiv_iff [TopologicalSpace Γ] [TopologicalSpace E] [IsTopologicalGroup E]
    (hφ : Continuous φ) (c : CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ)) :
    Continuous (liftEquiv K φ c).val ↔ Continuous c := by
  refine ⟨fun h ↦ continuous_induced_rng.2 ((h.mul hφ.inv).congr fun γ ↦ ?_), fun h ↦
    ((continuous_subtypeVal.comp h).mul hφ).congr fun γ ↦ ?_⟩
  · simp only [Pi.mul_apply, Pi.inv_apply, coe_liftEquiv_apply, mul_inv_cancel_right,
      Function.comp_apply]
  · simp only [Pi.mul_apply, coe_liftEquiv_apply, Function.comp_apply]

variable [TopologicalSpace Γ] [TopologicalSpace E] [IsTopologicalGroup E]

/-- Continuous crossed cocycles correspond to continuous lifts modulo (K). -/
def continuousLiftEquiv (hφ : Continuous φ) :
    CrossedCocycle.continuousSubMulAction
      ((MulAut.conjNormal : E →* MulAut K).comp φ)
      (Subgroup.continuous_conjNormal_comp K φ hφ) ≃
      {ψ : Γ →* E //
        (QuotientGroup.mk' K).comp ψ = (QuotientGroup.mk' K).comp φ ∧ Continuous ψ} where
  toFun c := ⟨(liftEquiv K φ c.val).val, (liftEquiv K φ c.val).property,
    (continuous_liftEquiv_iff K φ hφ c.val).mpr
      ((CrossedCocycle.mem_continuousSubMulAction _).mp c.property)⟩
  invFun ψ := ⟨(liftEquiv K φ).symm ⟨ψ.val, ψ.property.1⟩,
    (CrossedCocycle.mem_continuousSubMulAction _).mpr <|
      (continuous_liftEquiv_iff K φ hφ _).mp (by
        simpa only [Equiv.apply_symm_apply] using ψ.property.2)⟩
  left_inv c := Subtype.ext ((liftEquiv K φ).symm_apply_apply c.val)
  right_inv ψ := by
    have h := (liftEquiv K φ).apply_symm_apply ⟨ψ.val, ψ.property.1⟩
    have hh := congrArg Subtype.val h
    exact Subtype.ext hh

/-- Evaluate the continuous lift on an element of the source. -/
@[simp]
theorem coe_continuousLiftEquiv_apply (hφ : Continuous φ)
    (c : CrossedCocycle.continuousSubMulAction
      ((MulAut.conjNormal : E →* MulAut K).comp φ)
      (Subgroup.continuous_conjNormal_comp K φ hφ))
    (γ : Γ) : (continuousLiftEquiv K φ hφ c).val γ = (c.val γ : E) * φ γ :=
  coe_liftEquiv_apply K φ c.val γ

/-- The inverse gives the pointwise ratio with the chosen lift. -/
@[simp]
theorem coe_continuousLiftEquiv_symm_apply (hφ : Continuous φ)
    (ψ : {ψ : Γ →* E //
      (QuotientGroup.mk' K).comp ψ = (QuotientGroup.mk' K).comp φ ∧ Continuous ψ}) (γ : Γ) :
    (((continuousLiftEquiv K φ hφ).symm ψ).val γ : E) = ψ.val γ * (φ γ)⁻¹ :=
  coe_liftEquiv_symm_apply K φ ⟨ψ.val, ψ.property.1⟩ γ

/-- The unit continuous cocycle gives the chosen lift. -/
@[simp]
theorem coe_continuousLiftEquiv_one (hφ : Continuous φ) :
    (continuousLiftEquiv K φ hφ
      ⟨1, (CrossedCocycle.mem_continuousSubMulAction _).mpr continuous_const⟩).val = φ :=
  coe_liftEquiv_one K φ

/-- Gauge by an element of (K) conjugates the associated continuous lift. -/
theorem coe_continuousLiftEquiv_smul (hφ : Continuous φ) (k : K)
    (c : CrossedCocycle.continuousSubMulAction
      ((MulAut.conjNormal : E →* MulAut K).comp φ)
      (Subgroup.continuous_conjNormal_comp K φ hφ)) :
    (continuousLiftEquiv K φ hφ (k • c)).val =
      (MulAut.conj (k : E)).toMonoidHom.comp (continuousLiftEquiv K φ hφ c).val :=
  coe_liftEquiv_smul K φ k c.val

end Subgroup

namespace MonoidHom

open Subgroup

variable {Γ E Q : Type*} [Monoid Γ] [Group E] [MulOneClass Q]
variable [TopologicalSpace Γ] [TopologicalSpace E] [IsTopologicalGroup E]
variable (φ : Γ →* E) (α : E →* Q) (π : Γ →* Q)


/-- Choosing a continuous lift identifies continuous lifts of `π` with kernel-valued
crossed cocycles. Neither `π` nor the chosen lift has to be surjective. -/
def continuousLiftEquiv (hφ : Continuous φ) (hπ : α.comp φ = π) :
    CrossedCocycle.continuousSubMulAction
      ((MulAut.conjNormal : E →* MulAut α.ker).comp φ)
      (Subgroup.continuous_conjNormal_comp α.ker φ hφ) ≃
      {ψ : Γ →* E // α.comp ψ = π ∧ Continuous ψ} :=
  (Subgroup.continuousLiftEquiv α.ker φ hφ).trans <|
    Equiv.subtypeEquivRight fun ψ ↦ and_congr
      ((MonoidHom.mk'_ker_comp_eq_iff α).trans (by rw [hπ])) Iff.rfl

variable (hφ : Continuous φ) (hπ : α.comp φ = π)

/-- The change of predicate on lifts keeps the underlying homomorphism. -/
theorem val_continuousLiftEquiv
    (c : CrossedCocycle.continuousSubMulAction
      ((MulAut.conjNormal : E →* MulAut α.ker).comp φ)
      (Subgroup.continuous_conjNormal_comp α.ker φ hφ))
    : (continuousLiftEquiv φ α π hφ hπ c).val =
      (Subgroup.continuousLiftEquiv α.ker φ hφ c).val := (rfl)

/-- Inverting the change of predicate keeps the lift used to calculate the cocycle. -/
theorem val_continuousLiftEquiv_symm
    (ψ : {ψ : Γ →* E // α.comp ψ = π ∧ Continuous ψ}) :
    ((continuousLiftEquiv φ α π hφ hπ).symm ψ).val =
      ((Subgroup.continuousLiftEquiv α.ker φ hφ).symm
        ⟨ψ.val, (MonoidHom.mk'_ker_comp_eq_iff α).2 (ψ.property.1.trans hπ.symm),
          ψ.property.2⟩).val := (rfl)

/-- Evaluate the continuous lift associated to a cocycle. -/
@[simp]
theorem coe_continuousLiftEquiv_apply
    (c : CrossedCocycle.continuousSubMulAction
      ((MulAut.conjNormal : E →* MulAut α.ker).comp φ)
      (Subgroup.continuous_conjNormal_comp α.ker φ hφ))
    (γ : Γ) :
    (continuousLiftEquiv φ α π hφ hπ c).val γ = (c.val γ : E) * φ γ := by
  rw [val_continuousLiftEquiv, Subgroup.coe_continuousLiftEquiv_apply]

/-- Evaluate the ratio of a continuous lift and the chosen lift. -/
@[simp]
theorem coe_continuousLiftEquiv_symm_apply
    (ψ : {ψ : Γ →* E // α.comp ψ = π ∧ Continuous ψ}) (γ : Γ) :
    (((continuousLiftEquiv φ α π hφ hπ).symm ψ).val γ : E) = ψ.val γ * (φ γ)⁻¹ := by
  rw [val_continuousLiftEquiv_symm, Subgroup.coe_continuousLiftEquiv_symm_apply]

/-- The unit cocycle gives the chosen continuous lift. -/
@[simp]
theorem coe_continuousLiftEquiv_one :
    (continuousLiftEquiv φ α π hφ hπ
      ⟨1, (CrossedCocycle.mem_continuousSubMulAction _).mpr continuous_const⟩).val = φ := by
  rw [val_continuousLiftEquiv, Subgroup.coe_continuousLiftEquiv_one]

/-- Gauge by a kernel element conjugates a continuous lift of the prescribed map. -/
theorem coe_continuousLiftEquiv_smul (k : α.ker)
    (c : CrossedCocycle.continuousSubMulAction
      ((MulAut.conjNormal : E →* MulAut α.ker).comp φ)
      (Subgroup.continuous_conjNormal_comp α.ker φ hφ)) :
    (continuousLiftEquiv φ α π hφ hπ (k • c)).val =
      (MulAut.conj (k : E)).toMonoidHom.comp (continuousLiftEquiv φ α π hφ hπ c).val := by
  rw [val_continuousLiftEquiv, val_continuousLiftEquiv, Subgroup.coe_continuousLiftEquiv_smul]

end MonoidHom
