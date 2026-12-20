/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Basic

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

* `TauCeti.CrossedCocycle.continuousLiftEquiv` classifies the continuous lifts of a prescribed
  homomorphism along any group homomorphism once one continuous lift is given.

* `TauCeti.CrossedCocycle.ratioEquiv`: crossed cocycles for conjugation through `φ` with values
  in `K` are the homomorphisms `ψ : Γ →* E` that agree with `φ` modulo `K`.

## Main results

* `TauCeti.comp_mk'_eq_comp_mk'_iff`: two homomorphisms agree modulo a normal subgroup `K` exactly
  when `ψ γ * (φ γ)⁻¹ ∈ K` for all `γ`.
* `TauCeti.CrossedCocycle.coe_ratioEquiv_apply` and
  `TauCeti.CrossedCocycle.coe_ratioEquiv_symm_apply`: the two directions of `ratioEquiv`.
* `TauCeti.CrossedCocycle.ratioEquiv_one`: the unit crossed cocycle corresponds to `φ` itself.
* `TauCeti.CrossedCocycle.coe_ratioEquiv_smul`: gauge by `k` is conjugation by `k`.
* `TauCeti.CrossedCocycle.continuous_ratioEquiv_iff`: for a continuous `φ`, the homomorphism is
  continuous exactly when the crossed cocycle is.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, §I.5.
-/

public section

namespace TauCeti

variable {Γ E : Type*} [Monoid Γ] [Group E] (K : Subgroup E) [K.Normal]

/-- Two homomorphisms `ψ, φ : Γ →* E` have the same composite with the quotient map `E → E ⧸ K`
exactly when `ψ γ * (φ γ)⁻¹ ∈ K` for all `γ`. -/
theorem comp_mk'_eq_comp_mk'_iff {φ ψ : Γ →* E} :
    (QuotientGroup.mk' K).comp ψ = (QuotientGroup.mk' K).comp φ ↔ ∀ γ, ψ γ * (φ γ)⁻¹ ∈ K := by
  simp only [DFunLike.ext_iff, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]

namespace CrossedCocycle

variable (φ : Γ →* E)

/-- The homomorphisms `ψ : Γ →* E` that agree with `φ` modulo the normal subgroup `K` are
equivalent to the crossed cocycles of `Γ` with values in `K` for the action by conjugation through
`φ`. A crossed cocycle `c` gives `γ ↦ c γ * φ γ`, and `ψ` gives `γ ↦ ψ γ * (φ γ)⁻¹`. -/
def ratioEquiv :
    CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ) ≃
      {ψ : Γ →* E // (QuotientGroup.mk' K).comp ψ = (QuotientGroup.mk' K).comp φ} where
  toFun c :=
    ⟨MonoidHom.mk' (fun γ ↦ ((c γ : K) : E) * φ γ) fun γ δ ↦ by
        simp only [c.apply_mul, Subgroup.coe_mul, map_mul, MonoidHom.comp_apply,
          MulAut.conjNormal_apply]
        group,
      (comp_mk'_eq_comp_mk'_iff K).2 fun γ ↦ by simp⟩
  invFun s :=
    ⟨fun γ ↦ ⟨s.val γ * (φ γ)⁻¹, (comp_mk'_eq_comp_mk'_iff K).1 s.property γ⟩, fun γ δ ↦
      Subtype.ext <| by
        simp only [Subgroup.coe_mul, map_mul, MonoidHom.comp_apply,
          MulAut.conjNormal_apply, mul_inv_rev]
        group⟩
  left_inv c := ext fun γ ↦ Subtype.ext (mul_inv_cancel_right _ _)
  right_inv s := Subtype.ext (MonoidHom.ext fun γ ↦ inv_mul_cancel_right _ _)

/-- The homomorphism attached to a crossed cocycle `c` is `γ ↦ c γ * φ γ`. -/
@[simp]
theorem coe_ratioEquiv_apply
    (c : CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ)) (γ : Γ) :
    (ratioEquiv K φ c).val γ = ((c γ : K) : E) * φ γ :=
  (rfl)

/-- The crossed cocycle attached to a homomorphism `ψ` that agrees with `φ` modulo `K` is
`γ ↦ ψ γ * (φ γ)⁻¹`. -/
@[simp]
theorem coe_ratioEquiv_symm_apply
    (ψ : {ψ : Γ →* E // (QuotientGroup.mk' K).comp ψ = (QuotientGroup.mk' K).comp φ}) (γ : Γ) :
    ((((ratioEquiv K φ).symm ψ) γ : K) : E) = ψ.val γ * (φ γ)⁻¹ :=
  (rfl)

/-- The unit crossed cocycle corresponds to `φ` itself. -/
@[simp]
theorem ratioEquiv_one : (ratioEquiv K φ 1).val = φ :=
  MonoidHom.ext fun γ ↦ by
    rw [coe_ratioEquiv_apply, one_apply, Subgroup.coe_one, one_mul]

/-- Gauge of the crossed cocycle by `k ∈ K` is conjugation of the homomorphism by `k`. -/
theorem coe_ratioEquiv_smul (k : K)
    (c : CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ)) :
    (ratioEquiv K φ (k • c)).val = (MulAut.conj (k : E)).toMonoidHom.comp (ratioEquiv K φ c).val :=
  MonoidHom.ext fun γ ↦ by
    simp only [coe_ratioEquiv_apply, smul_apply, Subgroup.coe_mul, Subgroup.coe_inv,
      MonoidHom.comp_apply, MulAut.conjNormal_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

/-- For a continuous `φ`, the homomorphism attached to a crossed cocycle is continuous exactly when
the crossed cocycle is continuous. -/
theorem continuous_ratioEquiv_iff [TopologicalSpace Γ] [TopologicalSpace E] [IsTopologicalGroup E]
    (hφ : Continuous φ) (c : CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ)) :
    Continuous (ratioEquiv K φ c).val ↔ Continuous c := by
  refine ⟨fun h ↦ continuous_induced_rng.2 ((h.mul hφ.inv).congr fun γ ↦ ?_), fun h ↦
    ((continuous_subtypeVal.comp h).mul hφ).congr fun γ ↦ ?_⟩
  · simp only [Pi.mul_apply, Pi.inv_apply, coe_ratioEquiv_apply, mul_inv_cancel_right,
      Function.comp_apply]
  · simp only [Pi.mul_apply, coe_ratioEquiv_apply, Function.comp_apply]

/-- Choosing a continuous lift identifies continuous lifts of `π` with continuous crossed
cocycles in the kernel. Neither `π` nor the chosen lift has to be surjective. -/
def continuousLiftEquiv {Q : Type*} [Group Q] [TopologicalSpace Γ] [TopologicalSpace E]
    [IsTopologicalGroup E] (α : E →* Q) (π : Γ →* Q) (hφ : Continuous φ)
    (hπ : α.comp φ = π) :
    {c : CrossedCocycle ((MulAut.conjNormal : E →* MulAut α.ker).comp φ) // Continuous c} ≃
      {ψ : Γ →* E // α.comp ψ = π ∧ Continuous ψ} := by
  subst π
  have he (ψ : Γ →* E) :
      (QuotientGroup.mk' α.ker).comp ψ = (QuotientGroup.mk' α.ker).comp φ ↔
        α.comp ψ = α.comp φ := by
    rw [comp_mk'_eq_comp_mk'_iff, MonoidHom.ext_iff]
    simp only [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, MonoidHom.comp_apply]
  let e := ratioEquiv α.ker φ
  refine ⟨fun c ↦ ⟨(e c.val).val, (he _).mp (e c.val).property,
    (continuous_ratioEquiv_iff α.ker φ hφ c.val).mpr c.property⟩,
    fun ψ ↦ ⟨e.symm ⟨ψ.val, (he _).mpr ψ.property.1⟩, ?_⟩, ?_, ?_⟩
  · apply (continuous_ratioEquiv_iff α.ker φ hφ _).mp
    simp only [← show e = ratioEquiv α.ker φ from rfl, Equiv.apply_symm_apply]
    exact ψ.property.2
  · intro c
    exact Subtype.ext (e.symm_apply_apply c.val)
  · intro ψ
    have H := e.apply_symm_apply ⟨ψ.val, (he _).mpr ψ.property.1⟩
    have hval := congrArg Subtype.val H
    exact Subtype.ext hval

end CrossedCocycle

end TauCeti
