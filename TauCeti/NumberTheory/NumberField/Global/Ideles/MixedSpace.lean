/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Analysis.Normed.Algebra.Exponential.IdentityComponent

/-!
# The ideles with archimedean part in the mixed space

For a number field `K`, the infinite adele ring is the mixed space `ℝ^r₁ × ℂ^r₂`. This file writes
the idele group as the product of the unit group of the mixed space and the group of finite ideles.
The unit group of the mixed space is a real Lie group, as the unit group of a real Banach algebra,
so this presents the ideles as the product of a real Lie group and a nonarchimedean group. This is
the form in which `GL₁(𝔸_K)` appears in the theory of automorphic forms.

## Main definitions

* `TauCeti.GlobalNumberFields.ideleEquivMixedSpace`: the isomorphism of topological groups from the
  ideles to the units of the mixed space times the finite ideles.

## Main results

* `TauCeti.GlobalNumberFields.connectedComponentOfOne_sup_eq_top_of_forall_sq_eq_one_mem`: a
  subgroup of the units of the mixed space that contains the elements of square one, such as the
  maximal compact subgroup, meets every connected component.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- **The ideles as units of the mixed space times finite ideles.** -/
def ideleEquivMixedSpace : IdeleGroup (𝓞 K) K ≃ₜ*
    (mixedEmbedding.mixedSpace K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ :=
  (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).trans <|
    (Units.mapContinuousMulEquiv (InfiniteAdeleRing.continuousMulEquivMixedSpace K)).prodCongr
      (.refl _)

variable {K}

/-- The archimedean part of `ideleEquivMixedSpace` is `NumberField.IdeleGroup.toMixedUnits`. -/
@[simp]
theorem ideleEquivMixedSpace_fst (x : IdeleGroup (𝓞 K) K) :
    (ideleEquivMixedSpace K x).1 = IdeleGroup.toMixedUnits (𝓞 K) K x := by
  -- `prodUnits_apply` sees the adele ring as the product that defines it.
  have h := ContinuousMulEquiv.prodUnits_apply (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) x
  exact Units.ext (by simp [ideleEquivMixedSpace, h])

/-- The finite part of `ideleEquivMixedSpace` is `NumberField.IdeleGroup.toFiniteIdele`. -/
@[simp]
theorem ideleEquivMixedSpace_snd (x : IdeleGroup (𝓞 K) K) :
    (ideleEquivMixedSpace K x).2 = IdeleGroup.toFiniteIdele (𝓞 K) K x := by
  -- `prodUnits_apply` sees the adele ring as the product that defines it.
  have h := ContinuousMulEquiv.prodUnits_apply (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) x
  exact Units.ext (by simp [ideleEquivMixedSpace, h])

@[simp]
theorem ideleEquivMixedSpace_ofFiniteIdele (t : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ideleEquivMixedSpace K (IdeleGroup.ofFiniteIdele (𝓞 K) K t) = (1, t) :=
  Prod.ext (Units.ext (by
    rw [ideleEquivMixedSpace_fst, IdeleGroup.coe_toMixedUnits, IdeleGroup.coe_ofFiniteIdele,
      map_one, Units.val_one])) (by simp)

/-- **Elements of square one meet every component.** A subgroup of the unit group of the mixed space
`ℝ^r₁ × ℂ^r₂` that contains every element of square one meets every connected component. This
applies to the maximal compact subgroup, and to the group of signs at the real places. -/
theorem connectedComponentOfOne_sup_eq_top_of_forall_sq_eq_one_mem
    {S : Subgroup (mixedEmbedding.mixedSpace K)ˣ}
    (hS : ∀ u, u ^ 2 = 1 → u ∈ S) :
    Subgroup.connectedComponentOfOne (mixedEmbedding.mixedSpace K)ˣ ⊔ S = ⊤ := by
  classical
  refine eq_top_iff.2 fun u _ ↦ ?_
  have hu₁ (w) : u.val.1 w ≠ 0 :=
    left_ne_zero_of_mul_eq_one (congrFun (congrArg Prod.fst u.mul_inv) w)
  have hu₂ (w) : u.val.2 w ≠ 0 :=
    left_ne_zero_of_mul_eq_one (congrFun (congrArg Prod.snd u.mul_inv) w)
  -- The signs at the real places form a unit `s` of square `1`, and `u * s` is an exponential.
  let s₀ : mixedEmbedding.mixedSpace K := (fun w ↦ SignType.sign (u.val.1 w), 1)
  have hs₀ : s₀ * s₀ = 1 := by
    ext w
    · obtain h | h := lt_or_gt_of_ne (hu₁ w) <;> simp [s₀, h]
    · simp [s₀]
  let s : (mixedEmbedding.mixedSpace K)ˣ := ⟨s₀, s₀, hs₀, hs₀⟩
  let a : mixedEmbedding.mixedSpace K :=
    (fun w ↦ Real.log |u.val.1 w|, fun w ↦ Complex.log (u.val.2 w))
  have ha : NormedSpace.exp a = ↑(u * s) := by
    ext w
    · simp [a, s, s₀, Prod.fst_exp, Pi.coe_exp, ← Real.exp_eq_exp_ℝ, Real.exp_log_eq_abs (hu₁ w)]
    · simp [a, s, s₀, Prod.snd_exp, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_log (hu₂ w)]
  have hexp : u * s ∈ Subgroup.connectedComponentOfOne (mixedEmbedding.mixedSpace K)ˣ :=
    mem_connectedComponentOfOne_iff_exists_prod_exp.2 ⟨[a], by simpa using ha⟩
  have h := Subgroup.mul_mem_sup hexp (hS s (Units.ext (by simpa [sq] using hs₀)))
  rwa [mul_assoc, show s * s = 1 from Units.ext hs₀, mul_one] at h

end TauCeti.GlobalNumberFields
