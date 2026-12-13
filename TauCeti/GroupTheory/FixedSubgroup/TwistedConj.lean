/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.GroupTheory.TwistedConjClasses
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Twisted conjugacy on a fixed subgroup

An endomorphism `F` restricts to the fixed subgroup of `F ^ d`, where it defines a twisted
conjugation action. We describe its stabilizers and orbit classes in the ambient group.
-/

public section

namespace Monoid.End

open MonoidHom TauCeti

variable {G : Type*} [Group G] (F : Monoid.End G) (d : ℕ)

local notation "Gₙ" => fixedSubgroup ((F ^ d : Monoid.End G) : G →* G)

/-- The twisted action on the `F^d`-fixed subgroup, read in the ambient group. -/
@[simp] theorem coe_fixedSubgroupPowEnd_twistedConjAction_smul (y δ : Gₙ) :
    letI := (F.fixedSubgroupPowEnd d).twistedConjAction.toSMul
    (↑(y • δ) : G) = (y : G) * δ * (F y)⁻¹ := by
  rw [twistedConjAction_smul (F.fixedSubgroupPowEnd d : Gₙ →* Gₙ) y δ]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  congr 3
  exact F.coe_fixedSubgroupPowEnd_apply d y

/-- Membership in the twisted stabilizer of `δ` is the fixedness equation for the twisted action. -/
theorem mem_stabilizer_fixedSubgroupPowEnd_twistedConjAction_iff (y δ : Gₙ) :
    y ∈ @MulAction.stabilizer Gₙ Gₙ _ (F.fixedSubgroupPowEnd d).twistedConjAction δ ↔
      (y : G) * δ * (F y)⁻¹ = δ := by
  let : MulAction Gₙ Gₙ := (F.fixedSubgroupPowEnd d).twistedConjAction
  rw [MulAction.mem_stabilizer_iff, ← Subtype.coe_inj,
    coe_fixedSubgroupPowEnd_twistedConjAction_smul]

/-- The twisted stabilizer can also be described using the action of `y⁻¹`. -/
theorem mem_stabilizer_fixedSubgroupPowEnd_twistedConjAction_iff_inv (y δ : Gₙ) :
    y ∈ @MulAction.stabilizer Gₙ Gₙ _ (F.fixedSubgroupPowEnd d).twistedConjAction δ ↔
      (y : G)⁻¹ * δ * F y = δ := by
  simpa only [Subgroup.inv_mem_iff, Subgroup.coe_inv, map_inv, inv_inv] using
    F.mem_stabilizer_fixedSubgroupPowEnd_twistedConjAction_iff d y⁻¹ δ

/-- Twisted conjugacy classes of the `F^d`-fixed subgroup, under the action twisted by `F`. -/
abbrev FixedSubgroupPowTwistedConjClasses :=
  (F.fixedSubgroupPowEnd d).TwistedConjClasses

/-- The twisted classes of `a` and `b` coincide exactly when some `y` in the `F^d`-fixed subgroup
satisfies `y⁻¹ * a * F y = b` in the ambient group. -/
theorem fixedSubgroupPowTwistedConjClasses_mk_eq_mk_iff {a b : Gₙ} :
    (⟦a⟧ : F.FixedSubgroupPowTwistedConjClasses d) = ⟦b⟧ ↔
      ∃ y : Gₙ, (y : G)⁻¹ * a * F y = b := by
  let : MulAction Gₙ Gₙ := (F.fixedSubgroupPowEnd d).twistedConjAction
  rw [TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq (G := Gₙ)]
  simp only [← Subtype.coe_inj, coe_fixedSubgroupPowEnd_twistedConjAction_smul]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y⁻¹, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y⁻¹, ?_⟩⟩ <;>
    simpa only [Subgroup.coe_inv, map_inv, inv_inv] using hy

end Monoid.End
