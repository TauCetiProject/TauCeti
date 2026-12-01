/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.LeftCosetModule.Action
public import TauCeti.RepresentationTheory.HeckeOperator

/-!
# The Hecke ring action on invariant vectors

The right action on the left-coset module gives a left action on invariant vectors of a
representation of the Hecke monoid: evaluate the translated identity coset at the invariant
vector. The convention is Shimura, *Introduction to the arithmetic theory of automorphic
functions*, §3.1, as in `LeftCosetModule.instModuleMulOpposite`.
-/

public section

open scoped HeckeCosetModule
open HeckeCoset

namespace Representation

variable {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]
  {Δ : Submonoid G} {H : Subgroup G} (ρ : Representation R Δ V)

private noncomputable def evalCoset (v : V) : LeftCosetModule Δ H R →ₗ[R] V :=
  Finsupp.linearCombination R fun q : HeckeCoset Δ ⊥ H ↦ ρ q.rep v

variable [IsHeckeTriple Δ H H]

local notation "ιH" => Submonoid.inclusion (IsHeckeTriple.left_le (Δ := Δ) (H₁ := H) H)
local notation "W₀" => weightSpace (ρ.comp ιH : Representation R H V) 1

private theorem mem_fixed_iff (v : V) :
    v ∈ W₀ ↔ ∀ h : H, ρ (ιH h) v = v := by
  simp [mem_weightSpace]

private theorem evalCoset_single_mk (v : W₀) (β : Δ) (b : R) :
    ρ.evalCoset v (Finsupp.single (HeckeCoset.mk ⊥ H β) b) = b • ρ β v := by
  rw [evalCoset, Finsupp.linearCombination_single]
  let q := HeckeCoset.mk ⊥ H β
  let h : H := ⟨_, inv_rep_mul_mem (H := H) β⟩
  have heq : q.rep * ιH h = β := Subtype.ext (mul_inv_cancel_left _ _)
  congr 1
  calc
    ρ q.rep v = ρ (q.rep * ιH h) v := by
      rw [map_mul, mul_apply_eq_comp, (ρ.mem_fixed_iff v).mp v.property h]
    _ = ρ β v := by rw [heq]

private theorem op_single_smul_single_eq_sum (g β : Δ) (a b : R) :
    MulOpposite.op (HeckeCosetModule.single R (HeckeCoset.mk H H g) a) •
        (Finsupp.single (HeckeCoset.mk ⊥ H β) b : LeftCosetModule Δ H R) =
      ∑ q : DoubleCoset.DecompQuotient H H (g : G),
        Finsupp.single (HeckeCoset.mk ⊥ H (β * ιH q.out * g)) (b * a) := by
  classical
  rw [LeftCosetModule.single_smul_single, smulOrbit_congr _ (mk_rep _),
    smulOrbit_congr_left β (mk_rep _), smulOrbit_eq_image,
    Finset.sum_image (smulOrbit_map_injective g β).injOn]
  rfl

private theorem evalCoset_op_single_smul_single (v : W₀) (g β : Δ) (a b : R) :
    ρ.evalCoset v (MulOpposite.op (HeckeCosetModule.single R (HeckeCoset.mk H H g) a) •
      Finsupp.single (HeckeCoset.mk ⊥ H β) b) =
    ∑ q : DoubleCoset.DecompQuotient H H (g : G), (b * a) • ρ (β * ιH q.out * g) v := by
  simp only [op_single_smul_single_eq_sum, map_sum, evalCoset_single_mk]

private noncomputable def identityCoset : LeftCosetModule Δ H R :=
  Finsupp.single (HeckeCoset.mk ⊥ H (1 : Δ)) 1

-- Translating a left coset before applying the right action translates its image as well.
private theorem evalCoset_op_smul_single (v : W₀) (t : 𝕋 Δ H R) (β : Δ) (b : R) :
    ρ.evalCoset v (MulOpposite.op t • Finsupp.single (HeckeCoset.mk ⊥ H β) b) =
      b • ρ β (ρ.evalCoset v (MulOpposite.op t • (identityCoset : LeftCosetModule Δ H R))) := by
  induction t using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd t u ht hu => simp [ht, hu, smul_add]
  | hsingle D a =>
    induction D using HeckeCoset.induction with
    | h g =>
      unfold identityCoset
      rw [ρ.evalCoset_op_single_smul_single v g β a b,
        ρ.evalCoset_op_single_smul_single v g 1 a 1, map_sum, Finset.smul_sum]
      simp [mul_smul, map_mul, mul_apply_eq_comp, mul_assoc]

private theorem evalCoset_op_smul_mem_invariants (v : W₀) (t : 𝕋 Δ H R) :
    ρ.evalCoset v (MulOpposite.op t • (identityCoset : LeftCosetModule Δ H R)) ∈ W₀ := by
  refine (ρ.mem_fixed_iff _).mpr fun h ↦ ?_
  have hh : HeckeCoset.mk ⊥ H (ιH h) = HeckeCoset.mk ⊥ H (1 : Δ) :=
    mk_bot_eq_mk_bot.mpr (by simp)
  simpa [identityCoset, hh] using (ρ.evalCoset_op_smul_single v t (ιH h) 1).symm

-- Contravariance of evaluation turns the opposite action into an ordinary left action.
private theorem evalCoset_op_smul (v : W₀) (t : 𝕋 Δ H R) (m : LeftCosetModule Δ H R) :
    ρ.evalCoset (ρ.evalCoset v (MulOpposite.op t • (identityCoset : LeftCosetModule Δ H R))) m =
      ρ.evalCoset v (MulOpposite.op t • m) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n hm hn => simp [smul_add, hm, hn]
  | single q b =>
    induction q using HeckeCoset.induction with
    | h β =>
      rw [ρ.evalCoset_single_mk ⟨_, ρ.evalCoset_op_smul_mem_invariants v t⟩ β b]
      exact (ρ.evalCoset_op_smul_single v t β b).symm

private theorem linearCombination_coset_apply (m : LeftCosetModule Δ H R) (v : W₀) :
    (Finsupp.linearCombination R
      (fun q : HeckeCoset Δ ⊥ H ↦ (ρ q.rep).comp (W₀ : Submodule R V).subtype) m) v =
      ρ.evalCoset v m := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, evalCoset]

private noncomputable def heckeApply (t : 𝕋 Δ H R) : Module.End R W₀ :=
  (Finsupp.linearCombination R
    (fun q : HeckeCoset Δ ⊥ H ↦ (ρ q.rep).comp (W₀ : Submodule R V).subtype)
    (MulOpposite.op t • identityCoset)).codRestrict W₀ fun v ↦ by
      rw [linearCombination_coset_apply]
      exact ρ.evalCoset_op_smul_mem_invariants v t

private theorem coe_heckeApply (t : 𝕋 Δ H R) (v : W₀) :
    (ρ.heckeApply t v : V) =
      ρ.evalCoset v (MulOpposite.op t • (identityCoset : LeftCosetModule Δ H R)) :=
  ρ.linearCombination_coset_apply _ v

/-- The Hecke ring acts on `H`-invariant vectors. A basis double coset acts by the sum of
translations over its left cosets (`heckeRingAction_single_apply`). -/
noncomputable def heckeRingAction : 𝕋 Δ H R →+* Module.End R W₀ where
  toFun := ρ.heckeApply
  map_zero' := LinearMap.ext fun v ↦ Subtype.ext (by simp [coe_heckeApply])
  map_one' := LinearMap.ext fun v ↦ Subtype.ext (by
    rw [coe_heckeApply, MulOpposite.op_one, one_smul]
    simpa [identityCoset] using ρ.evalCoset_single_mk v (1 : Δ) 1)
  map_add' f g := LinearMap.ext fun v ↦ Subtype.ext (by
    simp [coe_heckeApply, add_smul])
  map_mul' f g := LinearMap.ext fun v ↦ Subtype.ext (by
    simp only [coe_heckeApply, mul_apply_eq_comp, MulOpposite.op_mul, mul_smul]
    exact (ρ.evalCoset_op_smul v g
      (MulOpposite.op f • (identityCoset : LeftCosetModule Δ H R))).symm)

private theorem coe_heckeRingAction (t : 𝕋 Δ H R) (v : W₀) :
    (ρ.heckeRingAction t v : V) =
      ρ.evalCoset v (MulOpposite.op t • (identityCoset : LeftCosetModule Δ H R)) :=
  ρ.coe_heckeApply t v

/-- Evaluate a Hecke element by weighting the translates of `v` by the coefficients of the
translated identity coset. -/
theorem heckeRingAction_apply (t : 𝕋 Δ H R) (v : W₀) :
    (ρ.heckeRingAction t v : V) =
      (MulOpposite.op t • (Finsupp.single 1 1 : LeftCosetModule Δ H R)).sum
        (fun q a ↦ a • ρ q.rep v) := by
  exact (ρ.coe_heckeRingAction t v).trans (Finsupp.linearCombination_apply _ _)

/-- The action is linear in the coefficients of the Hecke element. -/
@[simp]
theorem heckeRingAction_smul (a : R) (t : 𝕋 Δ H R) :
    ρ.heckeRingAction (a • t) = a • ρ.heckeRingAction t := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  simp only [LinearMap.smul_apply, SetLike.val_smul, coe_heckeRingAction, MulOpposite.op_smul,
    smul_assoc, map_smul]

/-- A Hecke basis element of coefficient `a` acts by `a` times the sum over `H / (H ∩ gHg⁻¹)`.
The elements summed act by the translates `qg`, not `gq`. -/
theorem heckeRingAction_single_apply (v : W₀) (g : Δ) (a : R) :
    (ρ.heckeRingAction (HeckeCosetModule.single R (HeckeCoset.mk H H g) a) v : V) =
      a • ∑ q : DoubleCoset.DecompQuotient H H (g : G), ρ (ιH q.out * g) v := by
  rw [coe_heckeRingAction]
  simpa only [identityCoset, one_mul, Finset.smul_sum] using
    ρ.evalCoset_op_single_smul_single v g 1 a 1

/-- For the restriction of an ambient group representation, a Hecke basis element acts as
the existing double-coset operator scaled by its coefficient. -/
theorem heckeRingAction_single_apply_eq_doubleCosetOperator (π : Representation R G V)
    (v : weightSpace ((π.comp Δ.subtype).comp ιH : Representation R H V) 1) (g : Δ) (a : R) :
    (heckeRingAction (π.comp Δ.subtype)
      (HeckeCosetModule.single R (HeckeCoset.mk H H g) a) v : V) =
      a • π.doubleCosetOperator H (g : G) v := by
  rw [heckeRingAction_single_apply, π.doubleCosetOperator_apply_eq_finsum g v.property,
    finsum_eq_sum_of_fintype]
  rfl

/-- Commuting basis elements of a Hecke ring give commuting double-coset operators on the
fixed vectors of an ambient group representation. -/
theorem doubleCosetOperator_apply_comm_of_commute (π : Representation R G V) (g h : Δ)
    (v : weightSpace ((π.comp Δ.subtype).comp ιH : Representation R H V) 1)
    (hc : Commute (HeckeCosetModule.single R (HeckeCoset.mk H H g) 1)
      (HeckeCosetModule.single R (HeckeCoset.mk H H h) 1)) :
    π.doubleCosetOperator H (g : G) (π.doubleCosetOperator H (h : G) v) =
      π.doubleCosetOperator H (h : G) (π.doubleCosetOperator H (g : G) v) := by
  have hm := hc.map (heckeRingAction (π.comp Δ.subtype) (H := H))
  have he := congrArg (fun f : Module.End R
    (weightSpace ((π.comp Δ.subtype).comp ιH : Representation R H V) 1) ↦ (f v : V)) hm.eq
  simpa only [mul_apply_eq_comp, heckeRingAction_single_apply_eq_doubleCosetOperator, one_smul]
    using he

end Representation
