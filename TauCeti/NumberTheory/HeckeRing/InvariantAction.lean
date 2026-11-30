/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.LeftCosetModule.Action
public import TauCeti.RepresentationTheory.HeckeOperator
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The Hecke ring action on invariant vectors

The right action on the left-coset module gives a left action on invariant vectors of a
representation: evaluate the translated identity coset at the invariant vector. In particular,
commutative spherical Hecke rings give commuting double-coset operators on invariant vectors.
The convention is Shimura, *Introduction to the arithmetic theory of automorphic functions*,
§3.1, as in `LeftCosetModule.instModuleMulOpposite`.
-/

public section

open scoped HeckeCosetModule
open HeckeCoset

namespace Representation

variable {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]
  {Δ : Submonoid G} {H : Subgroup G}
  (ρ : Representation R G V)

private noncomputable def evalCoset (v : V) : LeftCosetModule Δ H R →ₗ[R] V :=
  Finsupp.linearCombination R fun q : HeckeCoset Δ ⊥ H ↦ ρ q.rep v

private theorem evalCoset_single_mk (v : weightSpace (ρ.comp H.subtype : Representation R H V) 1)
    (β : Δ) (b : R) :
    ρ.evalCoset v (Finsupp.single (HeckeCoset.mk ⊥ H β) b) = b • ρ β v := by
  rw [evalCoset, Finsupp.linearCombination_single]
  have h := inv_rep_mul_mem (H := H) β
  have hfix := (mem_weightSpace.mp v.property) ⟨_, h⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.one_apply, one_smul] at hfix
  have he := congrArg (ρ ((HeckeCoset.mk ⊥ H β).rep : G)) hfix
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] at he
  rw [he]

variable [IsHeckeTriple Δ H H]

private noncomputable def identityCoset : LeftCosetModule Δ H R :=
  Finsupp.single (HeckeCoset.mk ⊥ H (1 : Δ)) 1

private theorem evalCoset_op_single_smul_single
    (v : weightSpace (ρ.comp H.subtype : Representation R H V) 1)
    (g β : Δ) (a b : R) :
    ρ.evalCoset v (MulOpposite.op (HeckeCosetModule.single R (HeckeCoset.mk H H g) a) •
      Finsupp.single (HeckeCoset.mk ⊥ H β) b) =
    ∑ q : DoubleCoset.DecompQuotient H H (g : G),
      (b * a) • ρ ((β : G) * (q.out : G) * g) v := by
  classical
  rw [LeftCosetModule.single_smul_single, smulOrbit_congr _ (mk_rep _),
    smulOrbit_congr_left β (mk_rep _), smulOrbit_eq_image,
    Finset.sum_image (smulOrbit_map_injective g β).injOn, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ ρ.evalCoset_single_mk v _ _

-- Translating a left coset before applying the right action translates its image as well.
private theorem evalCoset_op_smul_single
    (v : weightSpace (ρ.comp H.subtype : Representation R H V) 1)
    (t : 𝕋 Δ H R) (β : Δ) (b : R) :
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

private theorem evalCoset_op_smul_mem_invariants
    (v : weightSpace (ρ.comp H.subtype : Representation R H V) 1) (t : 𝕋 Δ H R) :
    ρ.evalCoset v (MulOpposite.op t • (identityCoset : LeftCosetModule Δ H R)) ∈
      weightSpace (ρ.comp H.subtype : Representation R H V) 1 := by
  refine mem_weightSpace.mpr fun h ↦ ?_
  let β : Δ := ⟨h, IsHeckeTriple.mem_of_mem_left H h.property⟩
  have hβ : HeckeCoset.mk ⊥ H β = HeckeCoset.mk ⊥ H (1 : Δ) :=
    mk_bot_eq_mk_bot.mpr (by simp [β])
  simpa [β, identityCoset, hβ] using (ρ.evalCoset_op_smul_single v t β 1).symm

-- Contravariance of evaluation turns the opposite action into an ordinary left action.
private theorem evalCoset_op_smul
    (v : weightSpace (ρ.comp H.subtype : Representation R H V) 1) (t : 𝕋 Δ H R)
    (m : LeftCosetModule Δ H R) :
    ρ.evalCoset (ρ.evalCoset v (MulOpposite.op t • (identityCoset : LeftCosetModule Δ H R))) m =
      ρ.evalCoset v (MulOpposite.op t • m) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n hm hn => simp [smul_add, hm, hn]
  | single q b =>
    induction q using HeckeCoset.induction with
    | h β =>
      rw [ρ.evalCoset_single_mk
        ⟨_, ρ.evalCoset_op_smul_mem_invariants v t⟩ β b]
      exact (ρ.evalCoset_op_smul_single v t β b).symm

private noncomputable def heckeApply (t : 𝕋 Δ H R) :
    Module.End R (weightSpace (ρ.comp H.subtype : Representation R H V) 1) where
  toFun v := ⟨ρ.evalCoset v (MulOpposite.op t • identityCoset),
    ρ.evalCoset_op_smul_mem_invariants v t⟩
  map_add' v w := Subtype.ext (by
    simp only [evalCoset, Finsupp.linearCombination_apply, Submodule.coe_add, map_add,
      smul_add, Finsupp.sum_add])
  map_smul' b v := Subtype.ext (by
    simp only [evalCoset, Finsupp.linearCombination_apply, SetLike.val_smul, map_smul,
      Finsupp.smul_sum, RingHom.id_apply]
    exact Finsupp.sum_congr fun _ _ ↦ smul_comm ..)

private theorem coe_heckeApply (t : 𝕋 Δ H R)
    (v : weightSpace (ρ.comp H.subtype : Representation R H V) 1) :
    (ρ.heckeApply t v : V) =
      ρ.evalCoset v (MulOpposite.op t • (identityCoset : LeftCosetModule Δ H R)) := rfl

/-- The Hecke ring acts on `H`-invariant vectors. A basis double coset acts by the sum of
translations over its left cosets (`heckeRingAction_single_apply`). -/
noncomputable def heckeRingAction :
    𝕋 Δ H R →+* Module.End R (weightSpace (ρ.comp H.subtype : Representation R H V) 1) where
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

/-- At a representative `g`, a Hecke basis element of coefficient `a` acts by `a` times the
sum over `H / (H ∩ gHg⁻¹)`. The elements summed act by the translates `qg`, not `gq`. -/
theorem heckeRingAction_single_apply
    (v : weightSpace (ρ.comp H.subtype : Representation R H V) 1) (g : Δ) (a : R) :
    (ρ.heckeRingAction (HeckeCosetModule.single R (HeckeCoset.mk H H g) a) v : V) =
      a • ∑ q : DoubleCoset.DecompQuotient H H (g : G), ρ ((q.out : G) * g) v := by
  have h := ρ.evalCoset_op_single_smul_single v g 1 a 1
  -- Evaluate the ring homomorphism through its underlying endomorphism before taking values.
  change (ρ.heckeApply _ v : V) = _
  rw [coe_heckeApply]
  simpa only [identityCoset, Submonoid.coe_one, one_mul, Finset.smul_sum] using h

/-- For a Hecke pair in a group, the action of a basis double coset is the existing
`doubleCosetOperator` on the invariant submodule. -/
@[simp]
theorem heckeRingAction_single_one_apply [IsHeckeTriple (⊤ : Submonoid G) H H]
    (v : weightSpace (ρ.comp H.subtype : Representation R H V) 1) (g : G) :
    (ρ.heckeRingAction (HeckeCosetModule.single R
      (HeckeCoset.mk H H (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid G))) 1) v : V) =
      ρ.doubleCosetOperator H g v := by
  rw [ρ.heckeRingAction_single_apply, one_smul, ρ.doubleCosetOperator_apply_eq_finsum g v.property]
  exact (@finsum_eq_sum_of_fintype (DoubleCoset.DecompQuotient H H g) V _
    (IsHeckeTriple.instFintypeDecompQuotientValMemSubmonoid
      (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid G)))
    (fun q ↦ ρ ((q.out : G) * g) v)).symm

end Representation
