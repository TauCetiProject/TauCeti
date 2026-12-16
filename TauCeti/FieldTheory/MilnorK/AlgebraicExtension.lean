/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import TauCeti.RingTheory.MilnorK.Basic

import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Milnor K-theory of an algebraic extension at a finite stage

Let `L / F` be an algebraic field extension. A relation in `K_*ᴹ(L)` involves only finitely many
units of `L`, and these lie in a subextension of finite degree over `F`. So a class of `K_*ᴹ(F)`
that vanishes in `K_*ᴹ(L)` already vanishes in `K_*ᴹ(E)` for some intermediate field `E` of finite
degree over `F` (`TauCeti.MilnorK.exists_finiteDimensional_map_algebraMap_eq_zero`).

The proof compares `K_*ᴹ(L)` with the direct limit `D` of the rings `K_*ᴹ(E)` over the
intermediate fields `E` of finite degree, ordered by inclusion (Mathlib's `DirectLimit`). A unit
`u` of `L` lies in the finite subextension `F⟮u⟯`, and the class in `D` of the symbol `{u}` of
`K_1ᴹ(E)` is the same for every finite subextension `E` containing `u`. These classes are
additive in `u` and kill the Steinberg products, so they define a ring homomorphism
`K_*ᴹ(L) → D`. It sends the image of a class of `K_*ᴹ(E)` to the class of that element in `D`,
and a class of `D` vanishes exactly when it vanishes at some later stage.

## Main results

* `TauCeti.MilnorK.exists_finiteDimensional_map_algebraMap_eq_zero`: if `x ∈ K_*ᴹ(F)` vanishes in
  `K_*ᴹ(L)` for an algebraic extension `L / F`, then it vanishes in `K_*ᴹ(E)` for some
  intermediate field `E` of finite degree over `F`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), §III.7.1, for the presentation of `K_*ᴹ` by symbols and relations used
  here.
-/

public section

open IntermediateField
open scoped IntermediateField

namespace TauCeti.MilnorK

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-! ### The direct limit over the finite subextensions -/

variable (F L) in
/-- The intermediate fields of `L / F` of finite degree over `F`, ordered by inclusion. -/
private abbrev FiniteStage : Type _ := {E : IntermediateField F L // FiniteDimensional F E}

private instance : Nonempty (FiniteStage F L) := ⟨⟨⊥, inferInstance⟩⟩

private instance : IsDirectedOrder (FiniteStage F L) where
  directed E E' :=
    have := E.property
    have := E'.property
    ⟨⟨E.val ⊔ E'.val, inferInstance⟩, Subtype.coe_le_coe.1 le_sup_left,
      Subtype.coe_le_coe.1 le_sup_right⟩

/-- The map `K_*ᴹ(E) → K_*ᴹ(E')` induced by an inclusion `E ≤ E'` of finite subextensions. -/
private def stageMap (E E' : FiniteStage F L) (h : E ≤ E') :
    MilnorK E.val →+* MilnorK E'.val :=
  map (inclusion (Subtype.coe_le_coe.2 h) : E.val →+* E'.val)

private instance : DirectedSystem (fun E : FiniteStage F L ↦ MilnorK E.val) (stageMap · · ·) where
  map_self E x := by simp [stageMap]
  map_map _ _ _ hij hjk x := by
    simp only [stageMap, map_map]
    exact congrArg (map · x) (RingHom.ext fun y ↦
      inclusion_inclusion (Subtype.coe_le_coe.2 hij) (Subtype.coe_le_coe.2 hjk) y)

variable (F L) in
/-- The direct limit `D` of the Milnor K-rings of the finite subextensions of `L / F`. -/
private abbrev StageLimit : Type _ :=
  DirectLimit (fun E : FiniteStage F L ↦ MilnorK E.val) stageMap

variable (F L) in
/-- The map `K_*ᴹ(E) → D` of a finite stage `E`. -/
private noncomputable abbrev ofStage (E : FiniteStage F L) : MilnorK E.val →+* StageLimit F L :=
  DirectLimit.Ring.of (fun E : FiniteStage F L ↦ MilnorK E.val) stageMap E

/-- A unit of `L` lying in an intermediate field `E`, as a unit of `E`. -/
private def unitOfMem {E : IntermediateField F L} {u : Lˣ} (hu : (u : L) ∈ E) : Eˣ :=
  Units.mk0 ⟨u, hu⟩ fun h ↦ u.ne_zero (congrArg Subtype.val h)

@[simp]
private theorem coe_unitOfMem {E : IntermediateField F L} {u : Lˣ} (hu : (u : L) ∈ E) :
    (((unitOfMem hu : Eˣ) : E) : L) = u :=
  rfl

/-- The class in `D` of the symbol `{u} ∈ K_1ᴹ(E)` of a unit `u` of `L` lying in a finite
subextension `E`. -/
private noncomputable def stageClass (E : FiniteStage F L) {u : Lˣ} (hu : (u : L) ∈ E.val) :
    StageLimit F L :=
  ofStage F L E (ofUnit (unitOfMem hu))

private theorem stageClass_of_le {E E' : FiniteStage F L} (h : E ≤ E') {u : Lˣ}
    (hu : (u : L) ∈ E.val) : stageClass E hu = stageClass E' (Subtype.coe_le_coe.2 h hu) := by
  refine (DirectLimit.Ring.of_f h _).symm.trans (congrArg (ofStage F L E') ?_)
  rw [stageMap, map_ofUnit]
  exact congrArg ofUnit (Units.ext (Subtype.ext (by simp)))

/-- The class of `{u}` in `D` does not depend on the finite subextension containing `u`. -/
private theorem stageClass_eq {E E' : FiniteStage F L} {u : Lˣ} (hu : (u : L) ∈ E.val)
    (hu' : (u : L) ∈ E'.val) : stageClass E hu = stageClass E' hu' := by
  obtain ⟨E'', h, h'⟩ := exists_ge_ge E E'
  rw [stageClass_of_le h, stageClass_of_le h']

private theorem stageClass_mul (E : FiniteStage F L) {u v : Lˣ} (hu : (u : L) ∈ E.val)
    (hv : (v : L) ∈ E.val) :
    stageClass E (u := u * v) (mul_mem hu hv) = stageClass E hu + stageClass E hv := by
  rw [stageClass, stageClass, stageClass, ← map_add, ← ofUnit_mul]
  exact congrArg (ofStage F L E ∘ ofUnit) (Units.ext (Subtype.ext (by simp)))

private theorem stageClass_mul_stageClass (E : FiniteStage F L) {a b : Lˣ}
    (ha : (a : L) ∈ E.val) (hb : (b : L) ∈ E.val) (h : (a : L) + b = 1) :
    stageClass E ha * stageClass E hb = 0 := by
  rw [stageClass, stageClass, ← map_mul, ofUnit_mul_ofUnit_of_add_eq_one (Subtype.ext h),
    map_zero]

/-! ### Comparison with the Milnor K-ring of `L` -/

variable [Algebra.IsAlgebraic F L]

variable (F) in
/-- The finite subextension `F⟮x⟯` generated by an element `x` of the algebraic extension `L`. -/
private noncomputable def stageOf (x : L) : FiniteStage F L :=
  ⟨F⟮x⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩

private theorem mem_stageOf (x : L) : x ∈ (stageOf F x).val :=
  mem_adjoin_simple_self F x

variable (F L) in
/-- The additive map `Lˣ → D` sending `u` to the class of `{u}` at any finite stage. -/
private noncomputable def unitClass : Additive Lˣ →+ StageLimit F L :=
  AddMonoidHom.mk' (fun u ↦ stageClass (stageOf F (u.toMul : L)) (mem_stageOf _)) fun u v ↦ by
    obtain ⟨E, hu, hv⟩ := exists_ge_ge (stageOf F (u.toMul : L)) (stageOf F (v.toMul : L))
    have hu' := Subtype.coe_le_coe.2 hu (mem_stageOf (u.toMul : L))
    have hv' := Subtype.coe_le_coe.2 hv (mem_stageOf (v.toMul : L))
    exact (stageClass_eq _ (u := u.toMul * v.toMul) (mul_mem hu' hv')).trans
      ((stageClass_mul E hu' hv').trans
        (congrArg₂ (· + ·) (stageClass_eq hu' _) (stageClass_eq hv' _)))

private theorem unitClass_ofMul (E : FiniteStage F L) {u : Lˣ} (hu : (u : L) ∈ E.val) :
    unitClass F L (.ofMul u) = stageClass E hu :=
  stageClass_eq _ hu

variable (F L) in
/-- The ring homomorphism `K_*ᴹ(L) → D` sending `{u}` to its class at any finite stage. -/
private noncomputable def toStageLimit : MilnorK L →+* StageLimit F L :=
  lift (unitClass F L) fun a b h ↦ by
    obtain ⟨E, ha, hb⟩ := exists_ge_ge (stageOf F (a : L)) (stageOf F (b : L))
    have ha' := Subtype.coe_le_coe.2 ha (mem_stageOf (a : L))
    have hb' := Subtype.coe_le_coe.2 hb (mem_stageOf (b : L))
    rw [unitClass_ofMul E ha', unitClass_ofMul E hb']
    exact stageClass_mul_stageClass E ha' hb' h

/-- The homomorphism `K_*ᴹ(L) → D` sends the image of a class of `K_*ᴹ(E)` to its class in `D`. -/
private theorem toStageLimit_map (E : FiniteStage F L) (y : MilnorK E.val) :
    toStageLimit F L (map (algebraMap E.val L) y) = ofStage F L E y := by
  refine RingHom.congr_fun (ringHom_ext fun a ↦ ?_ :
    (toStageLimit F L).comp (map (algebraMap E.val L)) = ofStage F L E) y
  rw [RingHom.comp_apply, map_ofUnit, toStageLimit, lift_ofUnit,
    unitClass_ofMul E (u := Units.map (algebraMap E.val L : E.val →* L) a) (a : E.val).property]
  exact congrArg (ofStage F L E ∘ ofUnit)
    (Units.ext (Subtype.ext ((coe_unitOfMem _).trans (Units.coe_map _ a))))

/-- **Vanishing at a finite stage.** If a class `x ∈ K_*ᴹ(F)` vanishes in `K_*ᴹ(L)` for an
algebraic extension `L / F`, then it vanishes in `K_*ᴹ(E)` for some intermediate field `E` of
finite degree over `F`. -/
theorem exists_finiteDimensional_map_algebraMap_eq_zero {x : MilnorK F}
    (hx : map (algebraMap F L) x = 0) :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧ map (algebraMap F E) x = 0 := by
  let E₀ : FiniteStage F L := ⟨⊥, inferInstance⟩
  have h₀ : ofStage F L E₀ (map (algebraMap F E₀.val) x) = 0 := by
    rw [← toStageLimit_map, map_map, ← IsScalarTower.algebraMap_eq, hx, map_zero]
  obtain ⟨E, h, hE⟩ := (DirectLimit.exists_eq_zero _).1 h₀
  refine ⟨E.val, E.property, ?_⟩
  rwa [stageMap, map_map, AlgHom.comp_algebraMap] at hE

end TauCeti.MilnorK
