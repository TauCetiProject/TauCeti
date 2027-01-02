/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import TauCeti.RingTheory.MilnorK.Grading

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.RestrictScalars
import TauCeti.FieldTheory.IntermediateField.FG

/-!
# Milnor K-theory of a field extension at a finitely generated stage

Let `L / F` be a field extension. A relation in `K_*ᴹ(L)` involves only finitely many units of `L`,
and these lie in a finitely generated subextension. So a class of `K_*ᴹ(F)` that vanishes in
`K_*ᴹ(L)` already vanishes in `K_*ᴹ(E)` for some finitely generated intermediate field `E`
(`TauCeti.MilnorK.exists_fg_map_algebraMap_eq_zero`). When `L / F` is algebraic, such an `E` has
finite degree over `F` (`TauCeti.MilnorK.exists_finiteDimensional_map_algebraMap_eq_zero`). In the
same way every class of `K_*ᴹ(L)` of a given degree comes from such an `E`.

The proof of the first statement compares `K_*ᴹ(L)` with the direct limit `D` of the rings `K_*ᴹ(E)`
over the finitely generated intermediate fields `E`, ordered by inclusion (Mathlib's `DirectLimit`).
A unit `u` of `L` lies in the finitely generated subextension `F⟮u⟯`, and the class in `D` of the
symbol `{u}` of `K_1ᴹ(E)` is the same for every finitely generated subextension `E` containing `u`.
These classes are additive in `u` and kill the Steinberg products, so they define a ring
homomorphism `K_*ᴹ(L) → D`. It sends the image of a class of `K_*ᴹ(E)` to the class of that element
in `D`, and a class of `D` vanishes exactly when it vanishes at some later stage.

## Main results

* `TauCeti.MilnorK.exists_fg_map_algebraMap_eq_zero`: if `x ∈ K_*ᴹ(F)` vanishes in `K_*ᴹ(L)`,
  then it vanishes in `K_*ᴹ(E)` for some finitely generated intermediate field `E` of `L / F`.
* `TauCeti.MilnorK.exists_finiteDimensional_map_algebraMap_eq_zero`: if `x ∈ K_*ᴹ(F)` vanishes in
  `K_*ᴹ(L)` for an algebraic extension `L / F`, then it vanishes in `K_*ᴹ(E)` for some
  intermediate field `E` of finite degree over `F`.
* `TauCeti.MilnorK.exists_fg_map_algebraMap_eq` and
  `TauCeti.MilnorK.exists_finiteDimensional_map_algebraMap_eq`: every class of `K_nᴹ(L)` comes from
  `K_nᴹ(E)` for some finitely generated intermediate field `E`, of finite degree over `F` when
  `L / F` is algebraic.
* `TauCeti.MilnorK.exists_fg_nsmul_eq_degreeMap_algebraMap` and
  `TauCeti.MilnorK.exists_finiteDimensional_nsmul_eq_degreeMap_algebraMap`: a class of `K_nᴹ(F)`
  that becomes divisible by `m` in `K_nᴹ(L)` is divisible by `m` in `K_nᴹ(E)` for some finitely
  generated intermediate field `E`, of finite degree over `F` when `L / F` is algebraic.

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

/-! ### The direct limit over the finitely generated subextensions -/

variable (F L) in
/-- The finitely generated intermediate fields of `L / F`, ordered by inclusion. -/
private abbrev FGStage : Type _ := {E : IntermediateField F L // E.FG}

/-- The map `K_*ᴹ(E) → K_*ᴹ(E')` induced by an inclusion `E ≤ E'` of finitely generated
subextensions. -/
private def stageMap (E E' : FGStage F L) (h : E ≤ E') :
    MilnorK E.val →+* MilnorK E'.val :=
  map (inclusion (Subtype.coe_le_coe.2 h) : E.val →+* E'.val)

private instance : DirectedSystem (fun E : FGStage F L ↦ MilnorK E.val) (stageMap · · ·) where
  map_self E x := by simp [stageMap]
  map_map _ _ _ hij hjk x := by
    simp only [stageMap, map_map]
    exact congrArg (map · x) (RingHom.ext fun y ↦
      inclusion_inclusion (Subtype.coe_le_coe.2 hij) (Subtype.coe_le_coe.2 hjk) y)

variable (F L) in
/-- The direct limit `D` of the Milnor K-rings of the finitely generated subextensions of
`L / F`. -/
private abbrev StageLimit : Type _ :=
  DirectLimit (fun E : FGStage F L ↦ MilnorK E.val) stageMap

variable (F L) in
/-- The map `K_*ᴹ(E) → D` of a finitely generated stage `E`. -/
private noncomputable abbrev ofStage (E : FGStage F L) : MilnorK E.val →+* StageLimit F L :=
  DirectLimit.Ring.of (fun E : FGStage F L ↦ MilnorK E.val) stageMap E

/-- A unit of `L` lying in an intermediate field `E`, as a unit of `E`. -/
private def unitOfMem {E : IntermediateField F L} {u : Lˣ} (hu : (u : L) ∈ E) : Eˣ :=
  Units.mk0 ⟨u, hu⟩ fun h ↦ u.ne_zero (congrArg Subtype.val h)

@[simp]
private theorem coe_unitOfMem {E : IntermediateField F L} {u : Lˣ} (hu : (u : L) ∈ E) :
    (((unitOfMem hu : Eˣ) : E) : L) = u :=
  rfl

/-- The class in `D` of the symbol `{u} ∈ K_1ᴹ(E)` of a unit `u` of `L` lying in a finitely
generated subextension `E`. -/
private noncomputable def stageClass (E : FGStage F L) {u : Lˣ} (hu : (u : L) ∈ E.val) :
    StageLimit F L :=
  ofStage F L E (ofUnit (unitOfMem hu))

private theorem stageClass_of_le {E E' : FGStage F L} (h : E ≤ E') {u : Lˣ}
    (hu : (u : L) ∈ E.val) : stageClass E hu = stageClass E' (Subtype.coe_le_coe.2 h hu) := by
  refine (DirectLimit.Ring.of_f h _).symm.trans (congrArg (ofStage F L E') ?_)
  rw [stageMap, map_ofUnit]
  exact congrArg ofUnit (Units.ext (Subtype.ext (by simp)))

/-- The class of `{u}` in `D` does not depend on the finitely generated subextension containing
`u`. -/
private theorem stageClass_eq {E E' : FGStage F L} {u : Lˣ} (hu : (u : L) ∈ E.val)
    (hu' : (u : L) ∈ E'.val) : stageClass E hu = stageClass E' hu' := by
  obtain ⟨E'', h, h'⟩ := exists_ge_ge E E'
  rw [stageClass_of_le h, stageClass_of_le h']

private theorem stageClass_mul (E : FGStage F L) {u v : Lˣ} (hu : (u : L) ∈ E.val)
    (hv : (v : L) ∈ E.val) :
    stageClass E (u := u * v) (mul_mem hu hv) = stageClass E hu + stageClass E hv := by
  rw [stageClass, stageClass, stageClass, ← map_add, ← ofUnit_mul]
  exact congrArg (ofStage F L E ∘ ofUnit) (Units.ext (Subtype.ext (by simp)))

private theorem stageClass_mul_stageClass (E : FGStage F L) {a b : Lˣ}
    (ha : (a : L) ∈ E.val) (hb : (b : L) ∈ E.val) (h : (a : L) + b = 1) :
    stageClass E ha * stageClass E hb = 0 := by
  rw [stageClass, stageClass, ← map_mul, ofUnit_mul_ofUnit_of_add_eq_one (Subtype.ext h),
    map_zero]

/-! ### Comparison with the Milnor K-ring of `L` -/

variable (F) in
/-- The finitely generated subextension `F⟮x⟯` generated by an element `x` of `L`. -/
private noncomputable def stageOf (x : L) : FGStage F L :=
  ⟨F⟮x⟯, fg_adjoin_of_finite (Set.finite_singleton x)⟩

private theorem mem_stageOf (x : L) : x ∈ (stageOf F x).val :=
  mem_adjoin_simple_self F x

variable (F L) in
/-- The additive map `Lˣ → D` sending `u` to the class of `{u}` at any stage containing `u`. -/
private noncomputable def unitClass : Additive Lˣ →+ StageLimit F L :=
  AddMonoidHom.mk' (fun u ↦ stageClass (stageOf F (u.toMul : L)) (mem_stageOf _)) fun u v ↦ by
    obtain ⟨E, hu, hv⟩ := exists_ge_ge (stageOf F (u.toMul : L)) (stageOf F (v.toMul : L))
    have hu' := Subtype.coe_le_coe.2 hu (mem_stageOf (u.toMul : L))
    have hv' := Subtype.coe_le_coe.2 hv (mem_stageOf (v.toMul : L))
    exact (stageClass_eq _ (u := u.toMul * v.toMul) (mul_mem hu' hv')).trans
      ((stageClass_mul E hu' hv').trans
        (congrArg₂ (· + ·) (stageClass_eq hu' _) (stageClass_eq hv' _)))

private theorem unitClass_ofMul (E : FGStage F L) {u : Lˣ} (hu : (u : L) ∈ E.val) :
    unitClass F L (.ofMul u) = stageClass E hu :=
  stageClass_eq _ hu

variable (F L) in
/-- The ring homomorphism `K_*ᴹ(L) → D` sending `{u}` to its class at any stage containing
`u`. -/
private noncomputable def toStageLimit : MilnorK L →+* StageLimit F L :=
  lift (unitClass F L) fun a b h ↦ by
    obtain ⟨E, ha, hb⟩ := exists_ge_ge (stageOf F (a : L)) (stageOf F (b : L))
    have ha' := Subtype.coe_le_coe.2 ha (mem_stageOf (a : L))
    have hb' := Subtype.coe_le_coe.2 hb (mem_stageOf (b : L))
    rw [unitClass_ofMul E ha', unitClass_ofMul E hb']
    exact stageClass_mul_stageClass E ha' hb' h

/-- The homomorphism `K_*ᴹ(L) → D` sends the image of a class of `K_*ᴹ(E)` to its class in `D`. -/
private theorem toStageLimit_map (E : FGStage F L) (y : MilnorK E.val) :
    toStageLimit F L (map (algebraMap E.val L) y) = ofStage F L E y := by
  refine RingHom.congr_fun (ringHom_ext fun a ↦ ?_ :
    (toStageLimit F L).comp (map (algebraMap E.val L)) = ofStage F L E) y
  rw [RingHom.comp_apply, map_ofUnit, toStageLimit, lift_ofUnit,
    unitClass_ofMul E (u := Units.map (algebraMap E.val L : E.val →* L) a) (a : E.val).property]
  exact congrArg (ofStage F L E ∘ ofUnit)
    (Units.ext (Subtype.ext ((coe_unitOfMem _).trans (Units.coe_map _ a))))

/-- **Vanishing at a finitely generated stage.** If a class `x ∈ K_*ᴹ(F)` vanishes in `K_*ᴹ(L)`
for a field extension `L / F`, then it vanishes in `K_*ᴹ(E)` for some finitely generated
intermediate field `E` of `L / F`. -/
theorem exists_fg_map_algebraMap_eq_zero {x : MilnorK F} (hx : map (algebraMap F L) x = 0) :
    ∃ E : IntermediateField F L, E.FG ∧ map (algebraMap F E) x = 0 := by
  let E₀ : FGStage F L := ⟨⊥, fg_bot⟩
  have h₀ : ofStage F L E₀ (map (algebraMap F E₀.val) x) = 0 := by
    rw [← toStageLimit_map, map_map, ← IsScalarTower.algebraMap_eq, hx, map_zero]
  obtain ⟨E, h, hE⟩ := (DirectLimit.exists_eq_zero _).1 h₀
  refine ⟨E.val, E.property, ?_⟩
  rwa [stageMap, map_map, AlgHom.comp_algebraMap] at hE

/-- **Vanishing at a finite stage.** If a class `x ∈ K_*ᴹ(F)` vanishes in `K_*ᴹ(L)` for an
algebraic extension `L / F`, then it vanishes in `K_*ᴹ(E)` for some intermediate field `E` of
finite degree over `F`. -/
theorem exists_finiteDimensional_map_algebraMap_eq_zero [Algebra.IsAlgebraic F L] {x : MilnorK F}
    (hx : map (algebraMap F L) x = 0) :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧ map (algebraMap F E) x = 0 := by
  obtain ⟨E, ⟨t, rfl⟩, hE⟩ := exists_fg_map_algebraMap_eq_zero hx
  exact ⟨_, finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y, hE⟩

/-! ### Classes that come from a finitely generated subextension -/

variable (F) in
/-- Every class of `K_nᴹ(L)` comes from `K_nᴹ(E)` for a finitely generated subextension `E` of
`L / F`. -/
theorem exists_fg_map_algebraMap_eq {n : ℕ} {x : MilnorK L} (hx : x ∈ degree L n) :
    ∃ E : IntermediateField F L, E.FG ∧ ∃ y ∈ degree E n, map (algebraMap E L) y = x := by
  rw [degree_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, rfl, rfl⟩ := h
    let E := adjoin F (Units.val '' {u | u ∈ l})
    let u (v : {v // v ∈ l}) : Eˣ :=
      unitOfMem (E := E) (subset_adjoin F _ ⟨v.val, v.property, rfl⟩)
    refine ⟨E, fg_adjoin_of_finite (l.finite_toSet.image _), symbol (l.attach.map u),
      by simpa using symbol_mem_degree (l.attach.map u), ?_⟩
    rw [map_symbol, List.map_map]
    conv_rhs => rw [← l.attach_map_subtype_val]
    exact congrArg symbol (List.map_congr_left fun v _ ↦ Units.ext (by simp [u]))
  | zero => exact ⟨⊥, fg_bot, 0, zero_mem _, map_zero _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨E, hE, a, ha, rfl⟩ := hx
    obtain ⟨E', hE', b, hb, rfl⟩ := hy
    refine ⟨E ⊔ E', fg_sup hE hE', _, add_mem
      (map_mem_degree (inclusion (le_sup_left : E ≤ E ⊔ E')).toRingHom ha)
      (map_mem_degree (inclusion (le_sup_right : E' ≤ E ⊔ E')).toRingHom hb), ?_⟩
    rw [map_add, map_map, map_map]
    -- The inclusions of `E` and `E'` in `L` factor definitionally through `E ⊔ E'`.
    rfl
  | smul m _ _ hx =>
    obtain ⟨E, hE, a, ha, rfl⟩ := hx
    exact ⟨E, hE, m • a, Submodule.smul_mem _ m ha, map_zsmul _ m a⟩

variable (F) in
/-- If `L / F` is algebraic, every class of `K_nᴹ(L)` comes from `K_nᴹ(E)` for a finite
subextension `E` of `L / F`. -/
theorem exists_finiteDimensional_map_algebraMap_eq [Algebra.IsAlgebraic F L] {n : ℕ}
    {x : MilnorK L} (hx : x ∈ degree L n) :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧
      ∃ y ∈ degree E n, map (algebraMap E L) y = x := by
  obtain ⟨_, ⟨t, rfl⟩, hy⟩ := exists_fg_map_algebraMap_eq F hx
  exact ⟨_, finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y, hy⟩

/-- **Divisibility at a finitely generated stage.** If the image of `x ∈ K_nᴹ(F)` in `K_nᴹ(L)` is
divisible by `m`, then the image of `x` in `K_nᴹ(E)` is divisible by `m` for some finitely generated
subextension `E` of `L / F`. -/
theorem exists_fg_nsmul_eq_degreeMap_algebraMap {m n : ℕ} {x : degree F n} {y : degree L n}
    (h : m • y = degreeMap (algebraMap F L) n x) :
    ∃ E : IntermediateField F L, E.FG ∧
      ∃ z : degree E n, m • z = degreeMap (algebraMap F E) n x := by
  obtain ⟨E₁, hE₁, z, hz, hzy⟩ := exists_fg_map_algebraMap_eq F y.property
  obtain rfl : degreeMap (algebraMap E₁ L) n ⟨z, hz⟩ = y := Subtype.ext (by simpa using hzy)
  let d : degree E₁ n := m • ⟨z, hz⟩ - degreeMap (algebraMap F E₁) n x
  have hd : degreeMap (algebraMap E₁ L) n d = 0 := by
    rw [map_sub, map_nsmul, h, degreeMap_algebraMap_degreeMap_algebraMap, sub_self]
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := exists_fg_map_algebraMap_eq_zero
    (by simpa using congrArg Subtype.val hd)
  let E₂ := adjoin E₁ (t : Set L)
  -- `E₂.restrictScalars F` has the same carrier, field structure and `F`-algebra structure as `E₂`,
  -- so the goal for it is by definition the statement over `E₂`
  refine ⟨E₂.restrictScalars F, hE₁.restrictScalars_adjoin t.finite_toSet,
    degreeMap (algebraMap E₁ E₂) n ⟨z, hz⟩, ?_⟩
  have h₂ : degreeMap (algebraMap E₁ E₂) n d = 0 := Subtype.ext (by simpa using ht)
  rw [map_sub, map_nsmul, degreeMap_algebraMap_degreeMap_algebraMap, sub_eq_zero] at h₂
  exact h₂

/-- **Divisibility at a finite stage.** If `L / F` is algebraic and the image of `x ∈ K_nᴹ(F)` in
`K_nᴹ(L)` is divisible by `m`, then the image of `x` in `K_nᴹ(E)` is divisible by `m` for some
finite subextension `E` of `L / F`. -/
theorem exists_finiteDimensional_nsmul_eq_degreeMap_algebraMap [Algebra.IsAlgebraic F L]
    {m n : ℕ} {x : degree F n} {y : degree L n} (h : m • y = degreeMap (algebraMap F L) n x) :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧
      ∃ z : degree E n, m • z = degreeMap (algebraMap F E) n x := by
  obtain ⟨_, ⟨t, rfl⟩, hz⟩ := exists_fg_nsmul_eq_degreeMap_algebraMap h
  exact ⟨_, finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y, hz⟩

end TauCeti.MilnorK
