/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
import Mathlib.NumberTheory.MulChar.Duality
import TauCeti.NumberTheory.MulChar.Lemmas

/-!
# Cyclic families of primitive Dirichlet characters

The cyclic family of a primitive character `ψ` consists of its powers in the group of primitive
characters, which are the primitive sources of the powers of `ψ.character`. A power can have
smaller conductor than the generator, but `ψ` has the order of `ψ.character`
(`TauCeti.PrimitiveDirichletCharacter.orderOf_character`), so the family is indexed without
repetition by exponents modulo the order of `ψ`.

The family is the one in Levent Alpöge's formalization of the Riemann hypothesis for
Dirichlet L-functions (`Formalism.HC.Level.cyc` and `Formalism.HC.Level.ofSub`, in
`ExplicitFormulaErrorOfHostConditions.lean` in the [published source][alpoege-rh]).

[alpoege-rh]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open DirichletCharacter

namespace TauCeti.PrimitiveDirichletCharacter

/-- Every primitive character has finite order, the order of its character. -/
theorem isOfFinOrder (ψ : PrimitiveDirichletCharacter) : IsOfFinOrder ψ := by
  rw [← orderOf_pos_iff, ← orderOf_character]
  exact orderOf_pos ψ.character

/-- The order of a primitive character is nonzero, so exponents modulo it form a finite ring. -/
instance instNeZeroOrderOf (ψ : PrimitiveDirichletCharacter) : NeZero (orderOf ψ) :=
  ⟨ψ.isOfFinOrder.orderOf_pos.ne'⟩

open scoped Classical in
/-- The cyclic family of `ψ`: the powers `ψ ^ l` with `l` below the order of `ψ`. They are the
primitive sources of the powers of `ψ.character` (`TauCeti.PrimitiveDirichletCharacter.of_pow`). -/
noncomputable def cyclicFamily (ψ : PrimitiveDirichletCharacter) :
    Finset PrimitiveDirichletCharacter :=
  (Finset.range (orderOf ψ)).image (ψ ^ ·)

open scoped Classical in
/-- The cyclic family as the image of the standard range of exponents. -/
theorem cyclicFamily_def (ψ : PrimitiveDirichletCharacter) :
    ψ.cyclicFamily = (Finset.range (orderOf ψ)).image (ψ ^ ·) :=
  (rfl)

variable {ψ κ : PrimitiveDirichletCharacter}

/-- Membership in the cyclic family, with the exponent chosen in its standard range. -/
theorem mem_cyclicFamily_iff : κ ∈ ψ.cyclicFamily ↔ ∃ l < orderOf ψ, ψ ^ l = κ := by
  simp only [cyclicFamily_def, Finset.mem_image, Finset.mem_range]

/-- Every integer power of `ψ` belongs to its cyclic family: its exponent can be reduced modulo
the order of `ψ`. -/
@[simp]
theorem zpow_mem_cyclicFamily (ψ : PrimitiveDirichletCharacter) (l : ℤ) :
    ψ ^ l ∈ ψ.cyclicFamily := by
  classical
  obtain ⟨n, hn, hn'⟩ := Finset.mem_image.mp
    (ψ.isOfFinOrder.mem_zpowers_iff_mem_range_orderOf.mp (Subgroup.zpow_mem_zpowers ψ l))
  exact mem_cyclicFamily_iff.mpr ⟨n, Finset.mem_range.mp hn, hn'⟩

/-- Membership in the cyclic family is equivalent to being an integer power of the generator. -/
theorem mem_cyclicFamily_iff_exists_zpow : κ ∈ ψ.cyclicFamily ↔ ∃ l : ℤ, ψ ^ l = κ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨l, -, rfl⟩ := mem_cyclicFamily_iff.mp h
    exact ⟨l, zpow_natCast ψ l⟩
  · rintro ⟨l, rfl⟩
    exact zpow_mem_cyclicFamily ψ l

/-- For a surjection `f` from `(ZMod N)ˣ`, the bundle of the pullback of `χ` along `f` lies in the
cyclic family of the bundle of the pullback of `ψ` exactly when `χ` is a power of `ψ`. -/
theorem of_ofUnitHom_comp_mem_cyclicFamily_iff {N : ℕ} [NeZero N] {G : Type*} [MulOneClass G]
    (f : (ZMod N)ˣ →* G) (hf : Function.Surjective f) (ψ χ : G →* ℂˣ) :
    of (MulChar.ofUnitHom (χ.comp f)) ∈ (of (MulChar.ofUnitHom (ψ.comp f))).cyclicFamily ↔
      χ ∈ Subgroup.zpowers ψ := by
  have hpow (l : ℤ) : MulChar.ofUnitHom (ψ.comp f) ^ l = MulChar.ofUnitHom ((ψ ^ l).comp f) := by
    have hcomp : (ψ ^ l).comp f = ψ.comp f ^ l := MonoidHom.ext fun x ↦ by simp
    rw [hcomp, MulChar.ofUnitHom_zpow]
  rw [mem_cyclicFamily_iff_exists_zpow, Subgroup.mem_zpowers_iff]
  simp_rw [← of_zpow, of_injective.eq_iff, hpow, (MulChar.ofUnitHom_comp_injective hf).eq_iff]

/-- Every natural power of `ψ` belongs to its cyclic family. -/
@[simp]
theorem pow_mem_cyclicFamily (ψ : PrimitiveDirichletCharacter) (l : ℕ) :
    ψ ^ l ∈ ψ.cyclicFamily := by
  simpa only [zpow_natCast] using zpow_mem_cyclicFamily ψ (l : ℤ)

/-- The trivial character belongs to every cyclic family. -/
@[simp]
theorem one_mem_cyclicFamily (ψ : PrimitiveDirichletCharacter) : 1 ∈ ψ.cyclicFamily := by
  simpa using pow_mem_cyclicFamily ψ 0

/-- The generator belongs to its own cyclic family. -/
@[simp]
theorem mem_cyclicFamily_self (ψ : PrimitiveDirichletCharacter) : ψ ∈ ψ.cyclicFamily := by
  simpa using pow_mem_cyclicFamily ψ 1

/-- The cyclic family of the trivial character has just one member. -/
@[simp]
theorem cyclicFamily_one : (1 : PrimitiveDirichletCharacter).cyclicFamily = {1} := by
  classical
  ext κ
  simp [mem_cyclicFamily_iff_exists_zpow, eq_comm]

/-- Inversion preserves membership in a cyclic family. -/
@[simp]
theorem inv_mem_cyclicFamily : κ⁻¹ ∈ ψ.cyclicFamily ↔ κ ∈ ψ.cyclicFamily := by
  have h {η : PrimitiveDirichletCharacter} (hη : η ∈ ψ.cyclicFamily) :
      η⁻¹ ∈ ψ.cyclicFamily := by
    obtain ⟨l, rfl⟩ := mem_cyclicFamily_iff_exists_zpow.mp hη
    simpa only [zpow_neg] using zpow_mem_cyclicFamily ψ (-l)
  exact ⟨fun hκ ↦ by simpa only [inv_inv] using h hκ, h⟩

/-- The conductor of every member divides the conductor of the generator. -/
theorem level_dvd_of_mem_cyclicFamily (h : κ ∈ ψ.cyclicFamily) :
    (κ.level : ℕ) ∣ (ψ.level : ℕ) := by
  obtain ⟨l, -, rfl⟩ := mem_cyclicFamily_iff.mp h
  simpa only [of_pow, of_character] using level_of_dvd (ψ.character ^ l)

/-- Exponents modulo the order of `ψ` index its cyclic family without repetition. -/
noncomputable def cyclicFamilyEquiv (ψ : PrimitiveDirichletCharacter) :
    ZMod (orderOf ψ) ≃ ↥ψ.cyclicFamily :=
  Equiv.ofBijective (fun l ↦ ⟨ψ ^ l.val, pow_mem_cyclicFamily ψ l.val⟩)
    ⟨fun l m hlm ↦ ZMod.val_injective _
      (pow_injOn_Iio_orderOf l.val_lt m.val_lt (congrArg Subtype.val hlm)), by
      rintro ⟨κ, hκ⟩
      obtain ⟨l, hl, rfl⟩ := mem_cyclicFamily_iff.mp hκ
      exact ⟨l, Subtype.ext (by simp only [ZMod.val_natCast_of_lt hl])⟩⟩

/-- The member indexed by an exponent is the corresponding power of the generator. -/
@[simp]
theorem coe_cyclicFamilyEquiv_apply (ψ : PrimitiveDirichletCharacter) (l : ZMod (orderOf ψ)) :
    (ψ.cyclicFamilyEquiv l : PrimitiveDirichletCharacter) = ψ ^ l.val :=
  (rfl)

/-- An integer exponent indexes the corresponding power of the generator, without taking a
representative explicitly. -/
@[simp]
theorem cyclicFamilyEquiv_intCast (ψ : PrimitiveDirichletCharacter) (l : ℤ) :
    ψ.cyclicFamilyEquiv (l : ZMod (orderOf ψ)) = ⟨ψ ^ l, zpow_mem_cyclicFamily ψ l⟩ :=
  Subtype.ext (by
    rw [coe_cyclicFamilyEquiv_apply, ← zpow_natCast, ZMod.val_intCast, zpow_mod_orderOf])

/-- The cyclic family has as many members as the order of its generator. -/
@[simp]
theorem card_cyclicFamily (ψ : PrimitiveDirichletCharacter) : ψ.cyclicFamily.card = orderOf ψ := by
  rw [← Fintype.card_coe, ← Fintype.card_congr ψ.cyclicFamilyEquiv, ZMod.card]

end TauCeti.PrimitiveDirichletCharacter
