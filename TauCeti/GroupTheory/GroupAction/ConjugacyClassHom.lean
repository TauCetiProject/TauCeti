/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Conjugacy classes of homomorphisms from `ℤ` and into commutative groups

`MonoidHom.ConjugacyClass G K` is the set `Rep(G, K)` of homomorphisms `G → K` modulo simultaneous
conjugation in `K`. This file records two of its basic computations.

* For a commutative target every conjugation is trivial, so the quotient map from `G →* K` is a
  bijection (`MonoidHom.ConjugacyClass.conjugacyClass_bijective`,
  `MonoidHom.ConjugacyClass.equivOfIsMulCommutative`).
* A homomorphism from `ℤ` is determined by the image of `1`, and conjugating it conjugates that
  image, so `Rep(ℤ, H)` is the set of conjugacy classes of `H`
  (`MonoidHom.ConjugacyClass.intEquivConjClasses`).

For the trivial target there is a single class, and for `H = S₃` there are three classes of
homomorphisms from `ℤ`, while there are six homomorphisms: the quotient is needed to count
representations up to conjugacy.

## Main definitions

* `MonoidHom.ConjugacyClass.equivOfIsMulCommutative`: for commutative `K`, `Rep(G, K) ≃ (G →* K)`.
* `MonoidHom.ConjugacyClass.intEquivConjClasses`: `Rep(ℤ, H) ≃ ConjClasses H`, `[ρ] ↦ [ρ 1]`.

## Main results

* `MonoidHom.ConjugacyClass.natCard_int_perm_fin_three`: `Rep(ℤ, S₃)` has three elements.
* `MonoidHom.ConjugacyClass.natCard_int_hom_perm_fin_three`: `Hom(ℤ, S₃)` has six elements.
-/

public section

namespace MonoidHom

namespace ConjugacyClass

section Commutative

variable {G K : Type*} [Monoid G] [Group K] [IsMulCommutative K]

/-- For a commutative target, two homomorphisms have the same class only if they are equal. -/
theorem conjugacyClass_injective :
    Function.Injective (conjugacyClass : (G →* K) → ConjugacyClass G K) := by
  intro ρ σ h
  obtain ⟨k, hk⟩ := conjugacyClass_eq_iff.mp h
  rw [hk]
  ext x
  simp [mul_comm' k]

/-- For a commutative target, the quotient map to classes of homomorphisms is a bijection. -/
theorem conjugacyClass_bijective :
    Function.Bijective (conjugacyClass : (G →* K) → ConjugacyClass G K) :=
  ⟨conjugacyClass_injective, fun c ↦ ⟨_, out_conjugacyClass c⟩⟩

/-- For a commutative target, classes of homomorphisms are homomorphisms. -/
noncomputable def equivOfIsMulCommutative : ConjugacyClass G K ≃ (G →* K) :=
  (Equiv.ofBijective _ conjugacyClass_bijective).symm

/-- The class of a homomorphism corresponds to the homomorphism itself. -/
@[simp]
theorem equivOfIsMulCommutative_conjugacyClass (ρ : G →* K) :
    equivOfIsMulCommutative ρ.conjugacyClass = ρ :=
  (Equiv.ofBijective _ conjugacyClass_bijective).symm_apply_apply ρ

end Commutative

section Subsingleton

variable {G K : Type*} [Monoid G] [Group K] [Subsingleton K]

/-- There is exactly one class of homomorphisms into the trivial group. -/
instance instUniqueOfSubsingleton : Unique (ConjugacyClass G K) where
  default := (1 : G →* K).conjugacyClass
  uniq c := c.induction_on fun ρ ↦ by
    rw [show ρ = 1 from MonoidHom.ext fun _ ↦ Subsingleton.elim _ _]

end Subsingleton

section Int

variable {H : Type*} [Group H]

/-- A homomorphism from `ℤ` and its conjugates have conjugate values at `1`, and conversely. -/
theorem int_conjugacyClass_eq_iff {ρ σ : Multiplicative ℤ →* H} :
    ρ.conjugacyClass = σ.conjugacyClass ↔
      IsConj (ρ (Multiplicative.ofAdd 1)) (σ (Multiplicative.ofAdd 1)) := by
  rw [conjugacyClass_eq_iff, isConj_comm, isConj_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; simp⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  refine (zpowersHom H).symm.injective ?_
  simp [hk]

/-- **`Rep(ℤ, H)` is the set of conjugacy classes of `H`**, through `[ρ] ↦ [ρ 1]`. -/
def intEquivConjClasses : ConjugacyClass (Multiplicative ℤ) H ≃ ConjClasses H where
  toFun := Quotient.lift (fun ρ ↦ ConjClasses.mk (ρ (Multiplicative.ofAdd 1)))
    fun ρ σ h ↦ by
      have h' := Quotient.sound h
      rw [quotient_mk_eq_conjugacyClass, quotient_mk_eq_conjugacyClass] at h'
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (int_conjugacyClass_eq_iff.mp h')
  invFun := Quotient.lift (fun h ↦ (zpowersHom H h).conjugacyClass)
    fun a b h ↦ by
      rw [int_conjugacyClass_eq_iff]
      simpa using (show IsConj a b from h)
  left_inv c := c.induction_on fun ρ ↦ by
    rw [← quotient_mk_eq_conjugacyClass]
    change (zpowersHom H (ρ (Multiplicative.ofAdd 1))).conjugacyClass = Quotient.mk _ ρ
    rw [quotient_mk_eq_conjugacyClass, ← zpowersHom_symm_apply, Equiv.apply_symm_apply]
  right_inv c := Quotient.inductionOn c fun h ↦ by
    change Quotient.lift _ _ (zpowersHom H h).conjugacyClass = _
    rw [← quotient_mk_eq_conjugacyClass]
    change ConjClasses.mk (zpowersHom H h (Multiplicative.ofAdd 1)) = ConjClasses.mk h
    simp

/-- The class of `ρ` corresponds to the conjugacy class of `ρ 1`. -/
@[simp]
theorem intEquivConjClasses_conjugacyClass (ρ : Multiplicative ℤ →* H) :
    intEquivConjClasses ρ.conjugacyClass = ConjClasses.mk (ρ (Multiplicative.ofAdd 1)) := by
  rw [← quotient_mk_eq_conjugacyClass]
  rfl

/-- The class corresponding to the conjugacy class of `h` is that of `n ↦ h ^ n`. -/
@[simp]
theorem intEquivConjClasses_symm_mk (h : H) :
    intEquivConjClasses.symm (ConjClasses.mk h) = (zpowersHom H h).conjugacyClass :=
  (rfl)

end Int

section Checks

/-- `Rep(ℤ, S₃)` has three elements, the conjugacy classes of `S₃`. -/
theorem natCard_int_perm_fin_three :
    Nat.card (ConjugacyClass (Multiplicative ℤ) (Equiv.Perm (Fin 3))) = 3 := by
  rw [Nat.card_congr intEquivConjClasses, Nat.card_eq_fintype_card]
  decide

/-- `Hom(ℤ, S₃)` has six elements, so `Rep(ℤ, S₃)` is a proper quotient of it. -/
theorem natCard_int_hom_perm_fin_three :
    Nat.card (Multiplicative ℤ →* Equiv.Perm (Fin 3)) = 6 := by
  rw [← Nat.card_congr (zpowersHom (Equiv.Perm (Fin 3))), Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  rfl

end Checks

end ConjugacyClass

end MonoidHom
