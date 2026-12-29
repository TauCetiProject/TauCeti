/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule.Completion
public import TauCeti.NumberTheory.Padics.Completion
public import TauCeti.NumberTheory.Padics.Characters
public import TauCeti.RingTheory.Finiteness.Cardinality
public import TauCeti.RingTheory.Ideal.Span.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.Algebra.GroupAction.Equiv
import TauCeti.NumberTheory.Padics.Module
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# The p-adic character double dual

For a finitely generated abelian group, the double dual with values in `ℚ_p/ℤ_p` in
Rubin, *Euler Systems* (1999 draft), I, Definition 6.2, agrees with the inverse limit
in I, Example 2.1. Finite generation gives a uniform bound on the orders of the values
of each character, so the inner dual is the primary component of the character module.
On the outer dual the values automatically lie in the primary component of the rational
circle. We identify that component using `TauCeti.ratCirclePrimaryEquivPadicQuotient`.
-/

public noncomputable section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A]

local notation "D" => ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])
local notation "𝔭" => Ideal.span {(p : ℤ)}

variable [Module.Finite ℤ A]

-- Use the action by precomposition consistently with the general adic comparison.
attribute [local instance high] CharacterModule.instModule Submodule.module

/-- Rubin's double dual completion of a finitely generated abelian group, identified
with its `p`-adic completion. Both duals use all additive homomorphisms. -/
def padicCompletionEquivBidual :
    PadicCompletion p A ≃+ ((A →+ D) →+ D) := by
  exact ((Ideal.FG.adicCompletionEquivCharacterBidual (I := 𝔭)
    (Submodule.fg_span_singleton _) A).toAddEquiv.trans
      (padicCharacterEquivOfIsAddPGroup p _
        (isAddPGroup_primaryComponent_span_natCast p ℤ (CharacterModule A))).symm).trans
        (padicCharacterEquiv p A).symm.addMonoidHomCongrLeft

/-- Transporting a bidual value to the rational circle gives the general adic bidual
evaluated at the corresponding primary character. -/
theorem coe_ratCirclePrimaryEquivPadicQuotient_symm_padicCompletionEquivBidual_apply
    (x : PadicCompletion p A) (f : A →+ D) :
    ((ratCirclePrimaryEquivPadicQuotient p).symm (padicCompletionEquivBidual p A x f)).val =
      Ideal.FG.adicCompletionEquivCharacterBidual (I := 𝔭) (Submodule.fg_span_singleton _)
        A x (padicCharacterEquiv p A f) := by
  simp [padicCompletionEquivBidual, AddEquiv.addMonoidHomCongrLeft_apply]

/-- The completion map corresponds to evaluation on all characters. -/
@[simp] theorem padicCompletionEquivBidual_of (x : A) (f : A →+ D) :
    padicCompletionEquivBidual p A (AdicCompletion.of 𝔭 A x) f = f x := by
  let h : (𝔭).FG := Submodule.fg_span_singleton _
  apply (ratCirclePrimaryEquivPadicQuotient p).symm.injective
  apply Subtype.ext
  rw [coe_ratCirclePrimaryEquivPadicQuotient_symm_padicCompletionEquivBidual_apply p A,
    h.adicCompletionEquivCharacterBidual_of A x, padicCharacterEquiv_apply]

/-- A character killed by `p ^ n` reads just the `n`th residue of the completed element. -/
theorem padicCompletionEquivBidual_apply_of_eval_eq (x : PadicCompletion p A) (f : A →+ D)
    {n : ℕ} (hf : p ^ n • f = 0) {a : A}
    (ha : AdicCompletion.eval 𝔭 A n x = Submodule.Quotient.mk a) :
    padicCompletionEquivBidual p A x f = f a := by
  let h : (𝔭).FG := Submodule.fg_span_singleton _
  have hkill : p ^ n • padicCharacterEquiv p A f = 0 := by
    rw [← map_nsmul, hf, map_zero]
  have hχ : (padicCharacterEquiv p A f).val ∈
      Submodule.torsionBySet ℤ (CharacterModule A) ↑(𝔭 ^ n) := by
    simp only [Ideal.span_singleton_pow, Submodule.torsionBySet_ideal_span_singleton_eq,
      Submodule.mem_torsionBy_iff, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ]
    exact congrArg Subtype.val hkill
  apply (ratCirclePrimaryEquivPadicQuotient p).symm.injective
  apply Subtype.ext
  rw [coe_ratCirclePrimaryEquivPadicQuotient_symm_padicCompletionEquivBidual_apply p A,
    h.adicCompletionEquivCharacterBidual_apply_of_eval_eq A x _ hχ ha,
    padicCharacterEquiv_apply]

open scoped PadicCompletion in
/-- The bidual comparison respects multiplication by p-adic integers. -/
@[simp] theorem padicCompletionEquivBidual_smul (a : ℤ_[p]) (x : PadicCompletion p A)
    (f : A →+ D) :
    padicCompletionEquivBidual p A (a • x) f = a • padicCompletionEquivBidual p A x f := by
  have : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) (PadicCompletion p A) := by
    rw [PadicInt.maximalIdeal_eq_span_p, ← IsHausdorff.span_natCast_iff (R := ℤ)]
    infer_instance
  let e := (padicCompletionEquivBidual p A).symm
  exact DFunLike.congr_fun (e.symm_map_smul_of_map_smul
    (PadicInt.map_smul_of_isHausdorff e) a x) f

variable {A} {B : Type*} [AddCommGroup B] [Module.Finite ℤ B]

/-- Mapping a completed element corresponds to precomposing the character. -/
@[simp] theorem padicCompletionEquivBidual_map (g : A →+ B) (x : PadicCompletion p A)
    (f : B →+ D) :
    padicCompletionEquivBidual p B (AdicCompletion.map 𝔭 g.toIntLinearMap x) f =
      padicCompletionEquivBidual p A x (f.comp g) := by
  let h : (𝔭).FG := Submodule.fg_span_singleton _
  apply (ratCirclePrimaryEquivPadicQuotient p).symm.injective
  apply Subtype.ext
  rw [coe_ratCirclePrimaryEquivPadicQuotient_symm_padicCompletionEquivBidual_apply p B,
    coe_ratCirclePrimaryEquivPadicQuotient_symm_padicCompletionEquivBidual_apply p A,
    h.adicCompletionEquivCharacterBidual_map,
    padicCharacterEquiv_comp]

end TauCeti
