/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule.Completion
public import TauCeti.NumberTheory.Padics.Completion
public import TauCeti.NumberTheory.Padics.Characters
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.RingTheory.Finiteness.Cardinality
import TauCeti.RingTheory.Ideal.Span.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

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

omit [Fact p.Prime] [Module.Finite ℤ A] in
private theorem characterPrimary_isAddPGroup :
    IsAddPGroup p ((𝔭).primaryComponent (CharacterModule A)) := by
  intro χ
  obtain ⟨n, hn⟩ := (mem_primaryComponent_iff_exists_pow_nsmul (R := ℤ) p _).mp χ.property
  exact ⟨n, Subtype.ext hn⟩

/-- Rubin's double dual completion of a finitely generated abelian group, identified
with its `p`-adic completion. Both duals use all additive homomorphisms. -/
def padicCompletionEquivBidual :
    PadicCompletion p A ≃+ ((A →+ D) →+ D) := by
  exact ((Ideal.FG.adicCompletionEquivCharacterBidual (I := 𝔭)
    (Submodule.fg_span_singleton _) A).toAddEquiv.trans
      (padicCharacterEquivOfIsAddPGroup p _ (characterPrimary_isAddPGroup p A)).symm).trans
        (padicCharacterEquiv p A).symm.addMonoidHomCongrLeft

private theorem coe_symm_padicCompletionEquivBidual
    (h : (𝔭).FG)
    (x : PadicCompletion p A) (f : A →+ D) :
    ((ratCirclePrimaryEquivPadicQuotient p).symm (padicCompletionEquivBidual p A x f)).val =
      h.adicCompletionEquivCharacterBidual A x (padicCharacterEquiv p A f) := by
  simp [padicCompletionEquivBidual, AddEquiv.addMonoidHomCongrLeft_apply]

/-- The completion map corresponds to evaluation on all characters. -/
@[simp] theorem padicCompletionEquivBidual_of (x : A) (f : A →+ D) :
    padicCompletionEquivBidual p A (AdicCompletion.of 𝔭 A x) f = f x := by
  let h : (𝔭).FG := Submodule.fg_span_singleton _
  apply (ratCirclePrimaryEquivPadicQuotient p).symm.injective
  apply Subtype.ext
  rw [coe_symm_padicCompletionEquivBidual p A h,
    h.adicCompletionEquivCharacterBidual_of A x, padicCharacterEquiv_apply]

/-- A character killed by `p ^ n` reads just the `n`th residue of the completed element. -/
theorem padicCompletionEquivBidual_apply_of_eval_eq (x : PadicCompletion p A) (f : A →+ D)
    {n : ℕ} (hf : p ^ n • f = 0) {a : A}
    (ha : AdicCompletion.eval 𝔭 A n x = Submodule.Quotient.mk a) :
    padicCompletionEquivBidual p A x f = f a := by
  let h : (𝔭).FG := Submodule.fg_span_singleton _
  have hχ : (padicCharacterEquiv p A f).val ∈
      Submodule.torsionBySet ℤ (CharacterModule A) ↑(𝔭 ^ n) := by
    rw [mem_torsionBySet_pow_iff, ← Submodule.coe_smul_of_tower, ← map_nsmul, hf,
      map_zero, Submodule.coe_zero]
  apply (ratCirclePrimaryEquivPadicQuotient p).symm.injective
  apply Subtype.ext
  rw [coe_symm_padicCompletionEquivBidual p A h,
    h.adicCompletionEquivCharacterBidual_apply_of_eval_eq A x _ hχ ha,
    padicCharacterEquiv_apply]

open scoped PadicCompletion in
/-- The bidual comparison respects multiplication by p-adic integers. -/
@[simp] theorem padicCompletionEquivBidual_smul (a : ℤ_[p]) (x : PadicCompletion p A)
    (f : A →+ D) :
    padicCompletionEquivBidual p A (a • x) f = a • padicCompletionEquivBidual p A x f := by
  obtain ⟨n, hn⟩ := characterPrimary_isAddPGroup p A (padicCharacterEquiv p A f)
  have hf : p ^ n • f = 0 := (padicCharacterEquiv p A).injective (by
    rw [map_nsmul, hn, map_zero])
  have hz (y : PadicCompletion p A) : p ^ n • padicCompletionEquivBidual p A y f = 0 := by
    rw [← map_nsmul, hf, map_zero]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
  rw [sub_eq_iff_eq_add, ← Nat.cast_pow] at hb
  rw [hb, add_smul, mul_smul, add_smul, mul_smul]
  simp only [Nat.cast_smul_eq_nsmul, map_add, map_nsmul, add_apply,
    AddMonoidHom.smul_apply, hz, zero_add]
  rw [smul_comm (p ^ n) b, hz, smul_zero, zero_add]

variable {A} {B : Type*} [AddCommGroup B] [Module.Finite ℤ B]

/-- Mapping a completed element corresponds to precomposing the character. -/
@[simp] theorem padicCompletionEquivBidual_map (g : A →+ B) (x : PadicCompletion p A)
    (f : B →+ D) :
    padicCompletionEquivBidual p B (AdicCompletion.map 𝔭 g.toIntLinearMap x) f =
      padicCompletionEquivBidual p A x (f.comp g) := by
  let h : (𝔭).FG := Submodule.fg_span_singleton _
  have pullback : Ideal.primaryComponent.map 𝔭 (CharacterModule.dual g.toIntLinearMap)
      (padicCharacterEquiv p B f) = padicCharacterEquiv p A (f.comp g) := by
    apply Subtype.ext
    ext a
    rw [Ideal.primaryComponent.map_apply_coe]
    change (padicCharacterEquiv p B f).val (g a) = (padicCharacterEquiv p A (f.comp g)).val a
    simp only [padicCharacterEquiv_apply, AddMonoidHom.comp_apply]
  apply (ratCirclePrimaryEquivPadicQuotient p).symm.injective
  apply Subtype.ext
  rw [coe_symm_padicCompletionEquivBidual p B h,
    coe_symm_padicCompletionEquivBidual p A h, h.adicCompletionEquivCharacterBidual_map,
    pullback]

end TauCeti
