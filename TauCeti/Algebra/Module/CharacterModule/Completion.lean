/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule.Bidual
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Characters and adic completion

Restriction along the completion map identifies characters killed by powers of a finitely
generated ideal on either side. Thus when the reductions are finite, the adic biduality
theorem `TauCeti.CharacterModule.adicEvalEquiv` identifies the completion with the full
character dual of the original module's ideal-power torsion characters.
-/

public noncomputable section

open AdicCompletion CharacterModule Submodule

namespace Ideal.FG

variable {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG)
  (M : Type*) [AddCommGroup M] [Module R M]

/-- Restriction of ideal-power torsion characters along the completion map. -/
def adicCharacterEquiv :
    I.primaryComponent (CharacterModule (AdicCompletion I M)) ≃ₗ[R]
      I.primaryComponent (CharacterModule M) := by
  refine LinearEquiv.ofBijective (Ideal.primaryComponent.map I (dual (of I M))) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro χ hχ
    obtain ⟨n, hn⟩ := (I.primaryComponent_mem _ _).mp χ.property
    apply Subtype.ext
    ext x
    obtain ⟨m, hm⟩ := mkQ_surjective _ (eval I M n x)
    have hx : x ≡ of I M m [SMOD (I ^ n • ⊤ : Submodule R (AdicCompletion I M))] := by
      rw [SModEq.sub_mem, pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, eval_of, hm,
        sub_self]
    have h := congrArg Subtype.val hχ
    rw [Ideal.primaryComponent.map_apply_coe] at h
    exact ((I ^ n).smodEq_iff_forall_torsionBySet.mp hx χ.val hn).trans
      (DFunLike.congr_fun h m)
  · intro χ
    obtain ⟨n, hn⟩ := (I.primaryComponent_mem _ _).mp χ.property
    rw [← Ideal.range_dual_mkQ_smul_top] at hn
    obtain ⟨ψ, hψ⟩ := hn
    refine ⟨⟨dual (eval I M n) ψ, (I.primaryComponent_mem _ _).mpr ⟨n, ?_⟩⟩, ?_⟩
    · apply (CharacterModule.mem_torsionBySet_iff_forall _ _).mpr
      intro x hx
      exact (congrArg ψ (pow_smul_top_le_ker_eval (M := M) I n hx)).trans (map_zero ψ)
    · apply Subtype.ext
      rw [Ideal.primaryComponent.map_apply_coe, ← hψ, ← eval_comp_of, dual_comp,
        LinearMap.comp_apply]

/-- Restriction evaluates a character on the canonical image. -/
@[simp] theorem adicCharacterEquiv_apply
    (χ : I.primaryComponent (CharacterModule (AdicCompletion I M))) (m : M) :
    (hI.adicCharacterEquiv M χ).val m = χ.val (of I M m) := (rfl)

/-- The extension agrees with the original character on the canonical image. -/
@[simp] theorem adicCharacterEquiv_symm_apply_of
    (χ : I.primaryComponent (CharacterModule M)) (m : M) :
    ((hI.adicCharacterEquiv M).symm χ).val (of I M m) = χ.val m := by
  rw [← hI.adicCharacterEquiv_apply, LinearEquiv.apply_symm_apply]

/-- A character killed by an ideal power extends by evaluation on that residue. -/
theorem adicCharacterEquiv_symm_apply_of_eval_eq
    (χ : I.primaryComponent (CharacterModule M)) {n : ℕ}
    (hχ : χ.val ∈ torsionBySet R (CharacterModule M) ↑(I ^ n))
    (x : AdicCompletion I M) {m : M} (hm : eval I M n x = Submodule.Quotient.mk m) :
    ((hI.adicCharacterEquiv M).symm χ).val x = χ.val m := by
  have hx : x ≡ of I M m [SMOD (I ^ n • ⊤ : Submodule R (AdicCompletion I M))] := by
    rw [SModEq.sub_mem, pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, eval_of,
      mkQ_apply, hm, sub_self]
  rw [← hI.adicCharacterEquiv_symm_apply_of M χ m]
  apply (I ^ n).smodEq_iff_forall_torsionBySet.mp hx
  rw [mem_torsionBySet_iff] at hχ ⊢
  intro a
  have ha : a.val • χ = 0 := Subtype.ext (hχ a)
  rw [← Submodule.coe_smul_of_tower, ← map_smul, ha, _root_.map_zero, Submodule.coe_zero]

private theorem congr_apply {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (c : CharacterModule M) (b : N) :
    CharacterModule.congr e c b = c (e.symm b) := rfl

variable [∀ n : ℕ, Finite (M ⧸ (I ^ n • ⊤ : Submodule R M))]

/-- For finite reductions, the completion is dual to the ideal-power torsion characters. -/
def adicCompletionEquivCharacterBidual :
    AdicCompletion I M ≃ₗ[R] CharacterModule (I.primaryComponent (CharacterModule M)) := by
  letI := AdicCompletion.isAdicComplete (M := M) hI
  haveI (n : ℕ) : Finite (AdicCompletion I M ⧸
      (I ^ n • ⊤ : Submodule R (AdicCompletion I M))) := by
    rw [pow_smul_top_eq_ker_eval hI]
    exact Finite.of_equiv _ ((eval I M n).quotKerEquivOfSurjective
      (eval_surjective I M n)).symm.toEquiv
  exact (TauCeti.CharacterModule.adicEvalEquiv _ I).trans
    (CharacterModule.congr (hI.adicCharacterEquiv M))

/-- The biduality pairing uses the unique ideal-power torsion extension of a character. -/
theorem adicCompletionEquivCharacterBidual_apply (x : AdicCompletion I M)
    (χ : I.primaryComponent (CharacterModule M)) :
    hI.adicCompletionEquivCharacterBidual M x χ = ((hI.adicCharacterEquiv M).symm χ).val x := by
  rw [adicCompletionEquivCharacterBidual, LinearEquiv.trans_apply,
    TauCeti.CharacterModule.adicEvalEquiv_apply, congr_apply, Ideal.adicEval_apply]

/-- The biduality pairing with a character killed by an ideal power uses just that residue. -/
theorem adicCompletionEquivCharacterBidual_apply_of_eval_eq (x : AdicCompletion I M)
    (χ : I.primaryComponent (CharacterModule M)) {n : ℕ}
    (hχ : χ.val ∈ torsionBySet R (CharacterModule M) ↑(I ^ n))
    {m : M} (hm : eval I M n x = Submodule.Quotient.mk m) :
    hI.adicCompletionEquivCharacterBidual M x χ = χ.val m := by
  rw [adicCompletionEquivCharacterBidual_apply,
    hI.adicCharacterEquiv_symm_apply_of_eval_eq M χ hχ x hm]

/-- On the original module the comparison is evaluation. -/
@[simp] theorem adicCompletionEquivCharacterBidual_of (m : M)
    (χ : I.primaryComponent (CharacterModule M)) :
    hI.adicCompletionEquivCharacterBidual M (of I M m) χ = χ.val m := by
  rw [adicCompletionEquivCharacterBidual_apply, adicCharacterEquiv_symm_apply_of]

end Ideal.FG
