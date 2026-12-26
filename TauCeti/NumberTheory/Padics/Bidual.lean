/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule.Completion
public import TauCeti.NumberTheory.Padics.Completion
public import TauCeti.NumberTheory.Padics.PruferQuotient
import TauCeti.Algebra.Module.Torsion.PrimaryComponent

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

private def circleEmbedding : D →+ AddCircle (1 : ℚ) :=
  (ratCirclePrimaryComponent p).subtype.comp
    (ratCirclePrimaryEquivPadicQuotient p).symm.toAddMonoidHom

private theorem circleEmbedding_apply (d : D) :
    circleEmbedding p d = ((ratCirclePrimaryEquivPadicQuotient p).symm d).val := rfl

private theorem circleEmbedding_injective : Function.Injective (circleEmbedding p) :=
  Subtype.val_injective.comp (ratCirclePrimaryEquivPadicQuotient p).symm.injective

private def circleComp : (A →+ D) →+ CharacterModule A :=
  AddMonoidHom.compHom (circleEmbedding p)

private theorem circleComp_injective : Function.Injective (circleComp p A) :=
  fun _ _ h ↦ (AddMonoidHom.cancel_left (circleEmbedding_injective p)).mp h

private theorem exists_circleLift (χ : CharacterModule A)
    (h : ∀ x, χ x ∈ ratCirclePrimaryComponent p) :
    ∃ f : A →+ D, circleComp p A f = χ := by
  let g : A →+ ratCirclePrimaryComponent p :=
    (χ : A →+ AddCircle (1 : ℚ)).codRestrict _ h
  refine ⟨(ratCirclePrimaryEquivPadicQuotient p).toAddMonoidHom.comp g, ?_⟩
  apply AddMonoidHom.ext
  intro x
  -- Rewrite through the character module definition to evaluate the composite.
  erw [circleComp, AddMonoidHom.compHom_apply_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, circleEmbedding_apply,
    AddEquiv.symm_apply_apply, AddMonoidHom.codRestrict_apply]

omit [Fact p.Prime] in
private theorem mem_torsionBySet_pow_iff {B : Type*} [AddCommGroup B] [m : Module ℤ B]
    (b : B) (n : ℕ) :
    b ∈ Submodule.torsionBySet ℤ B ↑(𝔭 ^ n) ↔ p ^ n • b = 0 := by
  rw [Ideal.span_singleton_pow, Submodule.torsionBySet_ideal_span_singleton_eq,
    Submodule.mem_torsionBy_iff]
  have he : m.smul ((p : ℤ) ^ n) b = p ^ n • b := by
    refine (int_smul_eq_zsmul m _ _).trans ?_
    rw [← Int.natCast_pow, natCast_zsmul]
  exact ⟨he.symm.trans, he.trans⟩

omit [Fact p.Prime] in
private theorem mem_primaryComponent_iff_exists_pow_nsmul {B : Type*} [AddCommGroup B]
    [Module ℤ B] (b : B) :
    b ∈ (𝔭).primaryComponent B ↔ ∃ n : ℕ, p ^ n • b = 0 := by
  simp only [Ideal.primaryComponent_mem, mem_torsionBySet_pow_iff]

variable [Module.Finite ℤ A]

variable {A} in
/-- A single power of `p` kills all values of a `ℚ_p/ℤ_p`-valued character on a finitely
generated abelian group. -/
theorem _root_.AddMonoidHom.exists_pow_nsmul_eq_zero_padicQuotient (f : A →+ D) :
    ∃ n : ℕ, p ^ n • f = 0 := by
  have h (x : D) : x ∈ (𝔭).primaryComponent D := by
    obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp
      ((ratCirclePrimaryEquivPadicQuotient p).symm x).property
    refine (mem_primaryComponent_iff_exists_pow_nsmul p x).mpr ⟨n, ?_⟩
    apply circleEmbedding_injective p
    rw [map_nsmul, map_zero, circleEmbedding_apply]
    exact hn
  obtain ⟨n, hn⟩ := (mem_primaryComponent_iff_exists_pow_nsmul p _).mp
    ((𝔭).mem_primaryComponent_linearMap_of_finite h f.toIntLinearMap)
  exact ⟨n, AddMonoidHom.ext fun x ↦ DFunLike.congr_fun hn x⟩

-- Use the action by precomposition consistently with the general adic comparison.
attribute [local instance high] CharacterModule.instModule Submodule.module

private theorem bounded_character (f : A →+ D) :
    circleComp p A f ∈ (𝔭).primaryComponent (CharacterModule A) := by
  obtain ⟨n, hn⟩ := f.exists_pow_nsmul_eq_zero_padicQuotient p
  refine (mem_primaryComponent_iff_exists_pow_nsmul p _).mpr ⟨n, ?_⟩
  rw [← map_nsmul, hn, map_zero]

private def padicCharacterEquiv :
    (A →+ D) ≃+ (𝔭).primaryComponent (CharacterModule A) := by
  refine AddEquiv.ofBijective ((circleComp p A).codRestrict _ (bounded_character p A))
    ⟨fun _ _ h ↦ circleComp_injective p A (congrArg Subtype.val h), ?_⟩
  intro χ
  obtain ⟨n, hn⟩ := (mem_primaryComponent_iff_exists_pow_nsmul p _).mp χ.property
  obtain ⟨f, hf⟩ := exists_circleLift p A χ.val fun x ↦
    AddCommGroup.mem_primaryComponent.mpr ⟨n, DFunLike.congr_fun hn x⟩
  exact ⟨f, Subtype.ext hf⟩

private theorem padicCharacterEquiv_apply (f : A →+ D) (x : A) :
    (padicCharacterEquiv p A f).val x =
      ((ratCirclePrimaryEquivPadicQuotient p).symm (f x)).val := rfl

private def outerEquiv :
    ((𝔭).primaryComponent (CharacterModule A) →+ D) ≃+
      CharacterModule ((𝔭).primaryComponent (CharacterModule A)) := by
  refine AddEquiv.ofBijective (circleComp p _) ⟨circleComp_injective p _, ?_⟩
  intro χ
  refine exists_circleLift p _ χ fun x ↦ ?_
  obtain ⟨n, hn⟩ := (mem_primaryComponent_iff_exists_pow_nsmul p _).mp x.property
  apply AddCommGroup.mem_primaryComponent.mpr
  refine ⟨n, ?_⟩
  rw [← map_nsmul]
  exact (congrArg χ (Subtype.ext hn : p ^ n • x = 0)).trans (map_zero χ)

omit [Module.Finite ℤ A] in
private theorem outerEquiv_apply (f : (𝔭).primaryComponent (CharacterModule A) →+ D)
    (χ : (𝔭).primaryComponent (CharacterModule A)) :
    outerEquiv p A f χ = circleEmbedding p (f χ) := rfl

/-- Rubin's double dual completion of a finitely generated abelian group, identified
with its `p`-adic completion. Both duals use all additive homomorphisms. -/
def padicCompletionEquivBidual :
    PadicCompletion p A ≃+ ((A →+ D) →+ D) := by
  haveI := PadicCompletion.finite_quotient_span_pow_smul_top p A
  exact ((Ideal.FG.adicCompletionEquivCharacterBidual (I := 𝔭)
    (Submodule.fg_span_singleton _) A).toAddEquiv.trans (outerEquiv p A).symm).trans
      (padicCharacterEquiv p A).symm.addMonoidHomCongrLeft

private theorem circleEmbedding_padicCompletionEquivBidual
    (h : (𝔭).FG) [∀ n : ℕ, Finite (A ⧸ (𝔭 ^ n • ⊤ : Submodule ℤ A))]
    (x : PadicCompletion p A) (f : A →+ D) :
    circleEmbedding p (padicCompletionEquivBidual p A x f) =
      h.adicCompletionEquivCharacterBidual A x (padicCharacterEquiv p A f) := by
  rw [padicCompletionEquivBidual, AddEquiv.trans_apply, AddEquiv.trans_apply,
    AddEquiv.addMonoidHomCongrLeft_apply, AddEquiv.symm_symm, AddMonoidHom.comp_apply,
    ← outerEquiv_apply, AddEquiv.apply_symm_apply, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, ← AddEquiv.toAddMonoidHom_eq_coe,
    AddEquiv.coe_toAddMonoidHom]

/-- The completion map corresponds to evaluation on all characters. -/
@[simp] theorem padicCompletionEquivBidual_of (x : A) (f : A →+ D) :
    padicCompletionEquivBidual p A (AdicCompletion.of 𝔭 A x) f = f x := by
  have := PadicCompletion.finite_quotient_span_pow_smul_top p A
  let h : (𝔭).FG := Submodule.fg_span_singleton _
  apply circleEmbedding_injective p
  rw [circleEmbedding_padicCompletionEquivBidual p A h,
    h.adicCompletionEquivCharacterBidual_of A x, padicCharacterEquiv_apply,
    circleEmbedding_apply]

/-- A character killed by `p ^ n` reads just the `n`th residue of the completed element. -/
theorem padicCompletionEquivBidual_apply_of_eval_eq (x : PadicCompletion p A) (f : A →+ D)
    {n : ℕ} (hf : p ^ n • f = 0) {a : A}
    (ha : AdicCompletion.eval 𝔭 A n x = Submodule.Quotient.mk a) :
    padicCompletionEquivBidual p A x f = f a := by
  have := PadicCompletion.finite_quotient_span_pow_smul_top p A
  let h : (𝔭).FG := Submodule.fg_span_singleton _
  have hχ : (padicCharacterEquiv p A f).val ∈
      Submodule.torsionBySet ℤ (CharacterModule A) ↑(𝔭 ^ n) := by
    rw [mem_torsionBySet_pow_iff, ← Submodule.coe_smul_of_tower, ← map_nsmul, hf,
      map_zero, Submodule.coe_zero]
  apply circleEmbedding_injective p
  rw [circleEmbedding_padicCompletionEquivBidual p A h,
    h.adicCompletionEquivCharacterBidual_apply_of_eval_eq A x _ hχ ha,
    padicCharacterEquiv_apply, circleEmbedding_apply]

end TauCeti
