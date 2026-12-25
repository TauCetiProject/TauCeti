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

private theorem circleEmbedding_injective : Function.Injective (circleEmbedding p) :=
  Subtype.val_injective.comp (ratCirclePrimaryEquivPadicQuotient p).symm.injective

private theorem exists_circleLift (χ : CharacterModule A)
    (h : ∀ x, χ x ∈ ratCirclePrimaryComponent p) :
    ∃ f : A →+ D, ∀ x, circleEmbedding p (f x) = χ x := by
  let g : A →+ ratCirclePrimaryComponent p :=
    (χ : A →+ AddCircle (1 : ℚ)).codRestrict _ h
  refine ⟨(ratCirclePrimaryEquivPadicQuotient p).toAddMonoidHom.comp g, fun x ↦ ?_⟩
  simp [circleEmbedding, g]
  rfl

-- Use the action by precomposition consistently with the general adic comparison.
attribute [local instance high] CharacterModule.instModule Submodule.module

variable [Module.Finite ℤ A]

private theorem bounded_character (f : A →+ D) :
    ((circleEmbedding p).comp f : CharacterModule A) ∈
      (𝔭).primaryComponent (CharacterModule A) := by
  have h (x : D) : x ∈ (𝔭).primaryComponent D := by
    obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp
      ((ratCirclePrimaryEquivPadicQuotient p).symm x).property
    refine (Ideal.mem_primaryComponent_span_singleton_iff _).mpr ⟨n, ?_⟩
    apply circleEmbedding_injective p
    rw [map_zsmul, map_zero, ← Int.natCast_pow, natCast_zsmul]
    exact hn
  obtain ⟨n, hn⟩ := (Ideal.mem_primaryComponent_span_singleton_iff _).mp
    ((𝔭).mem_primaryComponent_linearMap_of_finite h f.toIntLinearMap)
  refine (Ideal.mem_primaryComponent_span_singleton_iff (N := CharacterModule A) _).mpr ⟨n, ?_⟩
  ext x
  have hx := DFunLike.congr_fun hn x
  rw [LinearMap.smul_apply, ← map_smul] at hx
  exact (congrArg (circleEmbedding p) hx).trans (map_zero _)

/-- The `ℚ_p/ℤ_p`-valued characters of a finitely generated group identify with the
`p`-primary characters in its rational circle dual. -/
def padicCharacterEquiv :
    (A →+ D) ≃+ (𝔭).primaryComponent (CharacterModule A) := by
  let φ : (A →+ D) →+ (𝔭).primaryComponent (CharacterModule A) :=
    { toFun := fun f ↦ ⟨_, bounded_character p A f⟩
      map_zero' := Subtype.ext (AddMonoidHom.comp_zero _)
      map_add' := fun f g ↦ Subtype.ext (AddMonoidHom.comp_add _ f g) }
  refine AddEquiv.ofBijective φ ⟨fun f g h ↦ ?_, fun χ ↦ ?_⟩
  · exact DFunLike.ext _ _ fun x ↦ circleEmbedding_injective p
      (DFunLike.congr_fun (congrArg Subtype.val h) x)
  · obtain ⟨n, hn⟩ := (Ideal.mem_primaryComponent_span_singleton_iff _).mp χ.property
    obtain ⟨f, hf⟩ := exists_circleLift p A χ.val fun x ↦ by
      apply AddCommGroup.mem_primaryComponent.mpr
      refine ⟨n, ?_⟩
      rw [← natCast_zsmul, Int.natCast_pow, ← map_zsmul]
      exact DFunLike.congr_fun hn x
    exact ⟨f, Subtype.ext (DFunLike.ext _ _ hf)⟩

/-- The character equivalence uses the primary rational representative of each value. -/
@[simp] theorem padicCharacterEquiv_apply (f : A →+ D) (x : A) :
    (padicCharacterEquiv p A f).val x =
      ((ratCirclePrimaryEquivPadicQuotient p).symm (f x)).val := (rfl)

private def outerEquiv :
    ((𝔭).primaryComponent (CharacterModule A) →+ D) ≃+
      CharacterModule ((𝔭).primaryComponent (CharacterModule A)) := by
  let φ : ((𝔭).primaryComponent (CharacterModule A) →+ D) →+
      CharacterModule ((𝔭).primaryComponent (CharacterModule A)) :=
    { toFun := fun f ↦ (circleEmbedding p).comp f
      map_zero' := AddMonoidHom.comp_zero _
      map_add' := fun f g ↦ AddMonoidHom.comp_add _ f g }
  refine AddEquiv.ofBijective φ ⟨fun f g h ↦ ?_, fun χ ↦ ?_⟩
  · exact DFunLike.ext _ _ fun x ↦ circleEmbedding_injective p (DFunLike.congr_fun h x)
  · obtain ⟨f, hf⟩ := exists_circleLift p _ χ fun x ↦ by
      obtain ⟨n, hn⟩ := (Ideal.mem_primaryComponent_span_singleton_iff _).mp x.property
      apply AddCommGroup.mem_primaryComponent.mpr
      refine ⟨n, ?_⟩
      rw [← map_nsmul]
      have hz := (int_smul_eq_zsmul (CharacterModule.instModule ℤ A)
        ((p : ℤ) ^ n) x.val).symm.trans hn
      rw [← Int.natCast_pow, natCast_zsmul] at hz
      exact (congrArg χ (Subtype.ext hz : p ^ n • x = 0)).trans (map_zero χ)
    exact ⟨f, DFunLike.ext _ _ hf⟩

/-- Rubin's double dual completion of a finitely generated abelian group, identified
with its `p`-adic completion. Both duals use all additive homomorphisms. -/
def padicCompletionEquivBidual :
    PadicCompletion p A ≃+ ((A →+ D) →+ D) := by
  haveI := PadicCompletion.finite_reduction p A
  exact ((Ideal.FG.adicCompletionEquivCharacterBidual (I := 𝔭)
    (Submodule.fg_span_singleton _) A).toAddEquiv.trans (outerEquiv p A).symm).trans
      (padicCharacterEquiv p A).symm.addMonoidHomCongrLeft

/-- The completion map corresponds to evaluation on all characters. -/
@[simp] theorem padicCompletionEquivBidual_of (x : A) (f : A →+ D) :
    padicCompletionEquivBidual p A (AdicCompletion.of 𝔭 A x) f = f x := by
  have := PadicCompletion.finite_reduction p A
  let h : (𝔭).FG := Submodule.fg_span_singleton _
  let ψ := h.adicCompletionEquivCharacterBidual A (AdicCompletion.of 𝔭 A x)
  apply circleEmbedding_injective p
  have he := DFunLike.congr_fun ((outerEquiv p A).apply_symm_apply ψ)
    (padicCharacterEquiv p A f)
  exact he.trans (h.adicCompletionEquivCharacterBidual_of A x _)

/-- A character killed by `p ^ n` reads just the `n`th residue of the completed element. -/
theorem padicCompletionEquivBidual_apply_of_eval_eq (x : PadicCompletion p A) (f : A →+ D)
    {n : ℕ} (hf : p ^ n • f = 0) {a : A}
    (ha : AdicCompletion.eval 𝔭 A n x = Submodule.Quotient.mk a) :
    padicCompletionEquivBidual p A x f = f a := by
  have hx : x - AdicCompletion.of 𝔭 A a ∈
      (𝔭 ^ n • ⊤ : Submodule ℤ (PadicCompletion p A)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
      LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, ha, Submodule.mkQ_apply, sub_self]
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨y, _, hy⟩ := hx
  rw [← Int.natCast_pow, natCast_zsmul] at hy
  rw [← padicCompletionEquivBidual_of p A a f, ← sub_eq_zero, ← sub_apply,
    ← map_sub, ← hy, map_nsmul,
    smul_apply, ← map_nsmul, hf, map_zero]

end TauCeti
