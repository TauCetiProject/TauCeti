/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.NumberTheory.Padics.PruferQuotient
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Module.Torsion.PrimaryComponent

/-!
# Characters with values in the p-adic quotient

Embedding `ℚ_p/ℤ_p` into the rational circle identifies these characters with all circle
characters on a p-group and with the p-primary characters on a finitely generated group.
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

private theorem circleComp_apply (f : A →+ D) (x : A) :
    circleComp p A f x = circleEmbedding p (f x) := rfl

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
  refine (circleComp_apply p A _ x).trans ?_
  -- ext views χ as an AddMonoidHom, so matching its application needs unfolding CharacterModule.
  simpa [circleEmbedding_apply, g] using!
    congrArg Subtype.val (AddMonoidHom.codRestrict_apply χ (ratCirclePrimaryComponent p) h x)

/-- On a `p`-group every rational-circle character takes values in its `p`-primary part. -/
def padicCharacterEquivOfIsAddPGroup (hA : IsAddPGroup p A) :
    (A →+ D) ≃+ CharacterModule A := by
  refine AddEquiv.ofBijective (circleComp p A) ⟨circleComp_injective p A, ?_⟩
  intro χ
  refine exists_circleLift p A χ fun x ↦ ?_
  obtain ⟨n, hn⟩ := hA x
  exact AddCommGroup.mem_primaryComponent.mpr ⟨n, by rw [← map_nsmul, hn, map_zero]⟩

/-- The comparison on a `p`-group embeds each value in the rational circle. -/
@[simp] theorem padicCharacterEquivOfIsAddPGroup_apply (hA : IsAddPGroup p A)
    (f : A →+ D) (x : A) :
    padicCharacterEquivOfIsAddPGroup p A hA f x =
      ((ratCirclePrimaryEquivPadicQuotient p).symm (f x)).val := by rfl

/-- Embedding the lifted character back into the circle recovers the original value. -/
@[simp]
theorem coe_ratCirclePrimaryEquivPadicQuotient_symm_padicCharacterEquivOfIsAddPGroup_symm_apply
    (hA : IsAddPGroup p A) (χ : CharacterModule A) (x : A) :
    ((ratCirclePrimaryEquivPadicQuotient p).symm
      ((padicCharacterEquivOfIsAddPGroup p A hA).symm χ x)).val =
      χ x := by
  rw [← padicCharacterEquivOfIsAddPGroup_apply p A hA, AddEquiv.apply_symm_apply]

section Finite

-- Allow either the canonical integer action or the action by precomposition.
variable [Module.Finite ℤ A] [Module ℤ (CharacterModule A)]

private theorem bounded_character (f : A →+ D) :
    circleComp p A f ∈ (𝔭).primaryComponent (CharacterModule A) := by
  have hD := (AddCommGroup.primaryComponent.isAddPGroup (AddCircle (1 : ℚ)) p).of_equiv
    (ratCirclePrimaryEquivPadicQuotient p)
  obtain ⟨n, hn⟩ := hD.exists_pow_nsmul_addMonoidHom_eq_zero f
  refine (mem_primaryComponent_iff_exists_pow_nsmul (R := ℤ) p _).mpr ⟨n, ?_⟩
  rw [← map_nsmul, hn, map_zero]

/-- For a finitely generated group, characters valued in `ℚ_p/ℤ_p` correspond to
the `p`-primary part of the rational-circle character module. -/
def padicCharacterEquiv :
    (A →+ D) ≃+ (𝔭).primaryComponent (CharacterModule A) := by
  refine AddEquiv.ofBijective ((circleComp p A).codRestrict _ (bounded_character p A))
    ⟨fun _ _ h ↦ circleComp_injective p A (congrArg Subtype.val h), ?_⟩
  intro χ
  obtain ⟨n, hn⟩ := (mem_primaryComponent_iff_exists_pow_nsmul (R := ℤ) p _).mp χ.property
  obtain ⟨f, hf⟩ := exists_circleLift p A χ.val fun x ↦
    AddCommGroup.mem_primaryComponent.mpr ⟨n, DFunLike.congr_fun hn x⟩
  exact ⟨f, Subtype.ext hf⟩

/-- The primary character comparison embeds each value in the rational circle. -/
@[simp] theorem padicCharacterEquiv_apply (f : A →+ D) (x : A) :
    (padicCharacterEquiv p A f).val x =
      ((ratCirclePrimaryEquivPadicQuotient p).symm (f x)).val := by rfl

/-- Embedding the lifted character back into the circle recovers the original value. -/
@[simp] theorem coe_ratCirclePrimaryEquivPadicQuotient_symm_padicCharacterEquiv_symm_apply
    (χ : (𝔭).primaryComponent (CharacterModule A)) (x : A) :
    ((ratCirclePrimaryEquivPadicQuotient p).symm ((padicCharacterEquiv p A).symm χ x)).val =
      χ.val x := by
  rw [← padicCharacterEquiv_apply p A, AddEquiv.apply_symm_apply]

end Finite

section Naturality

attribute [local instance high] CharacterModule.instModule

variable {A} [Module.Finite ℤ A] {B : Type*} [AddCommGroup B] [Module.Finite ℤ B]

/-- Pulling back a quotient-valued character corresponds to the character dual map
on primary components. -/
@[simp] theorem padicCharacterEquiv_comp (g : A →+ B) (f : B →+ D) :
    padicCharacterEquiv p A (f.comp g) =
      Ideal.primaryComponent.map 𝔭 (CharacterModule.dual g.toIntLinearMap)
        (padicCharacterEquiv p B f) := by
  apply Subtype.ext
  ext a
  rw [Ideal.primaryComponent.map_apply_coe]
  -- Evaluate precomposition through the semireducible CharacterModule wrapper.
  change (padicCharacterEquiv p A (f.comp g)).val a = (padicCharacterEquiv p B f).val (g a)
  simp only [padicCharacterEquiv_apply, AddMonoidHom.comp_apply]

end Naturality

end TauCeti
