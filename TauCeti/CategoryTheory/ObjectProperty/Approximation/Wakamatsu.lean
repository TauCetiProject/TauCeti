/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Approximation
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.ExtOrthogonal
import Mathlib.Algebra.Homology.ShortComplex.Pushout
import TauCeti.Algebra.Homology.Ext.Efface
import TauCeti.Algebra.Homology.Ext.Opposite
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Wakamatsu's lemma and special approximations

If an object property is closed under extensions, the kernel of a minimal right approximation
belongs to its degree-one right Ext orthogonal. Dually, the cokernel of a minimal left
approximation belongs to its degree-one left Ext orthogonal.
For a resolving or coresolving property, the corresponding minimal approximations give short
exact sequences with the kernel or cokernel orthogonal in every positive degree.

## References

* H. Krause, *Homological Theory of Representations*, Lemma 7.1.13.
* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Lemma 1.3.
-/

public section

namespace CategoryTheory.ObjectProperty

open Abelian Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

section

variable (P : ObjectProperty C) [P.IsClosedUnderExtensions] {S : ShortComplex C}

/-- A map from the first term of an extension ending in `P` to the kernel of a minimal
right approximation extends over the middle term. -/
private theorem exists_extension_to_kernel [Mono S.f] (hS : S.Exact)
    (ha : P.IsRightApproximation S.g) (hm : TauCeti.IsRightMinimal S.g)
    {T : ShortComplex C} (hT : T.ShortExact) (hU : P T.X₃) (l : T.X₁ ⟶ S.X₁) :
    ∃ k : T.X₂ ⟶ S.X₁, T.f ≫ k = l := by
  let j := l ≫ S.f
  have hD : P (pushout T.f j) := P.prop_X₂_of_shortExact (hT.push j) ha.prop hU
  let q : pushout T.f j ⟶ S.X₃ := pushout.desc 0 S.g (by simp [j])
  obtain ⟨b, hb⟩ := ha.factors hD q
  -- Normalize the factorization so that it retracts the inclusion of the approximating object.
  let a := pushout.inr T.f j ≫ b
  have ha' : a ≫ S.g = S.g := by simp [a, Category.assoc, hb, q]
  have := hm.isIso a ha'
  let r := b ≫ inv a
  have hr : pushout.inr T.f j ≫ r = 𝟙 _ := by
    simpa only [r, ← Category.assoc] using IsIso.hom_inv_id a
  have hq : r ≫ S.g = q := by
    simp only [r, Category.assoc, (IsIso.inv_comp_eq a).2 ha'.symm, hb]
  -- Its restriction from the original extension takes values in the kernel.
  have hz : (pushout.inl T.f j ≫ r) ≫ S.g = 0 := by simp [Category.assoc, hq, q]
  refine ⟨hS.lift _ hz, (cancel_mono S.f).1 ?_⟩
  rw [Category.assoc, hS.lift_f, pushout.condition_assoc, hr, Category.comp_id]

/-- **Wakamatsu's lemma.** The kernel of a minimal right approximation by an extension-closed
property belongs to its degree-one right Ext orthogonal. -/
theorem wakamatsu [HasExt.{w} C] [Mono S.f] (hS : S.Exact) (ha : P.IsRightApproximation S.g)
    (hm : TauCeti.IsRightMinimal S.g) : P.extRightOrthogonal.{w} 1 S.X₁ := by
  rw [extRightOrthogonal_iff]
  intro U hU e
  obtain ⟨E, p, _, hp⟩ := e.exists_epi_mk₀_comp_eq_zero
  let hT := TauCeti.kernelSequence_shortExact p
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ hT S.X₁ e hp (n₀ := 0) rfl
  obtain ⟨l, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
  obtain ⟨k, hk⟩ := exists_extension_to_kernel P hS ha hm hT hU l
  rw [← hx, ← hk, ← Ext.mk₀_comp_mk₀]
  exact hT.extClass_comp_assoc (Ext.mk₀ k)

/-- The cokernel of a minimal left approximation by an extension-closed property belongs to
its degree-one left Ext orthogonal. -/
theorem wakamatsu_left [HasExt.{w} C] [Epi S.g] (hS : S.Exact) (ha : P.IsLeftApproximation S.f)
    (hm : TauCeti.IsLeftMinimal S.f) : P.extLeftOrthogonal.{w} 1 S.X₃ := by
  let := HasExt.standard Cᵒᵖ
  have : Mono S.op.f := inferInstanceAs (Mono S.g.op)
  have h : P.op.extRightOrthogonal.{max u v} 1 (Opposite.op S.X₃) :=
    P.op.wakamatsu hS.op ((isRightApproximation_op_iff S.f).2 ha)
      ((TauCeti.isRightMinimal_op_iff S.f).2 hm)
  rw [extLeftOrthogonal_iff]
  intro Y hY x
  have hYop : P.op (Opposite.op Y) := hY
  apply (Ext.opAddEquiv S.X₃ Y 1).injective
  rw [map_zero]
  exact extRightOrthogonal_iff.mp h hYop _

end

variable [HasExt.{w} C] {P : ObjectProperty C} {X M : C}

/-- A minimal right approximation by a resolving subcategory gives a short exact kernel
sequence whose first term is right orthogonal to the subcategory in every positive degree. -/
theorem IsRightApproximation.shortExact_kernel_and_positiveExtRightOrthogonal
    [P.IsARResolving] {f : X ⟶ M} (hf : P.IsRightApproximation f)
    (hm : TauCeti.IsRightMinimal f) :
    (ShortComplex.kernelSequence f).ShortExact ∧ P.positiveExtRightOrthogonal.{w} (kernel f) := by
  have := hf.epi_iff_exists_epi.mpr (IsARResolving.exists_epi (P := P) M)
  have hS := TauCeti.kernelSequence_shortExact f
  refine ⟨hS, ?_⟩
  rw [← P.extRightOrthogonal_one_eq_positiveExtRightOrthogonal]
  exact P.wakamatsu hS.exact hf hm

/-- A minimal left approximation by a coresolving subcategory gives a short exact cokernel
sequence whose last term is left orthogonal to the subcategory in every positive degree. -/
theorem IsLeftApproximation.shortExact_cokernel_and_positiveExtLeftOrthogonal
    [P.IsARCoresolving] {f : M ⟶ X} (hf : P.IsLeftApproximation f)
    (hm : TauCeti.IsLeftMinimal f) :
    (ShortComplex.cokernelSequence f).ShortExact ∧
      P.positiveExtLeftOrthogonal.{w} (cokernel f) := by
  have := hf.mono_iff_exists_mono.mpr (IsARCoresolving.exists_mono (P := P) M)
  have hS := TauCeti.cokernelSequence_shortExact f
  refine ⟨hS, ?_⟩
  rw [← P.extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal]
  exact P.wakamatsu_left hS.exact hf hm

end CategoryTheory.ObjectProperty
