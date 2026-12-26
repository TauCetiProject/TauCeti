/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic

/-!
# The covariant long exact sequence of Ext

A short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` in an abelian category and an object `X` give
the long exact sequence
`0 → Hom(X, S.X₁) → Hom(X, S.X₂) → Hom(X, S.X₃) → Ext¹(X, S.X₁) → ⋯`. This file packages it as a
`TauCeti.LongExactSeq`, so that the four and five lemmas for such sequences apply to it. The
contravariant sequence is
`CategoryTheory.ShortComplex.ShortExact.extContravariantLongExactSeq`.

## Main declarations

* `CategoryTheory.ShortComplex.ShortExact.extCovariantLongExactSeq`: the long exact sequence of
  `Ext(X, -)`.
* `CategoryTheory.ShortComplex.ShortExact.isHom_precomp_extCovariantLongExactSeq`: precomposition
  with a morphism `X' ⟶ X` is a morphism of long exact sequences.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Section 2.5.
-/

public section

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Abelian

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {S : ShortComplex C}
  (hS : S.ShortExact)

/-- The covariant long exact sequence in `Ext(X, -)` induced by a short exact sequence `hS` in an
abelian category with `HasExt`. -/
@[expose] noncomputable def extCovariantLongExactSeq (X : C) : TauCeti.LongExactSeq where
  A n := Ext.{w} X S.X₁ n
  B n := Ext.{w} X S.X₂ n
  C n := Ext.{w} X S.X₃ n
  f n := (Ext.mk₀ S.f).postcomp X (add_zero n)
  g n := (Ext.mk₀ S.g).postcomp X (add_zero n)
  δ _ := hS.extClass.postcomp X rfl
  exact_f_g n := TauCeti.exact_postcomp hS X n
  exact_g_delta n := TauCeti.exact_postcomp₃ hS X n (n + 1) rfl
  exact_delta_f n := TauCeti.exact_postcomp₁ hS X n (n + 1) rfl
  injective_f := have := hS.mono_f; Ext.postcomp_mk₀_injective_of_mono X S.f

/-- The `f` map of `extCovariantLongExactSeq` is postcomposition with `Ext.mk₀ S.f`. -/
@[simp]
lemma extCovariantLongExactSeq_f (X : C) (n : ℕ) (x : Ext.{w} X S.X₁ n) :
    (hS.extCovariantLongExactSeq X).f n x = x.comp (Ext.mk₀ S.f) (add_zero n) :=
  rfl

/-- The `g` map of `extCovariantLongExactSeq` is postcomposition with `Ext.mk₀ S.g`. -/
@[simp]
lemma extCovariantLongExactSeq_g (X : C) (n : ℕ) (x : Ext.{w} X S.X₂ n) :
    (hS.extCovariantLongExactSeq X).g n x = x.comp (Ext.mk₀ S.g) (add_zero n) :=
  rfl

/-- The connecting map `δ` of `extCovariantLongExactSeq` is postcomposition with `hS.extClass`. -/
@[simp]
lemma extCovariantLongExactSeq_δ (X : C) (n : ℕ) (x : Ext.{w} X S.X₃ n) :
    (hS.extCovariantLongExactSeq X).δ n x = x.comp hS.extClass rfl :=
  rfl

/-- **Naturality of the covariant long exact sequence.** Precomposition with `α : X' ⟶ X` is a
morphism from the long exact sequence of `Ext(X, -)` to that of `Ext(X', -)`. -/
theorem isHom_precomp_extCovariantLongExactSeq {X X' : C} (α : X' ⟶ X) :
    (hS.extCovariantLongExactSeq X).IsHom (hS.extCovariantLongExactSeq X')
      (fun n ↦ (Ext.mk₀ α).precomp S.X₁ (zero_add n))
      (fun n ↦ (Ext.mk₀ α).precomp S.X₂ (zero_add n))
      (fun n ↦ (Ext.mk₀ α).precomp S.X₃ (zero_add n)) where
  comm_f_apply n _ := (Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia)).symm
  comm_g_apply n _ := (Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia)).symm
  comm_delta_apply n _ := (Ext.comp_assoc _ _ _ (zero_add n) rfl (by lia)).symm

end CategoryTheory.ShortComplex.ShortExact
