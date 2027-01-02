/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Projective.Separator
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite covers from a separator

In an `R`-linear category, a family `s : ι → (P ⟶ X)` spanning the `R`-module `P ⟶ X` gives an
epimorphism `Sigma.desc s` from the coproduct of copies of a separator `P` indexed by `ι`
(`CategoryTheory.IsSeparator.epi_sigmaDesc_of_span_eq_top`); only that coproduct is assumed. When
`X` is projective, the same epimorphism is the projection of a retract
(`CategoryTheory.IsSeparator.retractSigmaOfSpanEqTop`). If `P ⟶ X` is a finitely generated
module, a finite spanning family exists, so when the finite copowers of `P` exist `X` admits an
epimorphism from, and when projective is a retract of, a finite coproduct of copies of `P`. Only
these copowers are assumed, not arbitrary finite coproducts.

A separator also detects the zero object: if `P ⟶ X` is a subsingleton then `X` is zero
(`CategoryTheory.IsSeparator.isZero_of_subsingleton`), and the empty spanning family is the
special case of that criterion.

These are the spanning-family counterparts of `CategoryTheory.IsSeparator.retractSigma` and of
Mathlib's `CategoryTheory.isSeparator_iff_epi`, whose coproducts are indexed by every morphism
`P ⟶ X`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.IsSeparator

section ZeroMorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {P X : C}

/-- A separator detects the zero object: if `P` admits only one morphism to `X`, then `X` is a
zero object. -/
lemma isZero_of_subsingleton (hP : IsSeparator P) [Subsingleton (P ⟶ X)] : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 <| hP.def _ _ fun t ↦ by
    rw [Subsingleton.elim t 0]; simp

/-- The empty family gives an epimorphism when `P` is a separator and `P ⟶ X` is subsingleton.
This is the case `Y = ∐ fun _ : Fin 0 ↦ P` of `isZero_of_subsingleton`, which makes every
morphism into `X` an epimorphism. -/
lemma epi_sigmaDesc_empty (hP : IsSeparator P) [Subsingleton (P ⟶ X)]
    [HasCoproduct fun _ : Fin 0 ↦ P] :
    Epi (Sigma.desc (fun i : Fin 0 ↦ (Fin.elim0 i : P ⟶ X))) :=
  hP.isZero_of_subsingleton.epi _

end ZeroMorphisms

section Linear

variable {R C : Type*} [Semiring R] [Category* C] [Preadditive C] [Linear R C] {P X : C}

/-- A family of morphisms from a separator `P` that spans the `R`-module `P ⟶ X` is jointly
epimorphic: the induced morphism from the coproduct of copies of `P` is an epimorphism. -/
lemma epi_sigmaDesc_of_span_eq_top (hP : IsSeparator P) {ι : Type*} (s : ι → (P ⟶ X))
    [HasCoproduct fun _ : ι ↦ P] (hs : Submodule.span R (Set.range s) = ⊤) :
    Epi (Sigma.desc s) := by
  constructor
  intro Y f g hfg
  refine hP.def _ _ fun t ↦ LinearMap.congr_fun (LinearMap.ext_on_range
    (f := Linear.rightComp R P f) (g := Linear.rightComp R P g) hs fun i ↦ ?_) t
  simpa using Sigma.ι (fun _ : ι ↦ P) i ≫= hfg

/-- If `P` is a separator and `P ⟶ X` is a finitely generated `R`-module, a finite coproduct of
copies of `P` admits an epimorphism onto `X`. The displayed family is the family of components. -/
theorem exists_fin_copower_epi [∀ n : ℕ, HasCoproduct fun _ : Fin n ↦ P] (hP : IsSeparator P)
    [Module.Finite R (P ⟶ X)] :
    ∃ (n : ℕ) (s : Fin n → (P ⟶ X)), Epi (Sigma.desc s) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := P ⟶ X)
  exact ⟨n, s, hP.epi_sigmaDesc_of_span_eq_top s hs⟩

/-- For a projective target, the epimorphism associated to a spanning family splits, so `X` is a
retract of the coproduct of copies of the separator `P` indexed by the family. The projection is
`Sigma.desc s` (`retractSigmaOfSpanEqTop_r`). -/
def retractSigmaOfSpanEqTop (hP : IsSeparator P) {ι : Type*} (s : ι → (P ⟶ X))
    [HasCoproduct fun _ : ι ↦ P] (hs : Submodule.span R (Set.range s) = ⊤) [Projective X] :
    Retract X (∐ fun _ : ι ↦ P) :=
  have := hP.epi_sigmaDesc_of_span_eq_top s hs
  ⟨Projective.factorThru (𝟙 X) (Sigma.desc s), Sigma.desc s, Projective.factorThru_comp _ _⟩

/-- The projection of `retractSigmaOfSpanEqTop` is the epimorphism `Sigma.desc s`. -/
@[simp]
lemma retractSigmaOfSpanEqTop_r (hP : IsSeparator P) {ι : Type*} (s : ι → (P ⟶ X))
    [HasCoproduct fun _ : ι ↦ P] (hs : Submodule.span R (Set.range s) = ⊤) [Projective X] :
    (hP.retractSigmaOfSpanEqTop s hs).r = Sigma.desc s :=
  (rfl)

/-- A projective target with finitely generated `R`-module `P ⟶ X` is a retract of a finite
coproduct of copies of the separator `P`. The witness retains the spanning family used by the
projection. -/
theorem exists_fin_copower_retract [∀ n : ℕ, HasCoproduct fun _ : Fin n ↦ P]
    (hP : IsSeparator P) [Projective X] [Module.Finite R (P ⟶ X)] :
    ∃ (n : ℕ) (s : Fin n → (P ⟶ X)),
      Submodule.span R (Set.range s) = ⊤ ∧
        ∃ r : Retract X (∐ fun _ : Fin n ↦ P), r.r = Sigma.desc s := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := P ⟶ X)
  exact ⟨n, s, hs, hP.retractSigmaOfSpanEqTop s hs, hP.retractSigmaOfSpanEqTop_r s hs⟩

end Linear

end CategoryTheory.IsSeparator

namespace TauCeti

open CategoryTheory.IsSeparator

variable {R C : Type*} [Semiring R] [Category* C] [Preadditive C] [Linear R C]

/-- If every `R`-module `P ⟶ X` is finitely generated, `P` is a separator if and only if every
object `X` receives an epimorphism from a finite coproduct of copies of `P`; only these finite
copowers of `P` are assumed to exist. This is the finite-coproduct counterpart of Mathlib's
`CategoryTheory.isSeparator_iff_epi`, which uses the coproduct indexed by all of `P ⟶ X`. -/
theorem isSeparator_iff_exists_fin_copower_epi (P : C) [∀ n : ℕ, HasCoproduct fun _ : Fin n ↦ P]
    [∀ X : C, Module.Finite R (P ⟶ X)] :
    IsSeparator P ↔ ∀ X : C, ∃ (n : ℕ) (s : Fin n → (P ⟶ X)), Epi (Sigma.desc s) := by
  refine ⟨fun hP X ↦ hP.exists_fin_copower_epi (R := R), fun h ↦ ?_⟩
  refine ObjectProperty.IsSeparating.mk_of_exists_epi.{0} fun X ↦ ?_
  obtain ⟨n, s, hs⟩ := h X
  exact ⟨Fin n, fun _ ↦ P, fun _ ↦ by simp, _, colimit.isColimit _, Sigma.desc s, hs⟩

end TauCeti
