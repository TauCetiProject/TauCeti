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

In an `R`-linear category with finite coproducts, a finite spanning family in `P ⟶ X`
gives an epimorphism from a finite coproduct of copies of a separator `P` onto `X`.
When `X` is projective, the same epimorphism is the projection of a retract.

This is the finite-coproduct counterpart of `CategoryTheory.IsSeparator.retractSigma`, whose
coproduct is indexed by every morphism `P ⟶ X`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.IsSeparator

variable {R C : Type*} [Semiring R] [Category* C] [Preadditive C] [Linear R C]
  [HasFiniteCoproducts C] {P X : C}

omit [HasFiniteCoproducts C] in
private lemma postcomp_eq_of_span_eq_top {n : ℕ} (s : Fin n → (P ⟶ X))
    (hs : Submodule.span R (Set.range s) = ⊤) {Y : C} (f g : X ⟶ Y)
    (h : ∀ i, s i ≫ f = s i ≫ g) (t : P ⟶ X) : t ≫ f = t ≫ g := by
  let L := Linear.rightComp R P f - Linear.rightComp R P g
  have hker : Submodule.span R (Set.range s) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h i))
  have ht : t ∈ LinearMap.ker L := hker (hs ▸ Submodule.mem_top)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp ht)

/-- A finite spanning family of morphisms from a separator is jointly epimorphic. -/
lemma epi_sigmaDesc_of_span_eq_top (hP : IsSeparator P) {n : ℕ} (s : Fin n → (P ⟶ X))
    (hs : Submodule.span R (Set.range s) = ⊤) : Epi (Sigma.desc s) := by
  constructor
  intro Y f g hfg
  apply hP.def
  intro t
  apply postcomp_eq_of_span_eq_top s hs f g
  intro i
  simpa using Sigma.ι (fun _ : Fin n ↦ P) i ≫= hfg

/-- The empty family gives an epimorphism when `P ⟶ X` is subsingleton. -/
lemma epi_sigmaDesc_empty (hP : IsSeparator P) [Subsingleton (P ⟶ X)] :
    Epi (Sigma.desc (fun i : Fin 0 ↦ (Fin.elim0 i : P ⟶ X))) := by
  constructor
  intro Y f g _
  apply hP.def
  intro t
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  simp

/-- If `P ⟶ X` is finitely generated and `P` is a separator, a finite coproduct of copies of
`P` admits an epimorphism onto `X`. The displayed family is the family of components. -/
theorem exists_fin_copower_epi (hP : IsSeparator P) [Module.Finite R (P ⟶ X)] :
    ∃ (n : ℕ) (s : Fin n → (P ⟶ X)), Epi (Sigma.desc s) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := P ⟶ X)
  exact ⟨n, s, hP.epi_sigmaDesc_of_span_eq_top s hs⟩

/-- Under finite generation of all the represented Hom modules, being a separator is equivalent
to the existence of finite-copower epimorphisms onto every object. -/
theorem isSeparator_iff_exists_fin_copower_epi (P : C)
    [∀ X : C, Module.Finite R (P ⟶ X)] :
    IsSeparator P ↔ ∀ X : C, ∃ (n : ℕ) (s : Fin n → (P ⟶ X)), Epi (Sigma.desc s) := by
  constructor
  · intro hP X
    exact hP.exists_fin_copower_epi (R := R)
  · intro h
    apply (isSeparator_def P).2
    intro X Y f g hfg
    obtain ⟨n, s, hs⟩ := h X
    exact (cancel_epi (Sigma.desc s)).1 (colimit.hom_ext fun ⟨i⟩ => by
      simpa using hfg (s i))

/-- For a projective target, the finite epimorphism associated to a specified spanning family
splits. Its retraction is definitionally the same `Sigma.desc s` as in
`epi_sigmaDesc_of_span_eq_top`. -/
def retractFinCopower (hP : IsSeparator P) {n : ℕ} (s : Fin n → (P ⟶ X))
    (hs : Submodule.span R (Set.range s) = ⊤) [Projective X] :
    Retract X (∐ fun _ : Fin n ↦ P) := by
  letI := hP.epi_sigmaDesc_of_span_eq_top s hs
  exact ⟨Projective.factorThru (𝟙 X) (Sigma.desc s), Sigma.desc s,
    Projective.factorThru_comp _ _⟩

/-- The projection of `retractFinCopower` is the finite-cover epimorphism. -/
@[simp]
lemma retractFinCopower_r (hP : IsSeparator P) {n : ℕ} (s : Fin n → (P ⟶ X))
    (hs : Submodule.span R (Set.range s) = ⊤) [Projective X] :
    (hP.retractFinCopower s hs).r = Sigma.desc s :=
  by simp [retractFinCopower]

/-- A projective target with finite `P`-Hom is a retract of a finite coproduct of copies of the
separator `P`. The witness retains the spanning family used by the projection. -/
theorem exists_fin_copower_retract (hP : IsSeparator P) [Projective X]
    [Module.Finite R (P ⟶ X)] :
    ∃ (n : ℕ) (s : Fin n → (P ⟶ X)),
      Submodule.span R (Set.range s) = ⊤ ∧
        ∃ r : Retract X (∐ fun _ : Fin n ↦ P), r.r = Sigma.desc s := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := P ⟶ X)
  exact ⟨n, s, hs, hP.retractFinCopower s hs, hP.retractFinCopower_r s hs⟩

end CategoryTheory.IsSeparator
