/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SequentCalculus.Derivation

/-!
# Derivations of `LK` along language maps

A language map `g : L →ᴸ L'` acts on first-order formulas (`FirstOrder.Language.LHom.onFormula`),
and it commutes with the syntactic operations that the rules of the sequent calculus `LK` use:
implication, the universal quantifier, equations, instances of formulas at terms, atomicity and
free variables. Applying `g` to every formula of a derivation of `Γ ⇒ Δ` in `L` therefore gives a
derivation of the image sequent in `L'`, of the same height and cut rank; in particular it sends
cut-free derivations to cut-free derivations. No injectivity of `g` is needed.

This transports derivations from a sublanguage to the whole language: a sequent that mentions
finitely many symbols can be derived in the countable sublanguage of those symbols, where the
model existence theorem applies, and the derivation is then mapped along the inclusion.

## Main results

* `TauCeti.SequentCalculus.LKDerivation.exists_map`: a derivation of `Γ ⇒ Δ` in `L` gives one of
  the image sequent in `L'`, of the same height and cut rank.
-/

public section

open FirstOrder Language BoundedFormula

namespace TauCeti.SequentCalculus

namespace LKDerivation

variable {L L' : Language} {Γ Δ : Finset (L.Formula ℕ)}

open Classical in
/-- `exists_map` with the image sequent given by equations, so that the induction can rewrite the
images of the premises into the premises of the image rule. -/
private theorem exists_map_aux (g : L →ᴸ L') (d : LKDerivation Γ Δ)
    {Γ' Δ' : Finset (L'.Formula ℕ)} (hΓ : Γ.image g.onFormula = Γ')
    (hΔ : Δ.image g.onFormula = Δ') :
    ∃ d' : LKDerivation Γ' Δ', d'.height = d.height ∧ d'.cutRank = d.cutRank := by
  -- One case per rule: rewrite the image of each premise into the premise of the same rule in
  -- `L'`, map it by the induction hypothesis, and apply that rule. The principal formulas are
  -- mapped by the defining equations of `LHom.onBoundedFormula` (closed by `rfl`), and
  -- `LHom.onFormula` is `LHom.onBoundedFormula` on formulas without bound positions.
  induction d generalizing Γ' Δ' with
  | ax φ hφ hΓ hΔ =>
    subst_vars
    -- Stated with `onFormula`, the form in which `φ` occurs in the image sequent.
    have hφ' : (g.onFormula φ).IsAtomic := hφ.onBoundedFormula g
    exact ⟨ax _ hφ' (Finset.mem_image_of_mem _ hΓ) (Finset.mem_image_of_mem _ hΔ), by simp,
      by simp⟩
  | botL h =>
    subst_vars
    exact ⟨botL (Finset.mem_image.2 ⟨_, h, rfl⟩), by simp, by simp⟩
  | impL φ ψ h d₁ d₂ ih₁ ih₂ =>
    subst_vars
    obtain ⟨d₁', h₁, h₁'⟩ := ih₁ rfl (Finset.image_insert ..)
    obtain ⟨d₂', h₂, h₂'⟩ := ih₂ (Finset.image_insert ..) rfl
    exact ⟨impL (g.onFormula φ) (g.onFormula ψ) (Finset.mem_image.2 ⟨_, h, rfl⟩) d₁' d₂',
      by simp [h₁, h₂], by simp [h₁', h₂']⟩
  | impR φ ψ h d ih =>
    subst_vars
    obtain ⟨d', h₁, h₂⟩ := ih (Finset.image_insert ..) (Finset.image_insert ..)
    exact ⟨impR (g.onFormula φ) (g.onFormula ψ) (Finset.mem_image.2 ⟨_, h, rfl⟩) d',
      by simp [h₁], by simp [h₂]⟩
  | @allL Γ Δ φ t h d ih =>
    subst_vars
    obtain ⟨d', h₁, h₂⟩ := ih (Γ' := insert ((g.onBoundedFormula φ).inst ![g.onTerm t])
      (Γ.image g.onFormula)) (by rw [Finset.image_insert, LHom.onFormula_inst_single]) rfl
    exact ⟨allL _ (g.onTerm t) (Finset.mem_image.2 ⟨_, h, rfl⟩) d', by simp [h₁], by simp [h₂]⟩
  | @allR Γ Δ φ y h hy d ih =>
    subst_vars
    obtain ⟨d', h₁, h₂⟩ := ih (Δ' := insert ((g.onBoundedFormula φ).inst ![Term.var y])
      (Δ.image g.onFormula)) rfl
      (by simp only [Finset.image_insert, LHom.onFormula_inst_single, LHom.onTerm])
    have hy' : ∀ ψ ∈ Γ.image g.onFormula ∪ Δ.image g.onFormula, y ∉ ψ.freeVarFinset := by
      intro ψ hψ
      rw [← Finset.image_union] at hψ
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hψ
      simpa using hy χ hχ
    exact ⟨allR (g.onBoundedFormula φ) y (Finset.mem_image.2 ⟨_, h, rfl⟩) hy' d', by simp [h₁],
      by simp [h₂]⟩
  | ref t d ih =>
    subst_vars
    obtain ⟨d', h₁, h₂⟩ := ih (by rw [Finset.image_insert, LHom.onFormula_equal]) rfl
    exact ⟨ref (g.onTerm t) d', by simp [h₁], by simp [h₂]⟩
  | @repl Γ Δ φ hφ s t h₁ h₂ d ih =>
    subst_vars
    obtain ⟨d', e₁, e₂⟩ := ih (Γ' := insert ((g.onBoundedFormula φ).inst ![g.onTerm t])
      (Γ.image g.onFormula)) (by rw [Finset.image_insert, LHom.onFormula_inst_single]) rfl
    have h₁' : (g.onTerm s).equal (g.onTerm t) ∈ Γ.image g.onFormula := by
      rw [← LHom.onFormula_equal]
      exact Finset.mem_image_of_mem _ h₁
    have h₂' : (g.onBoundedFormula φ).inst ![g.onTerm s] ∈ Γ.image g.onFormula :=
      Finset.mem_image.2 ⟨_, h₂, LHom.onFormula_inst_single g φ s⟩
    exact ⟨repl _ (hφ.onBoundedFormula g) _ _ h₁' h₂' d', by simp [e₁], by simp [e₂]⟩
  | cut φ d₁ d₂ ih₁ ih₂ =>
    subst_vars
    obtain ⟨d₁', h₁, h₁'⟩ := ih₁ rfl (Finset.image_insert ..)
    obtain ⟨d₂', h₂, h₂'⟩ := ih₂ (Finset.image_insert ..) rfl
    exact ⟨cut (g.onFormula φ) d₁' d₂', by simp [h₁, h₂], by
      rw [cutRank_cut, cutRank_cut, h₁', h₂', LHom.depth_onFormula]⟩

open Classical in
/-- Mapping every formula of a derivation of `Γ ⇒ Δ` along a language map `g` gives a derivation of
the image sequent, of the same height and cut rank. -/
theorem exists_map (g : L →ᴸ L') (d : LKDerivation Γ Δ) :
    ∃ d' : LKDerivation (Γ.image g.onFormula) (Δ.image g.onFormula),
      d'.height = d.height ∧ d'.cutRank = d.cutRank :=
  exists_map_aux g d rfl rfl

end LKDerivation

end TauCeti.SequentCalculus
