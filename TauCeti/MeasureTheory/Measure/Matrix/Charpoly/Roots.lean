/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.Sym.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Measurability of symmetric functions of the characteristic roots

A measurable function of `n` complex numbers that is invariant under permutations, evaluated at
the characteristic roots of a complex `n × n` matrix listed with multiplicity in any order, is
measurable in the matrix (`Measurable.comp_of_charpoly_eq_prod`). The function descends
along the continuous surjection from roots to the lower coefficients of the monic polynomial they
cut out, and a descended function is measurable by the Lusin–Souslin theorem. The form
`Measurable.comp_roots_charpoly` takes a function of the multiset of characteristic roots, and
needs no listing of them.

The same map from roots to coefficients is an open quotient map, so it has a measurable section,
and the characteristic roots can be numbered measurably in the matrix
(`Matrix.exists_measurable_roots_charpoly_eq`).
-/

public section

noncomputable section

open Matrix Polynomial

namespace TauCeti

variable {n : ℕ}

/-- The chart of the unordered tuple of characteristic roots of a matrix, listed in any order,
reads off the lower coefficients of the characteristic polynomial. -/
private theorem coeffEquiv_ofFn_of_charpoly_eq_prod {A : Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    (hz : A.charpoly = ∏ i, (X - C (z i))) :
    Sym.coeffEquiv ℂ n (Sym.ofFn z) = fun i : Fin n ↦ A.charpoly.coeff (i : ℕ) := by
  funext i
  simp only [Sym.coeffEquiv_ofFn_apply, hz]

/-- The lower coefficients of the characteristic polynomial are measurable in the matrix. -/
private theorem measurable_charpoly_coeff :
    Measurable fun (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) ↦ A.charpoly.coeff (i : ℕ) :=
  (continuous_pi fun i : Fin n ↦
    continuous_charpoly_coeff (n := Fin n) (R := ℂ) (i : ℕ)).measurable

/-- A measurable function of `n` complex numbers that is invariant under permutations, evaluated
at the characteristic roots of a matrix listed with multiplicity in any order, is measurable in
the matrix. -/
theorem _root_.Measurable.comp_of_charpoly_eq_prod {β : Type*} [MeasurableSpace β]
    {F : (Fin n → ℂ) → β} (hF : Measurable F)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), F (z ∘ σ) = F z)
    {Λ : Matrix (Fin n) (Fin n) ℂ → Fin n → ℂ} (hΛ : ∀ A, A.charpoly = ∏ i, (X - C (Λ A i))) :
    Measurable fun A ↦ F (Λ A) := by
  -- `F` descends along the continuous surjection from roots to the lower coefficients of
  -- the monic polynomial they cut out, and a descended function is measurable by Lusin–Souslin.
  let coef : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦ Sym.coeffEquiv ℂ n (Sym.ofFn z)
  have hcont : Continuous coef := Sym.continuous_coeffEquiv_comp_ofFn
  have hsurj : Function.Surjective coef :=
    (Sym.coeffEquiv ℂ n).surjective.comp Sym.ofFn_surjective
  let G : (Fin n → ℂ) → β := fun c ↦ F (Function.surjInv hsurj c)
  have hGF : G ∘ coef = F := by
    funext z
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.1
      ((Sym.coeffEquiv ℂ n).injective (Function.surjInv_eq hsurj (coef z)))
    calc G (coef z) = F (Function.surjInv hsurj (coef z) ∘ σ) := (hsymm σ _).symm
      _ = F z := by rw [hσ]
  have hG : Measurable G :=
    (hcont.measurable.measurable_comp_iff_of_surjective hsurj).1 (hGF ▸ hF)
  have hcoef (A : Matrix (Fin n) (Fin n) ℂ) :
      coef (Λ A) = fun i : Fin n ↦ A.charpoly.coeff (i : ℕ) :=
    coeffEquiv_ofFn_of_charpoly_eq_prod (hΛ A)
  have hcomp : (fun A ↦ F (Λ A)) =
      G ∘ fun A : Matrix (Fin n) (Fin n) ℂ ↦ fun i : Fin n ↦ A.charpoly.coeff (i : ℕ) := by
    funext A
    rw [Function.comp_apply, ← hcoef, ← Function.comp_apply (f := G), hGF]
  rw [hcomp]
  exact hG.comp measurable_charpoly_coeff

/-- The characteristic roots of a complex matrix can be listed with multiplicity, and the listing
factors the characteristic polynomial. -/
private theorem exists_charpoly_eq_prod_and_roots_eq (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ z : Fin n → ℂ, A.charpoly = ∏ i, (X - C (z i)) ∧
      A.charpoly.roots = Finset.univ.val.map z := by
  obtain ⟨z, hz⟩ := exists_charpoly_map_eq_prod_X_sub_C (E := ℂ) A
  rw [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at hz
  exact ⟨z, hz, by rw [hz, ← charpoly_diagonal, roots_charpoly_diagonal]⟩

/-- A function `G` of finite multisets of complex numbers whose value at the multiset of `n` complex
numbers is a measurable function of these numbers, evaluated at the characteristic roots of an
`n × n` matrix, is measurable in the matrix. -/
theorem _root_.Measurable.comp_roots_charpoly {β : Type*} [MeasurableSpace β]
    {G : Multiset ℂ → β} (hG : Measurable fun z : Fin n → ℂ ↦ G (Finset.univ.val.map z)) :
    Measurable fun A : Matrix (Fin n) (Fin n) ℂ ↦ G A.charpoly.roots := by
  choose Λ hΛ hroots using exists_charpoly_eq_prod_and_roots_eq (n := n)
  simp_rw [hroots]
  refine hG.comp_of_charpoly_eq_prod (fun σ z ↦ ?_) hΛ
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- **A measurable numbering of the characteristic roots.** The characteristic roots of a complex
`n × n` matrix, with multiplicity, can be numbered by `Fin n` measurably in the matrix. -/
theorem _root_.Matrix.exists_measurable_roots_charpoly_eq (n : ℕ) :
    ∃ Λ : Matrix (Fin n) (Fin n) ℂ → Fin n → ℂ,
      Measurable Λ ∧ ∀ A, A.charpoly.roots = Finset.univ.val.map (Λ A) := by
  -- The map from roots to the lower coefficients of a monic polynomial is an open quotient map,
  -- so it has a measurable section.
  have hq : IsOpenQuotientMap fun z : Fin n → ℂ ↦ Sym.coeffEquiv ℂ n (Sym.ofFn z) := by
    simpa only [Function.comp_def, Sym.coeffHomeomorph_apply] using
      (Sym.coeffHomeomorph ℂ n).isOpenQuotientMap.comp Sym.isOpenQuotientMap_ofFn
  obtain ⟨s, hs, hsq⟩ := hq.exists_measurable_rightInverse
  refine ⟨fun A ↦ s fun i ↦ A.charpoly.coeff (i : ℕ), hs.comp measurable_charpoly_coeff,
    fun A ↦ ?_⟩
  obtain ⟨z, hz, hroots⟩ := exists_charpoly_eq_prod_and_roots_eq A
  have h : Sym.ofFn z = Sym.ofFn (s fun i ↦ A.charpoly.coeff (i : ℕ)) :=
    (Sym.coeffEquiv ℂ n).injective <|
      (coeffEquiv_ofFn_of_charpoly_eq_prod hz).trans (hsq _).symm
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.1 h
  beta_reduce
  rw [hroots, ← hσ, ← Multiset.map_map, Multiset.map_univ_val_equiv]

end TauCeti
