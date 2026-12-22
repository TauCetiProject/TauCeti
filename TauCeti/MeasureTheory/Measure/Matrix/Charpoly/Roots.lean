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
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.Sym.Basic

/-!
# Measurability of symmetric functions of the characteristic roots

The characteristic roots of a complex `n × n` matrix, with multiplicity, can be numbered by `Fin n`
measurably in the matrix (`Matrix.exists_measurable_roots_charpoly_eq`): the map from `n` complex
numbers to the lower coefficients of the monic polynomial with these roots is an open quotient map,
so it has a measurable section, and the characteristic coefficients are measurable in the matrix.

Consequently a measurable function of `n` complex numbers that is invariant under permutations,
evaluated at the characteristic roots listed with multiplicity in any order, is measurable in the
matrix (`Measurable.comp_of_charpoly_eq_prod`). The form `Measurable.comp_roots_charpoly` takes a
function of the multiset of characteristic roots, and needs no listing of them.
-/

public section

noncomputable section

open Matrix Polynomial

namespace TauCeti

variable {n : ℕ}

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
  refine ⟨fun A ↦ s fun i ↦ A.charpoly.coeff i, hs.comp (by fun_prop), fun A ↦ ?_⟩
  have h := Sym.coeffEquiv_symm_coeff_of_monic A.charpoly_monic
    (A.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))
  rwa [← hsq fun i : Fin n ↦ A.charpoly.coeff i, Equiv.symm_apply_apply, Sym.coe_ofFn,
    ← Fin.univ_val_map, eq_comm] at h

/-- A function `G` of finite multisets of complex numbers whose value at the multiset of `n` complex
numbers is a measurable function of these numbers, evaluated at the characteristic roots of an
`n × n` matrix, is measurable in the matrix. -/
theorem _root_.Measurable.comp_roots_charpoly {β : Type*} [MeasurableSpace β]
    {G : Multiset ℂ → β} (hG : Measurable fun z : Fin n → ℂ ↦ G (Finset.univ.val.map z)) :
    Measurable fun A : Matrix (Fin n) (Fin n) ℂ ↦ G A.charpoly.roots := by
  obtain ⟨Λ, hΛ, hroots⟩ := exists_measurable_roots_charpoly_eq n
  simp_rw [hroots]
  exact hG.comp hΛ

/-- A measurable function of `n` complex numbers that is invariant under permutations, evaluated
at the characteristic roots of a matrix listed with multiplicity in any order, is measurable in
the matrix. -/
theorem _root_.Measurable.comp_of_charpoly_eq_prod {β : Type*} [MeasurableSpace β]
    {F : (Fin n → ℂ) → β} (hF : Measurable F)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), F (z ∘ σ) = F z)
    {Λ : Matrix (Fin n) (Fin n) ℂ → Fin n → ℂ} (hΛ : ∀ A, A.charpoly = ∏ i, (X - C (Λ A i))) :
    Measurable fun A ↦ F (Λ A) := by
  obtain ⟨Λ₀, hΛ₀, hroots⟩ := exists_measurable_roots_charpoly_eq n
  -- The two listings of the characteristic roots differ by a permutation.
  have h (A : Matrix (Fin n) (Fin n) ℂ) : F (Λ A) = F (Λ₀ A) := by
    obtain ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq
      (((isEigenvalueEnumeration_iff_map_univ _ _).1
        (isEigenvalueEnumeration_iff_charpoly_eq_prod.2 (hΛ A))).trans (hroots A))
    rw [← hσ, hsymm]
  simp_rw [h]
  exact hF.comp hΛ₀

end TauCeti
