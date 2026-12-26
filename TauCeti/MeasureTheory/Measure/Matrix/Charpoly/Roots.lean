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
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.Sym.Basic

/-!
# Measurability of symmetric functions of the characteristic roots

The characteristic roots of a complex square matrix, with multiplicity, can be numbered by the index
type of the matrix, measurably in the matrix (`Matrix.exists_measurable_roots_charpoly_eq`): the map
from `n` complex numbers to the lower coefficients of the monic polynomial with these roots is an
open quotient map, so it has a measurable section, and the characteristic coefficients are
measurable in the matrix.

Consequently a measurable function of `n` complex numbers that is invariant under permutations,
evaluated at the characteristic roots of an `n × n` matrix listed with multiplicity in any order, is
measurable in the matrix (`Measurable.comp_of_charpoly_eq_prod`). The form
`Measurable.comp_roots_charpoly` takes a function of the multiset of characteristic roots, and needs
no listing of them.
-/

public section

noncomputable section

open Matrix Polynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- **A measurable numbering of the characteristic roots.** The characteristic roots of a complex
square matrix, with multiplicity, can be numbered by the index type of the matrix, measurably in the
matrix. -/
theorem _root_.Matrix.exists_measurable_roots_charpoly_eq :
    ∃ Λ : Matrix ι ι ℂ → ι → ℂ,
      Measurable Λ ∧ ∀ A, A.charpoly.roots = Finset.univ.val.map (Λ A) := by
  let n := Fintype.card ι
  -- The map from roots to the lower coefficients of a monic polynomial is an open quotient map,
  -- so it has a measurable section.
  have hq : IsOpenQuotientMap fun z : Fin n → ℂ ↦ Sym.coeffEquiv ℂ n (Sym.ofFn z) := by
    simpa only [Function.comp_def, Sym.coeffHomeomorph_apply] using
      (Sym.coeffHomeomorph ℂ n).isOpenQuotientMap.comp Sym.isOpenQuotientMap_ofFn
  obtain ⟨s, hs, hsq⟩ := hq.exists_measurable_rightInverse
  refine ⟨fun A ↦ (s fun i ↦ A.charpoly.coeff i) ∘ Fintype.equivFin ι,
    (by fun_prop : Measurable fun z : Fin n → ℂ ↦ z ∘ Fintype.equivFin ι).comp
      (hs.comp (by fun_prop)), fun A ↦ ?_⟩
  have h := Sym.coeffEquiv_symm_coeff_of_monic A.charpoly_monic A.charpoly_natDegree_eq_dim
  rwa [← hsq fun i : Fin n ↦ A.charpoly.coeff i, Equiv.symm_apply_apply, Sym.coe_ofFn,
    ← Fin.univ_val_map, ← Multiset.map_univ_val_equiv (Fintype.equivFin ι), Multiset.map_map,
    eq_comm] at h

/-- A function `G` of finite multisets of complex numbers whose value at the multiset of the
coordinates of a vector `z : ι → ℂ` is a measurable function of `z`, evaluated at the characteristic
roots of a matrix indexed by `ι`, is measurable in the matrix. -/
theorem _root_.Measurable.comp_roots_charpoly {β : Type*} [MeasurableSpace β]
    {G : Multiset ℂ → β} (hG : Measurable fun z : ι → ℂ ↦ G (Finset.univ.val.map z)) :
    Measurable fun A : Matrix ι ι ℂ ↦ G A.charpoly.roots := by
  obtain ⟨Λ, hΛ, hroots⟩ := exists_measurable_roots_charpoly_eq ι
  simp_rw [hroots]
  exact hG.comp hΛ

/-- A measurable function of a vector `z : ι → ℂ` that is invariant under permutations of the
coordinates, evaluated at the characteristic roots of a matrix indexed by `ι`, listed with
multiplicity in any order, is measurable in the matrix. -/
theorem _root_.Measurable.comp_of_charpoly_eq_prod {β : Type*} [MeasurableSpace β]
    {F : (ι → ℂ) → β} (hF : Measurable F)
    (hsymm : ∀ (σ : Equiv.Perm ι) (z : ι → ℂ), F (z ∘ σ) = F z)
    {Λ : Matrix ι ι ℂ → ι → ℂ} (hΛ : ∀ A, A.charpoly = ∏ i, (X - C (Λ A i))) :
    Measurable fun A ↦ F (Λ A) := by
  obtain ⟨Λ₀, hΛ₀, hroots⟩ := exists_measurable_roots_charpoly_eq ι
  -- The two listings of the characteristic roots differ by a permutation.
  have h (A : Matrix ι ι ℂ) : F (Λ A) = F (Λ₀ A) := by
    obtain ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq
      (((isEigenvalueEnumeration_iff_map_univ _ _).1
        (isEigenvalueEnumeration_iff_charpoly_eq_prod.2 (hΛ A))).trans (hroots A))
    rw [← hσ, hsymm]
  simp_rw [h]
  exact hF.comp hΛ₀

end TauCeti
