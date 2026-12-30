/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.LinearAlgebra.Matrix.JordanBlock.Polynomial
public import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.Sym.Order

/-!
# Ordered real parts of the eigenvalues of a complex matrix

Following `Matrix.continuous_eigenvalueMeasure`, recover the multiset of roots from the
coefficients of the characteristic polynomial via the symmetric power. Instead of taking
the empirical measure, project to the real line and sort, retaining all multiplicities.
This gives continuous coordinates even at collisions and for nonreal eigenvalues.
-/

public section

open Finset Polynomial
open TauCeti (jordanIndex)
open scoped Matrix.Norms.L2Operator

namespace Matrix

noncomputable section

private def orderedRe {r : ℕ} (s : Sym ℂ r) : Fin r → ℝ :=
  ((Sym.monotoneEquiv ℝ r).symm (Sym.map Complex.re s)).val

private theorem monotone_orderedRe {r : ℕ} (s : Sym ℂ r) : Monotone (orderedRe s) :=
  ((Sym.monotoneEquiv ℝ r).symm (Sym.map Complex.re s)).property

private theorem ofFn_orderedRe {r : ℕ} (s : Sym ℂ r) :
    Sym.ofFn (orderedRe s) = Sym.map Complex.re s := by
  simpa only [orderedRe, Sym.monotoneEquiv_apply] using
    (Sym.monotoneEquiv ℝ r).apply_symm_apply (Sym.map Complex.re s)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real parts of the characteristic roots in increasing order with repetitions. -/
def sortedEigenvalueRe (A : Matrix n n ℂ) : Fin (Fintype.card n) → ℝ :=
  orderedRe ((Sym.coeffHomeomorph ℂ (Fintype.card n)).symm (fun i => A.charpoly.coeff i))

/-- Recover the unordered roots from the coefficients, take real parts and sort. -/
theorem sortedEigenvalueRe_def (A : Matrix n n ℂ) :
    A.sortedEigenvalueRe =
      ((Sym.monotoneEquiv ℝ (Fintype.card n)).symm (Sym.map Complex.re
        ((Sym.coeffHomeomorph ℂ (Fintype.card n)).symm
          (fun i ↦ A.charpoly.coeff i)))).val := (rfl)

/-- Ordering the real parts of the roots gives continuous real-valued coordinates. -/
@[fun_prop]
theorem continuous_sortedEigenvalueRe :
    Continuous (sortedEigenvalueRe (n := n)) :=
  continuous_subtypeVal.comp <| (Sym.continuous_monotoneEquiv_symm ℝ (Fintype.card n)).comp <|
    (Sym.continuous_map Complex.continuous_re).comp <|
      (Sym.coeffHomeomorph ℂ (Fintype.card n)).symm.continuous.comp
        (continuous_pi fun i => continuous_charpoly_coeff i)

/-- The real parts are ordered nondecreasingly. -/
theorem monotone_sortedEigenvalueRe (A : Matrix n n ℂ) : Monotone (sortedEigenvalueRe A) := by
  exact monotone_orderedRe _

/-- The sorted tuple lists all the real parts with their algebraic multiplicities. -/
theorem map_sortedEigenvalueRe (A : Matrix n n ℂ) :
    univ.val.map (sortedEigenvalueRe A) = A.charpoly.roots.map Complex.re := by
  have h (s : Sym ℂ (Fintype.card n)) :
      univ.val.map (orderedRe s) = (s : Multiset ℂ).map Complex.re := by
    rw [Fin.univ_val_map, ← Sym.coe_ofFn, ofFn_orderedRe, Sym.coe_map]
  rw [sortedEigenvalueRe, h, Sym.coeffHomeomorph_symm_apply,
    Sym.coeffEquiv_symm_coeff_of_monic A.charpoly_monic (charpoly_natDegree_eq_dim A)]

variable {D : Set ℝ} {A : Matrix n n ℂ}

/-- If all spectral values have real part in a set, every ordered coordinate lies there. -/
theorem sortedEigenvalueRe_mem (hA : spectrum ℂ A ⊆ Complex.re ⁻¹' D)
    (i : Fin (Fintype.card n)) : sortedEigenvalueRe A i ∈ D := by
  have h : sortedEigenvalueRe A i ∈ univ.val.map (sortedEigenvalueRe A) :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (mem_univ _), rfl⟩
  rw [map_sortedEigenvalueRe] at h
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.mp h
  rw [← e]
  exact hA (A.mem_roots_charpoly_iff_mem_spectrum.mp hz)

/-- Equal characteristic polynomials give identical sorted real parts. -/
theorem sortedEigenvalueRe_eq_of_charpoly_eq {B : Matrix n n ℂ}
    (h : A.charpoly = B.charpoly) : A.sortedEigenvalueRe = B.sortedEigenvalueRe := by
  rw [sortedEigenvalueRe, sortedEigenvalueRe, h]

/-- Each Jordan index is bounded by the multiplicity of the corresponding real part
in the sorted list of characteristic roots. -/
theorem jordanIndex_le_card_sortedEigenvalueRe
    (A : Matrix n n ℂ) (z : ℂ) :
    jordanIndex A z ≤ #{i | sortedEigenvalueRe A i = z.re} := by
  classical
  refine (A.jordanIndex_le_rootMultiplicity_charpoly z).trans ?_
  rw [← count_roots]
  calc
    _ ≤ (A.charpoly.roots.map Complex.re).count z.re := by
      rw [Multiset.count_eq_card_filter_eq, Multiset.count_map]
      exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ h =>
        congrArg Complex.re h)
    _ = _ := by rw [← map_sortedEigenvalueRe, Multiset.count_map]; simp [Finset.card, eq_comm]

end

end Matrix
