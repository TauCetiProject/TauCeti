/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Order.OrderStatistic

/-!
# Ordered real parts of the eigenvalues of a complex matrix

Following `Matrix.continuous_eigenvalueMeasure`, recover the multiset of roots from the
coefficients of the characteristic polynomial via the symmetric power. Instead of taking
the empirical measure, project to the real line and sort, retaining all multiplicities.
This gives continuous coordinates even at collisions and for nonreal eigenvalues.
-/

public section

open Finset Polynomial
open TauCeti (continuous_orderStatistic orderStatistic_def)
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

private theorem orderedRe_ofFn {r : ℕ} (z : Fin r → ℂ) :
    orderedRe (Sym.ofFn z) = (Complex.re ∘ z) ∘ Tuple.sort (Complex.re ∘ z) := by
  refine Sym.ofFn_injOn_monotone (monotone_orderedRe (Sym.ofFn z))
    (Tuple.monotone_sort (Complex.re ∘ z)) ?_
  rw [ofFn_orderedRe, Sym.map_ofFn, Sym.ofFn_comp_perm]

private theorem continuous_orderedRe (r : ℕ) :
    Continuous (orderedRe (r := r)) := by
  apply Sym.continuous_iff_comp_ofFn.mpr
  refine continuous_pi fun i => ?_
  simp only [Function.comp_apply, orderedRe_ofFn]
  simpa only [Function.comp_def, orderStatistic_def] using (continuous_orderStatistic i).comp
    (show Continuous (fun z : Fin r → ℂ => Complex.re ∘ z) by fun_prop)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real parts of the characteristic roots in increasing order with repetitions. -/
def sortedEigenvalueRe (A : Matrix n n ℂ) : Fin (Fintype.card n) → ℝ :=
  orderedRe ((Sym.coeffHomeomorph ℂ (Fintype.card n)).symm (fun i => A.charpoly.coeff i))

/-- Ordering the real parts of the roots gives continuous real-valued coordinates. -/
@[fun_prop]
theorem continuous_sortedEigenvalueRe :
    Continuous (sortedEigenvalueRe (n := n)) :=
  (continuous_orderedRe _).comp ((Sym.coeffHomeomorph ℂ (Fintype.card n)).symm.continuous.comp
    (continuous_pi fun i => continuous_charpoly_coeff i))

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

private theorem root_mem_iff {z : ℂ} : z ∈ A.charpoly.roots ↔ z ∈ spectrum ℂ A := by
  rw [mem_roots A.charpoly_monic.ne_zero, mem_spectrum_iff_isRoot_charpoly]

/-- If all spectral values have real part in a set, every ordered coordinate lies there. -/
theorem sortedEigenvalueRe_mem (hA : spectrum ℂ A ⊆ Complex.re ⁻¹' D)
    (i : Fin (Fintype.card n)) : sortedEigenvalueRe A i ∈ D := by
  have h : sortedEigenvalueRe A i ∈ univ.val.map (sortedEigenvalueRe A) :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (mem_univ _), rfl⟩
  rw [map_sortedEigenvalueRe] at h
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.mp h
  rw [← e]
  exact hA (root_mem_iff.mp hz)

/-- Equal characteristic polynomials give identical sorted real parts. -/
theorem sortedEigenvalueRe_eq_of_charpoly_eq {B : Matrix n n ℂ}
    (h : A.charpoly = B.charpoly) : A.sortedEigenvalueRe = B.sortedEigenvalueRe := by
  rw [sortedEigenvalueRe, sortedEigenvalueRe, h]

end

end Matrix
