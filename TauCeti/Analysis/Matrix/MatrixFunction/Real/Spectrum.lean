/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import TauCeti.Analysis.Calculus.DividedDifference.Hermite
public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Block
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Order.OrderStatistic

/-!
# Functions of a real variable on matrices with real spectrum

For a complex matrix with real eigenvalues, apply a complex-valued function of a real
variable by prescribing its real derivatives at each eigenvalue. No diagonalizability
assumption is needed.

We count roots of the characteristic polynomial with algebraic multiplicity. Sorting their
real parts is continuous even through collisions. The resulting Hermite coefficients therefore
depend continuously on the matrix, and the same polynomial works for every matrix with the
same characteristic polynomial.
-/

public section

open Matrix Polynomial Finset
open scoped Matrix.Norms.L2Operator

namespace TauCeti

noncomputable section

private def orderedRe {r : ℕ} (s : Sym ℂ r) (i : Fin r) : ℝ :=
  orderStatistic i (Complex.re ∘ (Sym.ofFn_surjective s).choose)

private theorem orderedRe_ofFn {r : ℕ} (z : Fin r → ℂ) :
    orderedRe (Sym.ofFn z) = (Complex.re ∘ z) ∘ Tuple.sort (Complex.re ∘ z) := by
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp (Sym.ofFn_surjective (Sym.ofFn z)).choose_spec
  funext i
  have e := orderStatistic_comp_perm i
    (Complex.re ∘ (Sym.ofFn_surjective (Sym.ofFn z)).choose) σ
  rw [Function.comp_assoc, hσ] at e
  rw [orderStatistic_def i (Complex.re ∘ z)] at e
  exact e.symm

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
  unfold sortedEigenvalueRe
  obtain ⟨z, hz⟩ := Sym.ofFn_surjective
    ((Sym.coeffHomeomorph ℂ (Fintype.card n)).symm fun i => A.charpoly.coeff i)
  rw [← hz, orderedRe_ofFn]
  exact Tuple.monotone_sort _

/-- The sorted tuple lists all the real parts with their algebraic multiplicities. -/
theorem map_sortedEigenvalueRe (A : Matrix n n ℂ) :
    univ.val.map (sortedEigenvalueRe A) = A.charpoly.roots.map Complex.re := by
  have h (s : Sym ℂ (Fintype.card n)) :
      univ.val.map (orderedRe s) = (s : Multiset ℂ).map Complex.re := by
    obtain ⟨z, rfl⟩ := Sym.ofFn_surjective s
    rw [orderedRe_ofFn, Sym.coe_ofFn, ← Fin.univ_val_map, Multiset.map_map]
    have he : Sym.ofFn ((Complex.re ∘ z) ∘ Tuple.sort (Complex.re ∘ z)) =
        Sym.ofFn (Complex.re ∘ z) :=
      (Sym.ofFn_eq_ofFn_iff.mpr ⟨Tuple.sort _, rfl⟩).symm
    simpa only [Sym.coe_ofFn, Fin.univ_val_map] using
      congrArg (fun s : Sym ℝ (Fintype.card n) => (s : Multiset ℝ)) he
  rw [sortedEigenvalueRe, h, Sym.coeffHomeomorph_symm_apply,
    Sym.coeffEquiv_symm_coeff_of_monic A.charpoly_monic (charpoly_natDegree_eq_dim A)]

variable {D : Set ℝ} {A : Matrix n n ℂ}

private theorem root_mem_iff {z : ℂ} : z ∈ A.charpoly.roots ↔ z ∈ spectrum ℂ A := by
  rw [mem_roots A.charpoly_monic.ne_zero, mem_spectrum_iff_isRoot_charpoly]

private theorem sortedEigenvalueRe_mem (hA : spectrum ℂ A ⊆ Complex.ofReal '' D)
    (i : Fin (Fintype.card n)) : sortedEigenvalueRe A i ∈ D := by
  have h : sortedEigenvalueRe A i ∈ univ.val.map (sortedEigenvalueRe A) :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (mem_univ _), rfl⟩
  rw [map_sortedEigenvalueRe] at h
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.mp h
  obtain ⟨a, ha, rfl⟩ := hA (root_mem_iff.mp hz)
  rwa [← e, Complex.ofReal_re]

private theorem jordanIndex_le_card (A : Matrix n n ℂ) (z : ℂ) :
    jordanIndex A z ≤ #{i | sortedEigenvalueRe A i = z.re} := by
  classical
  rw [jordanIndex_def]
  refine (rootMultiplicity_le_rootMultiplicity_of_dvd A.charpoly_monic.ne_zero
    A.minpoly_dvd_charpoly z).trans ?_
  rw [← count_roots]
  calc
    _ ≤ (A.charpoly.roots.map Complex.re).count z.re := by
      rw [Multiset.count_eq_card_filter_eq, Multiset.count_map]
      exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ h =>
        congrArg Complex.re h)
    _ = _ := by rw [← map_sortedEigenvalueRe, Multiset.count_map]; simp [Finset.card, eq_comm]

/-- Apply a function of a real variable to a matrix with real spectrum, using its ordinary
real derivatives as the jet at each eigenvalue. -/
def realMatrixFunction (f : ℝ → ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  primaryFunction A fun μ j => iteratedDeriv j f μ.re

/-- The underlying jet is formed from real derivatives at the real parts of eigenvalues. -/
theorem realMatrixFunction_def (f : ℝ → ℂ) (A : Matrix n n ℂ) :
    realMatrixFunction f A = primaryFunction A (fun μ j => iteratedDeriv j f μ.re) := (rfl)

/-- The polynomial determined by the characteristic roots, in monomial coordinates. -/
def realMatrixCoeffs (f : ℝ → ℂ) (A : Matrix n n ℂ) (i : Fin (Fintype.card n)) : ℂ :=
  (hermiteCoeffs (Complex.reCLM ∘ f) (sortedEigenvalueRe A) i : ℂ) +
    Complex.I * (hermiteCoeffs (Complex.imCLM ∘ f) (sortedEigenvalueRe A) i : ℂ)

/-- Interpolate the real and imaginary parts on the same ordered list. -/
theorem realMatrixCoeffs_def (f : ℝ → ℂ) (A : Matrix n n ℂ) (i : Fin (Fintype.card n)) :
    realMatrixCoeffs f A i =
      (hermiteCoeffs (Complex.reCLM ∘ f) (sortedEigenvalueRe A) i : ℂ) +
        Complex.I * (hermiteCoeffs (Complex.imCLM ∘ f) (sortedEigenvalueRe A) i : ℂ) :=
  (rfl)

/-- The coefficients only depend on the characteristic polynomial, not the Jordan blocks. -/
theorem realMatrixCoeffs_eq_of_charpoly_eq (f : ℝ → ℂ) {B : Matrix n n ℂ}
    (h : A.charpoly = B.charpoly) : realMatrixCoeffs f A = realMatrixCoeffs f B := by
  funext i
  rw [realMatrixCoeffs, realMatrixCoeffs, sortedEigenvalueRe, sortedEigenvalueRe, h]

variable {f : ℝ → ℂ}

/-- Continuity of the coefficients on the real-spectrum locus, without a gap condition. -/
theorem continuousOn_realMatrixCoeffs (hD : IsOpen D)
    (hf : ContDiffOn ℝ (Fintype.card n - 1 : ℕ) f D) :
    ContinuousOn (realMatrixCoeffs (n := n) f) {X | spectrum ℂ X ⊆ Complex.ofReal '' D} := by
  have h (g : ℂ →L[ℝ] ℝ) : ContinuousOn
      (fun X : Matrix n n ℂ => hermiteCoeffs (g ∘ f) (sortedEigenvalueRe X))
      {X | spectrum ℂ X ⊆ Complex.ofReal '' D} :=
    (continuousOn_hermiteCoeffs hD (g.contDiff.comp_contDiffOn hf)).comp
      continuous_sortedEigenvalueRe.continuousOn
      (fun X hX => ⟨monotone_sortedEigenvalueRe X, sortedEigenvalueRe_mem hX⟩)
  refine continuousOn_pi.mpr fun i => ?_
  exact (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_pi.mp (h Complex.reCLM) i)).add (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_pi.mp (h Complex.imCLM) i)))

private theorem primaryFunction_ofReal_eq_sum (g : ℝ → ℝ)
    (hA : spectrum ℂ A ⊆ Complex.ofReal '' D) :
    primaryFunction A (fun μ j => Complex.ofReal (iteratedDeriv j g μ.re)) =
      ∑ i : Fin (Fintype.card n), (hermiteCoeffs g (sortedEigenvalueRe A) i : ℂ) • A ^ i.val := by
  let p : ℝ[X] := ∑ i : Fin (Fintype.card n),
    C (hermiteCoeffs g (sortedEigenvalueRe A) i) * X ^ i.val
  have h : IsHermiteInterpolant A (fun μ j => Complex.ofReal (iteratedDeriv j g μ.re))
      (p.map Complex.ofRealHom) := by
    rw [isHermiteInterpolant_iff]
    intro μ hμ j hj
    have hk := hj.trans_le (jordanIndex_le_card A μ)
    obtain ⟨a, _, rfl⟩ := hA hμ
    rw [iterate_derivative_map, show (a : ℂ) = Complex.ofRealHom a from rfl, eval_map_apply]
    exact congrArg Complex.ofReal (eval_iterate_derivative_hermiteCoeffs g
      (monotone_sortedEigenvalueRe A) a hk)
  rw [primaryFunction_eq_aeval h]
  simp [p, Polynomial.map_sum, Algebra.smul_def]

/-- **Polynomial representation with continuous coefficients.** For real spectrum in an
open set, the real derivatives through order one less than the matrix size suffice. -/
theorem realMatrixFunction_eq_sum (hD : IsOpen D)
    (hf : ContDiffOn ℝ (Fintype.card n - 1 : ℕ) f D)
    (hA : spectrum ℂ A ⊆ Complex.ofReal '' D) :
    realMatrixFunction f A =
      ∑ i : Fin (Fintype.card n), realMatrixCoeffs f A i • A ^ i.val := by
  let jet (g : ℂ →L[ℝ] ℝ) := fun μ : ℂ => fun j : ℕ =>
    Complex.ofReal (iteratedDeriv j (g ∘ f) μ.re)
  have h : realMatrixFunction f A =
      primaryFunction A (jet Complex.reCLM + Complex.I • jet Complex.imCLM) := by
    rw [realMatrixFunction, primaryFunction_eq_iff]
    intro μ hμ j hj
    have hcard := (hj.trans_le (jordanIndex_le_card A μ)).trans_le
      (card_filter_le _ _)
    rw [card_univ, Fintype.card_fin] at hcard
    have hk : j ≤ Fintype.card n - 1 := by omega
    obtain ⟨a, ha, rfl⟩ := hA hμ
    have hd := hf.contDiffAt (hD.mem_nhds ha)
    simp only [jet, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_re,
      Complex.reCLM.iteratedDeriv_comp_left hd (i := j) (by exact_mod_cast hk),
      Complex.imCLM.iteratedDeriv_comp_left hd (i := j) (by exact_mod_cast hk)]
    simpa only [Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I] using
      (Complex.re_add_im (iteratedDeriv j f a)).symm
  rw [h, primaryFunction_add, primaryFunction_smul]
  unfold jet
  rw [primaryFunction_ofReal_eq_sum _ hA, primaryFunction_ofReal_eq_sum _ hA, Finset.smul_sum,
    ← sum_add_distrib]
  simp only [realMatrixCoeffs, add_smul, mul_smul]

/-- A function of class `C^(N - 1)` on an open set acts continuously on complex matrices of
order `N` whose spectrum is contained in that set of real numbers. -/
theorem continuousOn_realMatrixFunction (hD : IsOpen D)
    (hf : ContDiffOn ℝ (Fintype.card n - 1 : ℕ) f D) :
    ContinuousOn (realMatrixFunction (n := n) f) {X | spectrum ℂ X ⊆ Complex.ofReal '' D} := by
  refine ContinuousOn.congr ?_ (fun _ hX => realMatrixFunction_eq_sum hD hf hX)
  exact continuousOn_finsetSum _ fun i _ =>
    (continuousOn_pi.mp (continuousOn_realMatrixCoeffs hD hf) i).smul
      (continuousOn_id.pow _)

end

end TauCeti
