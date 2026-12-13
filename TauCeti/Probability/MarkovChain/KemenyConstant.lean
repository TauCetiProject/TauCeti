/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.FundamentalMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.RankOne
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.Probability.Kernel.Matrix.Spectral

/-!
# Kemeny's constant and the spectrum of a finite Markov chain

For an irreducible Markov kernel `κ` on a finite state space `S` with transition matrix `P`, and
any probability measure `π` on `S` (not necessarily stationary) with stationary matrix `Π`, the
fundamental matrix is `Z = (1 - P + Π)⁻¹ - Π`. Its trace `Z.trace` is Kemeny's constant, which for
the stationary law equals the mean hitting time of a `π`-random target state and does not depend
on `π`.

This file establishes the spectral characterization of `Z.trace` and Hunter's lower bound:

* `ProbabilityTheory.Kernel.charpoly_sub_stationaryMatrix`: for any Markov kernel `κ` and
  probability measure `π`, `(X - 1) * (P - Π).charpoly = X * P.charpoly`.
* `ProbabilityTheory.Kernel.rootMultiplicity_one_charpoly_transitionMatrix`: for an irreducible
  Markov kernel on a nonempty finite state space, `1` is a simple root of `P.charpoly`.
* `ProbabilityTheory.Kernel.trace_fundamentalMatrix_eq_sum_roots`: for an irreducible Markov
  kernel and any probability measure `π`, `1` is a simple root of `P.charpoly` and
  `Z.trace = ∑ (1 - λ)⁻¹`, summed over the complex roots `λ` of `P.charpoly` with one copy of `1`
  removed.
* `ProbabilityTheory.Kernel.abs_det_transitionMatrix_eq_one_iff`: a finite Markov kernel has
  `|P.det| = 1` if and only if it moves deterministically by a permutation of the state space.
* `ProbabilityTheory.Kernel.card_sub_one_div_two_le_trace`: **Hunter's lower bound**,
  `((Fintype.card S : ℝ) - 1) / 2 ≤ Z.trace`, with equality if and only if `κ` moves
  deterministically by a permutation of `S`.

## References

* J. J. Hunter, *The role of Kemeny's constant in properties of Markov chains*,
  Comm. Statist. Theory Methods 43 (2014), 1309–1321 (arXiv:1208.4716): equation (9), p. 5;
  lower bound, pp. 5–6; minimal value, p. 9.
* D. Bini, J. J. Hunter, G. Latouche, B. Meini, and P. Taylor,
  *Why is Kemeny's constant a constant?*, arXiv:1711.03313v2, Remark 4.2, p. 7.
* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- For a Markov kernel `κ` and any probability measure `π` (not necessarily stationary),
`(X - 1) * χ_{P - Π} = X * χ_P`. -/
theorem charpoly_sub_stationaryMatrix (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] :
    (X - 1) * (κ.transitionMatrix - π.stationaryMatrix).charpoly =
      X * κ.transitionMatrix.charpoly := by
  set u : S → ℝ := fun _ ↦ 1
  set v : S → ℝ := fun y ↦ -π.real {y}
  have hu : κ.transitionMatrix *ᵥ u = (1 : ℝ) • u := by simp [u]
  have hsub : κ.transitionMatrix - π.stationaryMatrix =
      κ.transitionMatrix + Matrix.vecMulVec u v := by
    ext x y
    simp [u, v, Matrix.vecMulVec_apply, sub_eq_add_neg]
  have hdot : v ⬝ᵥ u = -1 := by simp [dotProduct, u, v, Finset.sum_neg_distrib]
  have h := Matrix.charpoly_add_vecMulVec_of_mulVec_eq_smul hu v
  rw [← hsub, hdot, add_neg_cancel, map_one, C_0, sub_zero] at h
  exact h

/-- For an irreducible Markov kernel on a nonempty finite state space, `1` is a simple root of
the characteristic polynomial of its transition matrix. -/
theorem rootMultiplicity_one_charpoly_transitionMatrix [Nonempty S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    κ.transitionMatrix.charpoly.rootMultiplicity 1 = 1 := by
  let π : Measure S := Measure.dirac (Classical.arbitrary S)
  have hchar := charpoly_sub_stationaryMatrix κ π
  have hdet : (1 - κ.transitionMatrix + π.stationaryMatrix).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π)).ne_zero
  have heval : (κ.transitionMatrix - π.stationaryMatrix).charpoly.eval 1 ≠ 0 := by
    have heq : Matrix.scalar S (1 : ℝ) - (κ.transitionMatrix - π.stationaryMatrix) =
        1 - κ.transitionMatrix + π.stationaryMatrix := by
      simp [sub_eq_add_neg, add_comm, add_left_comm]
    rw [Matrix.eval_charpoly, heq]
    exact hdet
  have hne₁ : ((X - 1 : ℝ[X]) * (κ.transitionMatrix - π.stationaryMatrix).charpoly) ≠ 0 :=
    mul_ne_zero (monic_X_sub_C (1 : ℝ)).ne_zero (Matrix.charpoly_monic _).ne_zero
  have hne₂ : (X : ℝ[X]) * κ.transitionMatrix.charpoly ≠ 0 :=
    mul_ne_zero X_ne_zero (Matrix.charpoly_monic _).ne_zero
  have hrm := congrArg (rootMultiplicity (1 : ℝ)) hchar
  rw [rootMultiplicity_mul hne₁, rootMultiplicity_mul hne₂,
    show (X - 1 : ℝ[X]) = X - C 1 by simp, rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero heval, rootMultiplicity_eq_zero (by simp), zero_add, add_zero] at hrm
  exact hrm.symm

/-- **Eigenvalue formula for Kemeny's constant.** For an irreducible Markov kernel `κ` and any
probability measure `π`, `1` is a simple root of `χ_P` and the trace of the fundamental matrix
`Z = (1 - P + Π)⁻¹ - Π` equals `∑ (1 - λ)⁻¹` over the complex roots `λ` of `χ_P` with one copy
of `1` removed. -/
theorem trace_fundamentalMatrix_eq_sum_roots (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (π : Measure S) [IsProbabilityMeasure π] :
    κ.transitionMatrix.charpoly.rootMultiplicity 1 = 1 ∧
      ((κ.fundamentalMatrix π).trace : ℂ) =
        (((κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map
          fun z ↦ (1 - z)⁻¹).sum := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  refine ⟨rootMultiplicity_one_charpoly_transitionMatrix κ, ?_⟩
  set P := κ.transitionMatrix
  set Q := π.stationaryMatrix
  set M := 1 - P + Q
  have hunit : IsUnit M := isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  have hroots_sub :
      ((P - Q).charpoly.map (algebraMap ℝ ℂ)).roots =
        0 ::ₘ (P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1 := by
    have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (charpoly_sub_stationaryMatrix κ π)
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one] at hmap
    have hr := congrArg Polynomial.roots hmap
    rw [show (X - 1 : ℂ[X]) = X - C 1 by simp,
      roots_mul (mul_ne_zero (monic_X_sub_C (1 : ℂ)).ne_zero
        ((Matrix.charpoly_monic _).map _).ne_zero),
      roots_mul (mul_ne_zero X_ne_zero ((Matrix.charpoly_monic _).map _).ne_zero),
      roots_X_sub_C, roots_X, Multiset.singleton_add, Multiset.singleton_add] at hr
    simpa [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (zero_ne_one (α := ℂ))] using
      congrArg (fun s : Multiset ℂ ↦ s.erase 1) hr
  have hroots_M :
      (M.charpoly.map (algebraMap ℝ ℂ)).roots =
        1 ::ₘ ((P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map (fun z ↦ 1 - z) := by
    have hM_eq : M = 1 - (P - Q) := by simp [M, sub_eq_add_neg, add_comm, add_left_comm]
    have hM_aeval : M.map (algebraMap ℝ ℂ) =
        aeval ((P - Q).map (algebraMap ℝ ℂ)) (1 - X : ℂ[X]) := by
      rw [hM_eq]; simp [Matrix.map_sub, Matrix.map_one]
    have hmap_eq :
        (0 ::ₘ (P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map
          (fun μ : ℂ ↦ X - C (eval μ (1 - X : ℂ[X]))) =
        ((0 ::ₘ (P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map
          (fun μ : ℂ ↦ 1 - μ)).map (fun a : ℂ ↦ X - C a) := by
      simp [Multiset.map_map]
    rw [← Matrix.charpoly_map, hM_aeval,
      Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
      Matrix.charpoly_map, hroots_sub, hmap_eq, Polynomial.roots_multiset_prod_X_sub_C]
    simp
  let g : Matrix.GeneralLinearGroup S ℝ := hunit.unit
  have hg : (g : Matrix S S ℝ) = M := hunit.unit_spec
  have hginv : (↑g⁻¹ : Matrix S S ℝ) = M⁻¹ :=
    (Matrix.inv_eq_left_inv (by rw [← hg]; exact Units.inv_mul g)).symm
  have htrace_inv : ((M⁻¹).trace : ℂ) =
      1 + (((P.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).map fun z ↦ (1 - z)⁻¹).sum := by
    have htr : ((M⁻¹).trace : ℂ) = (M⁻¹.map (algebraMap ℝ ℂ)).trace := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr, Matrix.trace_eq_sum_roots_charpoly, Matrix.charpoly_map, ← hginv,
      ← aroots_def, Matrix.GeneralLinearGroup.aroots_charpoly_inv, aroots_def, hg, hroots_M]
    simp [Multiset.map_map]
  have htrace_Q : Q.trace = 1 := by simp [Matrix.trace, Q]
  rw [fundamentalMatrix_def, Matrix.trace_sub, Complex.ofReal_sub, htrace_inv, htrace_Q]
  simp

omit [Fintype S] in
/-- If a Markov kernel moves deterministically by a permutation `σ`, its transition matrix is the
permutation matrix of `σ`. -/
theorem transitionMatrix_eq_permMatrix_of_forall_apply_singleton_eq_one (κ : Kernel S S)
    [IsMarkovKernel κ] {σ : Equiv.Perm S} (hσ : ∀ x, κ x {σ x} = 1) :
    κ.transitionMatrix = σ.permMatrix ℝ := by
  ext x y
  rw [transitionMatrix_apply, measureReal_def, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_apply]
  by_cases hy : y = σ x
  · subst hy
    simp [hσ x]
  · have hzero : κ x {y} = 0 := by
      have hle : κ x {σ x} + κ x {y} ≤ 1 := by
        calc κ x {σ x} + κ x {y} = κ x ({σ x} ∪ {y}) :=
              (measure_union (Set.disjoint_singleton.mpr (Ne.symm hy))
                (measurableSet_singleton y)).symm
          _ ≤ κ x Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      rw [hσ x] at hle
      exact le_antisymm
        (ENNReal.le_of_add_le_add_left ENNReal.one_ne_top (by simpa using hle)) bot_le
    simp [hzero, hy]

omit [MeasurableSingletonClass S] in
/-- The absolute value of the determinant of a transition matrix is at most the sum of its
permutation diagonals. -/
theorem abs_det_transitionMatrix_le_sum_perm (κ : Kernel S S) :
    |κ.transitionMatrix.det| ≤ ∑ σ : Equiv.Perm S, ∏ x, κ.transitionMatrix x (σ x) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm S, Equiv.Perm.sign σ • ∏ x, κ.transitionMatrix (σ x) x|
      ≤ ∑ σ : Equiv.Perm S, |Equiv.Perm.sign σ • ∏ x, κ.transitionMatrix (σ x) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm S, ∏ x, κ.transitionMatrix (σ x) x := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hnn : 0 ≤ ∏ x, κ.transitionMatrix (σ x) x :=
          Finset.prod_nonneg fun x _ ↦ transitionMatrix_nonneg κ (σ x) x
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simp only [h, one_smul, abs_of_nonneg hnn]
        · rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, abs_neg,
            abs_of_nonneg hnn]
    _ = ∑ σ : Equiv.Perm S, ∏ x, κ.transitionMatrix x (σ x) :=
        Fintype.sum_equiv (Equiv.inv (Equiv.Perm S)) _ _ fun σ ↦
          Fintype.prod_equiv σ _ _ fun x ↦ by simp

/-- A finite Markov kernel has `|P.det| = 1` if and only if it moves deterministically by a
permutation of the state space. -/
theorem abs_det_transitionMatrix_eq_one_iff (κ : Kernel S S) [IsMarkovKernel κ] :
    |κ.transitionMatrix.det| = 1 ↔ ∃ σ : Equiv.Perm S, ∀ x, κ x {σ x} = 1 := by
  refine ⟨fun hdet ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · set P := κ.transitionMatrix
    have hprod_nn (f : S → S) : 0 ≤ ∏ x, P x (f x) :=
      Finset.prod_nonneg fun x _ ↦ transitionMatrix_nonneg κ x (f x)
    have hsum_all : ∑ f : S → S, ∏ x, P x (f x) = 1 := by
      rw [← Fintype.prod_sum (fun x y ↦ P x y)]
      exact Finset.prod_eq_one fun x _ ↦ sum_transitionMatrix_apply κ x
    have hsum_perm : ∑ σ : Equiv.Perm S, ∏ x, P x (σ x) = 1 := by
      have hle₂ : ∑ σ : Equiv.Perm S, ∏ x, P x (σ x) ≤ ∑ f : S → S, ∏ x, P x (f x) := by
        rw [← Finset.sum_image (f := fun f : S → S ↦ ∏ x, P x (f x))
          (g := (DFunLike.coe : Equiv.Perm S → S → S)) (fun _ _ _ _ h ↦ DFunLike.coe_injective h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ ↦ hprod_nn f
      exact le_antisymm (hle₂.trans_eq hsum_all) (hdet ▸ abs_det_transitionMatrix_le_sum_perm κ)
    have hnonbij (f : S → S) (hf : ¬ Function.Bijective f) : ∏ x, P x (f x) = 0 := by
      have hmem : f ∉ Finset.univ.image (DFunLike.coe : Equiv.Perm S → S → S) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun σ hσ ↦ hf (hσ ▸ σ.bijective)
      have hadd := Finset.sum_sdiff (Finset.subset_univ
        (Finset.univ.image (DFunLike.coe : Equiv.Perm S → S → S)))
        (f := fun g : S → S ↦ ∏ x, P x (g x))
      rw [Finset.sum_image (fun _ _ _ _ h ↦ DFunLike.coe_injective h), hsum_perm, hsum_all] at hadd
      exact (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ hprod_nn g).mp (by linarith) f
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hmem⟩)
    obtain ⟨σ, hσpos⟩ : ∃ σ : Equiv.Perm S, 0 < ∏ x, P x (σ x) := by
      by_contra! hle; linarith [Finset.sum_nonpos fun σ (_ : σ ∈ Finset.univ) ↦ hle σ]
    have hσentry (x : S) : 0 < P x (σ x) := by
      by_contra! hx
      have hx0 : P x (σ x) = 0 := le_antisymm hx (transitionMatrix_nonneg κ x (σ x))
      linarith [Finset.prod_eq_zero (f := fun z ↦ P z (σ z)) (Finset.mem_univ x) hx0]
    refine ⟨σ, fun x ↦ ?_⟩
    have hzero (y : S) (hy : y ≠ σ x) : P x y = 0 := by
      let f : S → S := Function.update σ x y
      have hne : σ.symm y ≠ x := fun h ↦ hy (by rw [← h, Equiv.apply_symm_apply])
      have hf0 : ∏ z, P z (f z) = 0 := hnonbij f fun hbij ↦
        hne (hbij.1 (by simp [f, Function.update_of_ne hne]))
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)] at hf0
      have hrest : ∏ z ∈ Finset.univ.erase x, P z (f z) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun z hz ↦ by
          simpa [f, Function.update_of_ne (Finset.mem_erase.mp hz).1] using (hσentry z).ne'
      simpa [f] using (mul_eq_zero.mp hf0).resolve_right hrest
    have hP1 : P x (σ x) = 1 := by
      have hsum := sum_transitionMatrix_apply κ x
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (σ x)),
        Finset.sum_eq_zero fun y hy ↦ hzero y (Finset.mem_erase.mp hy).1, add_zero] at hsum
      exact hsum
    rw [← ENNReal.toReal_eq_one_iff]
    simpa [P, transitionMatrix_apply, measureReal_def] using hP1
  · rw [transitionMatrix_eq_permMatrix_of_forall_apply_singleton_eq_one κ hσ,
      Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- For an irreducible Markov kernel on a nonempty finite state space, `1` has multiplicity `1`
in the multiset of complex roots of `χ_P`. -/
theorem count_one_roots_charpoly_transitionMatrix [Nonempty S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    ((κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots).count 1 = 1 := by
  let π : Measure S := Measure.dirac (Classical.arbitrary S)
  set P := κ.transitionMatrix
  have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (charpoly_sub_stationaryMatrix κ π)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one] at hmap
  have hneL : ((X - 1 : ℂ[X]) * (P - π.stationaryMatrix).charpoly.map (algebraMap ℝ ℂ)) ≠ 0 :=
    mul_ne_zero (monic_X_sub_C (1 : ℂ)).ne_zero ((Matrix.charpoly_monic _).map _).ne_zero
  have hneR : (X : ℂ[X]) * P.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    mul_ne_zero X_ne_zero ((Matrix.charpoly_monic _).map _).ne_zero
  have hr := congrArg (fun p : ℂ[X] ↦ p.roots.count 1) hmap
  rw [roots_mul hneL, roots_mul hneR, show (X - 1 : ℂ[X]) = X - C 1 by simp,
    roots_X_sub_C, roots_X, Multiset.singleton_add, Multiset.singleton_add,
    Multiset.count_cons_self, Multiset.count_cons_of_ne one_ne_zero] at hr
  have hnot1 : (1 : ℂ) ∉ ((P - π.stationaryMatrix).charpoly.map (algebraMap ℝ ℂ)).roots := by
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero, Polynomial.IsRoot,
      ← map_one (algebraMap ℝ ℂ), Polynomial.eval_map_apply, ← _root_.map_zero (algebraMap ℝ ℂ),
      (algebraMap ℝ ℂ).injective.eq_iff, Matrix.eval_charpoly]
    have heq : Matrix.scalar S (1 : ℝ) - (P - π.stationaryMatrix) =
        1 - P + π.stationaryMatrix := by simp [sub_eq_add_neg, add_comm, add_left_comm]
    rw [heq]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π)).ne_zero
  rw [Multiset.count_eq_zero.mpr hnot1] at hr
  exact hr.symm

/-- For any finite Markov kernel `κ`, `|det P| = 1` if and only if every complex root of `χ_P`
has modulus `1`. -/
theorem abs_det_transitionMatrix_eq_one_iff_forall_norm_eq_one (κ : Kernel S S) [IsMarkovKernel κ] :
    |κ.transitionMatrix.det| = 1 ↔
      ∀ z ∈ (κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots, ‖z‖ = 1 := by
  set P := κ.transitionMatrix
  set R := (P.charpoly.map (algebraMap ℝ ℂ)).roots
  have hnorm_le (z : ℂ) (hz : z ∈ R) : ‖z‖ ≤ 1 := by
    apply norm_le_one_of_mem_spectrum (κ := κ)
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
    exact Polynomial.isRoot_of_mem_roots hz
  have hdet_prod : |P.det| = (R.map fun z ↦ ‖z‖).prod := by
    have hd : (P.det : ℂ) = R.prod := by
      rw [← Complex.coe_algebraMap, RingHom.map_det (algebraMap ℝ ℂ) P, RingHom.mapMatrix_apply,
        Matrix.det_eq_prod_roots_charpoly (A := P.map (algebraMap ℝ ℂ)), Matrix.charpoly_map]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hd]
    clear hd
    induction R using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  rw [hdet_prod]
  refine ⟨fun hprod z hzR ↦ ?_, fun hall ↦ Multiset.prod_eq_one fun r hr ↦ ?_⟩
  · have hpm := congrArg (fun s : Multiset ℂ ↦ (s.map fun w ↦ ‖w‖).prod) (Multiset.cons_erase hzR)
    rw [hprod, Multiset.map_cons, Multiset.prod_cons] at hpm
    have hrest_le : (R.erase z |>.map fun w ↦ ‖w‖).prod ≤ 1 := by
      suffices ∀ s : Multiset ℂ, (∀ w ∈ s, ‖w‖ ≤ 1) → (s.map fun w ↦ ‖w‖).prod ≤ 1 from
        this (R.erase z) fun w hw ↦ hnorm_le w (Multiset.mem_of_mem_erase hw)
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hall
        simp only [Multiset.map_cons, Multiset.prod_cons]
        have ha : ‖a‖ ≤ 1 := hall a (Multiset.mem_cons_self a s)
        have hs : (s.map fun w ↦ ‖w‖).prod ≤ 1 := ih fun w hw ↦ hall w (Multiset.mem_cons_of_mem hw)
        have hnn : 0 ≤ (s.map fun w ↦ ‖w‖).prod := Multiset.prod_nonneg fun r hr ↦ by
          obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg w
        exact (mul_le_mul_of_nonneg_right ha hnn).trans (by rwa [one_mul])
    have h1 : ‖z‖ * (R.erase z |>.map fun w ↦ ‖w‖).prod ≤ ‖z‖ * 1 :=
      mul_le_mul_of_nonneg_left hrest_le (norm_nonneg z)
    exact le_antisymm (hnorm_le z hzR) (by linarith)
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
    exact hall z hz

/-- Every complex characteristic root `z ≠ 1` of a finite Markov kernel satisfies
`1 / 2 ≤ Re ((1 - z)⁻¹)`, with equality if and only if `‖z‖ = 1`. -/
theorem one_half_le_re_inv_one_sub_of_mem_roots_charpoly (κ : Kernel S S) [IsMarkovKernel κ]
    {z : ℂ} (hz : z ∈ (κ.transitionMatrix.charpoly.map (algebraMap ℝ ℂ)).roots) (hz1 : z ≠ 1) :
    (1 / 2 : ℝ) ≤ ((1 - z)⁻¹).re ∧ ((1 / 2 : ℝ) = ((1 - z)⁻¹).re ↔ ‖z‖ = 1) := by
  have hle : ‖z‖ ≤ 1 := norm_le_one_of_mem_spectrum (κ := κ) <| by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
    exact Polynomial.isRoot_of_mem_roots hz
  have hns : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hpos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1.symm)
  refine ⟨?_, ?_⟩
  · rw [Complex.inv_re, Complex.sub_re, Complex.one_re, div_le_div_iff₀ two_pos hpos, one_mul]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub] at hns ⊢
    nlinarith
  · rw [Complex.inv_re, Complex.sub_re, Complex.one_re, eq_comm,
      div_eq_div_iff hpos.ne' two_ne_zero, one_mul, ← sq_eq_sq₀ (norm_nonneg z) zero_le_one,
      one_pow, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub]
    constructor <;> intro h <;> linarith

/-- **Hunter's lower bound on Kemeny's constant.** For an irreducible Markov kernel `κ` on a finite
state space `S` and any probability measure `π`, `((Fintype.card S : ℝ) - 1) / 2 ≤ Z.trace`, with
equality if and only if `κ` moves deterministically by a permutation of `S`. -/
theorem card_sub_one_div_two_le_trace (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (π : Measure S) [IsProbabilityMeasure π] :
    ((Fintype.card S : ℝ) - 1) / 2 ≤ (κ.fundamentalMatrix π).trace ∧
      (((Fintype.card S : ℝ) - 1) / 2 = (κ.fundamentalMatrix π).trace ↔
        ∃ σ : Equiv.Perm S, ∀ x, κ x {σ x} = 1) := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  obtain ⟨_, htrace⟩ := trace_fundamentalMatrix_eq_sum_roots κ π
  set P := κ.transitionMatrix
  set R := (P.charpoly.map (algebraMap ℝ ℂ)).roots
  set R' := R.erase 1
  have h1_count : R.count 1 = 1 := count_one_roots_charpoly_transitionMatrix κ
  have h1_mem : (1 : ℂ) ∈ R := Multiset.count_pos.mp (by omega)
  have h1_notMem : (1 : ℂ) ∉ R' := fun h ↦ by
    have hc1 : R'.count 1 = R.count 1 - 1 := Multiset.count_erase_self 1 R
    have hc2 := Multiset.count_pos.mpr h; omega
  have hre (z : ℂ) (hz : z ∈ R') := one_half_le_re_inv_one_sub_of_mem_roots_charpoly κ
    (Multiset.mem_of_mem_erase hz) (fun h ↦ h1_notMem (h ▸ hz))
  have htrace_re : (κ.fundamentalMatrix π).trace = (R'.map fun z ↦ ((1 - z)⁻¹).re).sum := by
    have hre_sum (s : Multiset ℂ) : s.sum.re = (s.map Complex.re).sum :=
      AddMonoidHom.map_multiset_sum Complex.reAddGroupHom s
    rw [← Complex.ofReal_re (κ.fundamentalMatrix π).trace, htrace, hre_sum, Multiset.map_map]
    rfl
  have hcard_cast : ((Fintype.card S : ℝ) - 1) / 2 = (R'.map fun _ ↦ (1 / 2 : ℝ)).sum := by
    have hcardR : R.card = Fintype.card S := by
      rw [IsAlgClosed.card_roots_eq_natDegree (p := P.charpoly.map (algebraMap ℝ ℂ)),
        (Matrix.charpoly_monic P).natDegree_map, Matrix.charpoly_natDegree_eq_dim]
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      Multiset.card_erase_of_mem h1_mem, hcardR, Nat.pred_eq_sub_one,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    ring
  refine ⟨by rw [hcard_cast, htrace_re]; exact Multiset.sum_map_le_sum_map _ _ (hre · · |>.1), ?_⟩
  rw [hcard_cast, htrace_re, ← abs_det_transitionMatrix_eq_one_iff,
    abs_det_transitionMatrix_eq_one_iff_forall_norm_eq_one]
  have hsum_eq : (R'.map fun _ ↦ (1 / 2 : ℝ)).sum = (R'.map fun z ↦ ((1 - z)⁻¹).re).sum ↔
      ∀ z ∈ R', (1 / 2 : ℝ) = ((1 - z)⁻¹).re := by
    suffices ∀ s : Multiset ℂ, (∀ z ∈ s, (1 / 2 : ℝ) ≤ ((1 - z)⁻¹).re) →
        ((s.map fun _ ↦ (1 / 2 : ℝ)).sum = (s.map fun z ↦ ((1 - z)⁻¹).re).sum ↔
          ∀ z ∈ s, (1 / 2 : ℝ) = ((1 - z)⁻¹).re) from this R' fun z hz ↦ (hre z hz).1
    intro s; induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hall
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_cons, forall_eq_or_imp]
      have ha := hall a (Multiset.mem_cons_self a s)
      have hs : (s.map fun _ ↦ (1 / 2 : ℝ)).sum ≤ (s.map fun z ↦ ((1 - z)⁻¹).re).sum :=
        Multiset.sum_map_le_sum_map _ _ fun z hz ↦ hall z (Multiset.mem_cons_of_mem hz)
      have ih' := ih fun z hz ↦ hall z (Multiset.mem_cons_of_mem hz)
      exact ⟨fun h ↦ ⟨by linarith, ih'.mp (by linarith)⟩, fun ⟨h1, h2⟩ ↦ by rw [ih'.mpr h2, h1]⟩
  rw [hsum_eq]
  refine ⟨fun heq z hz ↦ ?_, fun hall z hz ↦
    (hre z hz).2.mpr (hall z (Multiset.mem_of_mem_erase hz))⟩
  by_cases hz1 : z = 1
  · simp [hz1]
  · exact (hre z ((Multiset.mem_erase_of_ne hz1).mpr hz)).2.mp
      (heq z ((Multiset.mem_erase_of_ne hz1).mpr hz))

end ProbabilityTheory.Kernel
