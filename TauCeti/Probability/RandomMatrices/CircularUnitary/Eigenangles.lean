/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple
public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.Probability.RandomMatrices.CircularUnitary.Weyl
import TauCeti.Analysis.Matrix.SpectralMeasure.Continuous
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Probability.Determinantal.Correlation

/-!
# The eigenangles of a Haar unitary matrix

The circular unitary ensemble of size `n` is a random matrix `U` with the Haar probability law of
`U(n)`. Its eigenvalues are `e^{iθⱼ}` for angles `θⱼ ∈ [0, 2π)`, and by Weyl's integration formula
(`TauCeti.map_haarProb_unitaryGroup_of_conj_eq`) every statistic of `U` that does not change under
conjugation has the law of the same statistic of `diag(e^{iθ₁}, …, e^{iθₙ})` for `θ` with density
`((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²`. This file applies the formula to the eigenvalues.

The eigenangles of a complex matrix `A` are the arguments in `[0, 2π)` of the roots of its
characteristic polynomial, with algebraic multiplicity. They have no canonical order, so they are
recorded as a point measure on `ℝ`, `Matrix.eigenanglePointMeasure A`. For a Haar unitary matrix
this random point measure is the determinantal point process with the CUE kernel
`Kₙ(θ, ψ) = (2π)⁻¹ ∑_{k<n} e^{ik(θ-ψ)}`. In particular the number of eigenvalues in a Borel set
`A ⊆ ℂ` has the generating function `det (1 + (z - 1) T)`, and `A` contains no eigenvalue with
probability `det (1 - T)`, for the Toeplitz matrix `T` of the Fourier coefficients of the set of
angles `θ` with `e^{iθ} ∈ A`.

## Main definitions

* `Matrix.eigenanglePointMeasure`: the point measure of the eigenangles of a complex matrix.

## Main results

* `Matrix.measurable_eigenanglePointMeasure`, `Matrix.count_eigenanglePointMeasure`: the eigenangle
  point measure is a measurable function of the matrix, and counts characteristic roots.
* `TauCeti.Probability.map_eigenanglePointMeasure_haarProb`: the eigenangles of a Haar unitary
  matrix have the law of `∑ⱼ δ_{θⱼ}` under the CUE eigenangle density.
* `TauCeti.Probability.isDeterminantal_eigenanglePointMeasure_haarProb`: the eigenangles of a Haar
  unitary matrix are a determinantal point process with the CUE kernel.
* `TauCeti.Probability.map_card_filter_roots_charpoly_haarProb`: the law of the number of
  eigenvalues in a Borel set.
* `TauCeti.Probability.integral_pow_card_filter_roots_charpoly_haarProb`,
  `TauCeti.Probability.measureReal_haarProb_disjoint_spectrum`: its generating function and the gap
  probabilities, as Toeplitz determinants.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Proposition 4.1.6.
* F. J. Dyson, *Statistical theory of the energy levels of complex systems. I*, J. Math. Phys. 3
  (1962), 140–156.
-/

public section

noncomputable section

open Complex Matrix Matrix.UnitaryGroup MeasureTheory TauCeti TauCeti.Probability

namespace Matrix

section EigenanglePointMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **eigenangle point measure** of a complex square matrix `A`: the point measure on `ℝ` with
an atom at the argument in `[0, 2π)` of each root of the characteristic polynomial of `A`, counted
with algebraic multiplicity. -/
def eigenanglePointMeasure (A : Matrix ι ι ℂ) : PointMeasure ℝ :=
  (A.charpoly.roots.map fun z ↦ PointMeasure.dirac (toIcoMod Real.two_pi_pos 0 (arg z))).sum

/-- The defining formula of the eigenangle point measure. -/
theorem eigenanglePointMeasure_def (A : Matrix ι ι ℂ) :
    A.eigenanglePointMeasure = (A.charpoly.roots.map fun z ↦
      PointMeasure.dirac (toIcoMod Real.two_pi_pos 0 (arg z))).sum := (rfl)

/-- The number of eigenangles of `A` in a set `B` is the number of roots of the characteristic
polynomial of `A` with argument in `B`, counted with algebraic multiplicity. -/
theorem count_eigenanglePointMeasure (A : Matrix ι ι ℂ) (B : Set ℝ)
    [DecidablePred fun z ↦ toIcoMod Real.two_pi_pos 0 (arg z) ∈ B] :
    A.eigenanglePointMeasure.count B =
      (A.charpoly.roots.filter fun z ↦ toIcoMod Real.two_pi_pos 0 (arg z) ∈ B).card := by
  classical
  rw [PointMeasure.count_eq_iff, eigenanglePointMeasure_def, ENat.toENNReal_coe,
    ← PointMeasure.toMeasureAddMonoidHom_apply, map_multiset_sum, Multiset.map_map]
  have h := Multiset.measure_apply_sum_map_dirac
    (A.charpoly.roots.map fun z ↦ toIcoMod Real.two_pi_pos 0 (arg z)) B
  simpa only [Multiset.map_map, Multiset.filter_map, Multiset.card_map, Function.comp_def,
    PointMeasure.toMeasureAddMonoidHom_apply, PointMeasure.toMeasure_dirac] using h

/-- Conjugating a matrix by an invertible matrix does not change its eigenangles. -/
@[simp]
theorem eigenanglePointMeasure_units_conj (M : (Matrix ι ι ℂ)ˣ) (A : Matrix ι ι ℂ) :
    (M.val * A * M.val⁻¹).eigenanglePointMeasure = A.eigenanglePointMeasure := by
  rw [eigenanglePointMeasure_def, eigenanglePointMeasure_def, charpoly_units_conj]

/-- The total number of eigenangles is the size of the matrix. -/
@[simp]
theorem count_univ_eigenanglePointMeasure (A : Matrix ι ι ℂ) :
    A.eigenanglePointMeasure.count Set.univ = Fintype.card ι := by
  classical
  rw [count_eigenanglePointMeasure]
  simp [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]

/-- The eigenangle point measure depends measurably on the matrix. -/
@[fun_prop]
theorem measurable_eigenanglePointMeasure :
    Measurable (eigenanglePointMeasure : Matrix ι ι ℂ → PointMeasure ℝ) := by
  classical
  refine PointMeasure.measurable_iff_count.2 fun B hB ↦ ?_
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hm : Measurable fun z : ℂ ↦ toIcoMod Real.two_pi_pos 0 (arg z) :=
    (measurePreserving_toIcoMod_restrict_Ioc (T := 2 * Real.pi) 0 0).measurable.comp measurable_arg
  simp_rw [count_eigenanglePointMeasure]
  exact (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℕ∞))).comp
    (measurable_card_filter_roots_charpoly (hm hB))

end EigenanglePointMeasure

end Matrix

namespace TauCeti.Probability

variable {n : ℕ}

/-- For `θ ∈ [0, 2π)`, the argument of `e^{iθ}` in `[0, 2π)` is `θ`. -/
private theorem toIcoMod_arg_exp_mul_I {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    toIcoMod Real.two_pi_pos 0 (arg (exp (θ * I))) = θ := by
  rw [arg_exp_mul_I, toIcoMod_toIocMod, toIcoMod_eq_self, zero_add]
  exact hθ

/-- The eigenangles of `diag(e^{iθ})`, for `θ ∈ [0, 2π) ^ n`, are the entries of `θ`. -/
theorem eigenanglePointMeasure_unitaryTorusHom_circleExp {θ : Fin n → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) :
    (unitaryTorusHom (Fin n) (fun j ↦ Circle.exp (θ j)) :
      Matrix (Fin n) (Fin n) ℂ).eigenanglePointMeasure = PointMeasure.ofTuple θ := by
  rw [coe_unitaryTorusHom, eigenanglePointMeasure_def, roots_charpoly_diagonal, Multiset.map_map,
    PointMeasure.ofTuple_def, Finset.sum]
  simp only [Function.comp_def, Circle.coe_exp, toIcoMod_arg_exp_mul_I (hθ _)]

/-- **The CUE eigenangle density defines a determinantal point process**: under the density
`((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²` on `[0, 2π) ^ n`, the point measure `∑ⱼ δ_{θⱼ}` is a
determinantal point process with the CUE kernel, for Lebesgue measure on `[0, 2π)`. -/
theorem isDeterminantal_ofTuple_determinantalEnsemble_cueFunction (n : ℕ) :
    IsDeterminantal (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ cueFunction k)) PointMeasure.ofTuple (cueKernel n)
      (volume.restrict (Set.Ico 0 (2 * Real.pi))) := by
  have hk : cueKernel n = finiteRankKernel fun k : Fin n ↦ cueFunction k :=
    funext₂ (cueKernel_def n)
  rw [hk]
  exact isDeterminantal_determinantalEnsemble (fun k ↦ (continuous_cueFunction k).measurable)
    (fun k ↦ memLp_two_cueFunction k)
    fun i j ↦ by simpa [Fin.val_inj] using integral_cueFunction_mul_conj i j

/-- Conjugation in the unitary group does not change the characteristic polynomial. -/
private theorem charpoly_coe_conj (U V : unitaryGroup (Fin n) ℂ) :
    ((V * U * V⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).charpoly =
      (U : Matrix (Fin n) (Fin n) ℂ).charpoly := by
  have h1 : ((V⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * V = 1 :=
    congrArg Subtype.val (inv_mul_cancel V)
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc,
    h1, Matrix.mul_one]

/-- The eigenangle point measure is measurable on the unitary group. -/
private theorem measurable_eigenanglePointMeasure_coe :
    Measurable fun U : unitaryGroup (Fin n) ℂ ↦
      (U : Matrix (Fin n) (Fin n) ℂ).eigenanglePointMeasure :=
  measurable_eigenanglePointMeasure.comp measurable_subtypeVal

/-- The number of eigenvalues in a Borel set is measurable on the unitary group. -/
private theorem measurable_card_filter_roots_charpoly_coe {A : Set ℂ} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] :
    Measurable fun U : unitaryGroup (Fin n) ℂ ↦
      ((U : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.filter (· ∈ A)).card :=
  (measurable_card_filter_roots_charpoly hA).comp measurable_subtypeVal

/-- Under the CUE eigenangle density, all angles lie in `[0, 2π)`. -/
private theorem ae_mem_Ico_determinantalEnsemble_cueFunction (n : ℕ) :
    ∀ᵐ θ ∂determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
      (fun k : Fin n ↦ cueFunction k), ∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [determinantalEnsemble_cueFunction]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  rw [← Measure.restrict_pi_pi]
  exact (ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)).mono fun θ hθ i ↦
    hθ i (Set.mem_univ i)

/-- **The law of the eigenangles of a Haar unitary matrix**: the eigenangle point measure of a
Haar unitary matrix has the law of `∑ⱼ δ_{θⱼ}` for `θ` with the CUE eigenangle density. -/
theorem map_eigenanglePointMeasure_haarProb (n : ℕ) :
    (haarProb (unitaryGroup (Fin n) ℂ)).map
        (fun U : unitaryGroup (Fin n) ℂ ↦
          (U : Matrix (Fin n) (Fin n) ℂ).eigenanglePointMeasure) =
      (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ cueFunction k)).map PointMeasure.ofTuple := by
  rw [map_haarProb_unitaryGroup_of_conj_eq measurable_eigenanglePointMeasure_coe.aemeasurable
    fun U V ↦ by rw [eigenanglePointMeasure_def, charpoly_coe_conj, eigenanglePointMeasure_def]]
  exact Measure.map_congr ((ae_mem_Ico_determinantalEnsemble_cueFunction n).mono fun θ hθ ↦
    eigenanglePointMeasure_unitaryTorusHom_circleExp hθ)

/-- **The eigenangles of a Haar unitary matrix form a determinantal point process** with the CUE
kernel `Kₙ(θ, ψ) = (2π)⁻¹ ∑_{k<n} e^{ik(θ-ψ)}`, for Lebesgue measure on `[0, 2π)`. -/
theorem isDeterminantal_eigenanglePointMeasure_haarProb (n : ℕ) :
    IsDeterminantal (haarProb (unitaryGroup (Fin n) ℂ))
      (fun U ↦ (U : Matrix (Fin n) (Fin n) ℂ).eigenanglePointMeasure) (cueKernel n)
      (volume.restrict (Set.Ico 0 (2 * Real.pi))) := by
  refine (isDeterminantal_map_iff measurable_eigenanglePointMeasure_coe).1 ?_
  have h := (isDeterminantal_ofTuple_determinantalEnsemble_cueFunction n).map
  rw [← map_eigenanglePointMeasure_haarProb] at h
  exact h

/-- **The law of the eigenvalue counts of a Haar unitary matrix**: the number of eigenvalues in a
Borel set `A ⊆ ℂ`, counted with multiplicity, has the law of the number of angles `θⱼ` with
`e^{iθⱼ} ∈ A` under the CUE eigenangle density. -/
theorem map_card_filter_roots_charpoly_haarProb (n : ℕ) {A : Set ℂ} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] :
    (haarProb (unitaryGroup (Fin n) ℂ)).map (fun U : unitaryGroup (Fin n) ℂ ↦
        ((U : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.filter (· ∈ A)).card) =
      (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ cueFunction k)).map
          fun θ ↦ particleCount θ {θ : ℝ | exp (θ * I) ∈ A} := by
  classical
  rw [map_haarProb_unitaryGroup_of_conj_eq
    (measurable_card_filter_roots_charpoly_coe hA).aemeasurable
    fun U V ↦ by rw [charpoly_coe_conj]]
  congr 1
  funext θ
  rw [coe_unitaryTorusHom, roots_charpoly_diagonal, Multiset.filter_map, Multiset.card_map,
    particleCount_def]
  simp only [Function.comp_def, Circle.coe_exp, Set.mem_ofPred_eq, Finset.card_def,
    Finset.filter_val]
  -- The two sides differ only in the decidability instance of the filter.
  congr

/-- **The count generating function of a Haar unitary matrix is a Toeplitz determinant**: for the
number `N(A)` of eigenvalues in a Borel set `A ⊆ ℂ`, counted with multiplicity,
`E z ^ N(A) = det (δⱼₖ + (z - 1) Tⱼₖ)` with `Tⱼₖ = (2π)⁻¹ ∫ e^{i(j-k)θ} dθ` over the `θ ∈ [0, 2π)`
with `e^{iθ} ∈ A`. -/
theorem integral_pow_card_filter_roots_charpoly_haarProb (n : ℕ) {A : Set ℂ}
    (hA : MeasurableSet A) [DecidablePred (· ∈ A)] (z : ℂ) :
    ∫ U, z ^ ((U : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.filter (· ∈ A)).card
        ∂haarProb (unitaryGroup (Fin n) ℂ) =
      det (1 + (z - 1) • Matrix.of fun j k : Fin n ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in {θ : ℝ | exp (θ * I) ∈ A} ∩ Set.Ico 0 (2 * Real.pi),
          exp (((j : ℤ) - k : ℤ) * θ * I)) := by
  have hB : MeasurableSet {θ : ℝ | exp (θ * I) ∈ A} :=
    (Continuous.measurable (by fun_prop : Continuous fun θ : ℝ ↦ exp (θ * I))) hA
  rw [← integral_pow_particleCount_determinantalEnsemble_cueFunction n hB.nullMeasurableSet z,
    ← integral_map (f := fun k ↦ z ^ k)
      (measurable_card_filter_roots_charpoly_coe hA).aemeasurable .of_discrete,
    map_card_filter_roots_charpoly_haarProb n hA,
    integral_map (aemeasurable_particleCount_determinantalEnsemble hB.nullMeasurableSet)
      .of_discrete]

/-- **Gap probabilities of a Haar unitary matrix are Toeplitz determinants**: no eigenvalue lies in
the Borel set `A ⊆ ℂ` with probability `det (δⱼₖ - Tⱼₖ)`, with `Tⱼₖ = (2π)⁻¹ ∫ e^{i(j-k)θ} dθ` over
the `θ ∈ [0, 2π)` with `e^{iθ} ∈ A`. -/
theorem measureReal_haarProb_disjoint_spectrum (n : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    (haarProb (unitaryGroup (Fin n) ℂ)).real
        {U | Disjoint (spectrum ℂ (U : Matrix (Fin n) (Fin n) ℂ)) A} =
      RCLike.re (det (1 - Matrix.of fun j k : Fin n ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in {θ : ℝ | exp (θ * I) ∈ A} ∩ Set.Ico 0 (2 * Real.pi),
          exp (((j : ℤ) - k : ℤ) * θ * I))) := by
  classical
  have hB : MeasurableSet {θ : ℝ | exp (θ * I) ∈ A} :=
    (Continuous.measurable (by fun_prop : Continuous fun θ : ℝ ↦ exp (θ * I))) hA
  have hset : {U : unitaryGroup (Fin n) ℂ |
      Disjoint (spectrum ℂ (U : Matrix (Fin n) (Fin n) ℂ)) A} =
      (fun U : unitaryGroup (Fin n) ℂ ↦
        ((U : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.filter (· ∈ A)).card) ⁻¹' {0} := by
    ext U
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Multiset.card_eq_zero,
      Multiset.filter_eq_nil, Set.disjoint_left, Set.mem_ofPred_eq,
      mem_spectrum_iff_isRoot_charpoly, Polynomial.mem_roots (charpoly_monic _).ne_zero]
  rw [← measureReal_determinantalEnsemble_cueFunction_particleCount_eq_zero n
    hB.nullMeasurableSet, hset, ← map_measureReal_apply
      (measurable_card_filter_roots_charpoly_coe hA) (measurableSet_singleton 0),
    map_card_filter_roots_charpoly_haarProb n hA,
    map_measureReal_apply (measurable_particleCount hB) (measurableSet_singleton 0)]
  simp only [Set.preimage, Set.mem_singleton_iff]

end TauCeti.Probability
