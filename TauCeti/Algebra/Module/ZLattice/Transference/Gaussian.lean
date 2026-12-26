/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Extend
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.Transference.Ellipsoid

/-!
# Transference with Gaussian integer tests

Let `X` be a complex `ι × κ` matrix, `y ∈ ℂ^ι`, `B ≥ 0`, `ε > 0` and `C ≥ 4 |ι|²`. Suppose that
the real part of `∑ i, p i * y i` lies within `1 / 8` of an integer for every vector `p` of
Gaussian integers with `ε |p i| ≤ C` for all `i` and `B |∑ i, p i * X i j| ≤ C` for all `j`. Then
some `z ∈ ℂ^κ` with `|z j| ≤ B` for all `j` has `y i - (X z) i` within `ε` of a Gaussian integer
for every `i` (`Matrix.exists_forall_norm_le_forall_norm_sub_mulVec_sub_le_of_forall_re`). In
particular this holds when `∑ i, p i * y i = 0` for every such `p`
(`Matrix.exists_forall_norm_le_forall_norm_sub_mulVec_sub_le_of_forall_sum_eq_zero`). This is a
quantitative Kronecker theorem: `y` is approximated by the image under `X` of a bounded vector,
modulo the Gaussian integers, unless some small integral relation detects that it is not.

The statement is transference along a linear surjection
(`ZLattice.exists_mem_sub_eq_apply_norm_le_of_forall_dual`) for the map
`A (u, u') = ε u + B X u'` from `ℂ^ι × ℂ^κ`, with its real Euclidean structure, onto `ℂ^ι`, seen
as a real vector space of dimension `2 |ι|`, and for the subgroup of Gaussian integer vectors.
A real linear form on `ℂ^ι` that is integral on the Gaussian integer vectors is
`v ↦ re (∑ i, p i * v i)` for a Gaussian integer vector `p`
(`Module.Dual.exists_gaussianInt_forall_apply_eq_re_sum`). Evaluating such a form along `A` at the
basis vectors of `ℂ^ι × ℂ^κ` shows that a form with `‖f ∘ A‖ ≤ C` passes the tests above.
-/

public section

open Complex ComplexConjugate

namespace Module.Dual

variable {ι : Type*} [Fintype ι]

/-- A real linear form on `ℂ^ι` that takes integer values on the vectors of Gaussian integers is
`v ↦ re (∑ i, p i * v i)` for a vector `p` of Gaussian integers: `p i` is the value at the `i`-th
basis vector of the complex linear form `Module.Dual.extendRCLike f` with real part `f`. -/
theorem exists_gaussianInt_forall_apply_eq_re_sum (f : Dual ℝ (ι → ℂ))
    (hf : ∀ g : ι → GaussianInt, ∃ k : ℤ, f (fun i ↦ (g i : ℂ)) = k) :
    ∃ p : ι → GaussianInt, ∀ v, f v = (∑ i, (p i : ℂ) * v i).re := by
  classical
  have hint (i : ι) (w : GaussianInt) : ∃ k : ℤ, f (fun j ↦ if i = j then (w : ℂ) else 0) = k := by
    simpa [apply_ite] using hf fun j ↦ if i = j then w else 0
  choose a ha using fun i ↦ hint i 1
  choose b hb using fun i ↦ hint i ⟨0, 1⟩
  refine ⟨fun i ↦ ⟨a i, -b i⟩, fun v ↦ ?_⟩
  rw [← re_extendRCLike_apply (𝕜 := ℂ), LinearMap.pi_apply_eq_sum_univ]
  refine congrArg re (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hai := ha i
  have hbi := hb i
  simp only [GaussianInt.toComplex_one, GaussianInt.toComplex_def', Int.cast_zero, zero_add,
    Int.cast_one, one_mul] at hai hbi
  have hI : (I • fun j ↦ if i = j then (1 : ℂ) else 0) = fun j ↦ if i = j then I else 0 := by
    ext j
    simp
  rw [smul_eq_mul, mul_comm, extendRCLike_apply, RCLike.I_to_complex, hI, hai, hbi,
    GaussianInt.toComplex_def']
  push_cast
  ring

end Module.Dual

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {ε B C : ℝ}

/-- The complex linear map `(u, u') ↦ ε u + B X u'` from `ℂ^ι × ℂ^κ`, with its Euclidean
structure, to `ℂ^ι`. -/
private noncomputable def gaussianTransferenceMap (X : Matrix ι κ ℂ) (ε B : ℝ) :
    EuclideanSpace ℂ (ι ⊕ κ) →ₗ[ℂ] ι → ℂ :=
  ((ε : ℂ) • LinearMap.funLeft ℂ ℂ Sum.inl +
      (B : ℂ) • X.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr) ∘ₗ
    (WithLp.linearEquiv 2 ℂ ((ι ⊕ κ) → ℂ)).toLinearMap

omit [Fintype ι] in
private theorem gaussianTransferenceMap_apply (X : Matrix ι κ ℂ) (ε B : ℝ)
    (u : EuclideanSpace ℂ (ι ⊕ κ)) (i : ι) :
    gaussianTransferenceMap X ε B u i =
      ε * u (.inl i) + B * (X *ᵥ fun j ↦ u (.inr j)) i := by
  have hinr : LinearMap.funLeft ℂ ℂ Sum.inr u.ofLp = fun j ↦ u (.inr j) := by ext; simp
  simp [gaussianTransferenceMap, WithLp.coe_linearEquiv, hinr]

omit [Fintype ι] in
private theorem gaussianTransferenceMap_surjective (X : Matrix ι κ ℂ) (hε : ε ≠ 0) (B : ℝ) :
    Function.Surjective (gaussianTransferenceMap X ε B) := fun v ↦
  ⟨WithLp.toLp 2 (Sum.elim (fun i ↦ (ε : ℂ)⁻¹ * v i) 0), by
    ext i
    simp [gaussianTransferenceMap_apply, ofReal_ne_zero.mpr hε, ← Pi.zero_def]⟩

/-- If `re (∑ i, p i * (ε u + B X u') i)` is at most `C ‖(u, u')‖` in absolute value for all
`(u, u')`, then `ε |p i| ≤ C`: test at the basis vector `conj (p i)` of the coordinate `i` of
`u`. -/
private theorem mul_norm_le_of_forall_abs_re_sum_le (X : Matrix ι κ ℂ) {p : ι → ℂ}
    (hp : ∀ u, |(∑ i, p i * gaussianTransferenceMap X ε B u i).re| ≤ C * ‖u‖) (i : ι) :
    ε * ‖p i‖ ≤ C := by
  classical
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hp (EuclideanSpace.single (.inl i) 1))
  have hi := hp (EuclideanSpace.single (.inl i) (conj (p i)))
  have hAu : gaussianTransferenceMap X ε B (EuclideanSpace.single (.inl i) (conj (p i))) =
      Pi.single i (ε * conj (p i)) := by
    ext x
    rcases eq_or_ne x i with rfl | hxi <;> simp [gaussianTransferenceMap_apply, ← Pi.zero_def, *]
  rw [hAu, Fintype.sum_eq_single i fun x hx ↦ by simp [hx], Pi.single_eq_same,
    show p i * (ε * conj (p i)) = ((ε * ‖p i‖ ^ 2 : ℝ) : ℂ) by
      rw [ofReal_mul, ← normSq_eq_norm_sq, ← mul_conj]
      ring] at hi
  rw [ofReal_re, PiLp.norm_single, norm_conj] at hi
  rcases (norm_nonneg (p i)).eq_or_lt with h0 | hpos
  · simpa [← h0] using hC
  · nlinarith [le_abs_self (ε * ‖p i‖ ^ 2)]

/-- If `re (∑ i, p i * (ε u + B X u') i)` is at most `C ‖(u, u')‖` in absolute value for all
`(u, u')`, then `B |∑ i, p i * X i j| ≤ C`: test at the basis vector `conj (∑ i, p i * X i j)` of
the coordinate `j` of `u'`. -/
private theorem mul_norm_sum_le_of_forall_abs_re_sum_le (X : Matrix ι κ ℂ) {p : ι → ℂ}
    (hp : ∀ u, |(∑ i, p i * gaussianTransferenceMap X ε B u i).re| ≤ C * ‖u‖) (j : κ) :
    B * ‖∑ i, p i * X i j‖ ≤ C := by
  classical
  set q := ∑ i, p i * X i j
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hp (EuclideanSpace.single (.inr j) 1))
  have hi := hp (EuclideanSpace.single (.inr j) (conj q))
  have hAu : gaussianTransferenceMap X ε B (EuclideanSpace.single (.inr j) (conj q)) =
      fun x ↦ B * (X x j * conj q) := by
    ext x
    simp [gaussianTransferenceMap_apply, ← Pi.single_apply, mulVec_single]
  rw [hAu, show ∑ x, p x * (B * (X x j * conj q)) = ((B * ‖q‖ ^ 2 : ℝ) : ℂ) by
    rw [ofReal_mul, ← normSq_eq_norm_sq, ← mul_conj, ← mul_assoc]
    simp only [q, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring] at hi
  rw [ofReal_re, PiLp.norm_single, norm_conj] at hi
  rcases (norm_nonneg q).eq_or_lt with h0 | hpos
  · simpa [← h0] using hC
  · nlinarith [le_abs_self (B * ‖q‖ ^ 2)]

variable (X : Matrix ι κ ℂ) (y : ι → ℂ) in
/-- **Transference with Gaussian integer tests.** Let `X` be a complex `ι × κ` matrix,
`y ∈ ℂ^ι`, `ε > 0`, `B ≥ 0` and `C ≥ 4 |ι|²`. Suppose that the real part of `∑ i, p i * y i` lies
within `1 / 8` of an integer for every vector `p` of Gaussian integers with `ε |p i| ≤ C` for all
`i` and `B |∑ i, p i * X i j| ≤ C` for all `j`. Then there are `z ∈ ℂ^κ` with `|z j| ≤ B` for all
`j` and a vector `g` of Gaussian integers with `|y i - (X z) i - g i| ≤ ε` for all `i`. -/
theorem exists_forall_norm_le_forall_norm_sub_mulVec_sub_le_of_forall_re (hε : 0 < ε)
    (hB : 0 ≤ B) (hC : 4 * (Fintype.card ι : ℝ) ^ 2 ≤ C)
    (htest : ∀ p : ι → GaussianInt, (∀ i, ε * ‖(p i : ℂ)‖ ≤ C) →
      (∀ j, B * ‖∑ i, (p i : ℂ) * X i j‖ ≤ C) →
      ∃ k : ℤ, |(∑ i, (p i : ℂ) * y i).re - k| ≤ 1 / 8) :
    ∃ z : κ → ℂ, ∃ g : ι → GaussianInt,
      (∀ j, ‖z j‖ ≤ B) ∧ ∀ i, ‖y i - (X *ᵥ z) i - g i‖ ≤ ε := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, 0, fun _ ↦ by simpa using hB, isEmptyElim⟩
  have hC0 : 0 < C := lt_of_lt_of_le (by have := Fintype.card_pos (α := ι); positivity) hC
  -- Transference along `A (u, u') = ε u + B X u'` for the Gaussian integer vectors `L`.
  set A := (gaussianTransferenceMap X ε B).restrictScalars ℝ
  let L : Submodule ℤ (ι → ℂ) :=
    LinearMap.range (LinearMap.compLeft GaussianInt.toComplex.toAddMonoidHom.toIntLinearMap ι)
  have hL (g : ι → GaussianInt) :
      LinearMap.compLeft GaussianInt.toComplex.toAddMonoidHom.toIntLinearMap ι g =
        fun i ↦ (g i : ℂ) := by
    ext i
    simp
  -- A real linear form on `ℂ^ι` integral on `L` is `v ↦ re (∑ i, p i * v i)` for a vector `p` of
  -- Gaussian integers, and `‖f ∘ A‖ ≤ C` makes `p` pass the tests.
  have htest' (f : Module.Dual ℝ (ι → ℂ)) (hfL : ∀ z ∈ L, ∃ k : ℤ, f z = k)
      (hfA : ∀ u, |f (A u)| ≤ C * ‖u‖) : ∃ k : ℤ, |f y - k| ≤ 1 / 8 := by
    obtain ⟨p, hp⟩ := f.exists_gaussianInt_forall_apply_eq_re_sum fun g ↦ hfL _ ⟨g, hL g⟩
    have hfA' (u : EuclideanSpace ℂ (ι ⊕ κ)) :
        |(∑ i, (p i : ℂ) * gaussianTransferenceMap X ε B u i).re| ≤ C * ‖u‖ := by
      simpa only [hp, A, LinearMap.restrictScalars_apply] using hfA u
    rw [hp]
    exact htest p (mul_norm_le_of_forall_abs_re_sum_le X hfA')
      (mul_norm_sum_le_of_forall_abs_re_sum_le X hfA')
  obtain ⟨_, ⟨g, rfl⟩, u, hyu, hu⟩ := ZLattice.exists_mem_sub_eq_apply_norm_le_of_forall_dual L y
    (gaussianTransferenceMap_surjective X hε.ne' B) hC0 htest'
  have hu1 : ‖u‖ ≤ 1 := by
    refine hu.trans ((div_le_one hC0).mpr ?_)
    have hfin : (Module.finrank ℝ (ι → ℂ) : ℝ) = 2 * Fintype.card ι := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
    rw [hfin]
    linarith
  refine ⟨(B : ℂ) • fun j ↦ u (.inr j), g, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_of_nonneg hB]
    exact mul_le_of_le_one_right hB ((PiLp.norm_apply_le u _).trans hu1)
  · have hi := congrFun hyu i
    rw [hL, Pi.sub_apply, LinearMap.restrictScalars_apply, gaussianTransferenceMap_apply] at hi
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul,
      show y i - B * (X *ᵥ fun j ↦ u (.inr j)) i - g i = ε * u (.inl i) by
        linear_combination hi,
      norm_mul, norm_real, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le ((PiLp.norm_apply_le u _).trans hu1)

variable (X : Matrix ι κ ℂ) (y : ι → ℂ) in
/-- **Transference with vanishing Gaussian integer relations.** Let `X` be a complex `ι × κ`
matrix, `y ∈ ℂ^ι`, `ε > 0`, `B ≥ 0` and `C ≥ 4 |ι|²`. If `∑ i, p i * y i = 0` for every vector `p`
of Gaussian integers with `ε |p i| ≤ C` for all `i` and `B |∑ i, p i * X i j| ≤ C` for all `j`,
then there are `z ∈ ℂ^κ` with `|z j| ≤ B` for all `j` and a vector `g` of Gaussian integers with
`|y i - (X z) i - g i| ≤ ε` for all `i`. -/
theorem exists_forall_norm_le_forall_norm_sub_mulVec_sub_le_of_forall_sum_eq_zero (hε : 0 < ε)
    (hB : 0 ≤ B) (hC : 4 * (Fintype.card ι : ℝ) ^ 2 ≤ C)
    (hrel : ∀ p : ι → GaussianInt, (∀ i, ε * ‖(p i : ℂ)‖ ≤ C) →
      (∀ j, B * ‖∑ i, (p i : ℂ) * X i j‖ ≤ C) → ∑ i, (p i : ℂ) * y i = 0) :
    ∃ z : κ → ℂ, ∃ g : ι → GaussianInt,
      (∀ j, ‖z j‖ ≤ B) ∧ ∀ i, ‖y i - (X *ᵥ z) i - g i‖ ≤ ε :=
  exists_forall_norm_le_forall_norm_sub_mulVec_sub_le_of_forall_re X y hε hB hC
    fun p hp hpX ↦ ⟨0, by simp [hrel p hp hpX]⟩

end Matrix
