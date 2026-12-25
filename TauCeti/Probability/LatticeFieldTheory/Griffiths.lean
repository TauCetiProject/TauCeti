/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Correlation
import TauCeti.Algebra.Ring.Subsemiring.Basic
import TauCeti.MeasureTheory.Integral.Ginibre
import TauCeti.Probability.Moments.NegInvariant

/-!
# Griffiths' inequalities

For a finite set `V` of sites, a ferromagnetic coupling `J` (that is, `J_{xy} ≥ 0` for `x ≠ y`)
and an even admissible single-site measure `ρ`, the correlation functions
`⟨φ_A⟩ = ⟨∏_x φ_x ^ A(x)⟩` of the Gibbs measure `μ_{V,J,ρ}` satisfy

* **Griffiths' first inequality**: `⟨φ_A⟩ ≥ 0`;
* **Griffiths' second inequality**: `⟨φ_A φ_B⟩ ≥ ⟨φ_A⟩ ⟨φ_B⟩`,

for all multi-indices `A, B : V → ℕ`, repeated sites included. They are the basic correlation
inequalities of ferromagnetic φ⁴ and Ising systems: the second one makes correlations
non-decreasing in the couplings and in the volume.

The first inequality holds because `exp (-H)` is a power series with nonnegative coefficients in
the products `φ_x φ_y`, and the moments of an even measure are nonnegative. For the second, with
an independent copy `φ'` of the field, `2 Z² (⟨φ_A φ_B⟩ - ⟨φ_A⟩ ⟨φ_B⟩)` is the integral of
`(φ_A - φ'_A) (φ_B - φ'_B) exp (-H(φ) - H(φ'))` against `ρ^{⊗V} ⊗ ρ^{⊗V}`. In the variables
`s = φ + φ'` and `t = φ - φ'`, both `φ_A - φ'_A` and `-H(φ) - H(φ')` are polynomials with
nonnegative coefficients (Ginibre's duplication), and the monomials in `s` and `t` have nonnegative
integrals by Ginibre's lemma `MeasureTheory.integral_prod_add_pow_mul_sub_pow_nonneg`.

## Main declarations

* `TauCeti.LatticeFieldTheory.integral_prod_pow_gibbsMeasure_nonneg`: Griffiths' first inequality.
* `TauCeti.LatticeFieldTheory.integral_prod_pow_mul_integral_prod_pow_le`: Griffiths' second
  inequality.

## References

* R. B. Griffiths, *Correlations in Ising ferromagnets. I*, J. Math. Phys. 8 (1967), 478–483.
* J. Ginibre, *General formulation of Griffiths' inequalities*, Comm. Math. Phys. 16 (1970),
  310–328.
* R. Peled, Y. Spinka, *Lectures on the spin and loop O(n) models*, Theorems 2.1 and 2.3 and
  Lemma 2.4.
* A. D. Sokal, *An alternate constructive approach to the φ⁴₃ quantum field theory, and a possible
  destructive approach to φ⁴₄*, Ann. Inst. H. Poincaré A 37 (1982), (2.19)–(2.20).
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped NNReal

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} {ρ : Measure ℝ}

section FirstInequality

variable [Fintype V] [DecidableEq V] {J : Sym2 V → ℝ}

/-- For a ferromagnetic coupling, `ω ↦ -H(v(ω))` is a polynomial with nonnegative coefficients in
the functions `v x`: it lies in every `ℝ≥0`-subalgebra containing them. -/
private theorem neg_hamiltonian_mem {Ω : Type*} {S : Subalgebra ℝ≥0 (Ω → ℝ)}
    (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) {v : V → Ω → ℝ} (hv : ∀ x, v x ∈ S) :
    (fun ω ↦ -hamiltonian J fun x ↦ v x ω) ∈ S := by
  have h : (fun ω ↦ -hamiltonian J fun x ↦ v x ω) =
      ∑ x, ∑ y, Real.toNNReal ((if x = y then 0 else J s(x, y)) / 2) • (v x * v y) := by
    ext ω
    simp only [hamiltonian_eq_sum_sum, neg_div, neg_neg, sum_div, Finset.sum_apply,
      Pi.smul_apply, Pi.mul_apply, NNReal.smul_def, smul_eq_mul]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    split_ifs with hxy
    · simp
    · rw [Real.coe_toNNReal _ (div_nonneg (hJ x y hxy) zero_le_two)]
      ring
  rw [h]
  exact sum_mem fun x _ ↦ sum_mem fun y _ ↦ Subalgebra.smul_mem _ (mul_mem (hv x) (hv y)) _

/-- Every coupling has a bound on its row sums `∑_{y ≠ x} |J_{xy}|`. -/
private theorem exists_forall_sum_abs_le (J : Sym2 V → ℝ) :
    ∃ K, ∀ x, ∑ y ∈ univ.erase x, |J s(x, y)| ≤ K :=
  ⟨_, fun x ↦ single_le_sum (f := fun x ↦ ∑ y ∈ univ.erase x, |J s(x, y)|)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ x)⟩

/-- Expectations under the Gibbs measure as ratios of integrals against `ρ^{⊗V}`:
`⟨F⟩ = (∫ F exp (-H) dρ^{⊗V}) / Z`. -/
private theorem integral_gibbsMeasure_eq_div (F : (V → ℝ) → ℝ) :
    ∫ φ, F φ ∂gibbsMeasure J ρ =
      (∫ φ, F φ * Real.exp (-hamiltonian J φ) ∂Measure.pi fun _ ↦ ρ) /
        (partitionFunction J ρ).toReal := by
  rw [integral_gibbsMeasure, ← integral_div]
  congr 1 with φ
  rw [smul_eq_mul]
  ring

/-- For an admissible single-site measure, `φ_A exp (-H)` is integrable against `ρ^{⊗V}`. -/
private theorem integrable_prod_pow_mul_exp (hρ : IsAdmissible ρ) (J : Sym2 V → ℝ) (A : V → ℕ) :
    Integrable (fun φ : V → ℝ ↦ (∏ x, φ x ^ A x) * Real.exp (-hamiltonian J φ))
      (Measure.pi fun _ ↦ ρ) := by
  have h := hρ.integrable_prod_pow_gibbsMeasure J A
  rw [gibbsMeasure_def, integrable_tilted_iff
    (partitionFunction_ne_top_iff.mp (hρ.partitionFunction_ne_top J))] at h
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using h

/-- **Griffiths' first inequality.** For an even admissible single-site measure and a ferromagnetic
coupling, every correlation function `⟨φ_A⟩ = ⟨∏_x φ_x ^ A(x)⟩` is nonnegative. -/
theorem integral_prod_pow_gibbsMeasure_nonneg [ρ.IsNegInvariant] (hρ : IsAdmissible ρ)
    (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) (A : V → ℕ) :
    0 ≤ ∫ φ, ∏ x, φ x ^ A x ∂gibbsMeasure J ρ := by
  have := hρ.isFiniteMeasure
  obtain ⟨K, hK⟩ := exists_forall_sum_abs_le J
  set S := Algebra.adjoin ℝ≥0 (Set.range fun (x : V) (φ : V → ℝ) ↦ φ x)
  have hu (x : V) : (fun φ : V → ℝ ↦ φ x) ∈ S := Algebra.subset_adjoin ⟨x, rfl⟩
  have hA : (fun φ : V → ℝ ↦ ∏ x, φ x ^ A x) ∈ S := by
    convert prod_mem fun x (_ : x ∈ univ) ↦ pow_mem (hu x) (A x) using 1
    ext φ
    simp [Finset.prod_apply]
  rw [integral_gibbsMeasure_eq_div]
  refine div_nonneg (integral_mul_exp_nonneg_of_mem_adjoin (u := fun x φ ↦ φ x)
    (fun m ↦ Integrable.fintype_prod (f := fun x t ↦ t ^ m x) fun x ↦ hρ.integrable_pow (m x))
    (fun m ↦ ?_) hA (neg_hamiltonian_mem hJ hu) ?_) ENNReal.toReal_nonneg
  · rw [integral_fintype_prod_eq_prod (fun x t ↦ t ^ m x)]
    exact prod_nonneg fun x _ ↦ by
      simpa [ProbabilityTheory.moment_def] using ProbabilityTheory.moment_id_nonneg ρ (m x)
  · refine ((hρ.integrable_exp_mul_sum_sq (1 + K / 2)).const_mul
      (∏ x, (A x).factorial * Real.exp 1)).mono' (by fun_prop) (ae_of_all _ fun φ ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, add_mul, one_mul, Real.exp_add,
      ← mul_assoc]
    gcongr
    · exact norm_prod_pow_le A φ
    · rw [abs_neg]
      exact abs_hamiltonian_le hK φ

end FirstInequality

/-! ### Ginibre's duplication -/

/-- The variables of Ginibre's duplication on a pair `p = (φ, φ')` of configurations:
`s_x = φ_x + φ'_x` at `Sum.inl x` and `t_x = φ_x - φ'_x` at `Sum.inr x`. -/
private def sumDiff (i : V ⊕ V) (p : (V → ℝ) × (V → ℝ)) : ℝ :=
  Sum.elim (fun x ↦ p.1 x + p.2 x) (fun x ↦ p.1 x - p.2 x) i

private theorem sumDiff_inl (x : V) (p : (V → ℝ) × (V → ℝ)) :
    sumDiff (.inl x) p = p.1 x + p.2 x := by
  rw [sumDiff, Sum.elim_inl]

private theorem sumDiff_inr (x : V) (p : (V → ℝ) × (V → ℝ)) :
    sumDiff (.inr x) p = p.1 x - p.2 x := by
  rw [sumDiff, Sum.elim_inr]

private theorem continuous_sumDiff (i : V ⊕ V) : Continuous (sumDiff i) := by
  cases i
  · simp_rw [funext (sumDiff_inl _)]
    fun_prop
  · simp_rw [funext (sumDiff_inr _)]
    fun_prop

section SecondInequality

variable [Fintype V]

/-- For an admissible single-site measure, a function of a pair of configurations dominated by
`C exp (c (∑ φ_x² + ∑ φ'_x²))` is integrable against `ρ^{⊗V} ⊗ ρ^{⊗V}`. -/
private theorem integrable_prod_of_norm_le (hρ : IsAdmissible ρ) {F : (V → ℝ) × (V → ℝ) → ℝ}
    (hF : AEStronglyMeasurable F ((Measure.pi fun _ ↦ ρ).prod (Measure.pi fun _ ↦ ρ))) (C c : ℝ)
    (hFC : ∀ p, ‖F p‖ ≤ C * Real.exp (c * ((∑ x, p.1 x ^ 2) + ∑ x, p.2 x ^ 2))) :
    Integrable F ((Measure.pi fun _ ↦ ρ).prod (Measure.pi fun _ ↦ ρ)) := by
  have := hρ.isFiniteMeasure
  refine (((hρ.integrable_exp_mul_sum_sq c).mul_prod
    (hρ.integrable_exp_mul_sum_sq c)).const_mul C).mono' hF (ae_of_all _ fun p ↦ ?_)
  rw [← Real.exp_add, ← mul_add]
  exact hFC p

/-- The monomials in the variables `s` and `t` are integrable. -/
private theorem integrable_prod_sumDiff_pow (hρ : IsAdmissible ρ) (m : V ⊕ V → ℕ) :
    Integrable (fun p ↦ ∏ i, sumDiff i p ^ m i)
      ((Measure.pi fun _ ↦ ρ).prod (Measure.pi fun _ ↦ ρ)) := by
  refine integrable_prod_of_norm_le hρ
    (continuous_finsetProd _ fun i _ ↦ (continuous_sumDiff i).pow _).aestronglyMeasurable
    (∏ i, (m i).factorial * Real.exp 1) 2 fun p ↦ ?_
  have hsq : ∑ i, sumDiff i p ^ 2 = 2 * ((∑ x, p.1 x ^ 2) + ∑ x, p.2 x ^ 2) := by
    simp only [Fintype.sum_sum_type, sumDiff_inl, sumDiff_inr, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring
  simpa only [hsq] using norm_prod_pow_le m fun i ↦ sumDiff i p

/-- The monomials in the variables `s` and `t` have nonnegative integrals, by Ginibre's lemma. -/
private theorem integral_prod_sumDiff_pow_nonneg [SigmaFinite ρ] [ρ.IsNegInvariant]
    (m : V ⊕ V → ℕ) :
    0 ≤ ∫ p, ∏ i, sumDiff i p ^ m i ∂(Measure.pi fun _ ↦ ρ).prod (Measure.pi fun _ ↦ ρ) := by
  simp only [Fintype.prod_sum_type, sumDiff_inl, sumDiff_inr, ← prod_mul_distrib]
  exact integral_prod_add_pow_mul_sub_pow_nonneg ρ _ _

/-- `φ_C - φ'_C` is a polynomial with nonnegative coefficients in `s` and `t`. -/
private theorem prod_pow_sub_prod_pow_mem_adjoin (C : V → ℕ) :
    (fun p : (V → ℝ) × (V → ℝ) ↦ (∏ x, p.1 x ^ C x) - ∏ x, p.2 x ^ C x) ∈
      Algebra.adjoin ℝ≥0 (Set.range sumDiff) := by
  have hu (i : V ⊕ V) : sumDiff i ∈ Algebra.adjoin ℝ≥0 (Set.range sumDiff) :=
    Algebra.subset_adjoin ⟨i, rfl⟩
  -- `φ_x = s_x / 2 + t_x / 2` and `φ'_x = s_x / 2 - t_x / 2`.
  convert SubsemiringClass.prod_add_pow_sub_prod_sub_pow_mem _ univ
    (e := fun x ↦ (2⁻¹ : ℝ≥0) • sumDiff (.inl x)) (o := fun x ↦ (2⁻¹ : ℝ≥0) • sumDiff (.inr x))
    (fun x _ ↦ Subalgebra.smul_mem _ (hu _) _) (fun x _ ↦ Subalgebra.smul_mem _ (hu _) _) C
    using 1
  ext p
  simp only [Pi.sub_apply, Finset.prod_apply, Pi.pow_apply, Pi.add_apply, Pi.smul_apply,
    NNReal.smul_def, smul_eq_mul, sumDiff_inl, sumDiff_inr, NNReal.coe_inv, NNReal.coe_ofNat]
  congr 1 <;> exact prod_congr rfl fun x _ ↦ by ring

variable [DecidableEq V] {J : Sym2 V → ℝ}

/-- For a ferromagnetic coupling, `-H(φ) - H(φ') = -(H(s) + H(t)) / 2` is a polynomial with
nonnegative coefficients in `s` and `t`. -/
private theorem neg_hamiltonian_sub_hamiltonian_mem_adjoin (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) :
    (fun p : (V → ℝ) × (V → ℝ) ↦ -hamiltonian J p.1 - hamiltonian J p.2) ∈
      Algebra.adjoin ℝ≥0 (Set.range sumDiff) := by
  have hu (i : V ⊕ V) : sumDiff i ∈ Algebra.adjoin ℝ≥0 (Set.range sumDiff) :=
    Algebra.subset_adjoin ⟨i, rfl⟩
  convert Subalgebra.smul_mem _ (add_mem (neg_hamiltonian_mem hJ (v := fun x ↦ sumDiff (.inl x))
    fun x ↦ hu _) (neg_hamiltonian_mem hJ (v := fun x ↦ sumDiff (.inr x)) fun x ↦ hu _))
    (2⁻¹ : ℝ≥0) using 1
  ext p
  have h := hamiltonian_add_add_hamiltonian_sub J p.1 p.2
  rw [Pi.add_def, Pi.sub_def] at h
  simp only [Pi.smul_apply, Pi.add_apply, NNReal.smul_def, smul_eq_mul, sumDiff_inl, sumDiff_inr,
    NNReal.coe_inv, NNReal.coe_ofNat]
  linarith

/-- The growth bound that makes Ginibre's inequality applicable to the duplicated system:
`|(φ_A - φ'_A) (φ_B - φ'_B)| exp |H(φ) + H(φ')| ≤ 4 c_A c_B exp ((2 + K / 2) (∑ φ_x² + ∑ φ'_x²))`
when the row sums of `|J|` are at most `K`. -/
private theorem norm_sub_mul_sub_mul_exp_le {K : ℝ} (hK : ∀ x, ∑ y ∈ univ.erase x, |J s(x, y)| ≤ K)
    (A B : V → ℕ) (p : (V → ℝ) × (V → ℝ)) :
    ‖((∏ x, p.1 x ^ A x) - ∏ x, p.2 x ^ A x) * ((∏ x, p.1 x ^ B x) - ∏ x, p.2 x ^ B x) *
        Real.exp |-hamiltonian J p.1 - hamiltonian J p.2|‖ ≤
      4 * ((∏ x, (A x).factorial * Real.exp 1) * ∏ x, (B x).factorial * Real.exp 1) *
        Real.exp ((2 + K / 2) * ((∑ x, p.1 x ^ 2) + ∑ x, p.2 x ^ 2)) := by
  set X := ∑ x, p.1 x ^ 2
  set Y := ∑ x, p.2 x ^ 2
  have hX : 0 ≤ X := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY : 0 ≤ Y := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC (C : V → ℕ) : ‖(∏ x, p.1 x ^ C x) - ∏ x, p.2 x ^ C x‖ ≤
      2 * (∏ x, (C x).factorial * Real.exp 1) * Real.exp (X + Y) := by
    have h₁ := norm_prod_pow_le C p.1
    have h₂ := norm_prod_pow_le C p.2
    have h₃ : Real.exp X ≤ Real.exp (X + Y) := Real.exp_le_exp.mpr (by linarith)
    have h₄ : Real.exp Y ≤ Real.exp (X + Y) := Real.exp_le_exp.mpr (by linarith)
    have h₅ : 0 ≤ ∏ x, (C x).factorial * Real.exp 1 := by positivity
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  have hH : |-hamiltonian J p.1 - hamiltonian J p.2| ≤ K / 2 * (X + Y) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, mul_add]
    exact add_le_add (abs_hamiltonian_le hK p.1) (abs_hamiltonian_le hK p.2)
  have hexp : Real.exp ((2 + K / 2) * (X + Y)) =
      Real.exp (X + Y) * Real.exp (X + Y) * Real.exp (K / 2 * (X + Y)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp]
  calc ‖(∏ x, p.1 x ^ A x) - ∏ x, p.2 x ^ A x‖ * ‖(∏ x, p.1 x ^ B x) - ∏ x, p.2 x ^ B x‖ *
        Real.exp |-hamiltonian J p.1 - hamiltonian J p.2|
      ≤ (2 * (∏ x, (A x).factorial * Real.exp 1) * Real.exp (X + Y)) *
          (2 * (∏ x, (B x).factorial * Real.exp 1) * Real.exp (X + Y)) *
            Real.exp (K / 2 * (X + Y)) := by
        gcongr
        exacts [hC A, hC B]
    _ = _ := by ring

/-- **Ginibre's duplication.** For an even admissible single-site measure and a ferromagnetic
coupling, `∫∫ (φ_A - φ'_A) (φ_B - φ'_B) exp (-H(φ) - H(φ')) dρ^{⊗V}(φ) dρ^{⊗V}(φ') ≥ 0`. -/
private theorem integral_sub_mul_sub_mul_exp_nonneg [ρ.IsNegInvariant] (hρ : IsAdmissible ρ)
    (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) (A B : V → ℕ) :
    0 ≤ ∫ p : (V → ℝ) × (V → ℝ), ((∏ x, p.1 x ^ A x) - ∏ x, p.2 x ^ A x) *
        ((∏ x, p.1 x ^ B x) - ∏ x, p.2 x ^ B x) *
          Real.exp (-hamiltonian J p.1 - hamiltonian J p.2)
        ∂(Measure.pi fun _ ↦ ρ).prod (Measure.pi fun _ ↦ ρ) := by
  have := hρ.isFiniteMeasure
  obtain ⟨K, hK⟩ := exists_forall_sum_abs_le J
  exact integral_mul_exp_nonneg_of_mem_adjoin (integrable_prod_sumDiff_pow hρ)
    integral_prod_sumDiff_pow_nonneg
    (mul_mem (prod_pow_sub_prod_pow_mem_adjoin A) (prod_pow_sub_prod_pow_mem_adjoin B))
    (neg_hamiltonian_sub_hamiltonian_mem_adjoin hJ)
    (integrable_prod_of_norm_le hρ (by fun_prop) _ _ (norm_sub_mul_sub_mul_exp_le hK A B))

/-- Griffiths' second inequality before normalisation:
`(∫ φ_A e^{-H}) (∫ φ_B e^{-H}) ≤ (∫ φ_A φ_B e^{-H}) (∫ e^{-H})`, all against `ρ^{⊗V}`. -/
private theorem integral_mul_integral_le_integral_mul_integral [ρ.IsNegInvariant]
    (hρ : IsAdmissible ρ) (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) (A B : V → ℕ) :
    (∫ φ, (∏ x, φ x ^ A x) * Real.exp (-hamiltonian J φ) ∂(Measure.pi fun _ ↦ ρ)) *
        ∫ φ, (∏ x, φ x ^ B x) * Real.exp (-hamiltonian J φ) ∂(Measure.pi fun _ ↦ ρ) ≤
      (∫ φ, (∏ x, φ x ^ A x) * (∏ x, φ x ^ B x) * Real.exp (-hamiltonian J φ)
          ∂(Measure.pi fun _ ↦ ρ)) * ∫ φ, Real.exp (-hamiltonian J φ) ∂(Measure.pi fun _ ↦ ρ) := by
  have := hρ.isFiniteMeasure
  set P := fun φ : V → ℝ ↦ (∏ x, φ x ^ A x) * (∏ x, φ x ^ B x) * Real.exp (-hamiltonian J φ)
  set Q := fun φ : V → ℝ ↦ (∏ x, φ x ^ A x) * Real.exp (-hamiltonian J φ)
  set R := fun φ : V → ℝ ↦ (∏ x, φ x ^ B x) * Real.exp (-hamiltonian J φ)
  set W := fun φ : V → ℝ ↦ Real.exp (-hamiltonian J φ)
  have hP : Integrable P (Measure.pi fun _ ↦ ρ) := by
    simpa only [Pi.add_apply, pow_add, prod_mul_distrib] using
      integrable_prod_pow_mul_exp hρ J (A + B)
  have hQ : Integrable Q (Measure.pi fun _ ↦ ρ) := integrable_prod_pow_mul_exp hρ J A
  have hR : Integrable R (Measure.pi fun _ ↦ ρ) := integrable_prod_pow_mul_exp hρ J B
  have hW : Integrable W (Measure.pi fun _ ↦ ρ) := by
    simpa using integrable_prod_pow_mul_exp hρ J 0
  have h := integral_sub_mul_sub_mul_exp_nonneg hρ hJ A B
  -- Expanding the product, the integral is `2 (∫ P ∫ W - ∫ Q ∫ R)`.
  have hexp (p : (V → ℝ) × (V → ℝ)) :
      ((∏ x, p.1 x ^ A x) - ∏ x, p.2 x ^ A x) * ((∏ x, p.1 x ^ B x) - ∏ x, p.2 x ^ B x) *
          Real.exp (-hamiltonian J p.1 - hamiltonian J p.2) =
        P p.1 * W p.2 + W p.1 * P p.2 - Q p.1 * R p.2 - R p.1 * Q p.2 := by
    simp only [P, Q, R, W, sub_eq_add_neg (-hamiltonian J p.1), Real.exp_add]
    ring
  simp_rw [hexp] at h
  have h₂ : Integrable (fun p : (V → ℝ) × (V → ℝ) ↦ P p.1 * W p.2 + W p.1 * P p.2)
      ((Measure.pi fun _ ↦ ρ).prod (Measure.pi fun _ ↦ ρ)) :=
    (hP.mul_prod hW).add (hW.mul_prod hP)
  have h₃ : Integrable (fun p : (V → ℝ) × (V → ℝ) ↦ P p.1 * W p.2 + W p.1 * P p.2 - Q p.1 * R p.2)
      ((Measure.pi fun _ ↦ ρ).prod (Measure.pi fun _ ↦ ρ)) :=
    h₂.sub (hQ.mul_prod hR)
  rw [integral_sub h₃ (hR.mul_prod hQ), integral_sub h₂ (hQ.mul_prod hR),
    integral_add (hP.mul_prod hW) (hW.mul_prod hP), integral_prod_mul, integral_prod_mul,
    integral_prod_mul, integral_prod_mul] at h
  linarith

/-- **Griffiths' second inequality.** For an even admissible single-site measure and a
ferromagnetic coupling, `⟨φ_A⟩ ⟨φ_B⟩ ≤ ⟨φ_A φ_B⟩` for all multi-indices `A` and `B`: the monomials
`φ_A = ∏_x φ_x ^ A(x)` are positively correlated. -/
theorem integral_prod_pow_mul_integral_prod_pow_le [ρ.IsNegInvariant] (hρ : IsAdmissible ρ)
    (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) (A B : V → ℕ) :
    (∫ φ, ∏ x, φ x ^ A x ∂gibbsMeasure J ρ) * ∫ φ, ∏ x, φ x ^ B x ∂gibbsMeasure J ρ ≤
      ∫ φ, (∏ x, φ x ^ A x) * ∏ x, φ x ^ B x ∂gibbsMeasure J ρ := by
  have h := integral_mul_integral_le_integral_mul_integral hρ hJ A B
  rw [← toReal_partitionFunction] at h
  simp only [integral_gibbsMeasure_eq_div]
  rcases (ENNReal.toReal_nonneg (a := partitionFunction J ρ)).eq_or_lt with hZ | hZ
  · simp [← hZ]
  · rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
    nlinarith

end SecondInequality

end TauCeti.LatticeFieldTheory
