/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.LatticeFieldTheory.IsingBlock
public import TauCeti.Probability.LatticeFieldTheory.FKG

/-!
# The FKG inequality on two sites, and without coupling

These examples test the FKG inequality on small systems.

* The lattice gas with single-site measure `(δ₀ + δ₁) / 2`, which is not even, on two sites with
  coupling `J`: the truncated correlation `⟨n₀ n₁⟩ - ⟨n₀⟩ ⟨n₁⟩` is `(e^J - 1) / (3 + e^J)²`. It is
  nonnegative exactly when `J ≥ 0`, so the FKG inequality needs a ferromagnetic coupling.
* Two Ising spins with coupling `J ≥ 0`, for the non-decreasing observable `σ₀` and the
  non-increasing observable `-σ₁`: the inequality is reversed, and reads `-tanh J ≤ 0`.
* Without coupling, the FKG inequality is Harris's inequality for a product measure. On one site,
  with both observables equal to the spin, it says that the variance of the single-site measure is
  nonnegative.
-/

public section

noncomputable section

open MeasureTheory TauCeti.LatticeFieldTheory TauCeti.Probability TauCeti.Examples.IsingBlock
open scoped ENNReal

namespace TauCeti.Examples.FKG

variable {J : Sym2 (Fin 2) → ℝ}

/-! ### The lattice gas on two sites -/

/-- The single-site measure `(δ₀ + δ₁) / 2` of the lattice gas: a site is empty or occupied. -/
def latticeGas : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

/-- The single-site measure of the lattice gas as a sum of two point masses. -/
theorem latticeGas_def :
    latticeGas = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 := by
  rw [latticeGas]

instance isProbabilityMeasure_latticeGas : IsProbabilityMeasure latticeGas :=
  ⟨by simp [latticeGas_def, ENNReal.inv_two_add_inv_two]⟩

/-- Every real function is integrable for the single-site measure of the lattice gas. -/
theorem integrable_latticeGas (f : ℝ → ℝ) : Integrable f latticeGas := by
  rw [latticeGas_def]
  exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

/-- Expectations for the single-site measure of the lattice gas are averages over `0` and `1`. -/
theorem integral_latticeGas (f : ℝ → ℝ) : ∫ n, f n ∂latticeGas = (f 0 + f 1) / 2 := by
  have h := integrable_latticeGas f
  rw [latticeGas_def, integrable_add_measure] at h
  rw [latticeGas_def, integral_add_measure h.1 h.2]
  simp
  ring

/-- Almost every configuration of independent lattice gas variables has entries `0` and `1`. -/
private theorem ae_eq_zero_or_eq_one (x : Fin 2) :
    ∀ᵐ n : Fin 2 → ℝ ∂Measure.pi fun _ ↦ latticeGas, n x = 0 ∨ n x = 1 := by
  have h : ∀ᵐ t ∂latticeGas, t = 0 ∨ t = 1 := by
    rw [latticeGas_def]
    exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp [ae_dirac_eq]) _,
      Measure.ae_smul_measure (by simp [ae_dirac_eq]) _⟩
  exact (measurePreserving_eval (fun _ : Fin 2 ↦ latticeGas) x).quasiMeasurePreserving.ae h

/-- The unnormalized correlations of the lattice gas on two sites: on configurations with entries
`0` and `1`, the Boltzmann weight is `1 + (e^J - 1) n₀ n₁`. -/
private theorem integral_pow_mul_pow_mul_exp (J : Sym2 (Fin 2) → ℝ) (a b : ℕ) :
    ∫ n : Fin 2 → ℝ, n 0 ^ a * n 1 ^ b * Real.exp (-hamiltonian J n)
        ∂(Measure.pi fun _ ↦ latticeGas) =
      ((0 ^ a + 1) * (0 ^ b + 1) + (Real.exp (J s(0, 1)) - 1)) / 4 := by
  have hint (a b : ℕ) : Integrable (fun n : Fin 2 → ℝ ↦ n 0 ^ a * n 1 ^ b)
      (Measure.pi fun _ ↦ latticeGas) := by
    simpa [Fin.prod_univ_two] using Integrable.fintype_prod (μ := fun _ : Fin 2 ↦ latticeGas)
      (f := fun i t ↦ t ^ ![a, b] i) fun _ ↦ integrable_latticeGas _
  have hval (a b : ℕ) : ∫ n : Fin 2 → ℝ, n 0 ^ a * n 1 ^ b ∂(Measure.pi fun _ ↦ latticeGas) =
      (0 ^ a + 1) * (0 ^ b + 1) / 2 ^ 2 := by
    simpa [Fin.prod_univ_two, integral_latticeGas] using
      integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 ↦ latticeGas) fun i t ↦ t ^ ![a, b] i
  have hae : (fun n : Fin 2 → ℝ ↦ n 0 ^ a * n 1 ^ b * Real.exp (-hamiltonian J n))
      =ᵐ[Measure.pi fun _ ↦ latticeGas] fun n ↦
        n 0 ^ a * n 1 ^ b + (Real.exp (J s(0, 1)) - 1) * (n 0 ^ (a + 1) * n 1 ^ (b + 1)) := by
    filter_upwards [ae_eq_zero_or_eq_one 0, ae_eq_zero_or_eq_one 1] with n h₀ h₁
    rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;> simp [hamiltonian_fin_two, h₀, h₁]
  rw [integral_congr_ae hae, integral_add (hint a b) ((hint _ _).const_mul _), integral_const_mul,
    hval, hval, zero_pow (Nat.add_one_ne_zero a), zero_pow (Nat.add_one_ne_zero b)]
  ring

/-- The correlations of the lattice gas on two sites. -/
private theorem integral_pow_mul_pow_gibbsMeasure (J : Sym2 (Fin 2) → ℝ) (a b : ℕ) :
    ∫ n, n 0 ^ a * n 1 ^ b ∂gibbsMeasure J latticeGas =
      ((0 ^ a + 1) * (0 ^ b + 1) + (Real.exp (J s(0, 1)) - 1)) / (3 + Real.exp (J s(0, 1))) := by
  have hZ : (partitionFunction J latticeGas).toReal = (3 + Real.exp (J s(0, 1))) / 4 := by
    have h := integral_pow_mul_pow_mul_exp J 0 0
    simp only [pow_zero, one_mul] at h
    rw [toReal_partitionFunction, h]
    ring
  rw [integral_gibbsMeasure_eq_div, integral_pow_mul_pow_mul_exp, hZ,
    div_div_div_cancel_right₀ four_ne_zero]

/-- The truncated correlation of the lattice gas on two sites with coupling `J` is
`(e^J - 1) / (3 + e^J)²`. -/
theorem integral_mul_sub_integral_mul_integral_gibbsMeasure_latticeGas (J : Sym2 (Fin 2) → ℝ) :
    ∫ n, n 0 * n 1 ∂gibbsMeasure J latticeGas -
        (∫ n, n 0 ∂gibbsMeasure J latticeGas) * ∫ n, n 1 ∂gibbsMeasure J latticeGas =
      (Real.exp (J s(0, 1)) - 1) / (3 + Real.exp (J s(0, 1))) ^ 2 := by
  have h₀₁ := integral_pow_mul_pow_gibbsMeasure J 1 1
  have h₀ := integral_pow_mul_pow_gibbsMeasure J 1 0
  have h₁ := integral_pow_mul_pow_gibbsMeasure J 0 1
  simp only [pow_one, pow_zero, mul_one, one_mul] at h₀₁ h₀ h₁
  rw [h₀₁, h₀, h₁]
  have : 3 + Real.exp (J s(0, 1)) ≠ 0 := by positivity
  field_simp
  ring

/-- For the lattice gas on two sites, the occupation numbers are positively correlated exactly when
the coupling is ferromagnetic. In particular the FKG inequality fails for every negative
coupling. -/
theorem integral_mul_integral_le_integral_mul_gibbsMeasure_latticeGas_iff (J : Sym2 (Fin 2) → ℝ) :
    (∫ n, n 0 ∂gibbsMeasure J latticeGas) * ∫ n, n 1 ∂gibbsMeasure J latticeGas ≤
      ∫ n, n 0 * n 1 ∂gibbsMeasure J latticeGas ↔ 0 ≤ J s(0, 1) := by
  rw [← sub_nonneg, integral_mul_sub_integral_mul_integral_gibbsMeasure_latticeGas,
    le_div_iff₀ (by positivity), zero_mul, sub_nonneg, Real.one_le_exp_iff]

/-! ### A non-decreasing and a non-increasing observable -/

/-- For two Ising spins with coupling `J`, the observables `σ₀` and `-σ₁` have the truncated
correlation `-tanh J`. -/
theorem integral_mul_neg_sub_gibbsMeasure_fin_two (J : Sym2 (Fin 2) → ℝ) :
    ∫ σ, σ 0 * -σ 1 ∂gibbsMeasure J rademacherMeasure -
        (∫ σ, σ 0 ∂gibbsMeasure J rademacherMeasure) *
          ∫ σ, -σ 1 ∂gibbsMeasure J rademacherMeasure =
      -Real.tanh (J s(0, 1)) := by
  simp [integral_neg, integral_mul_gibbsMeasure_fin_two]

/-- The FKG inequality for the non-decreasing observable `σ₀` and the non-increasing observable
`-σ₁` of two Ising spins with coupling `J ≥ 0`. By `integral_mul_neg_sub_gibbsMeasure_fin_two` it
says that `-tanh J ≤ 0`. -/
theorem integral_mul_neg_le_integral_mul_integral_gibbsMeasure_fin_two (hJ : 0 ≤ J s(0, 1)) :
    ∫ σ, σ 0 * -σ 1 ∂gibbsMeasure J rademacherMeasure ≤
      (∫ σ, σ 0 ∂gibbsMeasure J rademacherMeasure) *
        ∫ σ, -σ 1 ∂gibbsMeasure J rademacherMeasure := by
  have hi (x : Fin 2) : MemLp (fun σ : Fin 2 → ℝ ↦ σ x) 2 (gibbsMeasure J rademacherMeasure) :=
    isAdmissible_rademacherMeasure.memLp_eval_gibbsMeasure J x ENNReal.ofNat_ne_top
  exact integral_mul_le_integral_mul_integral_gibbsMeasure_of_antitone
    (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap])
    (fun _ _ h ↦ h 0) (fun _ _ h ↦ neg_le_neg (h 1))
    ((hi 0).integrable one_le_two) ((hi 1).neg.integrable one_le_two)
    ((hi 0).integrable_mul (hi 1).neg)

/-! ### No coupling -/

/-- Without coupling, the FKG inequality is **Harris's inequality**: bounded a.e.-strongly
measurable functions that are non-decreasing in every coordinate are positively correlated under a
product measure. -/
theorem integral_mul_integral_le_integral_mul_pi {V : Type*} [Fintype V] {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {F G : (V → ℝ) → ℝ} (hF : Monotone F) (hG : Monotone G)
    (hFm : AEStronglyMeasurable F (Measure.pi fun _ ↦ ρ))
    (hGm : AEStronglyMeasurable G (Measure.pi fun _ ↦ ρ)) {C D : ℝ}
    (hFC : ∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, |F φ| ≤ C) (hGD : ∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, |G φ| ≤ D) :
    (∫ φ, F φ ∂Measure.pi fun _ ↦ ρ) * ∫ φ, G φ ∂Measure.pi (fun _ ↦ ρ) ≤
      ∫ φ, F φ * G φ ∂Measure.pi fun _ ↦ ρ := by
  classical
  simpa using integral_mul_integral_le_integral_mul_gibbsMeasure_of_bounded (J := 0) (ρ := ρ)
    (fun _ _ _ ↦ le_rfl) hF hG (by simpa using hFm) (by simpa using hGm)
    (by simpa using hFC) (by simpa using hGD)

/-- On one site, the FKG inequality with both observables equal to the spin says that the variance
of an admissible single-site measure is nonnegative. -/
theorem sq_integral_le_integral_sq {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : IsAdmissible ρ) : (∫ φ, φ ∂ρ) ^ 2 ≤ ∫ φ, φ ^ 2 ∂ρ := by
  have h := hρ.integral_eval_mul_integral_eval_le_integral_mul_gibbsMeasure
    (J := (0 : Sym2 Unit → ℝ)) (fun _ _ _ ↦ le_rfl) () ()
  have hmap {f : ℝ → ℝ} (hf : Measurable f) :
      ∫ φ : Unit → ℝ, f (φ ()) ∂gibbsMeasure 0 ρ = ∫ t, f t ∂ρ := by
    rw [← integral_map (φ := fun φ : Unit → ℝ ↦ φ ()) (measurable_pi_apply ()).aemeasurable
      hf.aestronglyMeasurable]
    exact congrArg (fun μ ↦ ∫ t, f t ∂μ) (gibbsMeasure_map_eval_of_unique 0)
  simp only [← sq] at h
  rwa [hmap (f := fun t ↦ t) measurable_id, hmap (f := fun t ↦ t ^ 2) (by fun_prop)] at h

end TauCeti.Examples.FKG
