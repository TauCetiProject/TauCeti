/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.SquareRoot
public import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.Basic
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.SpectralType

/-!
# The form domain of the free Hamiltonian

For `m > 0` the free Hamiltonian `H₀ = -Δ / (2m)` on `L²(E; F)` is a nonnegative self-adjoint
operator with domain `H²(E; F)`. This file shows that the domain of its square root is the larger
Sobolev space `H¹(E; F)`, and that
`‖H₀ ^ (1/2) u‖² = ∫ 4π² ‖ξ‖² / (2m) ‖𝓕 u ξ‖² dξ = (2m)⁻¹ ∑ᵢ ‖∂ᵢ u‖²`.

The same holds for the closed semibounded form that represents `H₀`. That form exists and is unique
by `IsSelfAdjoint.existsUnique_semiboundedForm`.

## Main results

* `TauCeti.mem_domain_sqrtPosPart_freeHamiltonian_iff_memSobolev`: the domain of `H₀ ^ (1/2)` is
  `H¹(E; F)`.
* `TauCeti.norm_sq_sqrtPosPart_freeHamiltonian`,
  `TauCeti.norm_sq_sqrtPosPart_freeHamiltonian_eq_sum`: the value of `‖H₀ ^ (1/2) u‖²` on the
  Fourier side and in terms of the first derivatives.
* `TauCeti.mem_domain_iff_memSobolev_of_operator_eq_freeHamiltonian`,
  `TauCeti.re_form_self_of_operator_eq_freeHamiltonian`,
  `TauCeti.re_form_self_eq_sum_of_operator_eq_freeHamiltonian`: the domain and the values of the
  closed form of `H₀`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Sections 2.3 and 7.2.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory TemperedDistribution
open scoped ENNReal FourierTransform LineDeriv SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {m : ℝ}

/-- The first moment of the diagonal measure of `H₀` at `u` is `(2m)⁻¹ |u|²_{\dot H^1}`. -/
private theorem lintegral_spectralPVM_freeHamiltonian_diag (hm : 0 ≤ m)
    (u : Lp F 2 (volume : Measure E)) :
    ∫⁻ t, ENNReal.ofReal (max t 0)
        ∂((freeHamiltonian F m).spectralPVM (isSelfAdjoint_freeHamiltonian m)).diag u =
      ENNReal.ofReal (2 * m)⁻¹ * Lp.eHomogeneousSobolevNorm u 1 ^ 2 := by
  have hden : AEMeasurable (fun ξ ↦ ‖(𝓕 u : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  rw [spectralPVM_freeHamiltonian_diag, lintegral_map (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul₀ hden (by fun_prop),
    Lp.eHomogeneousSobolevNorm_sq_eq_lintegral,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ ↦ ?_
  rw [Pi.mul_apply, mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    max_eq_left (by positivity), Real.rpow_one]
  congr 2
  ring

/-! ### The square root -/

/-- **The domain of the square root of the free Hamiltonian is the Sobolev space `H¹`.** -/
theorem mem_domain_sqrtPosPart_freeHamiltonian_iff_memSobolev (hm : 0 < m)
    {u : Lp F 2 (volume : Measure E)} :
    u ∈ ((freeHamiltonian F m).sqrtPosPart (isSelfAdjoint_freeHamiltonian m)).domain ↔
      MemSobolev 1 2 (u : 𝓢'(E, F)) := by
  rw [IsSelfAdjoint.mem_sqrtPosPart_domain_iff, lintegral_spectralPVM_freeHamiltonian_diag hm.le,
    ← Lp.eHomogeneousSobolevNorm_ne_top_iff_memSobolev zero_le_one]
  simp [lt_top_iff_ne_top, ENNReal.mul_eq_top, hm]

private theorem norm_sq_sqrtPosPart_freeHamiltonian_eq_toReal (hm : 0 ≤ m)
    (u : ((freeHamiltonian (E := E) F m).sqrtPosPart (isSelfAdjoint_freeHamiltonian m)).domain) :
    ‖(freeHamiltonian F m).sqrtPosPart (isSelfAdjoint_freeHamiltonian m) u‖ ^ 2 =
      (2 * m)⁻¹ * (Lp.eHomogeneousSobolevNorm (u : Lp F 2 (volume : Measure E)) 1 ^ 2).toReal := by
  rw [IsSelfAdjoint.norm_sq_sqrtPosPart_apply, lintegral_spectralPVM_freeHamiltonian_diag hm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- **The square root of the free Hamiltonian on the Fourier side**:
`‖H₀ ^ (1/2) u‖² = ∫ 4π² ‖ξ‖² / (2m) ‖𝓕 u ξ‖² dξ` for `u` in the domain. -/
theorem norm_sq_sqrtPosPart_freeHamiltonian (hm : 0 ≤ m)
    (u : ((freeHamiltonian (E := E) F m).sqrtPosPart (isSelfAdjoint_freeHamiltonian m)).domain) :
    ‖(freeHamiltonian F m).sqrtPosPart (isSelfAdjoint_freeHamiltonian m) u‖ ^ 2 =
      ∫ ξ, 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) *
        ‖(𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ 2 *
      ‖(𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) volume :=
    (by fun_prop : Measurable fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ 2).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  rw [norm_sq_sqrtPosPart_freeHamiltonian_eq_toReal hm,
    Lp.eHomogeneousSobolevNorm_sq_eq_lintegral]
  have h (ξ : E) : ENNReal.ofReal (((2 * Real.pi * ‖ξ‖) ^ (1 : ℝ)) ^ 2) *
      ‖(𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2 *
        ‖(𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) := by
    rw [Real.rpow_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  simp_rw [h]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ξ ↦ by positivity) hmeas,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  ring

/-- **The square root of the free Hamiltonian and the gradient**:
`‖H₀ ^ (1/2) u‖² = (2m)⁻¹ ∑ᵢ ‖∂ᵢ u‖²`, where the `∂ᵢ u ∈ L²` are the distributional derivatives of
`u` along an orthonormal basis. -/
theorem norm_sq_sqrtPosPart_freeHamiltonian_eq_sum (hm : 0 ≤ m) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    (u : ((freeHamiltonian (E := E) F m).sqrtPosPart (isSelfAdjoint_freeHamiltonian m)).domain)
    {d : ι → Lp F 2 (volume : Measure E)}
    (hd : ∀ i, ∂_{b i} ((u : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) = d i) :
    ‖(freeHamiltonian F m).sqrtPosPart (isSelfAdjoint_freeHamiltonian m) u‖ ^ 2 =
      (2 * m)⁻¹ * ∑ i, ‖d i‖ ^ 2 := by
  rw [norm_sq_sqrtPosPart_freeHamiltonian_eq_toReal hm, Lp.eHomogeneousSobolevNorm_one_sq b _ hd,
    ENNReal.toReal_sum fun i _ ↦ by simp]
  simp

/-! ### The closed form -/

section Form

variable {q : SemiboundedForm ℂ (Lp F 2 (volume : Measure E))} (hq : q.IsClosed)
  (hd : Dense (q.domain : Set (Lp F 2 (volume : Measure E))))
  (h : q.operator hd = freeHamiltonian F m)

include hq h in
/-- A closed form that represents the free Hamiltonian is nonnegative. -/
theorem isLowerBound_zero_of_operator_eq_freeHamiltonian (hm : 0 ≤ m) : q.IsLowerBound 0 := by
  rw [SemiboundedForm.isLowerBound_iff_forall_operator hq hd, h]
  intro x
  simpa using re_inner_freeHamiltonian_self_nonneg hm x

include hq h in
private theorem exists_form_eq (hm : 0 ≤ m) :
    q.domain = ((freeHamiltonian F m).sqrtPosPart (isSelfAdjoint_freeHamiltonian m)).domain ∧
      ∀ (u : q.domain)
        (hu : (u : Lp F 2 (volume : Measure E)) ∈
          ((freeHamiltonian F m).sqrtPosPart (isSelfAdjoint_freeHamiltonian m)).domain),
        (q.form u u).re =
          ‖(freeHamiltonian F m).sqrtPosPart (isSelfAdjoint_freeHamiltonian m)
            ⟨(u : Lp F 2 (volume : Measure E)), hu⟩‖ ^ 2 := by
  have h₀ := isLowerBound_zero_of_operator_eq_freeHamiltonian hq hd h hm
  have key {A : Lp F 2 (volume : Measure E) →ₗ.[ℂ] Lp F 2 (volume : Measure E)}
      (hA : IsSelfAdjoint A) (hqA : q.operator hd = A) : q.domain = (A.sqrtPosPart hA).domain ∧
        ∀ (u : q.domain) (hu : (u : Lp F 2 (volume : Measure E)) ∈ (A.sqrtPosPart hA).domain),
          (q.form u u).re =
            ‖A.sqrtPosPart hA ⟨(u : Lp F 2 (volume : Measure E)), hu⟩‖ ^ 2 := by
    subst hqA
    exact ⟨SemiboundedForm.domain_eq_domain_sqrtPosPart hq hd h₀, fun u _ ↦
      (SemiboundedForm.norm_sq_sqrtPosPart hq hd h₀ u).symm⟩
  exact key _ h

include hq h in
/-- **The form domain of the free Hamiltonian is the Sobolev space `H¹`**: a closed form that
represents `H₀` has domain `H¹(E; F)`. -/
theorem mem_domain_iff_memSobolev_of_operator_eq_freeHamiltonian (hm : 0 < m)
    {u : Lp F 2 (volume : Measure E)} : u ∈ q.domain ↔ MemSobolev 1 2 (u : 𝓢'(E, F)) := by
  rw [(exists_form_eq hq hd h hm.le).1, mem_domain_sqrtPosPart_freeHamiltonian_iff_memSobolev hm]

include hq h in
/-- **The closed form of the free Hamiltonian on the Fourier side**:
`q u u = ∫ 4π² ‖ξ‖² / (2m) ‖𝓕 u ξ‖² dξ` for `u` in the domain of `q`. -/
theorem re_form_self_of_operator_eq_freeHamiltonian (hm : 0 ≤ m) (u : q.domain) :
    (q.form u u).re = ∫ ξ, 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) *
      ‖(𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
  obtain ⟨hdom, hform⟩ := exists_form_eq hq hd h hm
  rw [hform u (hdom.le u.property), norm_sq_sqrtPosPart_freeHamiltonian hm]

include hq h in
/-- **The closed form of the free Hamiltonian is the Dirichlet form**:
`q u u = (2m)⁻¹ ∑ᵢ ‖∂ᵢ u‖²` for `u` in the domain of `q` with derivatives `∂ᵢ u ∈ L²`. -/
theorem re_form_self_eq_sum_of_operator_eq_freeHamiltonian (hm : 0 ≤ m) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : q.domain) {d : ι → Lp F 2 (volume : Measure E)}
    (hd' : ∀ i, ∂_{b i} ((u : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) = d i) :
    (q.form u u).re = (2 * m)⁻¹ * ∑ i, ‖d i‖ ^ 2 := by
  obtain ⟨hdom, hform⟩ := exists_form_eq hq hd h hm
  have hu := hdom.le u.property
  exact (hform u hu).trans
    (norm_sq_sqrtPosPart_freeHamiltonian_eq_sum hm b ⟨(u : Lp F 2 (volume : Measure E)), hu⟩ hd')

end Form

end TauCeti
