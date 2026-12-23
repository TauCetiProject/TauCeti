/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EllipticSystem.EnergyForm
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TestFunction.Pi
import TauCeti.Analysis.Matrix.ContinuousBilinearForm
import TauCeti.Analysis.PDE.EllipticSystem.Hadamard
import TauCeti.Analysis.PDE.EllipticSystem.Legendre
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Topology.Algebra.Support

/-!
# Gårding's inequality for systems

Let `A` be a constant coefficient tensor of a system of `N` equations in `d` variables satisfying
the Legendre–Hadamard condition `A(ζ ⊗ η) : (ζ ⊗ η) ≥ λ |ζ|² |η|²`. Then

`∫_Ω A∇u : ∇u ≥ λ ‖∇u‖²_{L²(Ω)}` for every `u ∈ H¹₀(Ω)^N`

on every open set `Ω ⊆ ℝ^d` (`TauCeti.PDE.garding_of_constant`), for every real `λ` and every
additive Haar measure. Unlike the Legendre condition, the Legendre–Hadamard condition does not bound
the integrand `A∇u : ∇u` below pointwise; the inequality holds only after integration.
For a smooth compactly supported `φ` (`TauCeti.PDE.garding_of_constant_of_hasCompactSupport`),
Plancherel's theorem turns `∂_α` into multiplication by `2πi ξ_α`, so that
`∫ A∇φ : ∇φ = ∫ Re ((ζ(ξ) ⊗ ξ)^* A (ζ(ξ) ⊗ ξ)) dξ` with `ζ(ξ) = 2πi φ̂(ξ)`. The Legendre–Hadamard
condition applied to the real and imaginary parts of `ζ(ξ)` (`TauCeti.PDE.legendreHadamard_complex`)
bounds the integrand below by `λ |ζ(ξ)|² |ξ|²`, whose integral is `λ ∫ |∇φ|²`. Both sides of the
inequality are continuous on `H¹(Ω)^N`, and test functions are dense in `H¹₀(Ω)`.

The constant is optimal: on a nonempty open set, the inequality with constant `λ` implies the
Legendre–Hadamard condition with constant `λ` (`TauCeti.PDE.legendreHadamard_of_garding`), by
Hadamard's oscillating test maps (`IsOpen.legendreHadamard_of_integral_nonneg`) applied to the
bilinear form of `A − λ I`.

Under the stronger Legendre condition `Aξ : ξ ≥ λ |ξ|²` for all `ξ ∈ ℝ^{N×d}`, the principal part
is bounded below pointwise, and the inequality extends to measurable coefficients and lower-order
terms, on all of `H¹(Ω)^N` rather than only on `H¹₀(Ω)^N`. If `|b(x)ξ| ≤ K|ξ|` and
`c(x)v · v ≥ −γ|v|²` almost everywhere, Young's inequality absorbs the first-order term
(`TauCeti.PDE.garding_systemEnergyForm_integrand_of_legendre`), and for every `ε > 0`

`B(u, u) ≥ (λ − ε) ‖∇u‖²_{L²(Ω)} − (K²/(4ε) + γ) ‖u‖²_{L²(Ω)}` for every `u ∈ H¹(Ω)^N`

(`TauCeti.PDE.garding_systemEnergyForm_self_of_legendre`). For `λ > 0` and entries of `b`, `c`
bounded by `M`, the choice `ε = λ/2` gives `B(u, u) ≥ (λ/2) ‖∇u‖² − β ‖u‖²` with `β` depending
only on `λ`, `M`, `N` and `d` (`TauCeti.PDE.exists_garding_of_legendre`).

## References

* M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, 2012, Chapter 3.
* W. McLean, *Strongly Elliptic Systems and Boundary Integral Equations*, Cambridge University
  Press, 2000, Chapter 4.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace SchwartzMap LineDeriv
open scoped FourierTransform ContDiff Matrix InnerProductSpace ComplexConjugate

namespace TauCeti.PDE

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix (κ × ι) (κ × ι) ℝ} {lam : ℝ}

/-- Gårding's inequality for complex Schwartz maps, by Plancherel's theorem. -/
private theorem garding_schwartz
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (f : κ → 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    lam * ∑ q : κ × ι, ∫ x, ‖∂_{EuclideanSpace.basisFun ι ℝ q.2} (f q.1) x‖ ^ 2 ≤
      ∑ q, ∑ q', A q q' * ∫ x, (⟪∂_{EuclideanSpace.basisFun ι ℝ q.2} (f q.1) x,
        ∂_{EuclideanSpace.basisFun ι ℝ q'.2} (f q'.1) x⟫_ℂ).re := by
  have hint (g h : 𝓢(EuclideanSpace ℝ ι, ℂ)) : Integrable fun x => ⟪g x, h x⟫_ℂ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (g.toLp 2) (h.toLp 2)).congr ?_
    filter_upwards [g.coeFn_toLp two_ne_zero, h.coeFn_toLp two_ne_zero] with x hg hh
    rw [hg, hh]
  set e := EuclideanSpace.basisFun ι ℝ
  set D : κ × ι → 𝓢(EuclideanSpace ℝ ι, ℂ) := fun q => ∂_{e q.2} (f q.1)
  set G : κ × ι → 𝓢(EuclideanSpace ℝ ι, ℂ) := fun q => 𝓕 (D q)
  -- On the Fourier side the derivative is multiplication by `2πi ξ_α`.
  have hG (q : κ × ι) (ξ : EuclideanSpace ℝ ι) :
      G q ξ = (2 * Real.pi * Complex.I * 𝓕 (f q.1) ξ) * (ξ q.2 : ℂ) := by
    simp only [G, D, SchwartzMap.fourier_lineDerivOp_apply, e, EuclideanSpace.inner_basisFun_real,
      smul_eq_mul]
    ring
  have hre (g h : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
      ∫ x, (⟪g x, h x⟫_ℂ).re = ∫ ξ, (⟪𝓕 g ξ, 𝓕 h ξ⟫_ℂ).re := by
    have h₁ := Complex.reCLM.integral_comp_comm (hint g h)
    have h₂ := Complex.reCLM.integral_comp_comm (hint (𝓕 g) (𝓕 h))
    simp only [Complex.reCLM_apply] at h₁ h₂
    rw [h₁, h₂, integral_inner_fourier_fourier]
  have hnorm (q : κ × ι) : Integrable fun ξ => ‖G q ξ‖ ^ 2 :=
    ((G q).memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero
  have hinner (q q' : κ × ι) : Integrable fun ξ => A q q' * (⟪G q ξ, G q' ξ⟫_ℂ).re :=
    (hint (G q) (G q')).re.const_mul _
  calc lam * ∑ q, ∫ x, ‖D q x‖ ^ 2 = lam * ∑ q, ∫ ξ, ‖G q ξ‖ ^ 2 := by
        simp only [G, integral_norm_sq_fourier]
    _ = ∫ ξ, lam * ∑ q, ‖G q ξ‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun q _ => hnorm q]
    _ ≤ ∫ ξ, ∑ q, ∑ q', A q q' * (⟪G q ξ, G q' ξ⟫_ℂ).re := by
        refine integral_mono ((integrable_finsetSum _ fun q _ => hnorm q).const_mul lam)
          (integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun q' _ => hinner q q')
          fun ξ => ?_
        have h := legendreHadamard_complex hA (fun i => 2 * Real.pi * Complex.I * 𝓕 (f i) ξ)
          fun α => ξ α
        simp only [mul_comm (starRingEnd ℂ _)] at h
        simp only [hG, RCLike.inner_apply]
        refine le_trans (le_of_eq ?_) h
        rw [mul_assoc lam, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    _ = ∑ q, ∑ q', A q q' * ∫ ξ, (⟪G q ξ, G q' ξ⟫_ℂ).re := by
        rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun q' _ => hinner q q']
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_finsetSum _ fun q' _ => hinner q q']
        simp only [integral_const_mul]
    _ = ∑ q, ∑ q', A q q' * ∫ x, (⟪D q x, D q' x⟫_ℂ).re := by
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
        exact congrArg _ (hre (D q) (D q')).symm

/-- Gårding's inequality for smooth compactly supported maps under Lebesgue measure, from the one
for complex Schwartz maps. -/
private theorem garding_volume
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    {φ : EuclideanSpace ℝ ι → κ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    lam * ∫ x, ∑ q, classicalGradMatrix φ x q ^ 2 ≤
      ∫ x, classicalGradMatrix φ x ⬝ᵥ (A *ᵥ classicalGradMatrix φ x) := by
  set M := classicalGradMatrix φ with hMdef
  have hint (q q' : κ × ι) : Integrable fun x => M x q * M x q' :=
    hφ.integrable_comp_classicalGradMatrix (g := fun m => m q * m q') (by simp) hc (by fun_prop)
      (by simp)
  have hφi (i : κ) : ContDiff ℝ ∞ fun x => φ x i := contDiff_pi.1 hφ i
  have hci (i : κ) : HasCompactSupport fun x => (φ x i : ℂ) :=
    hc.mono fun x hx h0 => hx (by simp [h0])
  let g (i : κ) : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
    (hci i).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hφi i))
  have hg (q : κ × ι) (x : EuclideanSpace ℝ ι) :
      ∂_{EuclideanSpace.basisFun ι ℝ q.2} (g q.1) x = (M x q : ℂ) := by
    have hd : DifferentiableAt ℝ (fun y => φ y q.1) x :=
      ((hφi q.1).differentiable (by simp)).differentiableAt
    have hcoe : ⇑(g q.1) = Complex.ofRealCLM ∘ fun y => φ y q.1 :=
      funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    rw [lineDerivOp_apply_eq_fderiv, hcoe, hMdef,
      (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
      ((hφ.differentiable (by simp)) x).classicalGradMatrix_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have h := garding_schwartz hA g
  simp only [hg, Complex.norm_real, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  rw [integral_dotProduct_mulVec A hint,
    integral_finsetSum _ fun q _ => by simpa only [sq] using hint q q]
  refine h.trans_eq (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_)
  simp only [mul_comm (M _ q')]

/-- **Gårding's inequality for smooth compactly supported maps.** If the constant tensor `A`
satisfies the Legendre–Hadamard condition with constant `λ`, then for every smooth compactly
supported `φ : ℝ^d → ℝ^N` and every additive Haar measure,
`∫ A∇φ : ∇φ ≥ λ ∫ |∇φ|²`. -/
theorem garding_of_constant_of_hasCompactSupport {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure]
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    {φ : EuclideanSpace ℝ ι → κ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    lam * ∫ x, ∑ q, classicalGradMatrix φ x q ^ 2 ∂mu ≤
      ∫ x, classicalGradMatrix φ x ⬝ᵥ (A *ᵥ classicalGradMatrix φ x) ∂mu := by
  -- `mu` is a nonnegative multiple of Lebesgue measure.
  rw [Measure.isAddLeftInvariant_eq_smul mu volume]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, mul_left_comm lam]
  gcongr
  exact garding_volume hA hφ hc

open scoped Distributions in
/-- **Gårding's inequality for constant coefficients.** If the constant tensor `A` satisfies the
Legendre–Hadamard condition with constant `λ`, then `∫_Ω A∇u : ∇u ≥ λ ‖∇u‖²_{L²(Ω)}` for every
`u ∈ H¹₀(Ω)^N`, on every open set `Ω`, for every real `λ` and every additive Haar measure. -/
theorem garding_of_constant {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι))
    (hA : ∀ (ζ : κ → ℝ) (η : ι → ℝ), lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2))
    (u : κ → W1p0 mu Omega 2) :
    lam * ∑ i, ‖W1p.gradient (u i : W1p mu Omega 2)‖ ^ 2 ≤
      systemEnergyForm (fun _ => A) 0 0 (fun i => (u i : W1p mu Omega 2))
        (fun i => (u i : W1p mu Omega 2)) := by
  -- The inequality is a closed condition on `H¹(Ω)^N`.
  let S : Set (κ → W1p mu Omega 2) :=
    {v | lam * ∑ i, ‖W1p.gradient (v i)‖ ^ 2 ≤ systemEnergyForm (fun _ => A) 0 0 v v}
  have hS : IsClosed S := isClosed_le
    (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((W1p.gradient.continuous.comp (continuous_apply i)).norm.pow 2)))
    ((continuous_systemEnergyForm_const_zero_zero A).comp (continuous_id.prodMk continuous_id))
  -- It holds for families of test functions, by the inequality for smooth maps.
  let T : (κ → 𝓓(Omega, ℝ)) → κ → W1p mu Omega 2 :=
    fun ψ i => W1p.ofTestFunctionₗ mu Omega 2 (ψ i)
  have htest (ψ : κ → 𝓓(Omega, ℝ)) : T ψ ∈ S := by
    have h := garding_of_constant_of_hasCompactSupport (mu := mu) hA
      (TestFunction.contDiff_pi ψ)
      (hasCompactSupport_pi_iff.2 fun i => (ψ i).hasCompactSupport)
    rwa [← sum_norm_gradient_ofTestFunctionₗ_sq,
      ← systemEnergyForm_const_zero_zero_ofTestFunctionₗ] at h
  -- Families of test functions are dense in `H¹₀(Ω)^N`.
  have hu : (fun i => (u i : W1p mu Omega 2)) ∈ closure (Set.range T) := by
    -- `T` is `Pi.map` of the embedding, so its range is a product of ranges.
    rw [show Set.range T = _ from Set.range_piMap fun _ => W1p.ofTestFunctionₗ mu Omega 2,
      closure_pi_set]
    exact fun i _ => coe_w1p0Submodule (mu := mu) (Omega := Omega) (p := 2) ▸ (u i).property
  exact closure_minimal (Set.range_subset_iff.2 htest) hS hu

open scoped Distributions in
/-- **The constant in Gårding's inequality is optimal.** If a constant tensor `A` satisfies
`∫_Ω A∇u : ∇u ≥ λ ‖∇u‖²_{L²(Ω)}` for every `u ∈ H¹₀(Ω)^N` on a nonempty open set `Ω`, then `A`
satisfies the Legendre–Hadamard condition with constant `λ`. -/
theorem legendreHadamard_of_garding {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (h : ∀ u : κ → W1p0 mu Omega 2,
      lam * ∑ i, ‖W1p.gradient (u i : W1p mu Omega 2)‖ ^ 2 ≤
        systemEnergyForm (fun _ => A) 0 0 (fun i => (u i : W1p mu Omega 2))
          (fun i => (u i : W1p mu Omega 2)))
    (ζ : κ → ℝ) (η : ι → ℝ) :
    lam * (∑ i, ζ i ^ 2) * (∑ α, η α ^ 2) ≤
      (fun q : κ × ι => ζ q.1 * η q.2) ⬝ᵥ (A *ᵥ fun q : κ × ι => ζ q.1 * η q.2) := by
  classical
  obtain ⟨x, hx⟩ := hΩ
  set B := (A - lam • 1).toContinuousLinearMap₂'
  have hB (ξ : κ × ι → ℝ) : B ξ ξ = ξ ⬝ᵥ (A *ᵥ ξ) - lam * (ξ ⬝ᵥ ξ) := by
    simp [B, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec]
  -- The bilinear form of `A - λ I` is nonnegative on gradients of test maps.
  have hnonneg (φ : EuclideanSpace ℝ ι → κ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ Omega) :
      0 ≤ ∫ y, B (classicalGradMatrix φ y) (classicalGradMatrix φ y) ∂mu := by
    -- The components of the test map `φ` are test functions on `Ω`.
    let Φ : 𝓓(Omega, κ → ℝ) := ⟨φ, hφ, hc, hs⟩
    have hu := h fun i =>
      ⟨W1p.ofTestFunctionₗ mu Omega 2 (TestFunction.postcompCLM (𝕜 := ℝ) (.proj i) Φ),
        W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩
    rw [sum_norm_gradient_ofTestFunctionₗ_sq, systemEnergyForm_const_zero_zero_ofTestFunctionₗ]
      at hu
    simp only [hB, Matrix.dotProduct_self_eq_sum_sq]
    rw [integral_sub
      (hφ.integrable_comp_classicalGradMatrix (g := fun ξ => ξ ⬝ᵥ (A *ᵥ ξ)) (by simp) hc
        (by fun_prop) (by simp))
      ((hφ.integrable_comp_classicalGradMatrix (g := fun ξ => ∑ q, ξ q ^ 2) (by simp) hc
        (by fun_prop) (by simp)).const_mul lam), integral_const_mul, sub_nonneg]
    exact hu
  -- Hence it is nonnegative on rank-one matrices, by Hadamard's oscillating test maps.
  have key := Omega.isOpen.legendreHadamard_of_integral_nonneg (μ := mu) (A := fun _ => B)
    continuousOn_const hnonneg hx ζ η
  rw [hB, Matrix.mul_dotProduct_mul, Matrix.dotProduct_self_eq_sum_sq,
    Matrix.dotProduct_self_eq_sum_sq, sub_nonneg, ← mul_assoc] at key
  exact key

/-! ### The Legendre condition -/

section Legendre

/-- **The pointwise Gårding bound under the Legendre condition.** If `A` satisfies the Legendre
condition `A ξ : ξ ≥ λ |ξ|²` at `ξ`, `|b ξ|² ≤ K² |ξ|²` and `c v ⬝ v ≥ -γ |v|²`, then for every
`ε > 0` the integrand of the energy form satisfies
`A ξ : ξ + v ⬝ b ξ + v ⬝ c v ≥ (λ - ε) |ξ|² - (K²/(4ε) + γ) |v|²`. -/
theorem garding_systemEnergyForm_integrand_of_legendre {b : Matrix κ (κ × ι) ℝ}
    {c : Matrix κ κ ℝ} {K γ ε : ℝ} (hε : 0 < ε) {ξ : κ × ι → ℝ} {v : κ → ℝ}
    (hA : lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) (hb : (b *ᵥ ξ) ⬝ᵥ (b *ᵥ ξ) ≤ K ^ 2 * (ξ ⬝ᵥ ξ))
    (hc : -γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (c *ᵥ v)) :
    (lam - ε) * (ξ ⬝ᵥ ξ) - (K ^ 2 / (4 * ε) + γ) * (v ⬝ᵥ v) ≤
      ξ ⬝ᵥ (A *ᵥ ξ) + v ⬝ᵥ (b *ᵥ ξ) + v ⬝ᵥ (c *ᵥ v) := by
  have hξ := Matrix.dotProduct_self_nonneg ξ
  have hv := Matrix.dotProduct_self_nonneg v
  set Y := ε * (ξ ⬝ᵥ ξ) + K ^ 2 / (4 * ε) * (v ⬝ᵥ v)
  -- Young's inequality `|v ⬝ b ξ| ≤ Y`, from Cauchy–Schwarz and `4 ε (K²/(4ε)) = K²`.
  have hsq : (v ⬝ᵥ (b *ᵥ ξ)) ^ 2 ≤ Y ^ 2 := by
    have hY : Y ^ 2 = (ε * (ξ ⬝ᵥ ξ) - K ^ 2 / (4 * ε) * (v ⬝ᵥ v)) ^ 2 +
        (v ⬝ᵥ v) * (K ^ 2 * (ξ ⬝ᵥ ξ)) := by
      simp only [Y]
      field_simp
      ring
    calc (v ⬝ᵥ (b *ᵥ ξ)) ^ 2 ≤ (v ⬝ᵥ v) * ((b *ᵥ ξ) ⬝ᵥ (b *ᵥ ξ)) :=
          Matrix.dotProduct_sq_le_dotProduct_self_mul_dotProduct_self _ _
      _ ≤ (v ⬝ᵥ v) * (K ^ 2 * (ξ ⬝ᵥ ξ)) := mul_le_mul_of_nonneg_left hb hv
      _ ≤ Y ^ 2 := by rw [hY]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hYb := (abs_le_of_sq_le_sq' hsq
    (add_nonneg (mul_nonneg hε.le hξ) (mul_nonneg (by positivity) hv))).1
  simp only [Y] at hYb
  linarith

/-- **Gårding's inequality under the Legendre condition.** Let `A`, `b`, `c` be measurable
coefficients on `Ω`, with `A` and `c` essentially bounded. If almost everywhere on `Ω` the tensor
`A` satisfies the Legendre condition with constant `λ`, `b` has operator norm at most `|K|`, and
the quadratic form of `c` is bounded below by `-γ`, then for every `ε > 0`

`B(u, u) ≥ (λ - ε) ‖∇u‖²_{L²(Ω)} - (K²/(4ε) + γ) ‖u‖²_{L²(Ω)}`

for every `u ∈ H¹(Ω)^N`, not only on `H¹₀(Ω)^N`, on every open set `Ω`. With `ε = λ/2` this is
`B(u, u) ≥ (λ/2) ‖∇u‖² - (K²/(2λ) + γ) ‖u‖²`. -/
theorem garding_systemEnergyForm_self_of_legendre {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ}
    {b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ} {c : EuclideanSpace ℝ ι → Matrix κ κ ℝ}
    {K γ ε : ℝ} (hε : 0 < ε) (hA : ∀ q q', MemLp (fun x ↦ A x q q') ⊤ (mu.restrict Omega))
    (hbm : ∀ i q, AEStronglyMeasurable (fun x ↦ b x i q) (mu.restrict Omega))
    (hc : ∀ i j, MemLp (fun x ↦ c x i j) ⊤ (mu.restrict Omega))
    (hAl : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ))
    (hbK : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ, (b x *ᵥ ξ) ⬝ᵥ (b x *ᵥ ξ) ≤ K ^ 2 * (ξ ⬝ᵥ ξ))
    (hcγ : ∀ᵐ x ∂mu.restrict Omega, ∀ v, -γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (c x *ᵥ v))
    (u : κ → W1p mu Omega 2) :
    (lam - ε) * ∑ i, ‖W1p.gradient (u i)‖ ^ 2 -
        (K ^ 2 / (4 * ε) + γ) * ∑ i, ‖W1p.value (u i)‖ ^ 2 ≤
      systemEnergyForm A b c u u := by
  classical
  -- The entries of `b` are bounded by `|K|`, as `|b e_q|² ≤ K²` for the basis vectors `e_q`.
  have hb (i : κ) (q : κ × ι) : MemLp (fun x ↦ b x i q) ⊤ (mu.restrict Omega) := by
    refine memLp_top_of_bound (hbm i q) |K| ?_
    filter_upwards [hbK] with x hx
    have h := hx (Pi.single q 1)
    rw [Matrix.mulVec_single_one, dotProduct_single, Pi.single_eq_same, mul_one, mul_one,
      Matrix.dotProduct_self_eq_sum_sq] at h
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (abs_nonneg K)
    rw [sq_abs]
    exact le_trans (Finset.single_le_sum (f := fun i' ↦ (b x).col q i' ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) h
  have hgrad : Integrable (fun x ↦ ∑ q, gradMatrix u x q ^ 2) (mu.restrict Omega) :=
    integrable_finsetSum _ fun q _ ↦ by
      simpa only [sq] using (integrableOn_gradMatrix_mul_gradMatrix u u q q).integrable
  have hval : Integrable (fun x ↦ ∑ i, valueVec u x i ^ 2) (mu.restrict Omega) :=
    integrable_finsetSum _ fun i _ ↦ by
      simpa only [sq] using (integrableOn_valueVec_mul_valueVec u u i i).integrable
  rw [← setIntegral_sum_sq_gradMatrix, ← setIntegral_sum_sq_valueVec, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub (hgrad.const_mul _) (hval.const_mul _),
    systemEnergyForm_def]
  refine integral_mono_ae ((hgrad.const_mul _).sub (hval.const_mul _))
    (integrable_systemEnergyForm_integrand hA hb hc u u) ?_
  filter_upwards [hAl, hbK, hcγ] with x hAx hbx hcx
  simpa only [Matrix.dotProduct_self_eq_sum_sq] using
    garding_systemEnergyForm_integrand_of_legendre hε (hAx (gradMatrix u x))
      (hbx (gradMatrix u x)) (hcx (valueVec u x))

/-- **Gårding's inequality under the Legendre condition, with entrywise bounds.** For `λ > 0` and
`M` there is `β`, depending only on `λ`, `M`, `N` and `d`, with the following property. On every
open set `Ω`, if `A` is measurable, essentially bounded and satisfies the Legendre condition with
constant `λ` almost everywhere, and `b`, `c` are measurable with entries bounded by `M` almost
everywhere, then `B(u, u) ≥ (λ/2) ‖∇u‖²_{L²(Ω)} - β ‖u‖²_{L²(Ω)}` for every `u ∈ H¹(Ω)^N`. -/
theorem exists_garding_of_legendre (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (M : ℝ) (hlam : 0 < lam) :
    ∃ β : ℝ, ∀ (Omega : Opens (EuclideanSpace ℝ ι))
      (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
      (b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ) (c : EuclideanSpace ℝ ι → Matrix κ κ ℝ),
      (∀ q q', MemLp (fun x ↦ A x q q') ⊤ (mu.restrict Omega)) →
      (∀ i q, AEStronglyMeasurable (fun x ↦ b x i q) (mu.restrict Omega)) →
      (∀ i j, AEStronglyMeasurable (fun x ↦ c x i j) (mu.restrict Omega)) →
      (∀ᵐ x ∂mu.restrict Omega, ∀ i q, |b x i q| ≤ M) →
      (∀ᵐ x ∂mu.restrict Omega, ∀ i j, |c x i j| ≤ M) →
      (∀ᵐ x ∂mu.restrict Omega, ∀ ξ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ)) →
      ∀ u : κ → W1p mu Omega 2,
        lam / 2 * ∑ i, ‖W1p.gradient (u i)‖ ^ 2 - β * ∑ i, ‖W1p.value (u i)‖ ^ 2 ≤
          systemEnergyForm A b c u u := by
  set N : ℝ := (Fintype.card κ : ℝ)
  set D : ℝ := (Fintype.card (κ × ι) : ℝ)
  refine ⟨N * D * M ^ 2 / (2 * lam) + N * |M|, fun Omega A b c hA hbm hcm hb hc hAl u ↦ ?_⟩
  -- `b` has operator norm at most `√(N D) |M|`.
  have hK : (√(N * D) * M) ^ 2 = N * D * M ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hbK : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ,
      (b x *ᵥ ξ) ⬝ᵥ (b x *ᵥ ξ) ≤ (√(N * D) * M) ^ 2 * (ξ ⬝ᵥ ξ) := by
    filter_upwards [hb] with x hx ξ
    rw [hK]
    exact Matrix.dotProduct_self_mulVec_le_of_abs_le hx ξ
  -- The quadratic form of `c` is bounded below by `-N |M|`, by Cauchy–Schwarz.
  have hcγ : ∀ᵐ x ∂mu.restrict Omega, ∀ v, -(N * |M|) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (c x *ᵥ v) := by
    filter_upwards [hc] with x hx v
    have h := Matrix.abs_dotProduct_le_mul_dotProduct_self_of_dotProduct_self_le
      (u := c x *ᵥ v) (by positivity : 0 ≤ N * |M|)
      ((Matrix.dotProduct_self_mulVec_le_of_abs_le hx v).trans_eq (by rw [mul_pow, sq_abs]; ring))
    linarith [neg_abs_le (v ⬝ᵥ (c x *ᵥ v))]
  have hcm' (i j : κ) : MemLp (fun x ↦ c x i j) ⊤ (mu.restrict Omega) :=
    memLp_top_of_bound (hcm i j) M <| by
      filter_upwards [hc] with x hx using (Real.norm_eq_abs _).trans_le (hx i j)
  have h := garding_systemEnergyForm_self_of_legendre (half_pos hlam) hA hbm hcm' hAl hbK hcγ u
  rwa [hK, sub_half, show 4 * (lam / 2) = 2 * lam by ring] at h

end Legendre

end TauCeti.PDE
