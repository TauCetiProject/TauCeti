/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.Pseudodifferential.Quantization

/-!
# Quantization of polynomial differential symbols

A finite differential expression `u ↦ ∑ i ∈ s, bᵢ(x) (∂^{vᵢ} u)(x)` has left
Fourier symbol `∑ i ∈ s, (∏ j, i ⟪ξ, vᵢⱼ⟫) bᵢ(x)`. Here the directions are arbitrary
real vectors, the derivative orders may vary with the summand, and the coefficients are
continuous complex-linear maps between the input and output fibers.

`TauCeti.quantizeSchwartzValue_differentialSymbol` proves exact equality between this
expression and Kohn–Nirenberg quantization on Schwartz input. In particular the factor for
an order-`k` derivative is `i^k`, and there is no residual smoothing term. The frequency
rescaling by `2π` is the one in `TauCeti.quantizeSchwartzValue`.

No regularity or boundedness of the position-dependent coefficients is needed for the
pointwise identity or its absolute convergence: at a fixed position these are finitely
many fixed linear maps applied to Fourier transforms of Schwartz derivatives. Smooth
coefficients give smooth outputs. The support theorem records locality of these operators.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (1.1)–(1.4), for quantization and its differential-operator convention.
-/

public section

noncomputable section

open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace LineDeriv
open MeasureTheory Real FourierTransform

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {ι : Type*} {k : ι → ℕ}

/-- The left Fourier symbol of a finite differential expression with coefficient maps `b`
and derivative directions `v`. Each directional derivative contributes `i ⟪ξ, v⟫`. -/
def differentialSymbol (s : Finset ι) (v : ∀ i, Fin (k i) → E)
    (b : ι → E → V →L[ℂ] W) : E × E → V →L[ℂ] W :=
  fun p ↦ ∑ i ∈ s, (∏ j, (Complex.I * (⟪p.2, v i j⟫ : ℂ))) • b i p.1

theorem differentialSymbol_def (s : Finset ι) (v : ∀ i, Fin (k i) → E)
    (b : ι → E → V →L[ℂ] W) (p : E × E) :
    differentialSymbol s v b p =
      ∑ i ∈ s, (∏ j, (Complex.I * (⟪p.2, v i j⟫ : ℂ))) • b i p.1 := (rfl)

/-- The Fourier symbol of a differential expression is `i^order` times its geometric
polynomial symbol, separately in each summand. -/
theorem differentialSymbol_eq_sum_pow_mul (s : Finset ι) (v : ∀ i, Fin (k i) → E)
    (b : ι → E → V →L[ℂ] W) (p : E × E) :
    differentialSymbol s v b p =
      ∑ i ∈ s, (Complex.I ^ k i * ∏ j, (⟪p.2, v i j⟫ : ℂ)) • b i p.1 := by
  simp [differentialSymbol, Finset.prod_mul_distrib]

@[simp]
theorem differentialSymbol_empty (v : ∀ i, Fin (k i) → E)
    (b : ι → E → V →L[ℂ] W) : differentialSymbol ∅ v b = 0 := by
  funext _
  simp [differentialSymbol]

@[simp]
theorem differentialSymbol_singleton (i : ι) (v : ∀ i, Fin (k i) → E)
    (b : ι → E → V →L[ℂ] W) (p : E × E) :
    differentialSymbol {i} v b p =
      (∏ j, (Complex.I * (⟪p.2, v i j⟫ : ℂ))) • b i p.1 := by
  simp [differentialSymbol]

@[simp]
theorem differentialSymbol_insert [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∉ s)
    (v : ∀ i, Fin (k i) → E) (b : ι → E → V →L[ℂ] W) (p : E × E) :
    differentialSymbol (insert i s) v b p =
      (∏ j, (Complex.I * (⟪p.2, v i j⟫ : ℂ))) • b i p.1 +
        differentialSymbol s v b p := by
  simp [differentialSymbol, Finset.sum_insert hi]

@[simp]
theorem differentialSymbol_zero (s : Finset ι) (v : ∀ i, Fin (k i) → E) :
    differentialSymbol s v (0 : ι → E → V →L[ℂ] W) = 0 := by
  funext p
  simp [differentialSymbol]

@[simp]
theorem differentialSymbol_add (s : Finset ι) (v : ∀ i, Fin (k i) → E)
    (b c : ι → E → V →L[ℂ] W) (p : E × E) :
    differentialSymbol s v (b + c) p =
      differentialSymbol s v b p + differentialSymbol s v c p := by
  simp [differentialSymbol, smul_add, Finset.sum_add_distrib]

/-- The symbol of a differential expression of order at most `N` is the sum over `j ≤ N` of the
symbols of its summands of order `j`. -/
theorem differentialSymbol_eq_sum_range_filter (N : ℕ) (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (b : ι → E → V →L[ℂ] W) (hk : ∀ i ∈ s, k i ≤ N) (p : E × E) :
    differentialSymbol s v b p =
      ∑ j ∈ Finset.range (N + 1), differentialSymbol {i ∈ s | k i = j} v b p := by
  simp only [differentialSymbol_def]
  exact (Finset.sum_fiberwise_of_maps_to
    (fun i hi => Finset.mem_range_succ_iff.2 (hk i hi)) _).symm

@[simp]
theorem differentialSymbol_smul (s : Finset ι) (v : ∀ i, Fin (k i) → E)
    (z : ℂ) (b : ι → E → V →L[ℂ] W) :
    differentialSymbol s v (z • b) = z • differentialSymbol s v b := by
  funext p
  simp [differentialSymbol, smul_comm _ z, Finset.smul_sum]

/-- Multiplying every coefficient by a scalar function `c` of the position multiplies the symbol by
`c(x)`. -/
@[simp]
theorem differentialSymbol_fun_smul (s : Finset ι) (v : ∀ i, Fin (k i) → E) (c : E → ℂ)
    (b : ι → E → V →L[ℂ] W) (p : E × E) :
    differentialSymbol s v (fun i x ↦ c x • b i x) p = c p.1 • differentialSymbol s v b p := by
  simp [differentialSymbol, smul_comm _ (c p.1), Finset.smul_sum]

/-- The symbol of a differential expression indexed by a disjoint union `s ⊕ t` is the sum of the
symbols of its two parts. -/
@[simp]
theorem differentialSymbol_disjSum {κ : Type*} {l : ι ⊕ κ → ℕ} (s : Finset ι) (t : Finset κ)
    (v : ∀ i, Fin (l i) → E) (b : ι ⊕ κ → E → V →L[ℂ] W) (p : E × E) :
    differentialSymbol (s.disjSum t) v b p =
      differentialSymbol s (fun i ↦ v (.inl i)) (fun i ↦ b (.inl i)) p +
        differentialSymbol t (fun j ↦ v (.inr j)) (fun j ↦ b (.inr j)) p :=
  Finset.sum_disjSum ..

/-- The norm of a polynomial differential symbol is at most the sum over its summands of
`‖ξ‖ ^ order` times the norms of the derivative directions and of the coefficient. -/
theorem norm_differentialSymbol_le (s : Finset ι) (v : ∀ i, Fin (k i) → E)
    (b : ι → E → V →L[ℂ] W) (x ξ : E) :
    ‖differentialSymbol s v b (x, ξ)‖ ≤ ∑ i ∈ s, ‖ξ‖ ^ k i * (∏ j, ‖v i j‖) * ‖b i x‖ := by
  rw [differentialSymbol_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Complex.norm_prod]
  gcongr
  calc ∏ j, ‖Complex.I * (⟪ξ, v i j⟫ : ℂ)‖ ≤ ∏ j, ‖ξ‖ * ‖v i j‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
          exact norm_inner_le_norm ξ (v i j)
    _ = ‖ξ‖ ^ k i * ∏ j, ‖v i j‖ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Coefficients of class `C^r` give a polynomial differential symbol of class `C^r` jointly in
the position and the frequency. -/
theorem contDiff_differentialSymbol {r : ℕ∞} (s : Finset ι) (v : ∀ i, Fin (k i) → E)
    {b : ι → E → V →L[ℂ] W} (hb : ∀ i ∈ s, ContDiff ℝ r (b i)) :
    ContDiff ℝ r (differentialSymbol s v b) := by
  refine ContDiff.sum fun i hi ↦ ?_
  have hprod : ContDiff ℝ r fun p : E × E ↦ ∏ j, (Complex.I * (⟪p.2, v i j⟫ : ℂ)) :=
    contDiff_prod fun j _ ↦ contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_const))
  exact hprod.smul ((hb i hi).comp contDiff_fst)

/-- If every summand has order `d`, the polynomial differential symbol is homogeneous of
degree `d` in the frequency. -/
theorem differentialSymbol_smul_snd (s : Finset ι) (v : ∀ i, Fin (k i) → E)
    (b : ι → E → V →L[ℂ] W) {d : ℕ} (hk : ∀ i ∈ s, k i = d) (x ξ : E) (t : ℝ) :
    differentialSymbol s v b (x, t • ξ) = t ^ d • differentialSymbol s v b (x, ξ) := by
  simp only [differentialSymbol_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : ∏ j, (Complex.I * (⟪t • ξ, v i j⟫ : ℂ)) =
      (t : ℂ) ^ d * ∏ j, (Complex.I * (⟪ξ, v i j⟫ : ℂ)) :=
    calc ∏ j, (Complex.I * (⟪t • ξ, v i j⟫ : ℂ))
        _ = ∏ j, ((t : ℂ) * (Complex.I * (⟪ξ, v i j⟫ : ℂ))) :=
          Finset.prod_congr rfl fun j _ ↦ by rw [real_inner_smul_left, Complex.ofReal_mul]; ring
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← hk i hi]
  rw [h, mul_smul, ← Complex.ofReal_pow, Complex.coe_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- After frequency rescaling, a differential monomial times `𝓕 u` is exactly the Fourier
transform of the corresponding derivative, with the coefficient map applied afterwards. -/
private theorem smul_apply_fourier_eq_apply_fourier_iteratedLineDerivOp {r : ℕ} (v : Fin r → E)
    (B : V →L[ℂ] W) (u : 𝓢(E, V)) (ζ : E) :
    ((∏ j, (Complex.I * (⟪(2 * π) • ζ, v j⟫ : ℂ))) • B) (𝓕 u ζ) =
      B (𝓕 (∂^{v} u) ζ) := by
  rw [smul_apply, SchwartzMap.fourier_iteratedLineDerivOp_apply,
    map_smul]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [real_inner_smul_left]
  push_cast
  ring

/-- Absolute convergence for a differential monomial follows from the Schwartz decay of
the Fourier transform of the derivative, regardless of the coefficient map. -/
private theorem integrable_quantizeSchwartzValue_integrand_prod_inner {r : ℕ}
    (v : Fin r → E) (B : V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    Integrable (fun ζ ↦ 𝐞 ⟪ζ, x⟫ •
      ((∏ j, (Complex.I * (⟪(2 * π) • ζ, v j⟫ : ℂ))) • B) (𝓕 u ζ)) := by
  simp only [smul_apply_fourier_eq_apply_fourier_iteratedLineDerivOp]
  have h : Integrable (fun ζ ↦ 𝐞 ⟪ζ, x⟫ • 𝓕 (∂^{v} u) ζ) := by
    simpa [inner_neg_right] using
      (Real.fourierIntegral_convergent_iff (μ := volume) (-x)).2 (𝓕 (∂^{v} u)).integrable
  simpa only [Circle.smul_def, map_smul] using B.integrable_comp h

/-- A polynomial differential symbol has an absolutely convergent quantization integral
on every Schwartz input, even without smoothness of its position-dependent coefficients. -/
theorem integrable_quantizeSchwartzValue_integrand_differentialSymbol
    (s : Finset ι) (v : ∀ i, Fin (k i) → E) (b : ι → E → V →L[ℂ] W)
    (u : 𝓢(E, V)) (x : E) :
    Integrable (fun ζ ↦ 𝐞 ⟪ζ, x⟫ • differentialSymbol s v b (x, (2 * π) • ζ) (𝓕 u ζ)) := by
  simp only [differentialSymbol_def, sum_apply, Finset.smul_sum]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_quantizeSchwartzValue_integrand_prod_inner (v i) (b i x) u x

variable [CompleteSpace V] [CompleteSpace W]

/-- The monomial quantization integral is the corresponding derivative followed by
its fixed coefficient map. -/
private theorem integral_smul_apply_fourier_prod_inner {r : ℕ} (v : Fin r → E)
    (B : V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    (∫ ζ, 𝐞 ⟪ζ, x⟫ •
      ((∏ j, (Complex.I * (⟪(2 * π) • ζ, v j⟫ : ℂ))) • B) (𝓕 u ζ)) =
      B (∂^{v} u x) := by
  calc
    _ = quantizeSchwartzValue (fun _ ↦ B) (∂^{v} u) x := by
      simp only [quantizeSchwartzValue_def,
        smul_apply_fourier_eq_apply_fourier_iteratedLineDerivOp]
    _ = _ := quantizeSchwartzValue_comp_fst (fun _ ↦ B) (∂^{v} u) x

/-- **Exact differential-operator comparison.** The left quantization of the polynomial
Fourier symbol of a finite differential expression equals that expression on Schwartz input.
There are no derivatives of the coefficients in left quantization. -/
@[simp]
theorem quantizeSchwartzValue_differentialSymbol (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (b : ι → E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    quantizeSchwartzValue (differentialSymbol s v b) u x =
      ∑ i ∈ s, b i x (∂^{v i} u x) := by
  simp only [quantizeSchwartzValue_def, differentialSymbol_def,
    sum_apply, Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_quantizeSchwartzValue_integrand_prod_inner (v i) (b i x) u x]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_smul_apply_fourier_prod_inner (v i) (b i x) u x

/-- The same comparison written with native iterated Fréchet derivatives. -/
theorem quantizeSchwartzValue_differentialSymbol_eq_sum_iteratedFDeriv (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (b : ι → E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    quantizeSchwartzValue (differentialSymbol s v b) u x =
      ∑ i ∈ s, b i x (iteratedFDeriv ℝ (k i) u x (v i)) := by
  simp only [quantizeSchwartzValue_differentialSymbol,
    SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]

/-- Coefficients of class `C^n` give quantized differential expressions of class `C^n`.
No global boundedness of any coefficient or its derivatives is required. -/
theorem contDiff_quantizeSchwartzValue_differentialSymbol {n : ℕ∞} (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (b : ι → E → V →L[ℂ] W)
    (hb : ∀ i ∈ s, ContDiff ℝ n (b i)) (u : 𝓢(E, V)) :
    ContDiff ℝ n (quantizeSchwartzValue (differentialSymbol s v b) u) := by
  simp only [funext (quantizeSchwartzValue_differentialSymbol s v b u)]
  apply ContDiff.sum
  intro i hi
  -- Restrict coefficient maps to real scalars, since smoothness is over the real base.
  have hbi := (ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ).contDiff.comp (hb i hi)
  simpa only [Function.comp_apply, ContinuousLinearMap.coe_restrict_scalarsL',
    ContinuousLinearMap.coe_restrictScalars'] using hbi.clm_apply ((∂^{v i} u).smooth n)

/-- The quantized differential expression is supported in the topological support
(closure of the support) of the Schwartz input, even for nonsmooth coefficients. -/
theorem support_quantizeSchwartzValue_differentialSymbol_subset (s : Finset ι)
    (v : ∀ i, Fin (k i) → E) (b : ι → E → V →L[ℂ] W) (u : 𝓢(E, V)) :
    Function.support (quantizeSchwartzValue (differentialSymbol s v b) u) ⊆ tsupport u := by
  intro x hx
  by_contra h
  apply hx
  rw [quantizeSchwartzValue_differentialSymbol]
  apply Finset.sum_eq_zero
  intro i _
  have hzero : (∂^{v i} u) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' ↦
      h (SchwartzMap.tsupport_iteratedLineDerivOp_subset (v i) u hx')
  simp [hzero]


/-- **Second-order symbols on the line.** The quantization of `c₂(x) ξ² + c₁(x) i ξ` on `ℝ` is the
differential operator `-c₂ ∂² + c₁ ∂`; it is the explicit one-dimensional case of
`quantizeSchwartzValue_differentialSymbol_eq_sum_iteratedFDeriv`. -/
theorem quantizeSchwartzValue_mul_sq_add_mul_I_mul (c₂ c₁ : ℝ → ℂ) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    quantizeSchwartzValue (fun p : ℝ × ℝ ↦
      (c₂ p.1 * (p.2 : ℂ) ^ 2 + c₁ p.1 * (Complex.I * p.2)) • (1 : ℂ →L[ℂ] ℂ)) u x =
      -c₂ x * deriv (deriv u) x + c₁ x * deriv u x := by
  have hsym : (fun p : ℝ × ℝ ↦ (c₂ p.1 * (p.2 : ℂ) ^ 2 + c₁ p.1 * (Complex.I * p.2)) •
      (1 : ℂ →L[ℂ] ℂ)) = differentialSymbol (ι := Fin 2) (k := ![2, 1]) Finset.univ
      (fun _ _ ↦ (1 : ℝ))
      ![fun y ↦ (-c₂ y) • (1 : ℂ →L[ℂ] ℂ), fun y ↦ c₁ y • (1 : ℂ →L[ℂ] ℂ)] := by
    funext p
    simp [differentialSymbol_def, Fin.sum_univ_two, Complex.I_sq, mul_pow]
    module
  rw [hsym, quantizeSchwartzValue_differentialSymbol_eq_sum_iteratedFDeriv]
  simp [Fin.sum_univ_two, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ]

/-- The quantization of `c(x) ξ²` on `ℝ` is the differential operator `-c ∂²`. -/
theorem quantizeSchwartzValue_mul_sq (c : ℝ → ℂ) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    quantizeSchwartzValue (fun p : ℝ × ℝ ↦ (c p.1 * (p.2 : ℂ) ^ 2) • (1 : ℂ →L[ℂ] ℂ)) u x =
      -c x * deriv (deriv u) x := by
  simpa using quantizeSchwartzValue_mul_sq_add_mul_I_mul c 0 u x

end TauCeti
