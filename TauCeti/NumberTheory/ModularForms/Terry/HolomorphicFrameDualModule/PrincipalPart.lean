/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.HolomorphicFrameDualModule.PolynomialModule
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth

/-!
# Principal parts and the free `ℂ[J]`-module of weak forms

Let `F` be a vector-valued weak form for a matrix action `σ` whose translation matrix is the
diagonal `diag (exp (2πi λᵢ))` for a complex exponent vector `λ`. Each gauged component
`exp (-2πi λᵢ τ) Fᵢ(τ)` is `1`-periodic (`VectorWeakForm.periodic_exponentGauge`), grows at most
exponentially at `i∞` (`VectorWeakForm.isBigO_exponentGauge`, by moving to a vertical strip of
width one), and so has a cusp function meromorphic at `0`
(`VectorWeakForm.meromorphicAt_cuspFunction_exponentGauge`). The exponents are complex; no real
part normalization is assumed.

The principal part `P_λ F = ∑_{n ≤ 0} a(n) qⁿ`, including the coefficient at `q⁰`, is the
complex-linear map `VectorWeakForm.principalPartₗ` (PrincipalPartsOfVectorValuedModularForms
§1.1). Multiplication by `jᵐ` lowers the pole order by exactly `m` and keeps the leading
coefficient (`VectorWeakForm.gaugeCoeff_X_pow_smul`).

If `P_λ` is bijective (the chosen-exponent structure of §2.1, taken as a hypothesis), the
preimages `X(j;n) = P_λ⁻¹(q⁻ⁿ eⱼ)` form a complex basis (`VectorWeakForm.principalPartBasis`),
and the `d` forms `X(j;0)` are a `ℂ[J]`-basis (`VectorWeakForm.polynomialFundamentalBasis`, §2.2):
generation is induction on the pole degree, and independence compares top principal-part
coefficients. Every weak form is `F(τ) = Ξ(τ) p(j(τ))` at every point of `ℍ`
(`VectorWeakForm.toFun_eq_fundamentalMatrix_mulVec`), where the columns of `Ξ` are the `X(j;0)`.
None of this uses an inverse of `Ξ`, whose determinant may vanish at elliptic points.
-/

public noncomputable section

open Complex Filter Function Matrix
open scoped MatrixGroups ModularForm Topology UpperHalfPlane Manifold

namespace TauCeti.Terry

/-- If `x` vanishes below `a` and `y` below `b`, then `x * y` vanishes below `a + b`, with
coefficient `x.coeff a * y.coeff b` at `a + b`. -/
private theorem coeff_mul_add_of_le {x y : LaurentSeries ℂ} {a b : ℤ}
    (hx : (a : WithTop ℤ) ≤ x.orderTop) (hy : (b : WithTop ℤ) ≤ y.orderTop) :
    (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  by_cases hxa : x.orderTop = a
  · by_cases hyb : y.orderTop = b
    · have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hxa
      have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hyb
      have hxo : x.order = a := WithTop.coe_injective
        ((HahnSeries.order_eq_orderTop_of_ne_zero hx0).trans hxa)
      have hyo : y.order = b := WithTop.coe_injective
        ((HahnSeries.order_eq_orderTop_of_ne_zero hy0).trans hyb)
      rw [← hxo, ← hyo, HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
        HahnSeries.leadingCoeff_eq]
    · have hlt : (b : WithTop ℤ) < y.orderTop := lt_of_le_of_ne hy fun h ↦ hyb h.symm
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hlt, mul_zero]
      refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
      rw [HahnSeries.orderTop_mul, hxa, WithTop.coe_add]
      exact WithTop.add_lt_add_left WithTop.coe_ne_top hlt
  · have hlt : (a : WithTop ℤ) < x.orderTop := lt_of_le_of_ne hx fun h ↦ hxa h.symm
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hlt, zero_mul]
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    rw [HahnSeries.orderTop_mul, WithTop.coe_add]
    exact (WithTop.add_lt_add_right WithTop.coe_ne_top hlt).trans_le (add_le_add_right hy _)



/-- The Laurent expansion of `j ^ m` vanishes below `-m` and has coefficient `1` at `q⁻ᵐ`. -/
private theorem laurentQExpansion_j_pow (m : ℕ) :
    ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ (UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ m).orderTop ∧
      (UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ m).coeff (-(m : ℤ)) = 1 := by
  have hj : ((-1 : ℤ) : WithTop ℤ) ≤ (UpperHalfPlane.laurentQExpansion 1 ModularForm.j).orderTop :=
    ModularForm.orderTop_laurentQExpansion_j.ge
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) + -1 := by push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [pow_succ, HahnSeries.orderTop_mul, he, WithTop.coe_add]
      exact add_le_add ih.1 hj
    · rw [pow_succ, he, coeff_mul_add_of_le ih.1 hj, ih.2,
        ModularForm.laurentQExpansion_j_coeff_neg_one, one_mul]

namespace VectorWeakForm

variable {d : ℕ} {w : ℤ} {σ : SL(2, ℤ) → Matrix (Fin d) (Fin d) ℂ} (F : VectorWeakForm d w σ)
  {lam : Fin d → ℂ}

/-- Translation by one multiplies the `i`-th component by `exp (2πi λᵢ)`. -/
theorem component_vadd_one
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (i : Fin d) (τ : ℍ) :
    F.toFun ((1 : ℝ) +ᵥ τ) i = Complex.exp (2 * Real.pi * I * lam i) * F.toFun τ i := by
  have h := congrFun (F.transform ModularGroup.T τ) i
  rw [UpperHalfPlane.modular_T_smul] at h
  rw [h, hT]
  simp [UpperHalfPlane.denom, ModularGroup.T, mulVec_diagonal]

/-- The gauged component `exp (-2πi λᵢ τ) Fᵢ(τ)` is `1`-periodic. -/
theorem periodic_exponentGauge
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i)) (i : Fin d) :
    Periodic (UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ F.toFun τ i) ∘
      UpperHalfPlane.ofComplex) 1 :=
  (UpperHalfPlane.periodic_exponentGauge_comp_ofComplex_iff one_ne_zero).mpr
    (F.component_vadd_one hT i)

/-- The gauged component takes the same value at `τ` and at its translate into the strip
`0 ≤ re < 1`. -/
private theorem exponentGauge_eq_fract
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i)) (i : Fin d)
    (τ : ℍ) :
    UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ F.toFun τ i) τ =
      UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ F.toFun τ i)
        ((-(⌊τ.re⌋ : ℝ)) +ᵥ τ) := by
  have hp : Periodic (UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ F.toFun τ i) ∘
      UpperHalfPlane.ofComplex) ((-(⌊τ.re⌋ : ℝ) : ℝ) : ℂ) := by
    convert (F.periodic_exponentGauge hT i).int_mul (-⌊τ.re⌋) using 1
    push_cast
    ring
  exact (UpperHalfPlane.periodic_comp_ofComplex_iff.mp hp τ).symm

/-- **The gauged component grows at most exponentially at `i∞`.** The bound of `Fᵢ` holds
uniformly in the real part above some height; the exponential factor is bounded after moving to
the strip `0 ≤ re < 1` by periodicity. -/
theorem isBigO_exponentGauge
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i)) (i : Fin d) :
    ∃ C : ℝ, UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ F.toFun τ i) =O[
      UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C₀, hC₀⟩ := F.exists_isBigO_exp i 1
  rw [SlashAction.slash_one] at hC₀
  obtain ⟨K, hK⟩ := hC₀.bound
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hK
  set L : ℝ := 2 * Real.pi * ‖lam i‖
  refine ⟨L + C₀, Asymptotics.IsBigO.of_bound (|K| * Real.exp L) ?_⟩
  refine Filter.eventually_iff.mpr ((UpperHalfPlane.atImInfty_mem _).mpr ⟨A, fun τ hτ ↦ ?_⟩)
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp]
  set τ' : ℍ := (-(⌊τ.re⌋ : ℝ)) +ᵥ τ
  have hτ'im : τ'.im = τ.im := UpperHalfPlane.vadd_im _ _
  have hτ're : |τ'.re| ≤ 1 := by
    have h1 : τ'.re = τ.re - ⌊τ.re⌋ := by
      rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd]
      simp [sub_eq_neg_add]
    rw [h1, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg τ.re)]
    exact (Int.fract_lt_one τ.re).le
  have hnorm : ‖(τ' : ℂ)‖ ≤ 1 + τ.im := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hτ'im, abs_of_pos τ.im_pos]
    linarith
  have hF := hA τ' (hτ'im ▸ hτ)
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hτ'im] at hF
  rw [F.exponentGauge_eq_fract hT i τ, UpperHalfPlane.exponentGauge_apply, norm_mul]
  have hexp : ‖Complex.exp (-(2 * Real.pi * I * lam i * τ' / ((1 : ℝ) : ℂ)))‖ ≤
      Real.exp (L * (1 + τ.im)) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_neg, Complex.ofReal_one, div_one, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one]
    exact mul_le_mul_of_nonneg_left hnorm (by positivity)
  calc ‖Complex.exp (-(2 * Real.pi * I * lam i * τ' / ((1 : ℝ) : ℂ)))‖ * ‖F.toFun τ' i‖
      ≤ Real.exp (L * (1 + τ.im)) * (|K| * Real.exp (C₀ * τ.im)) :=
        mul_le_mul hexp (hF.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))
          (norm_nonneg _) (by positivity)
    _ = |K| * Real.exp L * Real.exp ((L + C₀) * τ.im) := by
        rw [mul_add, mul_one, add_mul, Real.exp_add, Real.exp_add]
        ring

/-- **The gauged component has a cusp function meromorphic at `0`.** -/
theorem meromorphicAt_cuspFunction_exponentGauge
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i)) (i : Fin d) :
    MeromorphicAt (UpperHalfPlane.cuspFunction 1
      (UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ F.toFun τ i))) 0 := by
  obtain ⟨C, hC⟩ := F.isBigO_exponentGauge hT i
  refine UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp one_pos
    (F.periodic_exponentGauge hT i) (Eventually.of_forall fun τ ↦ ?_) hC
  have hd : Differentiable ℂ fun z : ℂ ↦
      Complex.exp (-(2 * Real.pi * I * lam i * z / ((1 : ℝ) : ℂ))) := by fun_prop
  have hfun : UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ F.toFun τ i) =
      fun τ : ℍ ↦ Complex.exp (-(2 * Real.pi * I * lam i * τ / ((1 : ℝ) : ℂ))) * F.toFun τ i :=
    funext fun τ ↦ UpperHalfPlane.exponentGauge_apply _ _ _ τ
  rw [hfun]
  exact (hd.mdifferentiable.comp UpperHalfPlane.mdifferentiable_coe τ).mul
    (F.mdifferentiable_entry i τ)

/-- The Laurent coefficient at `q ^ n` of the `i`-th component in the exponential gauge `λ`:
`Fᵢ(τ) = exp (2πi λᵢ τ) ∑ₙ aᵢ(n) qⁿ`. -/
def gaugeCoeff (lam : Fin d → ℂ) (i : Fin d) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion 1
    (UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ F.toFun τ i)).coeff n

/-- The gauged coefficients vanish below some finite pole order. -/
theorem exists_gaugeCoeff_eq_zero (lam : Fin d → ℂ) (i : Fin d) :
    ∃ N : ℕ, ∀ n : ℤ, n < -N → F.gaugeCoeff lam i n = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
      (UpperHalfPlane.cuspFunction 1
        (UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ F.toFun τ i)) 0 := by
    cases meromorphicOrderAt (UpperHalfPlane.cuspFunction 1
        (UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ F.toFun τ i)) 0 using WithTop.recTopCoe with
    | top => exact ⟨0, le_top⟩
    | coe m => exact ⟨(-m).toNat, WithTop.coe_le_coe.mpr (by omega)⟩
  exact ⟨N, fun n hn ↦ UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg hN hn⟩

/-- **The principal part** `P_λ F = ∑_{n ≤ 0} a(n) qⁿ` in the exponential gauge `λ`, as the
finitely supported coefficients `n ↦ aᵢ(-n)`, `n ≥ 0`. The coefficient at `q⁰` is included. -/
def principalPart (lam : Fin d → ℂ) (i : Fin d) : ℕ →₀ ℂ :=
  Finsupp.onFinset (Finset.range ((F.exists_gaugeCoeff_eq_zero lam i).choose + 1))
    (fun n ↦ F.gaugeCoeff lam i (-n)) fun n hn ↦ by
      by_contra hmem
      refine hn ((F.exists_gaugeCoeff_eq_zero lam i).choose_spec _ ?_)
      simp only [Finset.mem_range, not_lt] at hmem
      omega

@[simp]
theorem principalPart_apply (lam : Fin d → ℂ) (i : Fin d) (n : ℕ) :
    F.principalPart lam i n = F.gaugeCoeff lam i (-n) :=
  Finsupp.onFinset_apply

/-- The principal part is additive. -/
theorem principalPart_add
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (G : VectorWeakForm d w σ) (i : Fin d) :
    (F + G).principalPart lam i = F.principalPart lam i + G.principalPart lam i := by
  ext n
  have hfun : (fun τ ↦ (F + G).toFun τ i) = (fun τ ↦ F.toFun τ i) + fun τ ↦ G.toFun τ i := rfl
  simp only [principalPart_apply, add_apply, gaugeCoeff, hfun,
    UpperHalfPlane.exponentGauge_add]
  rw [UpperHalfPlane.laurentQExpansion_add (F.meromorphicAt_cuspFunction_exponentGauge hT i)
    (G.meromorphicAt_cuspFunction_exponentGauge hT i), HahnSeries.coeff_add]

/-- Multiplication by a polynomial in `j` multiplies the gauged Laurent expansion by the Laurent
expansion of that polynomial in `j`. -/
theorem laurentQExpansion_exponentGauge_smul
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (P : Polynomial ℂ) (i : Fin d) :
    UpperHalfPlane.laurentQExpansion 1
        (UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ (P • F).toFun τ i) =
      UpperHalfPlane.laurentQExpansion 1 (fun τ : ℍ ↦ Polynomial.aeval (ModularForm.j τ) P) *
        UpperHalfPlane.laurentQExpansion 1
          (UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ F.toFun τ i) := by
  have hfun : (UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ (P • F).toFun τ i) =
      (fun τ : ℍ ↦ Polynomial.aeval (ModularForm.j τ) P) *
        UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ F.toFun τ i := by
    funext τ
    simp only [UpperHalfPlane.exponentGauge_apply, smul_toFun, Pi.smul_apply, smul_eq_mul,
      Pi.mul_apply]
    ring
  rw [hfun, UpperHalfPlane.laurentQExpansion_mul
    (Polynomial.meromorphicAt_cuspFunction_aeval_j P)
    (F.meromorphicAt_cuspFunction_exponentGauge hT i)]

/-- Complex scalar multiplication of vector-valued weak forms. -/
instance : SMul ℂ (VectorWeakForm d w σ) where
  smul c F := Polynomial.C c • F

@[simp] theorem complex_smul_toFun (c : ℂ) : (c • F).toFun = c • F.toFun := by
  funext τ
  change Polynomial.aeval (ModularForm.j τ) (Polynomial.C c) • F.toFun τ = c • F.toFun τ
  rw [Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

instance : Module ℂ (VectorWeakForm d w σ) :=
  Module.compHom (VectorWeakForm d w σ) (Polynomial.C : ℂ →+* Polynomial ℂ)

/-- The principal part as a complex-linear map. -/
def principalPartₗ
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i)) :
    VectorWeakForm d w σ →ₗ[ℂ] (Fin d → ℕ →₀ ℂ) where
  toFun F := F.principalPart lam
  map_add' F G := funext fun i ↦ F.principalPart_add hT G i
  map_smul' c F := funext fun i ↦ by
    ext n
    have hfun : (fun τ ↦ (c • F).toFun τ i) = c • fun τ ↦ F.toFun τ i := by
      funext τ
      simp [complex_smul_toFun]
    simp only [principalPart_apply, gaugeCoeff, RingHom.id_apply, Pi.smul_apply,
      smul_apply, smul_eq_mul]
    rw [hfun, UpperHalfPlane.exponentGauge_smul,
      UpperHalfPlane.laurentQExpansion_smul (F.meromorphicAt_cuspFunction_exponentGauge hT i),
      HahnSeries.coeff_smul, smul_eq_mul]

/-- **The principal-part preimages.** If the principal part is bijective (the chosen-exponent
structure of PrincipalPartsOfVectorValuedModularForms §2.1), the forms
`X(j;n) = P_λ⁻¹(q⁻ⁿ eⱼ)` are a complex basis of the weak forms. -/
def principalPartBasis
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (hbij : Bijective (principalPartₗ (w := w) hT)) :
    Module.Basis (Σ _ : Fin d, ℕ) ℂ (VectorWeakForm d w σ) :=
  (Pi.basis fun _ : Fin d ↦ Finsupp.basisSingleOne).map
    (LinearEquiv.ofBijective _ hbij).symm

/-- The principal part of `X(j;n)` is the single coefficient `1` at `q⁻ⁿ` in row `j`. -/
theorem principalPart_principalPartBasis
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (hbij : Bijective (principalPartₗ (w := w) hT)) (j : Fin d) (n : ℕ) :
    (principalPartBasis hT hbij ⟨j, n⟩).principalPart lam =
      Pi.single j (Finsupp.single n 1) := by
  rw [principalPartBasis, Module.Basis.map_apply]
  have h := (LinearEquiv.ofBijective _ hbij).apply_symm_apply
    ((Pi.basis fun _ : Fin d ↦ Finsupp.basisSingleOne) ⟨j, n⟩)
  rw [LinearEquiv.ofBijective_apply] at h
  change principalPartₗ hT _ = _
  rw [h]
  simp [Pi.basis_apply]

/-- **Multiplication by `jᵐ` shifts the pole order by `m`.** If the gauged coefficients of `Fᵢ`
vanish below `N`, those of `jᵐ Fᵢ` vanish below `N - m`, with the same coefficient at the new
bottom. -/
theorem gaugeCoeff_X_pow_smul
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (m : ℕ) (i : Fin d) {N : ℤ} (hF : ∀ n < N, F.gaugeCoeff lam i n = 0) :
    (∀ n < N - m, ((Polynomial.X ^ m : Polynomial ℂ) • F).gaugeCoeff lam i n = 0) ∧
      ((Polynomial.X ^ m : Polynomial ℂ) • F).gaugeCoeff lam i (N - m) =
        F.gaugeCoeff lam i N := by
  have hjm : UpperHalfPlane.laurentQExpansion 1
      (fun τ : ℍ ↦ Polynomial.aeval (ModularForm.j τ) (Polynomial.X ^ m : Polynomial ℂ)) =
      UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ m := by
    rw [show (fun τ : ℍ ↦ Polynomial.aeval (ModularForm.j τ) (Polynomial.X ^ m : Polynomial ℂ)) =
        Polynomial.aeval ModularForm.j (Polynomial.X ^ m : Polynomial ℂ) from
        (Polynomial.aeval_pi_apply _ _).symm,
      UpperHalfPlane.laurentQExpansion_aeval ModularForm.meromorphicAt_cuspFunction_j,
      Polynomial.aeval_X_pow]
  have hNF : (N : WithTop ℤ) ≤ (UpperHalfPlane.laurentQExpansion 1
      (UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ F.toFun τ i)).orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ hF n (WithTop.coe_lt_coe.mp hn)
  have hsum : N - m = -(m : ℤ) + N := by ring
  simp only [gaugeCoeff, F.laurentQExpansion_exponentGauge_smul hT, hjm]
  refine ⟨fun n hn ↦ HahnSeries.coeff_eq_zero_of_lt_orderTop ?_, ?_⟩
  · rw [HahnSeries.orderTop_mul]
    refine lt_of_lt_of_le ?_ (add_le_add (laurentQExpansion_j_pow m).1 hNF)
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    omega
  · rw [hsum, coeff_mul_add_of_le (laurentQExpansion_j_pow m).1 hNF,
      (laurentQExpansion_j_pow m).2, one_mul]

section Generation

variable (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
  (hbij : Bijective (principalPartₗ (w := w) hT))

/-- The principal part of `X(j;0)` is `eⱼ` in degree `0`. -/
private theorem principalPart_basis_zero (j i : Fin d) (n : ℕ) :
    (principalPartBasis hT hbij ⟨j, 0⟩).principalPart lam i n =
      if i = j ∧ n = 0 then 1 else 0 := by
  rw [principalPart_principalPartBasis]
  by_cases hij : i = j
  · subst hij
    by_cases hn : n = 0 <;> simp [hn]
  · simp [hij]

/-- The gauged coefficients of `X(j;0)` vanish in negative degree. -/
private theorem gaugeCoeff_basis_zero_neg (j i : Fin d) (k : ℤ) (hk : k < 0) :
    (principalPartBasis hT hbij ⟨j, 0⟩).gaugeCoeff lam i k = 0 := by
  have h := principalPart_basis_zero hT hbij j i (-k).toNat
  have hne : (-k).toNat ≠ 0 := by omega
  rw [principalPart_apply, Int.toNat_of_nonneg (by omega), neg_neg] at h
  simpa [hne] using h

/-- `jᵐ X(j;0)` has principal part `eⱼ q⁻ᵐ` in degrees at least `m`. -/
private theorem principalPart_X_pow_smul_basis (m : ℕ) (j i : Fin d) (n : ℕ) (hn : m ≤ n) :
    ((Polynomial.X ^ m : Polynomial ℂ) • principalPartBasis hT hbij ⟨j, 0⟩).principalPart lam i n =
      if i = j ∧ n = m then 1 else 0 := by
  have hg := (principalPartBasis hT hbij ⟨j, 0⟩).gaugeCoeff_X_pow_smul hT m i (N := 0)
    fun k hk ↦ gaugeCoeff_basis_zero_neg hT hbij j i k hk
  rw [principalPart_apply]
  rcases hn.lt_or_eq with hlt | heq
  · rw [hg.1 _ (by omega)]
    simp [show n ≠ m by omega]
  · subst heq
    rw [show -(m : ℤ) = 0 - m by ring, hg.2]
    have h0 := principalPart_basis_zero hT hbij j i 0
    rw [principalPart_apply, Nat.cast_zero, neg_zero] at h0
    rw [h0]
    simp

/-- The principal part of a complex combination, evaluated coefficientwise. -/
private theorem sum_smul_apply_apply (v : Fin d → Fin d → ℕ →₀ ℂ) (c : Fin d → ℂ) (i : Fin d)
    (n : ℕ) : (∑ j, c j • v j) i n = ∑ j, c j * v j i n := by
  simp [Finset.sum_apply]

/-- The principal part of `∑ cⱼ jᵐ X(j;0)` in degrees at least `m`. -/
private theorem principalPart_sum_X_pow_smul_basis (m : ℕ) (c : Fin d → ℂ) (i : Fin d) (n : ℕ)
    (hn : m ≤ n) :
    (∑ j, c j • ((Polynomial.X ^ m : Polynomial ℂ) •
      principalPartBasis hT hbij ⟨j, 0⟩)).principalPart lam i n = if n = m then c i else 0 := by
  change principalPartₗ hT _ i n = _
  simp only [map_sum, map_smul]
  rw [sum_smul_apply_apply]
  change ∑ j, c j * ((Polynomial.X ^ m : Polynomial ℂ) •
    principalPartBasis hT hbij ⟨j, 0⟩).principalPart lam i n = _
  simp only [principalPart_X_pow_smul_basis hT hbij m _ i n hn]
  by_cases h : n = m <;> simp [h]

/-- One step of the pole-degree induction: subtracting `∑ cⱼ jᴺ X(j;0)` from a weak form whose
principal part vanishes above degree `N` leaves one vanishing in degree `N` and above. -/
private theorem exists_lower_principalPart (N : ℕ) (F : VectorWeakForm d w σ)
    (hF : ∀ i n, N < n → F.principalPart lam i n = 0) :
    ∃ G : VectorWeakForm d w σ, (∀ i n, N ≤ n → G.principalPart lam i n = 0) ∧
      (G ∈ Submodule.span (Polynomial ℂ)
        (Set.range fun j : Fin d ↦ principalPartBasis hT hbij ⟨j, 0⟩) →
      F ∈ Submodule.span (Polynomial ℂ)
        (Set.range fun j : Fin d ↦ principalPartBasis hT hbij ⟨j, 0⟩)) := by
  set S := Submodule.span (Polynomial ℂ)
    (Set.range fun j : Fin d ↦ principalPartBasis hT hbij ⟨j, 0⟩)
  set c : Fin d → ℂ := fun j ↦ F.principalPart lam j N
  set H : VectorWeakForm d w σ :=
    ∑ j, c j • ((Polynomial.X ^ N : Polynomial ℂ) • principalPartBasis hT hbij ⟨j, 0⟩)
  have hHS : H ∈ S := S.sum_mem fun j _ ↦ by
    change Polynomial.C (c j) • ((Polynomial.X ^ N : Polynomial ℂ) •
      principalPartBasis hT hbij ⟨j, 0⟩) ∈ S
    rw [smul_smul]
    exact S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  -- `G = F - H`, computed in the principal-part space.
  obtain ⟨G, hG⟩ := hbij.2 (principalPartₗ hT F - principalPartₗ hT H)
  refine ⟨G, fun i n hn ↦ ?_, fun hGS ↦ ?_⟩
  · change principalPartₗ hT G i n = 0
    rw [hG, Pi.sub_apply, sub_apply]
    change F.principalPart lam i n - H.principalPart lam i n = 0
    rw [principalPart_sum_X_pow_smul_basis hT hbij N c i n hn]
    rcases hn.lt_or_eq with hlt | heq
    · rw [hF i n hlt]
      simp [show n ≠ N by omega]
    · subst heq
      simp [c]
  · have hEq : F = G + H := hbij.1 (by rw [map_add, hG, sub_add_cancel])
    rw [hEq]
    exact S.add_mem hGS hHS

/-- Weak forms whose principal part vanishes above degree `N` lie in the `ℂ[X]`-span of the
`X(j;0)`. -/
private theorem mem_span_of_principalPart_eq_zero (N : ℕ) (F : VectorWeakForm d w σ)
    (hF : ∀ i n, N < n → F.principalPart lam i n = 0) :
    F ∈ Submodule.span (Polynomial ℂ)
      (Set.range fun j : Fin d ↦ principalPartBasis hT hbij ⟨j, 0⟩) := by
  induction N generalizing F with
  | zero =>
    obtain ⟨G, hG, hGF⟩ := exists_lower_principalPart hT hbij 0 F hF
    have hG0 : G = 0 := hbij.1 (by
      rw [map_zero]
      funext i
      ext n
      exact hG i n (Nat.zero_le n))
    exact hGF (hG0 ▸ Submodule.zero_mem _)
  | succ N ih =>
    obtain ⟨G, hG, hGF⟩ := exists_lower_principalPart hT hbij (N + 1) F hF
    exact hGF (ih G fun i n hn ↦ hG i n hn)

/-- **Generation.** If the principal part is bijective, every weak form lies in the `ℂ[X]`-span of
the principal-part preimages `X(j;0)`; the proof is induction on the pole degree, multiplying by
powers of `j`, and needs no invertibility of the frame. -/
theorem mem_span_principalPartBasis (F : VectorWeakForm d w σ) :
    F ∈ Submodule.span (Polynomial ℂ)
      (Set.range fun j : Fin d ↦ principalPartBasis hT hbij ⟨j, 0⟩) := by
  choose N hN using fun i ↦ F.exists_gaugeCoeff_eq_zero lam i
  refine mem_span_of_principalPart_eq_zero hT hbij (Finset.univ.sup N) F fun i n hn ↦ ?_
  rw [principalPart_apply]
  exact hN i _ (by
    have := Finset.le_sup (f := N) (Finset.mem_univ i)
    omega)

/-- The principal-part coefficients of `∑ pⱼ(j) X(j;0)`, expanded in the monomials of the `pⱼ`. -/
private theorem principalPart_sum_smul_basis (D : ℕ) (p : Fin d → Polynomial ℂ)
    (hp : ∀ j, (p j).natDegree < D) (i : Fin d) (n : ℕ) :
    (∑ j, p j • principalPartBasis hT hbij ⟨j, 0⟩).principalPart lam i n =
      ∑ j, ∑ k ∈ Finset.range D, (p j).coeff k *
        ((Polynomial.X ^ k : Polynomial ℂ) • principalPartBasis hT hbij ⟨j, 0⟩).principalPart
          lam i n := by
  have hexp (j : Fin d) : p j • principalPartBasis hT hbij ⟨j, 0⟩ = ∑ k ∈ Finset.range D,
      (p j).coeff k • ((Polynomial.X ^ k : Polynomial ℂ) • principalPartBasis hT hbij ⟨j, 0⟩) := by
    conv_lhs => rw [(p j).as_sum_range' D (hp j)]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul]
    rfl
  change principalPartₗ hT _ i n = _
  simp only [hexp, map_sum, map_smul]
  rw [Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  rfl

/-- **Independence.** If the principal part is bijective, the principal-part preimages `X(j;0)`
are linearly independent over `ℂ[X]`: the top-degree principal-part coefficient of
`∑ pⱼ(j) X(j;0)` recovers the top coefficients of the `pⱼ`. -/
theorem linearIndependent_principalPartBasis :
    LinearIndependent (Polynomial ℂ) fun j : Fin d ↦ principalPartBasis hT hbij ⟨j, 0⟩ := by
  set X : Fin d → VectorWeakForm d w σ := fun j ↦ principalPartBasis hT hbij ⟨j, 0⟩
  rw [Fintype.linearIndependent_iffₛ]
  intro f g hfg
  set D : ℕ := (Finset.univ.sup fun j ↦ max (f j).natDegree (g j).natDegree) + 1
  have hD (p : Fin d → Polynomial ℂ) (hp : p = f ∨ p = g) (j : Fin d) : (p j).natDegree < D := by
    have := Finset.le_sup (f := fun j ↦ max (f j).natDegree (g j).natDegree) (Finset.mem_univ j)
    rcases hp with rfl | rfl <;> omega
  have hcoeff (i : Fin d) (n : ℕ) : ∑ j, ∑ k ∈ Finset.range D,
      ((f j).coeff k - (g j).coeff k) *
        ((Polynomial.X ^ k : Polynomial ℂ) • X j).principalPart lam i n = 0 := by
    have h := congrArg (fun F : VectorWeakForm d w σ ↦ F.principalPart lam i n) hfg
    rw [principalPart_sum_smul_basis hT hbij D f (hD f (Or.inl rfl)) i n,
      principalPart_sum_smul_basis hT hbij D g (hD g (Or.inr rfl)) i n] at h
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  by_contra hne
  set T := (Finset.range D).filter fun k ↦ ∃ j, (f j).coeff k ≠ (g j).coeff k
  have hTne : T.Nonempty := by
    by_contra hTne
    refine hne fun j ↦ ?_
    ext k
    by_cases hk : k < D
    · by_contra hjk
      exact hTne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, j, hjk⟩⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hD f (Or.inl rfl) j).trans_le
          (not_lt.mp hk)),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hD g (Or.inr rfl) j).trans_le
          (not_lt.mp hk))]
  set N := T.max' hTne
  obtain ⟨hNmem, j₀, hj₀⟩ := Finset.mem_filter.mp (T.max'_mem hTne)
  have habove (j : Fin d) (k : ℕ) (hk : N < k) (hkD : k ∈ Finset.range D) :
      (f j).coeff k = (g j).coeff k := by
    by_contra h
    exact absurd (T.le_max' k (Finset.mem_filter.mpr ⟨hkD, j, h⟩)) (not_le.mpr hk)
  refine hj₀ (sub_eq_zero.mp ?_)
  have h := hcoeff j₀ N
  rw [Finset.sum_eq_single j₀] at h
  · rw [Finset.sum_eq_single_of_mem N hNmem fun k hk hkN ↦ ?_] at h
    · simpa [X, principalPart_X_pow_smul_basis hT hbij N j₀ j₀ N le_rfl] using h
    · rcases lt_or_gt_of_ne hkN with hlt | hgt
      · simp [X, principalPart_X_pow_smul_basis hT hbij k j₀ j₀ N hlt.le, hlt.ne']
      · simp [habove j₀ k hgt hk]
  · intro j _ hj
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases le_or_gt k N with hle | hgt
    · simp [X, principalPart_X_pow_smul_basis hT hbij k j j₀ N hle, Ne.symm hj]
    · simp [habove j k hgt hk]
  · exact fun h ↦ absurd (Finset.mem_univ j₀) h

/-- **The free `ℂ[J]`-module structure** (PrincipalPartsOfVectorValuedModularForms §2.2,
`polynomial_fundamental_basis`). If the principal part is bijective, the principal-part
preimages `X(j;0)` are a `ℂ[X]`-basis of the weak forms, `X` acting as multiplication by `j`. -/
def polynomialFundamentalBasis : Module.Basis (Fin d) (Polynomial ℂ) (VectorWeakForm d w σ) :=
  Module.Basis.mk (linearIndependent_principalPartBasis hT hbij)
    fun F _ ↦ mem_span_principalPartBasis hT hbij F

@[simp]
theorem polynomialFundamentalBasis_apply (j : Fin d) :
    polynomialFundamentalBasis hT hbij j = principalPartBasis hT hbij ⟨j, 0⟩ :=
  Module.Basis.mk_apply _ _ j

/-- The fundamental matrix `Ξ(τ)` whose columns are the principal-part preimages `X(j;0)`. Its
determinant may vanish at elliptic points; no pointwise inverse is used below. -/
def fundamentalMatrix (τ : ℍ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ (principalPartBasis hT hbij ⟨j, 0⟩).toFun τ i

/-- **Every weak form is `Ξ p(J)`.** With `p` the coordinates of `F` in
`polynomialFundamentalBasis`, `F(τ) = Ξ(τ) p(j(τ))` at every point of the upper half-plane,
including the elliptic points. -/
theorem toFun_eq_fundamentalMatrix_mulVec (F : VectorWeakForm d w σ) (τ : ℍ) :
    F.toFun τ = fundamentalMatrix hT hbij τ *ᵥ fun j ↦
      Polynomial.aeval (ModularForm.j τ) ((polynomialFundamentalBasis hT hbij).repr F j) := by
  conv_lhs => rw [← (polynomialFundamentalBasis hT hbij).sum_repr F]
  have hsum (s : Finset (Fin d)) (G : Fin d → VectorWeakForm d w σ) :
      (∑ j ∈ s, G j).toFun τ = ∑ j ∈ s, (G j).toFun τ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_toFun, Pi.add_apply, ih]
  rw [hsum]
  funext i
  simp only [smul_toFun, polynomialFundamentalBasis_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, fundamentalMatrix, mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end Generation

end VectorWeakForm

end TauCeti.Terry
