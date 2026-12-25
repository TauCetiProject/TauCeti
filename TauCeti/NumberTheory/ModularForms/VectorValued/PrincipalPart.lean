/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.LinearAlgebra.LinearIndependent.Polynomial
public import TauCeti.NumberTheory.ModularForms.VectorValued.WeakForm
public import TauCeti.NumberTheory.ModularForms.QExpansion.PrincipalPart
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
import TauCeti.RingTheory.HahnSeries.Multiplication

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
complex-linear map `VectorWeakForm.principalPartₗ`. Multiplication by `jᵐ` shifts the lower
exponent bound by `-m` and preserves the coefficient at that bound
(`VectorWeakForm.gaugeCoeff_X_pow_smul`).

If `P_λ` is bijective, the preimages `X(j;n) = P_λ⁻¹(q⁻ⁿ eⱼ)` form a complex basis
(`VectorWeakForm.principalPartBasis`), and the degree-zero forms indexed by `ι` are a `ℂ[J]`-basis
(`VectorWeakForm.polynomialFundamentalBasis`):
generation is induction on the pole degree, and independence compares top principal-part
coefficients. Every weak form is `F(τ) = Ξ(τ) p(j(τ))` at every point of `ℍ`
(`VectorWeakForm.toFun_eq_fundamentalMatrix_mulVec`), where the columns of `Ξ` are the `X(j;0)`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, equation (23), equation (27) and Theorem 3.3(a).
-/

public noncomputable section

open Complex Filter Function Matrix
open scoped MatrixGroups ModularForm Topology UpperHalfPlane Manifold

namespace TauCeti

namespace VectorWeakForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℤ}
  {σ : SL(2, ℤ) → Matrix ι ι ℂ} (F : VectorWeakForm ι w σ)
  {lam : ι → ℂ}

/-- Translation by one multiplies the `i`-th component by `exp (2πi λᵢ)`. -/
theorem component_vadd_one
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (i : ι) (τ : ℍ) :
    F.toFun ((1 : ℝ) +ᵥ τ) i = Complex.exp (2 * Real.pi * I * lam i) * F.toFun τ i := by
  have h := congrFun (F.transform ModularGroup.T τ) i
  rw [UpperHalfPlane.modular_T_smul] at h
  rw [h, hT]
  simp [UpperHalfPlane.denom, ModularGroup.T, mulVec_diagonal]

/-- The gauged component `exp (-2πi λᵢ τ) Fᵢ(τ)` is `1`-periodic. -/
theorem periodic_exponentGauge
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i)) (i : ι) :
    Periodic (UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ F.toFun τ i) ∘
      UpperHalfPlane.ofComplex) 1 :=
  (UpperHalfPlane.periodic_exponentGauge_comp_ofComplex_iff one_ne_zero).mpr
    (F.component_vadd_one hT i)

/-- The gauged component grows at most exponentially at `i∞`. -/
theorem isBigO_exponentGauge
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i)) (i : ι) :
    ∃ C : ℝ, UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ F.toFun τ i) =O[
      UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C₀, hC₀⟩ := F.exists_isBigO_exp i 1
  rw [SlashAction.slash_one] at hC₀
  exact UpperHalfPlane.exists_isBigO_exp_exponentGauge one_pos
    (F.periodic_exponentGauge hT i) hC₀

/-- **The gauged component has a cusp function meromorphic at `0`.** -/
theorem meromorphicAt_cuspFunction_exponentGauge
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i)) (i : ι) :
    MeromorphicAt (UpperHalfPlane.cuspFunction 1
      (UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ F.toFun τ i))) 0 := by
  obtain ⟨C, hC⟩ := F.isBigO_exponentGauge hT i
  refine UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp one_pos
    (F.periodic_exponentGauge hT i) (Eventually.of_forall fun τ ↦ ?_) hC
  exact UpperHalfPlane.mdifferentiable_exponentGauge (F.mdifferentiable_entry i) τ

/-- The Laurent coefficient at integer degree `n` of the component gauged by `λᵢ`. When
`σ(T) = diag(exp(2πi λᵢ))`, this is the coefficient in the periodic gauged cusp expansion. -/
def gaugeCoeff (lam : ι → ℂ) (i : ι) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion 1
    (UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ F.toFun τ i)).coeff n

omit [DecidableEq ι] in
/-- The definition of a gauged coefficient at an arbitrary integer degree. -/
theorem gaugeCoeff_def (lam : ι → ℂ) (i : ι) (n : ℤ) :
    F.gaugeCoeff lam i n = (UpperHalfPlane.laurentQExpansion 1
      (UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ F.toFun τ i)).coeff n := by
  unfold gaugeCoeff
  rfl

omit [DecidableEq ι] in
/-- The gauged coefficients vanish below some finite pole order. -/
theorem exists_gaugeCoeff_eq_zero (lam : ι → ℂ) (i : ι) :
    ∃ N : ℕ, ∀ n : ℤ, n < -N → F.gaugeCoeff lam i n = 0 :=
  (UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction 1 _).imp fun _ hN _ hn ↦
    UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg hN hn

/-- Multiplication by a polynomial in `j` multiplies the gauged Laurent expansion by the Laurent
expansion of that polynomial in `j`. -/
theorem laurentQExpansion_exponentGauge_smul
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (P : Polynomial ℂ) (i : ι) :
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

omit [DecidableEq ι] in
/-- The zero form has zero gauged coefficients at every integer degree. -/
@[simp] theorem gaugeCoeff_zero (lam : ι → ℂ) (i : ι) (n : ℤ) :
    (0 : VectorWeakForm ι w σ).gaugeCoeff lam i n = 0 := by
  have hfun : (fun τ ↦ (0 : VectorWeakForm ι w σ).toFun τ i) = 0 := by
    funext _
    simp only [zero_toFun, Pi.zero_apply]
  rw [gaugeCoeff_def, hfun, UpperHalfPlane.exponentGauge_zero,
    UpperHalfPlane.laurentQExpansion_zero, HahnSeries.coeff_zero]

/-- Gauged coefficients are additive at every integer degree. -/
@[simp] theorem gaugeCoeff_add
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (G : VectorWeakForm ι w σ) (i : ι) (n : ℤ) :
    (F + G).gaugeCoeff lam i n = F.gaugeCoeff lam i n + G.gaugeCoeff lam i n := by
  have hfun : (fun τ ↦ (F + G).toFun τ i) =
      (fun τ ↦ F.toFun τ i) + fun τ ↦ G.toFun τ i := rfl
  rw [gaugeCoeff_def, hfun, UpperHalfPlane.exponentGauge_add,
    UpperHalfPlane.laurentQExpansion_add (F.meromorphicAt_cuspFunction_exponentGauge hT i)
      (G.meromorphicAt_cuspFunction_exponentGauge hT i), HahnSeries.coeff_add,
    ← gaugeCoeff_def, ← gaugeCoeff_def]

/-- Gauged coefficients commute with complex scalars at every integer degree. -/
@[simp] theorem gaugeCoeff_smul
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (c : ℂ) (i : ι) (n : ℤ) : (c • F).gaugeCoeff lam i n = c * F.gaugeCoeff lam i n := by
  have hfun : (fun τ ↦ (c • F).toFun τ i) = c • fun τ ↦ F.toFun τ i := by
    simp only [complex_smul_toFun, Pi.smul_apply, Pi.smul_def]
  rw [gaugeCoeff_def, hfun, UpperHalfPlane.exponentGauge_smul,
    UpperHalfPlane.laurentQExpansion_smul (F.meromorphicAt_cuspFunction_exponentGauge hT i),
    HahnSeries.coeff_smul, smul_eq_mul, ← gaugeCoeff_def]

/-- The exponential gauge on the `i`-th component as a complex-linear map. -/
private def gaugedComponentₗ (lam : ι → ℂ) (i : ι) :
    VectorWeakForm ι w σ →ₗ[ℂ] (ℍ → ℂ) where
  toFun F := UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ F.toFun τ i
  map_add' F G := UpperHalfPlane.exponentGauge_add 1 (lam i) _ _
  map_smul' c F := by
    -- Unfold only the linear-map application; rewrite the public complex action below.
    change UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ (c • F).toFun τ i) =
      c • UpperHalfPlane.exponentGauge 1 (lam i) (fun τ ↦ F.toFun τ i)
    rw [complex_smul_toFun]
    exact UpperHalfPlane.exponentGauge_smul 1 (lam i) c _

omit [DecidableEq ι] in
private theorem gaugedComponentₗ_apply (lam : ι → ℂ) (i : ι) (F : VectorWeakForm ι w σ) :
    gaugedComponentₗ lam i F = UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ F.toFun τ i := rfl

omit [DecidableEq ι] in
/-- Restricting the gauged component map to its range preserves its underlying function. -/
private theorem gaugedComponentₗ_rangeRestrict_apply (lam : ι → ℂ) (i : ι)
    (F : VectorWeakForm ι w σ) :
    ((gaugedComponentₗ lam i).rangeRestrict F).val = gaugedComponentₗ lam i F := rfl

/-- The scalar inclusive principal map on the range of the gauged component. -/
private def componentPrincipalPartₗ
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (i : ι) : VectorWeakForm ι w σ →ₗ[ℂ] (ℕ →₀ ℂ) :=
  let G := gaugedComponentₗ (w := w) (σ := σ) lam i
  (UpperHalfPlane.principalMap 1 G.range (fun f ↦ by
    obtain ⟨F, hF⟩ := LinearMap.mem_range.mp f.property
    rw [← hF]
    exact F.meromorphicAt_cuspFunction_exponentGauge hT i)).comp G.rangeRestrict

/-- The inclusive principal part `P_λ`: its coefficient `(i,n)` is the gauged Laurent
coefficient at `q⁻ⁿ`, including `n = 0`. The translation hypothesis makes each gauged component
periodic and meromorphic at the cusp. -/
def principalPartₗ
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i)) :
    VectorWeakForm ι w σ →ₗ[ℂ] (ι → ℕ →₀ ℂ) :=
  LinearMap.pi (componentPrincipalPartₗ hT)

/-- Each component of the assembled map is the corresponding gauged Laurent coefficient. -/
@[simp]
theorem principalPartₗ_apply
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (i : ι) (n : ℕ) : principalPartₗ hT F i n = F.gaugeCoeff lam i (-n) := by
  simp only [principalPartₗ, LinearMap.pi_apply, componentPrincipalPartₗ,
    LinearMap.comp_apply, UpperHalfPlane.principalMap_apply, gaugedComponentₗ_rangeRestrict_apply,
    gaugedComponentₗ_apply, gaugeCoeff_def]

/-- **The principal-part preimages.** If the principal part is bijective, the forms
`X(j;n) = P_λ⁻¹(q⁻ⁿ eⱼ)` are a complex basis of the weak forms. -/
def principalPartBasis
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (hbij : Bijective (principalPartₗ (w := w) hT)) :
    Module.Basis (Σ _ : ι, ℕ) ℂ (VectorWeakForm ι w σ) :=
  (Pi.basis fun _ : ι ↦ Finsupp.basisSingleOne).map
    (LinearEquiv.ofBijective _ hbij).symm

/-- The principal part of `X(j;n)` is the single coefficient `1` at `q⁻ⁿ` in row `j`. -/
@[simp]
theorem principalPartₗ_principalPartBasis
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (hbij : Bijective (principalPartₗ (w := w) hT)) (j : ι) (n : ℕ) :
    principalPartₗ hT (principalPartBasis hT hbij ⟨j, n⟩) =
      Pi.single j (Finsupp.single n 1) := by
  rw [principalPartBasis, Module.Basis.map_apply]
  have h := (LinearEquiv.ofBijective _ hbij).apply_symm_apply
    ((Pi.basis fun _ : ι ↦ Finsupp.basisSingleOne) ⟨j, n⟩)
  rw [LinearEquiv.ofBijective_apply] at h
  rw [h]
  simp [Pi.basis_apply]

/-- The complex basis coordinate of a weak form is its inclusive principal-part coefficient. -/
@[simp] theorem principalPartBasis_repr_apply
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (hbij : Bijective (principalPartₗ (w := w) hT)) (j : ι) (n : ℕ) :
    (principalPartBasis hT hbij).repr F ⟨j, n⟩ = principalPartₗ hT F j n := by
  simp [principalPartBasis, Module.Basis.map_repr, Pi.basis_repr]

/-- **Multiplication by `jᵐ` shifts the lower exponent bound by `-m`.** If the gauged
coefficients of `Fᵢ` vanish below `N`, those of `jᵐ Fᵢ` vanish below `N - m`, with the same
coefficient at the new bound. -/
theorem gaugeCoeff_X_pow_smul
    (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
    (m : ℕ) (i : ι) {N : ℤ} (hF : ∀ n < N, F.gaugeCoeff lam i n = 0) :
    (∀ n < N - m, ((Polynomial.X ^ m : Polynomial ℂ) • F).gaugeCoeff lam i n = 0) ∧
      ((Polynomial.X ^ m : Polynomial ℂ) • F).gaugeCoeff lam i (N - m) =
        F.gaugeCoeff lam i N := by
  have hjm : UpperHalfPlane.laurentQExpansion 1
      (fun τ : ℍ ↦ Polynomial.aeval (ModularForm.j τ) (Polynomial.X ^ m : Polynomial ℂ)) =
      UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ m := by
    rw [Polynomial.laurentQExpansion_aeval_j, Polynomial.eval₂_X_pow]
  have hj : ∀ n ∈ (UpperHalfPlane.laurentQExpansion 1 ModularForm.j).support, -1 ≤ n :=
    fun n hn ↦ WithTop.coe_le_coe.mp (ModularForm.orderTop_laurentQExpansion_j.ge.trans
      (HahnSeries.orderTop_le_of_coeff_ne_zero hn))
  have hjOrder : (UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ m).orderTop =
      ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
    rw [HahnSeries.orderTop_pow, ModularForm.orderTop_laurentQExpansion_j]
    -- Expose the integer cast of the order of `j` before moving `nsmul` through it.
    change m • ((-1 : ℤ) : WithTop ℤ) = _
    rw [← WithTop.coe_nsmul]
    simp
  have hjCoeff : (UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ m).coeff (-(m : ℤ)) = 1 := by
    simpa [ModularForm.laurentQExpansion_j_coeff_neg_one] using
      HahnSeries.coeff_pow_nsmul_of_forall_le hj m
  have hNF : (N : WithTop ℤ) ≤ (UpperHalfPlane.laurentQExpansion 1
      (UpperHalfPlane.exponentGauge 1 (lam i) fun τ ↦ F.toFun τ i)).orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ hF n (WithTop.coe_lt_coe.mp hn)
  have hsum : N - m = -(m : ℤ) + N := by ring
  simp only [gaugeCoeff, F.laurentQExpansion_exponentGauge_smul hT, hjm]
  refine ⟨fun n hn ↦ HahnSeries.coeff_eq_zero_of_lt_orderTop ?_, ?_⟩
  · rw [HahnSeries.orderTop_mul]
    rw [hjOrder]
    refine lt_of_lt_of_le ?_ (add_le_add le_rfl hNF)
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    omega
  · rw [hsum, HahnSeries.coeff_mul_add_of_forall_le
      (fun n hn ↦ by simpa using HahnSeries.nsmul_le_of_mem_support_pow hj m n hn)
      (fun n hn ↦ not_lt.mp fun h ↦ hn (hF n h)), hjCoeff, one_mul]

section Generation

variable (hT : σ ModularGroup.T = diagonal fun i ↦ Complex.exp (2 * Real.pi * I * lam i))
  (hbij : Bijective (principalPartₗ (w := w) hT))

/-- The principal part of `X(j;0)` is `eⱼ` in degree `0`. -/
private theorem principalPartₗ_basis_zero (j i : ι) (n : ℕ) :
    principalPartₗ hT (principalPartBasis hT hbij ⟨j, 0⟩) i n =
      if i = j ∧ n = 0 then 1 else 0 := by
  rw [principalPartₗ_principalPartBasis]
  by_cases hij : i = j
  · subst hij
    by_cases hn : n = 0 <;> simp [hn]
  · simp [hij]

/-- The gauged coefficients of `X(j;0)` vanish in negative degree. -/
private theorem gaugeCoeff_basis_zero_neg (j i : ι) (k : ℤ) (hk : k < 0) :
    (principalPartBasis hT hbij ⟨j, 0⟩).gaugeCoeff lam i k = 0 := by
  have h := principalPartₗ_basis_zero hT hbij j i (-k).toNat
  have hne : (-k).toNat ≠ 0 := by omega
  rw [principalPartₗ_apply, Int.toNat_of_nonneg (by omega), neg_neg] at h
  simpa [hne] using h

/-- `jᵐ X(j;0)` has principal part `eⱼ q⁻ᵐ` in degrees at least `m`. -/
private theorem principalPartₗ_X_pow_smul_basis (m : ℕ) (j i : ι) (n : ℕ) (hn : m ≤ n) :
    principalPartₗ hT
      ((Polynomial.X ^ m : Polynomial ℂ) • principalPartBasis hT hbij ⟨j, 0⟩) i n =
      if i = j ∧ n = m then 1 else 0 := by
  have hg := (principalPartBasis hT hbij ⟨j, 0⟩).gaugeCoeff_X_pow_smul hT m i (N := 0)
    fun k hk ↦ gaugeCoeff_basis_zero_neg hT hbij j i k hk
  rw [principalPartₗ_apply]
  rcases hn.lt_or_eq with hlt | heq
  · rw [hg.1 _ (by omega)]
    simp [show n ≠ m by omega]
  · subst heq
    rw [show -(m : ℤ) = 0 - m by ring, hg.2]
    have h0 := principalPartₗ_basis_zero hT hbij j i 0
    rw [principalPartₗ_apply, Nat.cast_zero, neg_zero] at h0
    rw [h0]
    simp

/-- The principal part of `∑ cⱼ jᵐ X(j;0)` in degrees at least `m`. -/
private theorem principalPartₗ_sum_X_pow_smul_basis (m : ℕ) (c : ι → ℂ) (i : ι) (n : ℕ)
    (hn : m ≤ n) :
    principalPartₗ hT (∑ j, c j • ((Polynomial.X ^ m : Polynomial ℂ) •
      principalPartBasis hT hbij ⟨j, 0⟩)) i n = if n = m then c i else 0 := by
  simp only [map_sum, map_smul, Finset.sum_apply, FunLike.coe_sum, Pi.smul_apply, smul_apply,
    smul_eq_mul, principalPartₗ_X_pow_smul_basis hT hbij m _ i n hn]
  by_cases h : n = m <;> simp [h]

/-- One step of the pole-degree induction: subtracting `∑ cⱼ jᴺ X(j;0)` from a weak form whose
principal part vanishes above degree `N` leaves one vanishing in degree `N` and above. -/
private theorem exists_lower_principalPart (N : ℕ) (F : VectorWeakForm ι w σ)
    (hF : ∀ i n, N < n → principalPartₗ hT F i n = 0) :
    ∃ G : VectorWeakForm ι w σ, (∀ i n, N ≤ n → principalPartₗ hT G i n = 0) ∧
      (G ∈ Submodule.span (Polynomial ℂ)
        (Set.range fun j : ι ↦ principalPartBasis hT hbij ⟨j, 0⟩) →
      F ∈ Submodule.span (Polynomial ℂ)
        (Set.range fun j : ι ↦ principalPartBasis hT hbij ⟨j, 0⟩)) := by
  set S := Submodule.span (Polynomial ℂ)
    (Set.range fun j : ι ↦ principalPartBasis hT hbij ⟨j, 0⟩)
  set c : ι → ℂ := fun j ↦ principalPartₗ hT F j N
  set H : VectorWeakForm ι w σ :=
    ∑ j, c j • ((Polynomial.X ^ N : Polynomial ℂ) • principalPartBasis hT hbij ⟨j, 0⟩)
  have hHS : H ∈ S := S.sum_mem fun j _ ↦ by
    rw [complex_smul_def]
    rw [smul_smul]
    exact S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  -- `G = F - H`, computed in the principal-part space.
  obtain ⟨G, hG⟩ := hbij.2 (principalPartₗ hT F - principalPartₗ hT H)
  refine ⟨G, fun i n hn ↦ ?_, fun hGS ↦ ?_⟩
  · rw [hG, Pi.sub_apply, sub_apply]
    -- Pointwise subtraction in the function of finitely supported rows.
    change principalPartₗ hT F i n - principalPartₗ hT H i n = 0
    rw [principalPartₗ_sum_X_pow_smul_basis hT hbij N c i n hn]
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
private theorem mem_span_of_principalPart_eq_zero (N : ℕ) (F : VectorWeakForm ι w σ)
    (hF : ∀ i n, N < n → principalPartₗ hT F i n = 0) :
    F ∈ Submodule.span (Polynomial ℂ)
      (Set.range fun j : ι ↦ principalPartBasis hT hbij ⟨j, 0⟩) := by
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

/-- Every weak form lies in the polynomial span of the degree-zero principal-part preimages. -/
theorem mem_span_range_principalPartBasis_zero (F : VectorWeakForm ι w σ) :
    F ∈ Submodule.span (Polynomial ℂ)
      (Set.range fun j : ι ↦ principalPartBasis hT hbij ⟨j, 0⟩) := by
  choose N hN using fun i ↦ F.exists_gaugeCoeff_eq_zero lam i
  refine mem_span_of_principalPart_eq_zero hT hbij (Finset.univ.sup N) F fun i n hn ↦ ?_
  rw [principalPartₗ_apply]
  exact hN i _ (by
    have := Finset.le_sup (f := N) (Finset.mem_univ i)
    omega)

include hbij in
/-- A nonzero weak form acquires a nonzero positive principal-part degree after multiplication
by `j`. -/
private theorem exists_principalPartₗ_X_smul_ne_zero (y : VectorWeakForm ι w σ) (hy : y ≠ 0) :
    ∃ i n, 0 < n ∧ principalPartₗ hT ((Polynomial.X : Polynomial ℂ) • y) i n ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, principalPartₗ hT y i ≠ 0 := by
    by_contra h
    push Not at h
    apply hy
    apply hbij.1
    simp only [map_zero]
    funext i
    exact h i
  let s := (principalPartₗ hT y i).support
  have hs : s.Nonempty := Finsupp.support_nonempty_iff.mpr hi
  let n := s.max' hs
  have hn : principalPartₗ hT y i n ≠ 0 := Finsupp.mem_support_iff.mp (s.max'_mem hs)
  have hbelow : ∀ k < -(n : ℤ), y.gaugeCoeff lam i k = 0 := by
    intro k hk
    have hkn : n < (-k).toNat := by omega
    have hzero : principalPartₗ hT y i (-k).toNat = 0 := by
      by_contra hne
      exact (not_le.mpr hkn) (s.le_max' _ (Finsupp.mem_support_iff.mpr hne))
    rw [principalPartₗ_apply, Int.toNat_of_nonneg (by omega), neg_neg] at hzero
    exact hzero
  have hx := (y.gaugeCoeff_X_pow_smul hT 1 i hbelow).2
  rw [Nat.cast_one] at hx
  refine ⟨i, n + 1, Nat.succ_pos _, ?_⟩
  rw [principalPartₗ_apply, ← pow_one (Polynomial.X : Polynomial ℂ),
    show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega, hx]
  rwa [principalPartₗ_apply] at hn

/-- The degree-zero principal-part preimages are linearly independent over `ℂ[X]`. -/
theorem linearIndependent_principalPartBasis_zero :
    LinearIndependent (Polynomial ℂ) fun j : ι ↦ principalPartBasis hT hbij ⟨j, 0⟩ := by
  have hli : LinearIndependent ℂ fun j : ι ↦ principalPartBasis hT hbij ⟨j, 0⟩ :=
    (principalPartBasis hT hbij).linearIndependent.comp (fun j ↦ ⟨j, 0⟩)
      (fun _ _ h ↦ Sigma.mk.inj_iff.mp h |>.1)
  refine hli.polynomial (fun y _ hy ↦ ?_) (fun z hz y _ hzy ↦ ?_)
  · by_contra hy0
    obtain ⟨i, n, _, hn⟩ := exists_principalPartₗ_X_smul_ne_zero hT hbij y hy0
    exact hn (by rw [hy, map_zero]; simp)
  · have hz0 : ∀ i n, 0 < n → principalPartₗ hT z i n = 0 := by
      clear hzy
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        intro i n hn
        rw [principalPartₗ_basis_zero hT hbij j i n]
        simp only [ne_of_gt hn, and_false, ↓reduceIte]
      | zero => simp
      | add x y _ _ hx hy =>
        intro i n hn
        rw [map_add]
        simp only [Pi.add_apply, add_apply, hx i n hn, hy i n hn, add_zero]
      | smul c x _ hx =>
        intro i n hn
        rw [map_smul]
        simp only [Pi.smul_apply, smul_apply, hx i n hn, smul_zero]
    by_cases hy : y = 0
    · rw [hzy, hy, smul_zero]
    · obtain ⟨i, n, hn, hne⟩ := exists_principalPartₗ_X_smul_ne_zero hT hbij y hy
      exact False.elim (hne (hzy ▸ hz0 i n hn))


/-- **The free `ℂ[J]`-module structure.** If the principal part is bijective, the principal-part
preimages `X(j;0)` are a `ℂ[X]`-basis of the weak forms, `X` acting as multiplication by `j`. -/
def polynomialFundamentalBasis : Module.Basis (ι) (Polynomial ℂ) (VectorWeakForm ι w σ) :=
  Module.Basis.mk (linearIndependent_principalPartBasis_zero hT hbij)
    fun F _ ↦ mem_span_range_principalPartBasis_zero hT hbij F

@[simp]
theorem polynomialFundamentalBasis_apply (j : ι) :
    polynomialFundamentalBasis hT hbij j = principalPartBasis hT hbij ⟨j, 0⟩ :=
  Module.Basis.mk_apply _ _ j

/-- The fundamental matrix `Ξ(τ)` whose columns are the principal-part preimages `X(j;0)`. -/
def fundamentalMatrix (τ : ℍ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (principalPartBasis hT hbij ⟨j, 0⟩).toFun τ i

/-- An entry of the fundamental matrix is the corresponding degree-zero basis component. -/
@[simp] theorem fundamentalMatrix_apply (τ : ℍ) (i j : ι) :
    fundamentalMatrix hT hbij τ i j = (principalPartBasis hT hbij ⟨j, 0⟩).toFun τ i := by
  unfold fundamentalMatrix
  rfl

/-- **Every weak form is `Ξ p(J)`.** With `p` the coordinates of `F` in
`polynomialFundamentalBasis`, `F(τ) = Ξ(τ) p(j(τ))` at every point of the upper half-plane,
including the elliptic points. -/
theorem toFun_eq_fundamentalMatrix_mulVec (F : VectorWeakForm ι w σ) (τ : ℍ) :
    F.toFun τ = fundamentalMatrix hT hbij τ *ᵥ fun j ↦
      Polynomial.aeval (ModularForm.j τ) ((polynomialFundamentalBasis hT hbij).repr F j) := by
  conv_lhs => rw [← (polynomialFundamentalBasis hT hbij).sum_repr F, sum_toFun]
  funext i
  simp only [smul_toFun, polynomialFundamentalBasis_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, fundamentalMatrix, mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end Generation

end VectorWeakForm

end TauCeti
