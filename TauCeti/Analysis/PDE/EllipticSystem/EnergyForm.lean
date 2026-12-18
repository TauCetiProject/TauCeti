/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Gradient.Matrix
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Integral.Bochner.Finset

/-!
# The energy form of a second-order system

A map `u = (u^1, …, u^N)` with components in `W^{1,p}(Ω)`, `Ω ⊆ ℝ^d` open, is a family
`u : κ → W1p mu Omega p`. Its gradient matrix `(i, α) ↦ ∂_α u^i(x)` (`TauCeti.PDE.gradMatrix`) and
its value vector `i ↦ u^i(x)` (`TauCeti.PDE.valueVec`) are read pointwise from the weak gradients
and values of the components. For coefficients `A : ℝ^d → Matrix (κ × ι) (κ × ι) ℝ`,
`b : ℝ^d → Matrix κ (κ × ι) ℝ` and `c : ℝ^d → Matrix κ κ ℝ`, the energy form
(`TauCeti.PDE.systemEnergyForm`) is

`B(u, v) = ∫_Ω (A∇u : ∇v + b^β_{ij} ∂_β u^j v^i + c_{ij} u^j v^i)`,

with `A∇u : ∇v = A^{αβ}_{ij} ∂_β u^j ∂_α v^i` and `A (i, α) (j, β) = A^{αβ}_{ij}`. A weak solution
of the system `−∂_α(A^{αβ}_{ij} ∂_β u^j) + b^β_{ij} ∂_β u^j + c_{ij} u^j = f_i` is a `u` with
`B(u, v) = ⟨f, v⟩` for every `v ∈ H¹₀(Ω)^N`.

## Main results

* `TauCeti.PDE.setIntegral_gradMatrix_mul_gradMatrix`: each product of two entries of gradient
  matrices integrates to the `L²(Ω)` inner product of two directional weak derivatives.
* `TauCeti.PDE.systemEnergyForm_const_zero_zero`: for constant coefficients without lower-order
  terms, `B(u, v) = ∑_{p, q} A p q ∫_Ω ∂_{p.2} v^{p.1} ∂_{q.2} u^{q.1}`, a finite combination of
  such pairings, so that `B` is bilinear (`TauCeti.PDE.systemEnergyForm_const_zero_zero_add_left`
  and its companions) and jointly continuous in `u` and `v`
  (`TauCeti.PDE.continuous_systemEnergyForm_const_zero_zero`).
* `TauCeti.PDE.setIntegral_sum_sq_gradMatrix`: `∫_Ω |∇u|² = ∑_i ‖∇u^i‖²_{L²(Ω)}`.
* `TauCeti.PDE.gradMatrix_ofTestFunctionₗ_ae`: for a family of test functions on `Ω` the gradient
  matrix is almost everywhere the classical one, so that the energy form and `∑_i ‖∇u^i‖²` of such
  a family are the corresponding classical integrals over the whole space
  (`TauCeti.PDE.systemEnergyForm_const_zero_zero_ofTestFunctionₗ`,
  `TauCeti.PDE.sum_norm_gradient_ofTestFunctionₗ_sq`).

## References

* M. Giaquinta and L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, 2012, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped Matrix InnerProductSpace

namespace TauCeti.PDE

variable {ι κ : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {p : ENNReal} [Fact (1 ≤ p)]

/-- The gradient matrix `(i, α) ↦ ∂_α u^i(x)` of a map `u ∈ W^{1,p}(Ω)^N`, read pointwise from the
weak gradients of its components. -/
def gradMatrix (u : κ → W1p mu Omega p) (x : EuclideanSpace ℝ ι) : κ × ι → ℝ :=
  fun q => W1p.gradient (u q.1) x q.2

@[simp]
theorem gradMatrix_apply (u : κ → W1p mu Omega p) (x : EuclideanSpace ℝ ι) (q : κ × ι) :
    gradMatrix u x q = W1p.gradient (u q.1) x q.2 := (rfl)

/-- The value vector `i ↦ u^i(x)` of a map `u ∈ W^{1,p}(Ω)^N`. -/
def valueVec (u : κ → W1p mu Omega p) (x : EuclideanSpace ℝ ι) : κ → ℝ :=
  fun i => W1p.value (u i) x

@[simp]
theorem valueVec_apply (u : κ → W1p mu Omega p) (x : EuclideanSpace ℝ ι) (i : κ) :
    valueVec u x i = W1p.value (u i) x := (rfl)

/-- An entry of the gradient matrix is almost everywhere the directional weak derivative of the
corresponding component in the corresponding coordinate direction. -/
theorem gradMatrix_ae_eq_directionalGradientL (u : κ → W1p mu Omega p) (q : κ × ι) :
    (fun x => gradMatrix u x q) =ᵐ[mu.restrict Omega]
      W1p.directionalGradientL (EuclideanSpace.basisFun ι ℝ q.2) (u q.1) := by
  filter_upwards [W1p.coeFn_directionalGradientL (EuclideanSpace.basisFun ι ℝ q.2) (u q.1)]
    with x hx
  rw [hx, EuclideanSpace.basisFun_inner, gradMatrix_apply]

/-- The product of an entry of `∇v` and an entry of `∇u` integrates to the `L²(Ω)` inner product
of the two directional weak derivatives. -/
theorem setIntegral_gradMatrix_mul_gradMatrix (u v : κ → W1p mu Omega 2) (q q' : κ × ι) :
    ∫ x in Omega, gradMatrix v x q * gradMatrix u x q' ∂mu =
      ⟪W1p.directionalGradientL (EuclideanSpace.basisFun ι ℝ q.2) (v q.1),
        W1p.directionalGradientL (EuclideanSpace.basisFun ι ℝ q'.2) (u q'.1)⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gradMatrix_ae_eq_directionalGradientL v q,
    gradMatrix_ae_eq_directionalGradientL u q'] with x hv hu
  rw [hv, hu, Real.inner_apply]

/-- The product of an entry of `∇v` and an entry of `∇u` is integrable on `Ω`. -/
theorem integrableOn_gradMatrix_mul_gradMatrix (u v : κ → W1p mu Omega 2) (q q' : κ × ι) :
    IntegrableOn (fun x => gradMatrix v x q * gradMatrix u x q') Omega mu := by
  refine (L2.integrable_inner (𝕜 := ℝ)
    (W1p.directionalGradientL (EuclideanSpace.basisFun ι ℝ q.2) (v q.1))
    (W1p.directionalGradientL (EuclideanSpace.basisFun ι ℝ q'.2) (u q'.1))).congr ?_
  filter_upwards [gradMatrix_ae_eq_directionalGradientL v q,
    gradMatrix_ae_eq_directionalGradientL u q'] with x hv hu
  rw [hv, hu, Real.inner_apply]

open scoped Distributions in
/-- The map `x ↦ (ψ_i(x))_i` of a finite family of test functions is differentiable. -/
private theorem differentiable_testFunction_pi [Finite κ] (ψ : κ → 𝓓(Omega, ℝ)) :
    Differentiable ℝ fun x i => ψ i x :=
  have := Fintype.ofFinite κ
  (contDiff_pi.2 fun i => (ψ i).contDiff).differentiable (by simp)

open scoped Distributions in
/-- The gradient matrix of a family of test functions, embedded in `W^{1,p}(Ω)`, is almost
everywhere on `Ω` the classical gradient matrix of the map `x ↦ (ψ_i(x))_i`. -/
theorem gradMatrix_ofTestFunctionₗ_ae [Finite κ] (ψ : κ → 𝓓(Omega, ℝ)) :
    (gradMatrix fun i => W1p.ofTestFunctionₗ mu Omega p (ψ i)) =ᵐ[mu.restrict Omega]
      classicalGradMatrix fun x i => ψ i x := by
  filter_upwards [ae_all_iff.2 fun i =>
    gradientTestFunctionLp_apply_ae (mu := mu) (Omega := Omega) p (ψ i)] with x hx
  ext q
  rw [gradMatrix_apply, W1p.gradient_ofTestFunctionₗ, hx q.1,
    ← EuclideanSpace.inner_basisFun_real, inner_gradient_left,
    (differentiable_testFunction_pi ψ x).classicalGradMatrix_apply]

open scoped Distributions in
/-- The classical gradient matrix of a family of test functions on `Ω` vanishes off `Ω`. -/
private theorem classicalGradMatrix_testFunction_eq_zero [Finite κ] (ψ : κ → 𝓓(Omega, ℝ))
    {x : EuclideanSpace ℝ ι} (hx : x ∉ (Omega : Set (EuclideanSpace ℝ ι))) :
    classicalGradMatrix (fun y i => ψ i y) x = 0 := by
  ext q
  simp [(differentiable_testFunction_pi ψ x).classicalGradMatrix_apply,
    fderiv_of_notMem_tsupport ℝ fun h => hx ((ψ q.1).tsupport_subset h)]

variable [Fintype κ]

/-- **The energy form of a second-order system**:
`B(u, v) = ∫_Ω (A∇u : ∇v + b^β_{ij} ∂_β u^j v^i + c_{ij} u^j v^i)` on `H¹(Ω)^N × H¹(Ω)^N`, with
`A∇u : ∇v = A^{αβ}_{ij} ∂_β u^j ∂_α v^i`. -/
def systemEnergyForm (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
    (b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ) (c : EuclideanSpace ℝ ι → Matrix κ κ ℝ)
    (u v : κ → W1p mu Omega 2) : ℝ :=
  ∫ x in Omega, (gradMatrix v x ⬝ᵥ (A x *ᵥ gradMatrix u x) +
    valueVec v x ⬝ᵥ (b x *ᵥ gradMatrix u x) + valueVec v x ⬝ᵥ (c x *ᵥ valueVec u x)) ∂mu

/-- The energy form is the integral of its integrand over `Ω`. -/
theorem systemEnergyForm_def (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
    (b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ) (c : EuclideanSpace ℝ ι → Matrix κ κ ℝ)
    (u v : κ → W1p mu Omega 2) :
    systemEnergyForm A b c u v =
      ∫ x in Omega, (gradMatrix v x ⬝ᵥ (A x *ᵥ gradMatrix u x) +
        valueVec v x ⬝ᵥ (b x *ᵥ gradMatrix u x) + valueVec v x ⬝ᵥ (c x *ᵥ valueVec u x)) ∂mu :=
  (rfl)

/-- Without lower-order terms the energy form is `∫_Ω A∇u : ∇v`. -/
theorem systemEnergyForm_zero_zero (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
    (u v : κ → W1p mu Omega 2) :
    systemEnergyForm A 0 0 u v = ∫ x in Omega, gradMatrix v x ⬝ᵥ (A x *ᵥ gradMatrix u x) ∂mu := by
  simp [systemEnergyForm_def]

/-- **Constant coefficients without lower-order terms.** The energy form is the finite
combination `∑_{p, q} A p q ∫_Ω ∂_{p.2} v^{p.1} ∂_{q.2} u^{q.1}` of pairings of weak derivatives. -/
theorem systemEnergyForm_const_zero_zero (A : Matrix (κ × ι) (κ × ι) ℝ)
    (u v : κ → W1p mu Omega 2) :
    systemEnergyForm (fun _ => A) 0 0 u v =
      ∑ q, ∑ q', A q q' * ∫ x in Omega, gradMatrix v x q * gradMatrix u x q' ∂mu := by
  rw [systemEnergyForm_zero_zero,
    integral_dotProduct_mulVec A (integrableOn_gradMatrix_mul_gradMatrix u v)]

/-- For constant coefficients without lower-order terms the energy form is additive in `u`. -/
theorem systemEnergyForm_const_zero_zero_add_left (A : Matrix (κ × ι) (κ × ι) ℝ)
    (u u' v : κ → W1p mu Omega 2) :
    systemEnergyForm (fun _ => A) 0 0 (u + u') v =
      systemEnergyForm (fun _ => A) 0 0 u v + systemEnergyForm (fun _ => A) 0 0 u' v := by
  simp only [systemEnergyForm_const_zero_zero, setIntegral_gradMatrix_mul_gradMatrix,
    Pi.add_apply, map_add, inner_add_right, mul_add, Finset.sum_add_distrib]

/-- For constant coefficients without lower-order terms the energy form is additive in `v`. -/
theorem systemEnergyForm_const_zero_zero_add_right (A : Matrix (κ × ι) (κ × ι) ℝ)
    (u v v' : κ → W1p mu Omega 2) :
    systemEnergyForm (fun _ => A) 0 0 u (v + v') =
      systemEnergyForm (fun _ => A) 0 0 u v + systemEnergyForm (fun _ => A) 0 0 u v' := by
  simp only [systemEnergyForm_const_zero_zero, setIntegral_gradMatrix_mul_gradMatrix,
    Pi.add_apply, map_add, inner_add_left, mul_add, Finset.sum_add_distrib]

/-- For constant coefficients without lower-order terms the energy form is homogeneous in `u`. -/
theorem systemEnergyForm_const_zero_zero_smul_left (A : Matrix (κ × ι) (κ × ι) ℝ) (a : ℝ)
    (u v : κ → W1p mu Omega 2) :
    systemEnergyForm (fun _ => A) 0 0 (a • u) v = a * systemEnergyForm (fun _ => A) 0 0 u v := by
  simp only [systemEnergyForm_const_zero_zero, setIntegral_gradMatrix_mul_gradMatrix,
    Pi.smul_apply, map_smul, real_inner_smul_right, Finset.mul_sum, mul_left_comm a]

/-- For constant coefficients without lower-order terms the energy form is homogeneous in `v`. -/
theorem systemEnergyForm_const_zero_zero_smul_right (A : Matrix (κ × ι) (κ × ι) ℝ) (a : ℝ)
    (u v : κ → W1p mu Omega 2) :
    systemEnergyForm (fun _ => A) 0 0 u (a • v) = a * systemEnergyForm (fun _ => A) 0 0 u v := by
  simp only [systemEnergyForm_const_zero_zero, setIntegral_gradMatrix_mul_gradMatrix,
    Pi.smul_apply, map_smul, real_inner_smul_left, Finset.mul_sum, mul_left_comm a]

/-- For constant coefficients without lower-order terms the energy form vanishes at `u = 0`. -/
@[simp]
theorem systemEnergyForm_const_zero_zero_zero_left (A : Matrix (κ × ι) (κ × ι) ℝ)
    (v : κ → W1p mu Omega 2) :
    systemEnergyForm (fun _ => A) 0 0 0 v = 0 := by
  simpa using systemEnergyForm_const_zero_zero_smul_left A 0 0 v

/-- For constant coefficients without lower-order terms the energy form vanishes at `v = 0`. -/
@[simp]
theorem systemEnergyForm_const_zero_zero_zero_right (A : Matrix (κ × ι) (κ × ι) ℝ)
    (u : κ → W1p mu Omega 2) :
    systemEnergyForm (fun _ => A) 0 0 u 0 = 0 := by
  simpa using systemEnergyForm_const_zero_zero_smul_right A 0 u 0

/-- For constant coefficients without lower-order terms the energy form is jointly continuous on
`H¹(Ω)^N × H¹(Ω)^N`. -/
theorem continuous_systemEnergyForm_const_zero_zero (A : Matrix (κ × ι) (κ × ι) ℝ) :
    Continuous fun w : (κ → W1p mu Omega 2) × (κ → W1p mu Omega 2) =>
      systemEnergyForm (fun _ => A) 0 0 w.1 w.2 := by
  simp only [systemEnergyForm_const_zero_zero, setIntegral_gradMatrix_mul_gradMatrix]
  refine continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun q' _ => ?_
  refine continuous_const.mul (Continuous.inner ?_ ?_)
  · exact (W1p.directionalGradientL _).continuous.comp ((continuous_apply q.1).comp continuous_snd)
  · exact (W1p.directionalGradientL _).continuous.comp ((continuous_apply q'.1).comp continuous_fst)

/-- `∫_Ω |∇u|² = ∑_i ‖∇u^i‖²_{L²(Ω)}`, the squared Frobenius norm of the gradient matrix
integrated over `Ω`. -/
theorem setIntegral_sum_sq_gradMatrix (u : κ → W1p mu Omega 2) :
    ∫ x in Omega, ∑ q, gradMatrix u x q ^ 2 ∂mu = ∑ i, ‖W1p.gradient (u i)‖ ^ 2 := by
  have h (x : EuclideanSpace ℝ ι) :
      ∑ q, gradMatrix u x q ^ 2 = ∑ i, ‖W1p.gradient (u i) x‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, gradMatrix_apply, EuclideanSpace.real_norm_sq_eq]
  simp only [h]
  rw [integral_finsetSum _ fun i _ => (Lp.memLp (W1p.gradient (u i))).integrable_norm_pow
    two_ne_zero]
  exact Finset.sum_congr rfl fun i _ => W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u i)

open scoped Distributions in
/-- For families `ψ, ψ'` of test functions on `Ω`, embedded in `H¹(Ω)`, the constant-coefficient
energy form is the integral `∫ A∇φ : ∇φ'` over the whole space of the classical gradient matrices
of `φ = (ψ_i)_i` and `φ' = (ψ'_i)_i`. -/
theorem systemEnergyForm_const_zero_zero_ofTestFunctionₗ (A : Matrix (κ × ι) (κ × ι) ℝ)
    (ψ ψ' : κ → 𝓓(Omega, ℝ)) :
    systemEnergyForm (fun _ => A) 0 0 (fun i => W1p.ofTestFunctionₗ mu Omega 2 (ψ i))
        (fun i => W1p.ofTestFunctionₗ mu Omega 2 (ψ' i)) =
      ∫ x, classicalGradMatrix (fun y i => ψ' i y) x ⬝ᵥ
        (A *ᵥ classicalGradMatrix (fun y i => ψ i y) x) ∂mu := by
  rw [systemEnergyForm_zero_zero, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun x => classicalGradMatrix (fun y i => ψ' i y) x ⬝ᵥ
      (A *ᵥ classicalGradMatrix (fun y i => ψ i y) x))
    fun x hx => by simp [classicalGradMatrix_testFunction_eq_zero ψ' hx]]
  refine integral_congr_ae ?_
  filter_upwards [gradMatrix_ofTestFunctionₗ_ae (mu := mu) (p := 2) ψ,
    gradMatrix_ofTestFunctionₗ_ae (mu := mu) (p := 2) ψ'] with x hx hx'
  rw [hx, hx']

open scoped Distributions in
/-- For a family `ψ` of test functions on `Ω`, embedded in `H¹(Ω)`, `∑_i ‖∇ψ_i‖²_{L²(Ω)}` is the
integral over the whole space of the squared Frobenius norm of the classical gradient matrix. -/
theorem sum_norm_gradient_ofTestFunctionₗ_sq (ψ : κ → 𝓓(Omega, ℝ)) :
    ∑ i, ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 (ψ i))‖ ^ 2 =
      ∫ x, ∑ q, classicalGradMatrix (fun y i => ψ i y) x q ^ 2 ∂mu := by
  rw [← setIntegral_sum_sq_gradMatrix, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun x => ∑ q, classicalGradMatrix (fun y i => ψ i y) x q ^ 2)
    fun x hx => by simp [classicalGradMatrix_testFunction_eq_zero ψ hx]]
  refine integral_congr_ae ?_
  filter_upwards [gradMatrix_ofTestFunctionₗ_ae (mu := mu) (p := 2) ψ] with x hx
  rw [hx]

end TauCeti.PDE
