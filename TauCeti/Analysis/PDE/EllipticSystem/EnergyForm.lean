/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Gradient.Matrix
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Distribution.TestFunction.Pi
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Matrix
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

* `TauCeti.PDE.gradMatrix_add_ae`, `TauCeti.PDE.gradMatrix_smul_ae`, `TauCeti.PDE.valueVec_add_ae`
  and `TauCeti.PDE.valueVec_smul_ae`: the gradient matrix and the value vector are almost everywhere
  additive and homogeneous.
* `TauCeti.PDE.setIntegral_gradMatrix_mul_gradMatrix`: each product of two entries of gradient
  matrices integrates to the `L²(Ω)` inner product of two directional weak derivatives.
* `TauCeti.PDE.integrableOn_systemEnergyForm_integrand`: for measurable coefficients with almost
  everywhere bounded entries the integrand of `B(u, v)` is integrable on `Ω`, so that `B` is
  additive in each argument (`TauCeti.PDE.systemEnergyForm_add_left`,
  `TauCeti.PDE.systemEnergyForm_add_right`). It is homogeneous in each argument for all
  coefficients (`TauCeti.PDE.systemEnergyForm_smul_left`,
  `TauCeti.PDE.systemEnergyForm_smul_right`).
* `TauCeti.PDE.systemEnergyForm_const_zero_zero`: for constant coefficients without lower-order
  terms, `B(u, v) = ∑_{p, q} A p q ∫_Ω ∂_{p.2} v^{p.1} ∂_{q.2} u^{q.1}`, a finite combination of
  such pairings, so that `B` is jointly continuous in `u` and `v`
  (`TauCeti.PDE.continuous_systemEnergyForm_const_zero_zero`).
* `TauCeti.PDE.setIntegral_sum_sq_gradMatrix`: `∫_Ω |∇u|² = ∑_i ‖∇u^i‖²_{L²(Ω)}`, and
  `TauCeti.PDE.setIntegral_sum_sq_valueVec`: `∫_Ω |u|² = ∑_i ‖u^i‖²_{L²(Ω)}`.
* `TauCeti.PDE.gradMatrix_ofTestFunctionₗ_ae`: for a family of test functions on `Ω` the gradient
  matrix is almost everywhere the classical one, so that the energy form and `∑_i ‖∇u^i‖²` of such
  a family are the corresponding classical integrals over the whole space
  (`TauCeti.PDE.systemEnergyForm_const_zero_zero_ofTestFunctionₗ`,
  `TauCeti.PDE.sum_norm_gradient_ofTestFunctionₗ_sq`).
* `TauCeti.PDE.systemEnergyForm_eq_sum_energyFormH1`: for entrywise essentially bounded
  coefficients the system form is the sum of the scalar energy forms
  (`TauCeti.PDE.energyFormH1`) of its coefficient blocks, one for each ordered pair of test and
  trial components. Identities for scalar coefficients thus apply separately to each block, even
  when the full coefficient matrix has no symmetry. The same decomposition gives the continuous
  bilinear map `TauCeti.PDE.systemEnergyFormL` from the scalar `TauCeti.PDE.energyFormH1L`.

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

/-- The gradient matrix of a sum is almost everywhere the sum of the gradient matrices. -/
theorem gradMatrix_add_ae [Countable κ] (u u' : κ → W1p mu Omega p) :
    gradMatrix (u + u') =ᵐ[mu.restrict Omega] gradMatrix u + gradMatrix u' := by
  filter_upwards [ae_all_iff.2 fun i => W1p.gradient_add_ae (u i) (u' i)] with x hx
  ext q
  simp only [gradMatrix_apply, Pi.add_apply, hx q.1, PiLp.add_apply]

/-- The gradient matrix of a scalar multiple is almost everywhere the scalar multiple of the
gradient matrix. -/
theorem gradMatrix_smul_ae [Countable κ] (a : ℝ) (u : κ → W1p mu Omega p) :
    gradMatrix (a • u) =ᵐ[mu.restrict Omega] a • gradMatrix u := by
  filter_upwards [ae_all_iff.2 fun i => W1p.gradient_smul_ae a (u i)] with x hx
  ext q
  simp only [gradMatrix_apply, Pi.smul_apply, hx q.1, PiLp.smul_apply]

/-- The value vector of a sum is almost everywhere the sum of the value vectors. -/
theorem valueVec_add_ae [Countable κ] (u u' : κ → W1p mu Omega p) :
    valueVec (u + u') =ᵐ[mu.restrict Omega] valueVec u + valueVec u' := by
  filter_upwards [ae_all_iff.2 fun i => W1p.value_add_ae (u i) (u' i)] with x hx
  ext i
  simp only [valueVec_apply, Pi.add_apply, hx i]

/-- The value vector of a scalar multiple is almost everywhere the scalar multiple of the value
vector. -/
theorem valueVec_smul_ae [Countable κ] (a : ℝ) (u : κ → W1p mu Omega p) :
    valueVec (a • u) =ᵐ[mu.restrict Omega] a • valueVec u := by
  filter_upwards [ae_all_iff.2 fun i => W1p.value_smul_ae a (u i)] with x hx
  ext i
  simp only [valueVec_apply, Pi.smul_apply, hx i]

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

/-- The product of an entry of the value vector of `v` and an entry of `∇u` is integrable on
`Ω`. -/
theorem integrableOn_valueVec_mul_gradMatrix (u v : κ → W1p mu Omega 2) (i : κ) (q : κ × ι) :
    IntegrableOn (fun x => valueVec v x i * gradMatrix u x q) Omega mu := by
  refine (L2.integrable_inner (𝕜 := ℝ) (W1p.value (v i))
    (W1p.directionalGradientL (EuclideanSpace.basisFun ι ℝ q.2) (u q.1))).congr ?_
  filter_upwards [gradMatrix_ae_eq_directionalGradientL u q] with x hu
  rw [valueVec_apply, hu, Real.inner_apply]

/-- The product of an entry of the value vector of `v` and an entry of the value vector of `u` is
integrable on `Ω`. -/
theorem integrableOn_valueVec_mul_valueVec (u v : κ → W1p mu Omega 2) (i j : κ) :
    IntegrableOn (fun x => valueVec v x i * valueVec u x j) Omega mu :=
  (L2.integrable_inner (𝕜 := ℝ) (W1p.value (v i)) (W1p.value (u j))).congr
    (ae_of_all _ fun x => by simp only [valueVec_apply, Real.inner_apply])

open scoped Distributions in
/-- The gradient matrix of a family of test functions, embedded in `W^{1,p}(Ω)`, is almost
everywhere on `Ω` the classical gradient matrix of the map `x ↦ (ψ_i(x))_i`. -/
theorem gradMatrix_ofTestFunctionₗ_ae [Finite κ] (ψ : κ → 𝓓(Omega, ℝ)) :
    (gradMatrix fun i => W1p.ofTestFunctionₗ mu Omega p (ψ i)) =ᵐ[mu.restrict Omega]
      classicalGradMatrix fun x i => ψ i x := by
  have := Fintype.ofFinite κ
  filter_upwards [ae_all_iff.2 fun i =>
    gradientTestFunctionLp_apply_ae (mu := mu) (Omega := Omega) p (ψ i)] with x hx
  ext q
  rw [gradMatrix_apply, W1p.gradient_ofTestFunctionₗ, hx q.1,
    ← EuclideanSpace.inner_basisFun_real, inner_gradient_left,
    ((TestFunction.contDiff_pi ψ).differentiable (by simp) x).classicalGradMatrix_apply]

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

/-- For measurable coefficients with entries almost everywhere bounded by `Λ` and `M`, the
integrand of the energy form is integrable on `Ω`. -/
theorem integrableOn_systemEnergyForm_integrand {A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ}
    {b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ} {c : EuclideanSpace ℝ ι → Matrix κ κ ℝ}
    {Λ M : ℝ} (hAm : ∀ q q', AEStronglyMeasurable (fun x => A x q q') (mu.restrict Omega))
    (hA : ∀ᵐ x ∂mu.restrict Omega, ∀ q q', |A x q q'| ≤ Λ)
    (hbm : ∀ i q, AEStronglyMeasurable (fun x => b x i q) (mu.restrict Omega))
    (hb : ∀ᵐ x ∂mu.restrict Omega, ∀ i q, |b x i q| ≤ M)
    (hcm : ∀ i j, AEStronglyMeasurable (fun x => c x i j) (mu.restrict Omega))
    (hc : ∀ᵐ x ∂mu.restrict Omega, ∀ i j, |c x i j| ≤ M) (u v : κ → W1p mu Omega 2) :
    IntegrableOn (fun x => gradMatrix v x ⬝ᵥ (A x *ᵥ gradMatrix u x) +
      valueVec v x ⬝ᵥ (b x *ᵥ gradMatrix u x) + valueVec v x ⬝ᵥ (c x *ᵥ valueVec u x)) Omega mu :=
  ((integrable_dotProduct_mulVec hAm hA (integrableOn_gradMatrix_mul_gradMatrix u v)).add
    (integrable_dotProduct_mulVec hbm hb (integrableOn_valueVec_mul_gradMatrix u v))).add
    (integrable_dotProduct_mulVec hcm hc (integrableOn_valueVec_mul_valueVec u v))

/-- For measurable coefficients with a.e. bounded entries the energy form is additive in `u`. -/
theorem systemEnergyForm_add_left {A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ}
    {b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ} {c : EuclideanSpace ℝ ι → Matrix κ κ ℝ}
    {Λ M : ℝ} (hAm : ∀ q q', AEStronglyMeasurable (fun x => A x q q') (mu.restrict Omega))
    (hA : ∀ᵐ x ∂mu.restrict Omega, ∀ q q', |A x q q'| ≤ Λ)
    (hbm : ∀ i q, AEStronglyMeasurable (fun x => b x i q) (mu.restrict Omega))
    (hb : ∀ᵐ x ∂mu.restrict Omega, ∀ i q, |b x i q| ≤ M)
    (hcm : ∀ i j, AEStronglyMeasurable (fun x => c x i j) (mu.restrict Omega))
    (hc : ∀ᵐ x ∂mu.restrict Omega, ∀ i j, |c x i j| ≤ M) (u u' v : κ → W1p mu Omega 2) :
    systemEnergyForm A b c (u + u') v =
      systemEnergyForm A b c u v + systemEnergyForm A b c u' v := by
  rw [systemEnergyForm_def, systemEnergyForm_def, systemEnergyForm_def, ← integral_add
    (integrableOn_systemEnergyForm_integrand hAm hA hbm hb hcm hc u v)
    (integrableOn_systemEnergyForm_integrand hAm hA hbm hb hcm hc u' v)]
  refine integral_congr_ae ?_
  filter_upwards [gradMatrix_add_ae u u', valueVec_add_ae u u'] with x hG hV
  simp only [hG, hV, Pi.add_apply, Matrix.mulVec_add, dotProduct_add]
  ring

/-- For measurable coefficients with a.e. bounded entries the energy form is additive in `v`. -/
theorem systemEnergyForm_add_right {A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ}
    {b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ} {c : EuclideanSpace ℝ ι → Matrix κ κ ℝ}
    {Λ M : ℝ} (hAm : ∀ q q', AEStronglyMeasurable (fun x => A x q q') (mu.restrict Omega))
    (hA : ∀ᵐ x ∂mu.restrict Omega, ∀ q q', |A x q q'| ≤ Λ)
    (hbm : ∀ i q, AEStronglyMeasurable (fun x => b x i q) (mu.restrict Omega))
    (hb : ∀ᵐ x ∂mu.restrict Omega, ∀ i q, |b x i q| ≤ M)
    (hcm : ∀ i j, AEStronglyMeasurable (fun x => c x i j) (mu.restrict Omega))
    (hc : ∀ᵐ x ∂mu.restrict Omega, ∀ i j, |c x i j| ≤ M) (u v v' : κ → W1p mu Omega 2) :
    systemEnergyForm A b c u (v + v') =
      systemEnergyForm A b c u v + systemEnergyForm A b c u v' := by
  rw [systemEnergyForm_def, systemEnergyForm_def, systemEnergyForm_def, ← integral_add
    (integrableOn_systemEnergyForm_integrand hAm hA hbm hb hcm hc u v)
    (integrableOn_systemEnergyForm_integrand hAm hA hbm hb hcm hc u v')]
  refine integral_congr_ae ?_
  filter_upwards [gradMatrix_add_ae v v', valueVec_add_ae v v'] with x hG hV
  simp only [hG, hV, Pi.add_apply, add_dotProduct]
  ring

/-- The energy form is homogeneous in `u`. -/
theorem systemEnergyForm_smul_left (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
    (b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ) (c : EuclideanSpace ℝ ι → Matrix κ κ ℝ) (a : ℝ)
    (u v : κ → W1p mu Omega 2) :
    systemEnergyForm A b c (a • u) v = a * systemEnergyForm A b c u v := by
  rw [systemEnergyForm_def, systemEnergyForm_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [gradMatrix_smul_ae a u, valueVec_smul_ae a u] with x hG hV
  simp only [hG, hV, Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

/-- The energy form is homogeneous in `v`. -/
theorem systemEnergyForm_smul_right (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
    (b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ) (c : EuclideanSpace ℝ ι → Matrix κ κ ℝ) (a : ℝ)
    (u v : κ → W1p mu Omega 2) :
    systemEnergyForm A b c u (a • v) = a * systemEnergyForm A b c u v := by
  rw [systemEnergyForm_def, systemEnergyForm_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [gradMatrix_smul_ae a v, valueVec_smul_ae a v] with x hG hV
  simp only [hG, hV, Pi.smul_apply, smul_dotProduct, smul_eq_mul]
  ring

/-- The energy form vanishes at `u = 0`. -/
@[simp]
theorem systemEnergyForm_zero_left (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
    (b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ) (c : EuclideanSpace ℝ ι → Matrix κ κ ℝ)
    (v : κ → W1p mu Omega 2) :
    systemEnergyForm A b c 0 v = 0 := by
  simpa using systemEnergyForm_smul_left A b c 0 0 v

/-- The energy form vanishes at `v = 0`. -/
@[simp]
theorem systemEnergyForm_zero_right (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
    (b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ) (c : EuclideanSpace ℝ ι → Matrix κ κ ℝ)
    (u : κ → W1p mu Omega 2) :
    systemEnergyForm A b c u 0 = 0 := by
  simpa using systemEnergyForm_smul_right A b c 0 u 0

/-- Without lower-order terms the energy form is `∫_Ω A∇u : ∇v`. -/
theorem systemEnergyForm_zero_zero (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
    (u v : κ → W1p mu Omega 2) :
    systemEnergyForm A 0 0 u v = ∫ x in Omega, gradMatrix v x ⬝ᵥ (A x *ᵥ gradMatrix u x) ∂mu := by
  simp [systemEnergyForm_def]

/-- **Betti's reciprocity theorem.** With the major symmetry `Aᵀ = A` almost everywhere on `Ω`,
the principal energy form is symmetric: `∫ Ω A∇u : ∇v = ∫ Ω A∇v : ∇u`. -/
theorem systemEnergyForm_comm {A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ}
    (hmajor : ∀ᵐ x ∂mu.restrict Omega, (A x).IsSymm) (u v : κ → W1p mu Omega 2) :
    systemEnergyForm A 0 0 u v = systemEnergyForm A 0 0 v u := by
  rw [systemEnergyForm_zero_zero, systemEnergyForm_zero_zero]
  refine integral_congr_ae ?_
  filter_upwards [hmajor] with x hx
  exact Matrix.IsSymm.dotProduct_mulVec_comm hx

/-- **Constant coefficients without lower-order terms.** The energy form is the finite
combination `∑_{p, q} A p q ∫_Ω ∂_{p.2} v^{p.1} ∂_{q.2} u^{q.1}` of pairings of weak derivatives. -/
theorem systemEnergyForm_const_zero_zero (A : Matrix (κ × ι) (κ × ι) ℝ)
    (u v : κ → W1p mu Omega 2) :
    systemEnergyForm (fun _ => A) 0 0 u v =
      ∑ q, ∑ q', A q q' * ∫ x in Omega, gradMatrix v x q * gradMatrix u x q' ∂mu := by
  rw [systemEnergyForm_zero_zero,
    integral_dotProduct_mulVec A (integrableOn_gradMatrix_mul_gradMatrix u v)]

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

/-- The squared L² norms of the entries of the gradient matrix sum to the squared
gradient seminorm of the field. -/
theorem sum_norm_directionalGradientL_sq (v : κ → W1p mu Omega 2) :
    ∑ i, ∑ j, ‖W1p.directionalGradientL (EuclideanSpace.basisFun ι ℝ j) (v i)‖ ^ 2 =
      ∑ i, ‖W1p.gradient (v i)‖ ^ 2 := by
  rw [← setIntegral_sum_sq_gradMatrix v, integral_finsetSum, Fintype.sum_prod_type]
  · simp only [sq, setIntegral_gradMatrix_mul_gradMatrix, real_inner_self_eq_norm_mul_norm]
  · intro q _
    simp only [sq]
    exact integrableOn_gradMatrix_mul_gradMatrix v v q q

/-- `∫_Ω |u|² = ∑_i ‖u^i‖²_{L²(Ω)}`, the squared Euclidean norm of the value vector integrated
over `Ω`. -/
theorem setIntegral_sum_sq_valueVec (u : κ → W1p mu Omega 2) :
    ∫ x in Omega, ∑ i, valueVec u x i ^ 2 ∂mu = ∑ i, ‖W1p.value (u i)‖ ^ 2 := by
  simp only [valueVec_apply]
  rw [integral_finsetSum _ fun i _ => (Lp.memLp (W1p.value (u i))).integrable_sq]
  exact Finset.sum_congr rfl fun i _ => W1p.integral_value_sq_eq_norm_value_sq (u i)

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
    fun x hx => by
      simp [classicalGradMatrix_eq_zero_of_notMem_tsupport fun h =>
        hx (TestFunction.tsupport_pi_subset ψ' h)]]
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
    fun x hx => by
      simp [classicalGradMatrix_eq_zero_of_notMem_tsupport fun h =>
        hx (TestFunction.tsupport_pi_subset ψ h)]]
  refine integral_congr_ae ?_
  filter_upwards [gradMatrix_ofTestFunctionₗ_ae (mu := mu) (p := 2) ψ] with x hx
  rw [hx]

section Blocks

open Matrix
open scoped ENNReal

/-- The weak gradient matrix belongs to `Lᵖ` as a field of arrays. -/
theorem memLp_gradMatrix (u : κ → W1p mu Omega p) : MemLp (gradMatrix u) p (mu.restrict Omega) :=
  MemLp.of_eval fun q ↦ by
    simp only [gradMatrix_apply]
    exact (Lp.memLp (W1p.gradient (u q.1))).eval_piLp q.2

/-- The value vector belongs to `Lᵖ`. -/
theorem memLp_valueVec (u : κ → W1p mu Omega p) : MemLp (valueVec u) p (mu.restrict Omega) :=
  MemLp.of_eval fun i ↦ by
    simp only [valueVec_apply]
    exact Lp.memLp _

variable (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
  (b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ) (c : EuclideanSpace ℝ ι → Matrix κ κ ℝ)

/-- The energy density is the sum of the scalar densities indexed by the test and trial
components, in that order. -/
theorem systemEnergyForm_integrand_eq_sum {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : κ → W1p mu Omega p) (v : κ → W1p mu Omega q) (x : EuclideanSpace ℝ ι) :
    gradMatrix v x ⬝ᵥ (A x *ᵥ gradMatrix u x) + valueVec v x ⬝ᵥ (b x *ᵥ gradMatrix u x) +
        valueVec v x ⬝ᵥ (c x *ᵥ valueVec u x) =
      ∑ i, ∑ j, energyIntegrand ((A x).submatrix (Prod.mk i) (Prod.mk j))
        (WithLp.toLp 2 fun β ↦ b x i (j, β)) (c x i j) (jetField (u j) x) (jetField (v i) x) := by
  simp only [energyIntegrand_apply, matrixBilinearForm_apply, driftForm_apply, massForm_apply,
    jetField_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mulVec,
    Fintype.sum_prod_type, submatrix_apply, gradMatrix_apply, valueVec_apply,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mul_comm, mul_comm (b x _ _)]
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mul_comm]

variable {A b c}

/-- The form is independent of the choice of representatives for its coefficient fields. -/
theorem systemEnergyForm_congr_ae
    {A' : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ}
    {b' : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ} {c' : EuclideanSpace ℝ ι → Matrix κ κ ℝ}
    (hA : A =ᵐ[mu.restrict Omega] A') (hb : b =ᵐ[mu.restrict Omega] b')
    (hc : c =ᵐ[mu.restrict Omega] c') (u v : κ → W1p mu Omega 2) :
    systemEnergyForm A b c u v = systemEnergyForm A' b' c' u v := by
  rw [systemEnergyForm_def, systemEnergyForm_def]
  refine integral_congr_ae ?_
  filter_upwards [hA, hb, hc] with x hx hy hz
  rw [hx, hy, hz]

omit [mu.IsAddHaarMeasure] [Fintype κ] in
private theorem memLp_block_energyIntegrand
    (hA : ∀ r s, MemLp (fun x ↦ A x r s) ⊤ (mu.restrict Omega))
    (hb : ∀ i s, MemLp (fun x ↦ b x i s) ⊤ (mu.restrict Omega))
    (hc : ∀ i j, MemLp (fun x ↦ c x i j) ⊤ (mu.restrict Omega)) (i j : κ) :
    MemLp (fun x ↦ energyIntegrand ((A x).submatrix (Prod.mk i) (Prod.mk j))
      (WithLp.toLp 2 fun β ↦ b x i (j, β)) (c x i j)) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_forall_memLp_top
    (Matrix.aestronglyMeasurable_iff_forall_apply.2 fun α β ↦
      (hA (i, α) (j, β)).aestronglyMeasurable)
    (fun α β ↦ hA (i, α) (j, β)) (MemLp.of_eval_piLp fun β ↦ hb i (j, β)) (hc i j)

/-- Entrywise essentially bounded coefficients give an integrable energy density. -/
theorem integrable_systemEnergyForm_integrand
    (hA : ∀ r s, MemLp (fun x ↦ A x r s) ⊤ (mu.restrict Omega))
    (hb : ∀ i s, MemLp (fun x ↦ b x i s) ⊤ (mu.restrict Omega))
    (hc : ∀ i j, MemLp (fun x ↦ c x i j) ⊤ (mu.restrict Omega)) (u v : κ → W1p mu Omega 2) :
    Integrable (fun x ↦ gradMatrix v x ⬝ᵥ (A x *ᵥ gradMatrix u x) +
      valueVec v x ⬝ᵥ (b x *ᵥ gradMatrix u x) + valueVec v x ⬝ᵥ (c x *ᵥ valueVec u x))
      (mu.restrict Omega) := by
  simp_rw [systemEnergyForm_integrand_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_energyIntegrand_jetField (memLp_block_energyIntegrand hA hb hc i j) (u j) (v i)

/-- The system form is the sum of the scalar forms of its coefficient blocks. -/
theorem systemEnergyForm_eq_sum_energyFormH1
    (hA : ∀ r s, MemLp (fun x ↦ A x r s) ⊤ (mu.restrict Omega))
    (hb : ∀ i s, MemLp (fun x ↦ b x i s) ⊤ (mu.restrict Omega))
    (hc : ∀ i j, MemLp (fun x ↦ c x i j) ⊤ (mu.restrict Omega)) (u v : κ → W1p mu Omega 2) :
    systemEnergyForm A b c u v =
      ∑ i, ∑ j, energyFormH1 (fun x ↦ (A x).submatrix (Prod.mk i) (Prod.mk j))
        (fun x ↦ WithLp.toLp 2 fun β ↦ b x i (j, β)) (fun x ↦ c x i j) (u j) (v i) := by
  have hint i j := integrable_energyIntegrand_jetField
    (memLp_block_energyIntegrand hA hb hc i j) (u j) (v i)
  simp_rw [systemEnergyForm_def, systemEnergyForm_integrand_eq_sum, energyFormH1_def]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j

/-- The system form bundled as a continuous bilinear map on families of `H¹` functions. -/
def systemEnergyFormL
    (hA : ∀ r s, MemLp (fun x ↦ A x r s) ⊤ (mu.restrict Omega))
    (hb : ∀ i s, MemLp (fun x ↦ b x i s) ⊤ (mu.restrict Omega))
    (hc : ∀ i j, MemLp (fun x ↦ c x i j) ⊤ (mu.restrict Omega)) :
    (κ → W1p mu Omega 2) →L[ℝ] (κ → W1p mu Omega 2) →L[ℝ] ℝ :=
  -- Cache the product instances for elaboration of the nested sum of bilinear maps.
  letI : NormedAddCommGroup (κ → W1p mu Omega 2) := inferInstance
  letI : NormedSpace ℝ (κ → W1p mu Omega 2) := inferInstance
  ∑ i, ∑ j, (energyFormH1L (memLp_block_energyIntegrand hA hb hc i j)).bilinearComp
    (ContinuousLinearMap.proj j) (ContinuousLinearMap.proj i)

/-- Evaluation of the bundled system form. -/
@[simp]
theorem systemEnergyFormL_apply
    (hA : ∀ r s, MemLp (fun x ↦ A x r s) ⊤ (mu.restrict Omega))
    (hb : ∀ i s, MemLp (fun x ↦ b x i s) ⊤ (mu.restrict Omega))
    (hc : ∀ i j, MemLp (fun x ↦ c x i j) ⊤ (mu.restrict Omega)) (u v : κ → W1p mu Omega 2) :
    systemEnergyFormL hA hb hc u v = systemEnergyForm A b c u v := by
  simp only [systemEnergyFormL, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.proj_apply, energyFormH1L_apply,
    systemEnergyForm_eq_sum_energyFormH1 hA hb hc]

end Blocks

end TauCeti.PDE
