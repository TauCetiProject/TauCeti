/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.Norm.Density
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Gaussian.NormDensity

/-!
# The Gaussian at the infinite places against the norm density

Let `E` be a CM field with `f` infinite places, all complex, and let `ι` be a finite type with
`n = |ι| ≥ 2`. For a function `Φ₀` on `𝔸_f^ι` and `α ∈ E` with `a_v = Re Φ_v(α) > 0` at every
infinite place `v`, weigh the adelic vectors `x = (x_∞, x_f) ∈ 𝔸^ι` by the Gaussian
`γ(x_∞) = exp (-∑_{i,v} ‖x_{i,v}‖²)` at the infinite places and by `Φ₀(x_f)` at the finite places,
and integrate against the character `ψ(z (x*x − α) / 2)` of the self-adjoint adeles
`z = (z_∞, z_f) ∈ ℝ^f × 𝔸_f⁺`, where `ψ` is the standard character of the adeles: at the infinite
places it is `𝐞(-∑_v z_v (∑_i ‖x_{i,v}‖² − a_v))`, at the finite places
`ψ_f(z_f (x_f* x_f − α) / 2)`. Then
`∫_z ∫_x γ(x_∞) Φ₀(x_f) ψ(z (x*x − α) / 2) dx dz = ∏_v π^n a_v^{n-1} e^{-a_v} / (n − 1)! · δ(Φ₀, α)`
(`TauCeti.integral_integral_gaussian_mul_eq_prod_mul_standardNormDensity`). Here `x_∞` runs over
`E_∞^ι` with Lebesgue measure read in the mixed space `ℂ^f`, `x_f` over `𝔸_f^ι` with the standard
Haar measure, `z_∞` over `ℝ^f` with Lebesgue measure and `z_f` over `𝔸_f⁺` with the Haar measure
of `TauCeti.normDensity`, and `δ(Φ₀, α)` is the standard norm density
(`TauCeti.standardNormDensity`).

At each infinite place the factor `π^n a^{n-1} e^{-a} / (n − 1)!` is the density at `a` of
`w ↦ ∑_i ‖w_i‖²` against the Gaussian on `ℂ^n`, by Laplace's integral
(`TauCeti.integral_fourierChar_smul_integral_cexp_neg_sum_norm_sq_mul_fourierChar`); this is the
archimedean factor of Siegel's formula for the number of vectors of norm `α` in a definite
hermitian lattice. The identities are between Bochner integrals and need no integrability.

## Main results

* `TauCeti.integral_integral_gaussian_mul_eq_prod_mul_standardNormDensity`: the iterated integral
  of the Gaussian times `Φ₀` against `ψ(z (x*x − α) / 2)` is the product of the archimedean
  factors times the standard norm density of `Φ₀` at `α`.

## References

Adapted from `New.integral_gaussian_mul_stdAddChar` and
`integral_gaussian_fourierCoeff_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the vectors are read in a product of
copies of `ℂ` and the finite weight is locally constant and nonnegative; here they are adelic
vectors with Lebesgue measure transported from the mixed space, and `Φ₀` is any function.
-/

public section
noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace.Completion
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]

/-- The Gaussian-character integral over `ℂ^ι` is the `|ι|`-th power of the one over `ℂ`. -/
private theorem integral_pi_cexp_neg_norm_sq_mul_fourierChar (t : ℝ) :
    ∫ x : ι → ℂ, Complex.exp (-(∑ j, ‖x j‖ ^ 2 : ℝ)) *
        Real.fourierChar (t * (∑ j, ‖x j‖ ^ 2) / 2) =
      (∫ w : ℂ, Complex.exp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (t * ‖w‖ ^ 2 / 2)) ^
        Fintype.card ι := by
  rw [← integral_fintype_prod_volume_eq_pow]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Real.fourierChar_apply, ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]

/-- The character `𝐞` turns finite sums into products. -/
private theorem coe_fourierChar_sum {κ : Type*} (s : Finset κ) (f : κ → ℝ) :
    (Real.fourierChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (Real.fourierChar (f i) : ℂ) := by
  simp only [Real.fourierChar_apply, ← Complex.exp_sum]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

/-- **The archimedean factor at one place**: for `n = |ι| ≥ 2` and `a > 0`,
`∫_s 𝐞(s a) (∫_ℂ exp (-‖w‖²) 𝐞(-s ‖w‖²) dw)^n ds = π^n a^{n-1} e^{-a} / (n − 1)!`. -/
private theorem integral_fourierChar_mul_integral_cexp_neg_norm_sq_pow
    (hι : 2 ≤ Fintype.card ι) {a : ℝ} (ha : 0 < a) :
    ∫ s : ℝ, (Real.fourierChar (s * a) : ℂ) *
        (∫ w : ℂ, Complex.exp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (-(s * ‖w‖ ^ 2))) ^
          Fintype.card ι =
      ((Real.pi ^ Fintype.card ι * a ^ (Fintype.card ι - 1) * Real.exp (-a) /
        (Fintype.card ι - 1).factorial : ℝ) : ℂ) := by
  have h := integral_fourierChar_smul_integral_cexp_neg_sum_norm_sq_mul_fourierChar hι ha
  simp_rw [integral_pi_cexp_neg_norm_sq_mul_fourierChar (ι := ι)] at h
  set M : ℝ → ℂ := fun t ↦ Real.fourierChar (-t * a / 2) •
    (∫ w : ℂ, Complex.exp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (t * ‖w‖ ^ 2 / 2)) ^
      Fintype.card ι
  -- The integrand at `s` is `M` at `-2 s`.
  have h_eq (s : ℝ) : (Real.fourierChar (s * a) : ℂ) *
      (∫ w : ℂ, Complex.exp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (-(s * ‖w‖ ^ 2))) ^
        Fintype.card ι = M (-2 * s) := by
    have e₁ : -(-2 * s) * a / 2 = s * a := by ring
    have e₂ (w : ℂ) : -2 * s * ‖w‖ ^ 2 / 2 = -(s * ‖w‖ ^ 2) := by ring
    simp only [M, Circle.smul_def, e₁, e₂, smul_eq_mul]
  simp_rw [h_eq]
  rw [Measure.integral_comp_mul_left M (-2), h]
  norm_num [Complex.ofReal_exp]
  ring

open Classical in
/-- **The Gaussian against a character at the infinite places of one adele**: for real `z_v`,
`∫_{E_∞} ∏_v exp (-‖x_v‖²) 𝐞(-z_v ‖x_v‖²) dx = ∏_v ∫_ℂ exp (-‖w‖²) 𝐞(-z_v ‖w‖²) dw`, for
Lebesgue measure transported from the mixed space. -/
private theorem integral_prod_cexp_neg_norm_sq_mul_fourierChar (z : InfinitePlace E → ℝ) :
    ∫ x : InfiniteAdeleRing E, ∏ v, Complex.exp (-(‖x v‖ ^ 2 : ℝ)) *
        Real.fourierChar (-(z v * ‖x v‖ ^ 2))
      ∂volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm =
    ∏ v, ∫ w : ℂ, Complex.exp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (-(z v * ‖w‖ ^ 2)) := by
  have hc : ∀ v : InfinitePlace E, v.IsComplex := IsTotallyComplex.isComplex
  have : IsEmpty {w : InfinitePlace E // w.IsReal} :=
    ⟨fun w ↦ InfinitePlace.not_isReal_iff_isComplex.2 (hc w.val) w.property⟩
  let e : mixedEmbedding.mixedSpace E ≃ᵐ InfiniteAdeleRing E :=
    { toEquiv := (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm.toEquiv
      measurable_toFun := (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm E).measurable
      measurable_invFun := (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace E).measurable }
  let κ : ({w : InfinitePlace E // w.IsComplex} → ℂ) → InfiniteAdeleRing E :=
    fun u ↦ (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm (0, u)
  have hκ : MeasurableEmbedding κ := e.measurableEmbedding.comp (measurableEmbedding_prodMk_left 0)
  -- With no real places, the mixed space is `ℂ^f` and its volume is the image of that of `ℂ^f`.
  have h₀ : (volume : Measure ({w : InfinitePlace E // w.IsReal} → ℝ)) = Measure.dirac 0 := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ 0
  have h_map : (volume : Measure (mixedEmbedding.mixedSpace E)).map
      (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm = volume.map κ := by
    calc (volume : Measure (mixedEmbedding.mixedSpace E)).map
          (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm =
        ((volume : Measure ({w : InfinitePlace E // w.IsReal} → ℝ)).prod volume).map e := rfl
      _ = (volume.map (Prod.mk 0)).map e := by rw [h₀, Measure.dirac_prod]
      _ = volume.map κ := Measure.map_map e.measurable measurable_prodMk_left
  -- The component of `κ u` at `v` has the norm of `u_v`.
  have h_norm (u : {w : InfinitePlace E // w.IsComplex} → ℂ) (v : InfinitePlace E) :
      ‖κ u v‖ = ‖u ⟨v, hc v⟩‖ := by
    have h := (InfiniteAdeleRing.ringEquiv_mixedSpace E).apply_symm_apply (0, u)
    rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply] at h
    have h₂ := congrFun (congrArg Prod.snd h) ⟨v, hc v⟩
    dsimp only at h₂
    rw [← h₂, (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _)]
  let F (v : InfinitePlace E) (w : ℂ) : ℂ :=
    Complex.exp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (-(z v * ‖w‖ ^ 2))
  let ec := Equiv.subtypeUnivEquiv hc
  rw [h_map, hκ.integral_map]
  simp_rw [h_norm]
  calc ∫ u : {w : InfinitePlace E // w.IsComplex} → ℂ, ∏ v, F v (u ⟨v, hc v⟩) =
        ∫ u : {w : InfinitePlace E // w.IsComplex} → ℂ, ∏ w, F w.val (u w) :=
        integral_congr_ae (.of_forall fun u ↦ (ec.prod_comp fun v ↦ F v (u ⟨v, hc v⟩)).symm)
    _ = ∏ w : {w : InfinitePlace E // w.IsComplex}, ∫ x, F w.val x :=
        integral_fintype_prod_volume_eq_prod
          fun w : {w : InfinitePlace E // w.IsComplex} ↦ F w.val
    _ = ∏ v, ∫ x, F v x := ec.prod_comp fun v ↦ ∫ x, F v x

open Classical in
/-- The Gaussian against the character at the infinite places, over vectors of infinite adeles:
`∫_{E_∞^ι} γ(x) 𝐞(-∑_v z_v (∑_i ‖x_{i,v}‖² − a_v)) dx` is
`∏_v 𝐞(z_v a_v) (∫_ℂ exp (-‖w‖²) 𝐞(-z_v ‖w‖²) dw)^{|ι|}`. -/
private theorem integral_gaussian_mul_fourierChar_pi (z a : InfinitePlace E → ℝ) :
    ∫ x : ι → InfiniteAdeleRing E, (Real.exp (-∑ i, ∑ v, ‖x i v‖ ^ 2) : ℂ) *
        (Real.fourierChar (-∑ v, z v * (∑ i, ‖x i v‖ ^ 2 - a v)) : ℂ)
      ∂(Measure.pi fun _ ↦ volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm) =
    ∏ v, (Real.fourierChar (z v * a v) : ℂ) *
      (∫ w : ℂ, Complex.exp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (-(z v * ‖w‖ ^ 2))) ^
        Fintype.card ι := by
  -- The integrand is a constant times a product over the coordinates and the places.
  have h_eq (x : ι → InfiniteAdeleRing E) :
      (Real.exp (-∑ i, ∑ v, ‖x i v‖ ^ 2) : ℂ) *
          Real.fourierChar (-∑ v, z v * (∑ i, ‖x i v‖ ^ 2 - a v)) =
        (∏ v, (Real.fourierChar (z v * a v) : ℂ)) * ∏ i, ∏ v,
          Complex.exp (-(‖x i v‖ ^ 2 : ℝ)) * Real.fourierChar (-(z v * ‖x i v‖ ^ 2)) := by
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib, Finset.sum_comm (γ := ι),
      ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.sum_neg_distrib, coe_fourierChar_sum]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have h_arg : -(z v * (∑ i, ‖x i v‖ ^ 2 - a v)) = z v * a v + ∑ i, -(z v * ‖x i v‖ ^ 2) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [h_arg, AddChar.map_add_eq_mul, Circle.coe_mul, coe_fourierChar_sum,
      ← Finset.sum_neg_distrib, Complex.exp_sum, Finset.prod_mul_distrib]
    ring
  simp_rw [h_eq]
  rw [integral_const_mul, integral_fintype_prod_eq_pow fun y : InfiniteAdeleRing E ↦ ∏ v,
    Complex.exp (-(‖y v‖ ^ 2 : ℝ)) * (Real.fourierChar (-(z v * ‖y v‖ ^ 2)) : ℂ),
    integral_prod_cexp_neg_norm_sq_mul_fourierChar, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]

open Classical in
/-- **The Gaussian against the norm density.** Let `E` be a CM field, `ι` a finite type with
`n = |ι| ≥ 2`, `Φ₀` a function on `𝔸_f^ι` and `α ∈ E` with `a_v = Re Φ_v(α) > 0` at every
infinite place `v`. Then the iterated integral over the self-adjoint adeles `z = (z_∞, z_f)` and
the adelic vectors `x = (x_∞, x_f)` of `exp (-∑_{i,v} ‖x_{i,v}‖²) Φ₀(x_f) ψ(z (x*x − α) / 2)` is
`∏_v π^n a_v^{n-1} e^{-a_v} / (n − 1)!` times the standard norm density `δ(Φ₀, α)`. Here the
character `ψ(z (x*x − α) / 2)` is `𝐞(-∑_v z_v (∑_i ‖x_{i,v}‖² − a_v))` at the infinite places and
`ψ_f(z_f (x_f* x_f − α) / 2)` at the finite places; `x_∞` carries Lebesgue measure read in the
mixed space, `x_f` the standard Haar measure, `z_∞` Lebesgue measure and `z_f` the Haar measure
of `TauCeti.normDensity`. -/
theorem integral_integral_gaussian_mul_eq_prod_mul_standardNormDensity
    (hι : 2 ≤ Fintype.card ι) (Φ₀ : (ι → 𝔸ᶠ[E]) → ℂ) {α : E}
    (hα : ∀ v : InfinitePlace E, 0 < (v.embedding α).re) :
    ∫ z, ∫ x, ((Real.exp (-∑ i, ∑ v, ‖x.1 i v‖ ^ 2) : ℂ) * Φ₀ x.2) *
        ((Real.fourierChar (-∑ v, z.1 v * (∑ i, ‖x.1 i v‖ ^ 2 - (v.embedding α).re)) : ℂ) *
          finiteAdeleAddChar E ((2 : E)⁻¹ •
            ((z.2 : 𝔸ᶠ[E]) * (star x.2 ⬝ᵥ x.2 - algebraMap E 𝔸ᶠ[E] α))))
      ∂(Measure.pi fun _ : ι ↦
          volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).prod
        (Measure.pi fun _ : ι ↦ standardFiniteAdeleHaar E)
      ∂(volume : Measure (InfinitePlace E → ℝ)).prod (selfAdjointFiniteAdeleHaar E) =
      (∏ v : InfinitePlace E, ((Real.pi ^ Fintype.card ι *
          (v.embedding α).re ^ (Fintype.card ι - 1) * Real.exp (-(v.embedding α).re) /
            (Fintype.card ι - 1).factorial : ℝ) : ℂ)) *
        standardNormDensity E Φ₀ (algebraMap E 𝔸ᶠ[E] α) := by
  let K (v : InfinitePlace E) (s : ℝ) : ℂ := (Real.fourierChar (s * (v.embedding α).re) : ℂ) *
    (∫ w : ℂ, Complex.exp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (-(s * ‖w‖ ^ 2))) ^
      Fintype.card ι
  let G (z : selfAdjoint 𝔸ᶠ[E]) : ℂ := ∫ x, Φ₀ x * finiteAdeleAddChar E ((2 : E)⁻¹ •
    ((z : 𝔸ᶠ[E]) * (star x ⬝ᵥ x - algebraMap E 𝔸ᶠ[E] α)))
      ∂Measure.pi fun _ ↦ standardFiniteAdeleHaar E
  -- The integral over `x` splits into its infinite and finite parts.
  have h_inner (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
      ∫ x, ((Real.exp (-∑ i, ∑ v, ‖x.1 i v‖ ^ 2) : ℂ) * Φ₀ x.2) *
        ((Real.fourierChar (-∑ v, z.1 v * (∑ i, ‖x.1 i v‖ ^ 2 - (v.embedding α).re)) : ℂ) *
          finiteAdeleAddChar E ((2 : E)⁻¹ •
            ((z.2 : 𝔸ᶠ[E]) * (star x.2 ⬝ᵥ x.2 - algebraMap E 𝔸ᶠ[E] α))))
        ∂(Measure.pi fun _ : ι ↦
            volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).prod
          (Measure.pi fun _ : ι ↦ standardFiniteAdeleHaar E) =
        (∏ v, K v (z.1 v)) * G z.2 := by
    have h₁ := integral_gaussian_mul_fourierChar_pi (E := E) (ι := ι) z.1
      fun v ↦ (v.embedding α).re
    have h₂ := integral_prod_mul (μ := Measure.pi fun _ : ι ↦
        volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm)
      (ν := Measure.pi fun _ : ι ↦ standardFiniteAdeleHaar E)
      (fun x : ι → InfiniteAdeleRing E ↦ (Real.exp (-∑ i, ∑ v, ‖x i v‖ ^ 2) : ℂ) *
        (Real.fourierChar (-∑ v, z.1 v * (∑ i, ‖x i v‖ ^ 2 - (v.embedding α).re)) : ℂ))
      fun x ↦ Φ₀ x * finiteAdeleAddChar E ((2 : E)⁻¹ •
        ((z.2 : 𝔸ᶠ[E]) * (star x ⬝ᵥ x - algebraMap E 𝔸ᶠ[E] α)))
    refine (integral_congr_ae (.of_forall fun x ↦ mul_mul_mul_comm _ _ _ _)).trans
      (h₂.trans ?_)
    exact congrArg (· * G z.2) h₁
  simp_rw [h_inner]
  rw [integral_prod_mul (fun z : InfinitePlace E → ℝ ↦ ∏ v, K v (z v)) G,
    integral_fintype_prod_volume_eq_prod K]
  congr 1
  · exact Finset.prod_congr rfl fun v _ ↦
      integral_fourierChar_mul_integral_cexp_neg_norm_sq_pow hι (hα v)
  · rw [standardNormDensity_def, Measure.normDensity_def]

end TauCeti
