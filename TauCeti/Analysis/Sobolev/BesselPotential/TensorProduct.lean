/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.Fourier.Prod
import TauCeti.Analysis.InnerProductSpace.TensorProduct
import TauCeti.Analysis.Sobolev.BesselPotential.Duality

/-!
# The `L²` and `H¹` norms of tensor products on a product of Euclidean spaces

Let `E` and `D` be finite-dimensional real inner product spaces and `Z` one more, identified with
the Euclidean product `WithLp 2 (E × D)` by a linear isometry `e`, for instance `ℝⁿ⁺ᵐ` with
`ℝⁿ × ℝᵐ`. A frequency `ζ` of `Z` then splits into frequencies `ξ` of `E` and `η` of `D` with
`‖ζ‖² = ‖ξ‖² + ‖η‖²`, so the weight of the Bessel-potential space `H¹(Z)` splits as

`(1 + ‖ζ‖²) + 1 = (1 + ‖ξ‖²) + (1 + ‖η‖²)`.

For a tensor product `F(z) = f(x) g(y)`, where `(x, y) = e z`, the Fourier transform is the tensor
product of the Fourier transforms, and Fubini's
theorem turns the splitting of the weight into the identity

`⟪F, F'⟫_{H¹(Z)} + ⟪F, F'⟫_{L²(Z)} =`
`⟪f, f'⟫_{H¹(E)} ⟪g, g'⟫_{L²(D)} + ⟪f, f'⟫_{L²(E)} ⟪g, g'⟫_{H¹(D)}`

(`SchwartzMap.inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_mul`). The
right side is the sum of the inner products of `f ⊗ g` and `f' ⊗ g'` in the algebraic tensor
products `H¹(E) ⊗ L²(D)` and `L²(E) ⊗ H¹(D)` with Mathlib's tensor inner product. By
sesquilinearity it extends to finite sums of tensor products
(`SchwartzMap.inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_sum`), so for
every finite sum `F = ∑ₐ fₐ ⊗ gₐ`,

`‖F‖²_{H¹(Z)} + ‖F‖²_{L²(Z)} = ‖∑ₐ fₐ ⊗ gₐ‖²_{H¹(E) ⊗ L²(D)} + ‖∑ₐ fₐ ⊗ gₐ‖²_{L²(E) ⊗ H¹(D)}`

(`SchwartzMap.norm_toBesselPotentialSpaceCLM_one_sq_add_norm_zero_sq_of_forall_apply_eq_sum`). This
is the Euclidean form of the comparison of `H¹` of a product with the intersection
`(H¹ ⊗̂ L²) ∩ (L² ⊗̂ H¹)` of the two partial Sobolev spaces: on finite sums of tensor products the
norm of `H¹(Z)` and the norm of the intersection agree, up to the `L²` norm. Read in product
charts, it gives the same identity for the chart Sobolev norms of sections of external tensor
products over a product of manifolds.

At order `0` the weight is `1` and the identity is simply
`⟪F, F'⟫_{L²(Z)} = ⟪f, f'⟫_{L²(E)} ⟪g, g'⟫_{L²(D)}`
(`SchwartzMap.inner_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_mul`), so that
`‖F‖_{L²(Z)} = ‖∑ₐ fₐ ⊗ gₐ‖_{L²(E) ⊗ L²(D)}` for every finite sum `F = ∑ₐ fₐ ⊗ gₐ`
(`SchwartzMap.norm_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_sum`).

The proofs use the norm of a sum of pure tensors in Mathlib's tensor product of inner product
spaces (`TensorProduct.norm_sum_tmul_sq`), the inner product of two Schwartz functions in `H^s` on
the Fourier side (`SchwartzMap.inner_toBesselPotentialSpaceCLM_eq_integral`) with its integrable
integrand (`SchwartzMap.integrable_one_add_norm_sq_rpow_mul_inner_fourier_fourier`), the tensor
product of Schwartz functions (`SchwartzMap.prodSMul`) read through the isometry
(`SchwartzMap.compCLMOfContinuousLinearEquiv`), and its Fourier transform
(`SchwartzMap.fourier_apply_eq_mul_of_forall_apply_eq_mul`).

## Main results

* `SchwartzMap.inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_mul`: the
  `H¹` and `L²` inner products of two tensor products.
* `SchwartzMap.inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_sum`: the
  `H¹` and `L²` inner products of two finite sums of tensor products.
* `SchwartzMap.norm_toBesselPotentialSpaceCLM_one_sq_add_norm_zero_sq_of_forall_apply_eq_sum`: the
  `H¹` norm of a finite sum of tensor products.
* `SchwartzMap.inner_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_mul`,
  `SchwartzMap.inner_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_sum` and
  `SchwartzMap.norm_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_sum`: the same at order `0`,
  the `L²` inner products and norm of tensor products and of their finite sums.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §1
  (the Sobolev spaces `H^s(ℝⁿ)` on the Fourier side).
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap BesselPotentialSpace InnerProductSpace TensorProduct

namespace SchwartzMap

variable {E D Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
/-- The Schwartz tensor product `f ⊗ g` read through a linear isometry
`e : Z ≃ WithLp 2 (E × D)` is `z ↦ f (e z).1 * g (e z).2`. -/
private theorem compCLMOfContinuousLinearEquiv_prodSMul_apply (e : Z ≃ₗᵢ[ℝ] WithLp 2 (E × D))
    (f : 𝓢(E, ℂ)) (g : 𝓢(D, ℂ)) (z : Z) :
    compCLMOfContinuousLinearEquiv ℝ
        (e.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ E D))
        (prodSMul f g) z = f (e z).fst * g (e z).snd := by
  simp [prodSMul_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
/-- A finite sum `F(z) = ∑ₐ fₐ(x) gₐ(y)` of tensor products read through `e`, with `(x, y) = e z`,
is the sum of the Schwartz tensor products `fₐ ⊗ gₐ` composed with `e`. -/
private theorem eq_sum_compCLMOfContinuousLinearEquiv_prodSMul_of_forall_apply_eq_sum
    (e : Z ≃ₗᵢ[ℝ] WithLp 2 (E × D)) {α : Type*} (s : Finset α) {f : α → 𝓢(E, ℂ)}
    {g : α → 𝓢(D, ℂ)} {F : 𝓢(Z, ℂ)} (hF : ∀ z, F z = ∑ a ∈ s, f a (e z).fst * g a (e z).snd) :
    F = ∑ a ∈ s, compCLMOfContinuousLinearEquiv ℝ
      (e.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ E D))
      (prodSMul (f a) (g a)) := by
  ext z
  simp only [hF, sum_apply, compCLMOfContinuousLinearEquiv_prodSMul_apply]

/-- **The `H¹` inner product of tensor products.** Let `e : Z ≃ WithLp 2 (E × D)` be a linear
isometry, and let `F(z) = f(x) g(y)` and `F'(z) = f'(x) g'(y)` with `(x, y) = e z`. Then

`⟪F, F'⟫_{H¹} + ⟪F, F'⟫_{L²} = ⟪f, f'⟫_{H¹} ⟪g, g'⟫_{L²} + ⟪f, f'⟫_{L²} ⟪g, g'⟫_{H¹}`,

since the weight `(1 + ‖ζ‖²) + 1` of the left side is `(1 + ‖ξ‖²) + (1 + ‖η‖²)`. -/
theorem inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_mul
    (e : Z ≃ₗᵢ[ℝ] WithLp 2 (E × D)) {f f' : 𝓢(E, ℂ)} {g g' : 𝓢(D, ℂ)} {F F' : 𝓢(Z, ℂ)}
    (hF : ∀ z, F z = f (e z).fst * g (e z).snd) (hF' : ∀ z, F' z = f' (e z).fst * g' (e z).snd) :
    ⟪toBesselPotentialSpaceCLM 1 2 F, toBesselPotentialSpaceCLM 1 2 F'⟫_ℂ +
        ⟪toBesselPotentialSpaceCLM 0 2 F, toBesselPotentialSpaceCLM 0 2 F'⟫_ℂ =
      ⟪toBesselPotentialSpaceCLM 1 2 f, toBesselPotentialSpaceCLM 1 2 f'⟫_ℂ *
          ⟪toBesselPotentialSpaceCLM 0 2 g, toBesselPotentialSpaceCLM 0 2 g'⟫_ℂ +
        ⟪toBesselPotentialSpaceCLM 0 2 f, toBesselPotentialSpaceCLM 0 2 f'⟫_ℂ *
          ⟪toBesselPotentialSpaceCLM 1 2 g, toBesselPotentialSpaceCLM 1 2 g'⟫_ℂ := by
  -- The integrands of the inner products of the factors, on the Fourier side.
  set A : ℝ → E → ℂ := fun r ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ r : ℝ) : ℂ) * ⟪𝓕 f ξ, 𝓕 f' ξ⟫_ℂ
  set B : ℝ → D → ℂ := fun r η ↦ (((1 + ‖η‖ ^ 2) ^ r : ℝ) : ℂ) * ⟪𝓕 g η, 𝓕 g' η⟫_ℂ
  have hAB (r r' : ℝ) : Integrable (fun p : E × D ↦ A r p.1 * B r' p.2) (volume.prod volume) :=
    (integrable_one_add_norm_sq_rpow_mul_inner_fourier_fourier r f f').mul_prod
      (integrable_one_add_norm_sq_rpow_mul_inner_fourier_fourier r' g g')
  simp only [inner_toBesselPotentialSpaceCLM_eq_integral]
  rw [e.integral_eq_integral_prod, e.integral_eq_integral_prod]
  -- On `E × D` the integrands of the left side are products of functions of `ξ` and of `η`.
  have hpt (r : ℝ) (p : E × D) :
      (((1 + ‖e.symm (WithLp.toLp 2 p)‖ ^ 2) ^ r : ℝ) : ℂ) *
          ⟪𝓕 F (e.symm (WithLp.toLp 2 p)), 𝓕 F' (e.symm (WithLp.toLp 2 p))⟫_ℂ =
        (((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ r : ℝ) : ℂ) *
          (⟪𝓕 f p.1, 𝓕 f' p.1⟫_ℂ * ⟪𝓕 g p.2, 𝓕 g' p.2⟫_ℂ) := by
    simp only [fourier_apply_eq_mul_of_forall_apply_eq_mul e hF,
      fourier_apply_eq_mul_of_forall_apply_eq_mul e hF', LinearIsometryEquiv.norm_map,
      WithLp.prod_norm_sq_eq_of_L2, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, RCLike.inner_apply, map_mul, add_assoc]
    ring
  simp_rw [hpt]
  have h1 : (fun p : E × D ↦ (((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ (1 : ℝ) : ℝ) : ℂ) *
      (⟪𝓕 f p.1, 𝓕 f' p.1⟫_ℂ * ⟪𝓕 g p.2, 𝓕 g' p.2⟫_ℂ)) =
      fun p ↦ A 1 p.1 * B 0 p.2 + A 0 p.1 * B 1 p.2 - A 0 p.1 * B 0 p.2 := by
    ext p
    simp only [A, B, Real.rpow_one, Real.rpow_zero]
    push_cast
    ring
  have h0 : (fun p : E × D ↦ (((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ (0 : ℝ) : ℝ) : ℂ) *
      (⟪𝓕 f p.1, 𝓕 f' p.1⟫_ℂ * ⟪𝓕 g p.2, 𝓕 g' p.2⟫_ℂ)) =
      fun p ↦ A 0 p.1 * B 0 p.2 := by
    ext p
    simp only [A, B, Real.rpow_zero]
    push_cast
    ring
  have hsum : Integrable (fun p : E × D ↦ A 1 p.1 * B 0 p.2 + A 0 p.1 * B 1 p.2)
      (volume.prod volume) := (hAB 1 0).add (hAB 0 1)
  -- Fubini's theorem for each product.
  rw [h1, h0, integral_sub hsum (hAB 0 0), integral_add (hAB 1 0) (hAB 0 1), integral_prod_mul,
    integral_prod_mul, integral_prod_mul]
  simp only [A, B, Real.rpow_one, Real.rpow_zero]
  ring

/-- **The `H¹` inner product of finite sums of tensor products.** Let `e : Z ≃ WithLp 2 (E × D)`
be a linear isometry, and let `F(z) = ∑ₐ fₐ(x) gₐ(y)` and `F'(z) = ∑_b f'_b(x) g'_b(y)` with
`(x, y) = e z`. Then `⟪F, F'⟫_{H¹} + ⟪F, F'⟫_{L²}` is

`∑ₐ ∑_b (⟪fₐ, f'_b⟫_{H¹} ⟪gₐ, g'_b⟫_{L²} + ⟪fₐ, f'_b⟫_{L²} ⟪gₐ, g'_b⟫_{H¹})`. -/
theorem inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_sum
    (e : Z ≃ₗᵢ[ℝ] WithLp 2 (E × D)) {α β : Type*} (s : Finset α) (s' : Finset β)
    {f : α → 𝓢(E, ℂ)} {g : α → 𝓢(D, ℂ)} {f' : β → 𝓢(E, ℂ)} {g' : β → 𝓢(D, ℂ)}
    {F F' : 𝓢(Z, ℂ)} (hF : ∀ z, F z = ∑ a ∈ s, f a (e z).fst * g a (e z).snd)
    (hF' : ∀ z, F' z = ∑ b ∈ s', f' b (e z).fst * g' b (e z).snd) :
    ⟪toBesselPotentialSpaceCLM 1 2 F, toBesselPotentialSpaceCLM 1 2 F'⟫_ℂ +
        ⟪toBesselPotentialSpaceCLM 0 2 F, toBesselPotentialSpaceCLM 0 2 F'⟫_ℂ =
      ∑ a ∈ s, ∑ b ∈ s',
        (⟪toBesselPotentialSpaceCLM 1 2 (f a), toBesselPotentialSpaceCLM 1 2 (f' b)⟫_ℂ *
            ⟪toBesselPotentialSpaceCLM 0 2 (g a), toBesselPotentialSpaceCLM 0 2 (g' b)⟫_ℂ +
          ⟪toBesselPotentialSpaceCLM 0 2 (f a), toBesselPotentialSpaceCLM 0 2 (f' b)⟫_ℂ *
            ⟪toBesselPotentialSpaceCLM 1 2 (g a), toBesselPotentialSpaceCLM 1 2 (g' b)⟫_ℂ) := by
  -- `F` and `F'` are finite sums of the Schwartz tensor products `fₐ ⊗ gₐ` read through `e`.
  rw [eq_sum_compCLMOfContinuousLinearEquiv_prodSMul_of_forall_apply_eq_sum e s hF,
    eq_sum_compCLMOfContinuousLinearEquiv_prodSMul_of_forall_apply_eq_sum e s' hF']
  simp only [map_sum, sum_inner, inner_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_mul e
      (compCLMOfContinuousLinearEquiv_prodSMul_apply e _ _)
      (compCLMOfContinuousLinearEquiv_prodSMul_apply e _ _)

/-- **The `H¹` norm of a finite sum of tensor products.** Let `e : Z ≃ WithLp 2 (E × D)` be a
linear isometry and `F(z) = ∑ₐ fₐ(x) gₐ(y)` with `(x, y) = e z`. Then

`‖F‖²_{H¹} + ‖F‖²_{L²} = ‖∑ₐ fₐ ⊗ gₐ‖²_{H¹(E) ⊗ L²(D)} + ‖∑ₐ fₐ ⊗ gₐ‖²_{L²(E) ⊗ H¹(D)}`,

the norms on the right being those of Mathlib's tensor products of inner product spaces. -/
theorem norm_toBesselPotentialSpaceCLM_one_sq_add_norm_zero_sq_of_forall_apply_eq_sum
    (e : Z ≃ₗᵢ[ℝ] WithLp 2 (E × D)) {α : Type*} (s : Finset α) (f : α → 𝓢(E, ℂ))
    (g : α → 𝓢(D, ℂ)) {F : 𝓢(Z, ℂ)} (hF : ∀ z, F z = ∑ a ∈ s, f a (e z).fst * g a (e z).snd) :
    ‖toBesselPotentialSpaceCLM 1 2 F‖ ^ 2 + ‖toBesselPotentialSpaceCLM 0 2 F‖ ^ 2 =
      ‖∑ a ∈ s, toBesselPotentialSpaceCLM 1 2 (f a) ⊗ₜ[ℂ] toBesselPotentialSpaceCLM 0 2 (g a)‖ ^ 2 +
        ‖∑ a ∈ s, toBesselPotentialSpaceCLM 0 2 (f a) ⊗ₜ[ℂ]
          toBesselPotentialSpaceCLM 1 2 (g a)‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  refine (congrArg₂ (· + ·) (inner_self_eq_norm_sq_to_K (toBesselPotentialSpaceCLM 1 2 F))
    (inner_self_eq_norm_sq_to_K (toBesselPotentialSpaceCLM 0 2 F))).symm.trans
      (Eq.trans ?_ (congrArg₂ (· + ·) (TensorProduct.norm_sum_tmul_sq s _ _).symm
        (TensorProduct.norm_sum_tmul_sq s _ _).symm))
  rw [inner_toBesselPotentialSpaceCLM_one_add_inner_zero_of_forall_apply_eq_sum e s s hF hF]
  simp only [Finset.sum_add_distrib]

/-- **The `L²` inner product of tensor products.** Let `e : Z ≃ WithLp 2 (E × D)` be a linear
isometry, and let `F(z) = f(x) g(y)` and `F'(z) = f'(x) g'(y)` with `(x, y) = e z`. Then

`⟪F, F'⟫_{L²(Z)} = ⟪f, f'⟫_{L²(E)} ⟪g, g'⟫_{L²(D)}`. -/
theorem inner_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_mul
    (e : Z ≃ₗᵢ[ℝ] WithLp 2 (E × D)) {f f' : 𝓢(E, ℂ)} {g g' : 𝓢(D, ℂ)} {F F' : 𝓢(Z, ℂ)}
    (hF : ∀ z, F z = f (e z).fst * g (e z).snd) (hF' : ∀ z, F' z = f' (e z).fst * g' (e z).snd) :
    ⟪toBesselPotentialSpaceCLM 0 2 F, toBesselPotentialSpaceCLM 0 2 F'⟫_ℂ =
      ⟪toBesselPotentialSpaceCLM 0 2 f, toBesselPotentialSpaceCLM 0 2 f'⟫_ℂ *
        ⟪toBesselPotentialSpaceCLM 0 2 g, toBesselPotentialSpaceCLM 0 2 g'⟫_ℂ := by
  simp only [inner_toBesselPotentialSpaceCLM_eq_integral, Real.rpow_zero, Complex.ofReal_one,
    one_mul]
  rw [e.integral_eq_integral_prod, ← integral_prod_mul]
  -- On `E × D` the integrand is the product of a function of `ξ` and a function of `η`.
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [fourier_apply_eq_mul_of_forall_apply_eq_mul e hF,
    fourier_apply_eq_mul_of_forall_apply_eq_mul e hF', LinearIsometryEquiv.apply_symm_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply, map_mul]
  ring

/-- **The `L²` inner product of finite sums of tensor products.** Let `e : Z ≃ WithLp 2 (E × D)`
be a linear isometry, and let `F(z) = ∑ₐ fₐ(x) gₐ(y)` and `F'(z) = ∑_b f'_b(x) g'_b(y)` with
`(x, y) = e z`. Then `⟪F, F'⟫_{L²} = ∑ₐ ∑_b ⟪fₐ, f'_b⟫_{L²} ⟪gₐ, g'_b⟫_{L²}`. -/
theorem inner_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_sum
    (e : Z ≃ₗᵢ[ℝ] WithLp 2 (E × D)) {α β : Type*} (s : Finset α) (s' : Finset β)
    {f : α → 𝓢(E, ℂ)} {g : α → 𝓢(D, ℂ)} {f' : β → 𝓢(E, ℂ)} {g' : β → 𝓢(D, ℂ)}
    {F F' : 𝓢(Z, ℂ)} (hF : ∀ z, F z = ∑ a ∈ s, f a (e z).fst * g a (e z).snd)
    (hF' : ∀ z, F' z = ∑ b ∈ s', f' b (e z).fst * g' b (e z).snd) :
    ⟪toBesselPotentialSpaceCLM 0 2 F, toBesselPotentialSpaceCLM 0 2 F'⟫_ℂ =
      ∑ a ∈ s, ∑ b ∈ s',
        ⟪toBesselPotentialSpaceCLM 0 2 (f a), toBesselPotentialSpaceCLM 0 2 (f' b)⟫_ℂ *
          ⟪toBesselPotentialSpaceCLM 0 2 (g a), toBesselPotentialSpaceCLM 0 2 (g' b)⟫_ℂ := by
  -- `F` and `F'` are finite sums of the Schwartz tensor products `fₐ ⊗ gₐ` read through `e`.
  rw [eq_sum_compCLMOfContinuousLinearEquiv_prodSMul_of_forall_apply_eq_sum e s hF,
    eq_sum_compCLMOfContinuousLinearEquiv_prodSMul_of_forall_apply_eq_sum e s' hF']
  simp only [map_sum, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    inner_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_mul e
      (compCLMOfContinuousLinearEquiv_prodSMul_apply e _ _)
      (compCLMOfContinuousLinearEquiv_prodSMul_apply e _ _)

/-- **The `L²` norm of a finite sum of tensor products.** Let `e : Z ≃ WithLp 2 (E × D)` be a
linear isometry and `F(z) = ∑ₐ fₐ(x) gₐ(y)` with `(x, y) = e z`. Then

`‖F‖_{L²(Z)} = ‖∑ₐ fₐ ⊗ gₐ‖_{L²(E) ⊗ L²(D)}`,

the norm on the right being that of Mathlib's tensor product of inner product spaces. -/
theorem norm_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_sum
    (e : Z ≃ₗᵢ[ℝ] WithLp 2 (E × D)) {α : Type*} (s : Finset α) (f : α → 𝓢(E, ℂ))
    (g : α → 𝓢(D, ℂ)) {F : 𝓢(Z, ℂ)} (hF : ∀ z, F z = ∑ a ∈ s, f a (e z).fst * g a (e z).snd) :
    ‖toBesselPotentialSpaceCLM 0 2 F‖ =
      ‖∑ a ∈ s, toBesselPotentialSpaceCLM 0 2 (f a) ⊗ₜ[ℂ] toBesselPotentialSpaceCLM 0 2 (g a)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Complex.ofReal_injective ?_)
  push_cast
  exact (inner_self_eq_norm_sq_to_K (toBesselPotentialSpaceCLM 0 2 F)).symm.trans
    ((inner_toBesselPotentialSpaceCLM_zero_of_forall_apply_eq_sum e s s hF hF).trans
      (TensorProduct.norm_sum_tmul_sq s _ _).symm)

end SchwartzMap
