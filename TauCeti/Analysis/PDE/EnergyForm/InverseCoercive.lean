/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Ellipticity.AlmostEverywhere
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Prod

/-!
# Normalizing inverse-coercive coefficients in the `H¹` energy form

Let `a` be a measurable coefficient field which is uniformly elliptic on `Ω` in the
almost-everywhere inverse-coercive sense (`TauCeti.PDE.IsUniformlyEllipticAE`) with constants
`λ, Λ`. Dividing `a`, together with a drift `b` and a mass coefficient `c`, by `λ` multiplies the
energy form `a(u, v)` on `H¹(Ω)` by `λ⁻¹` and normalizes the ellipticity constants to
`(1, Λ / λ)`; changing the principal part on a null set gives a field satisfying the pointwise
operator-bound predicate `TauCeti.PDE.UniformlyEllipticOn` everywhere on `Ω`, without changing the
energy form. This lets estimates proved for the operator-bound
predicate be applied to inverse-coercive coefficients, with constants depending only on `Λ / λ`.

* `TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq`: the normalized
  field, with constants `1` and any bound `ratio` for `Λ / λ`, and the identity
  `a'(u, v) = λ⁻¹ a(u, v)`, where the lower-order coefficients `b, c` of `a` become `λ⁻¹ b, λ⁻¹ c`
  in `a'`.
* `TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq_zero`: a weak
  solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` is a weak solution of the equation with
  coefficients `(a', λ⁻¹ b, λ⁻¹ c)` for a measurable field `a'` satisfying the operator bound with
  constants `1` and any bound `ratio` for `Λ / λ`.
* `TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_nonpos` and
  `TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_nonneg`: the same for
  weak subsolutions and supersolutions.
* `TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq_divergence`: a
  weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = ∂ᵢFⁱ` solves the normalized equation with datum
  `λ⁻¹ F`.
* `TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence`:
  the same for the right-hand side `f + ∂ᵢFⁱ`, with both data divided by `λ`, and, in the same
  namespace, `exists_uniformlyEllipticOn_setIntegral_sub_setIntegral_le_energyFormH1` for weak
  supersolutions with that right-hand side.

Without normalizing, almost-everywhere bounds on all three coefficients become pointwise bounds:

* `TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_and_bounds_and_energyFormH1_eq`:
  if `‖b‖ ≤ β`, `|c| ≤ γ` and `δ ≤ c` almost everywhere on `Ω`, there are coefficients
  `(a', b', c')` with the same energy form on `H¹(Ω)` satisfying the ellipticity and all these
  bounds at every point of `Ω`, with the same constants.
* `TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_and_bounds_and_ae_ae_eq`: the same
  for coefficients depending on a parameter `t`, such as time, and jointly measurable in `(t, x)`.
  The new coefficients are jointly measurable too, which applying the previous statement at each `t`
  would not give, and agree with the old ones almost everywhere for almost every `t`.

The normalization transfers the drift-free diagonal lower bounds to inverse-coercive `a`, for a
drift vanishing almost everywhere and almost everywhere bounds on the mass coefficient:

* `TauCeti.PDE.IsUniformlyEllipticAE.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift`:
  `λ/(P² + 1) ‖u‖²_{H¹} ≤ a(u, u)` when `c ≥ 0`, under a Poincaré inequality `‖u‖ ≤ P ‖∇u‖`;
* `TauCeti.PDE.IsUniformlyEllipticAE.min_mul_norm_sq_le_energyFormH1_self_of_zero_drift`:
  `min λ δ ‖u‖²_{H¹} ≤ a(u, u)` when `c ≥ δ`.

With lower-order terms bounded almost everywhere, `‖b‖ ≤ β` and `|c| ≤ γ` with no sign condition,
the energy form is bounded and satisfies Gårding's inequality with the constants of Evans,
§6.2.2, Theorem 2, without normalizing `a`:

* `TauCeti.PDE.IsUniformlyEllipticAE.memLp_energyIntegrand`: the energy density is essentially
  bounded by `Λ + β + γ`;
* `TauCeti.PDE.IsUniformlyEllipticAE.memLp_energyIntegrand_of_drift_ae_eq_zero`: the energy
  density is essentially bounded when the drift vanishes almost everywhere and `c` is essentially
  bounded;
* `TauCeti.PDE.IsUniformlyEllipticAE.norm_energyFormH1_le`:
  `|a(u, v)| ≤ (Λ + β + γ) ‖u‖_{H¹} ‖v‖_{H¹}`, with the inverse-coercive `Λ`;
* `TauCeti.PDE.IsUniformlyEllipticAE.garding_energyFormH1_self_norm_of_norm_le`:
  `(λ/2)‖u‖²_{H¹} - (λ/2 + γ + β²/(2λ))‖u‖²_{L²} ≤ a(u, u)`, and
  `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le`, the same bound for
  pointwise operator-bound ellipticity, derived from it.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}

namespace IsUniformlyEllipticAE

/-- **Normalizing an inverse-coercive coefficient field.** For a measurable field `a` which is
inverse-coercive on `Ω` with constants `λ, Λ`, and any `ratio` with `Λ ≤ ratio · λ` (for instance
`ratio = Λ / λ`), there is a measurable field `a'` satisfying the pointwise operator-bound
predicate on `Ω` with constants `1` and `ratio` such that, for every drift `b` and mass
coefficient `c`, the energy form of `a'` with the lower-order coefficients `λ⁻¹ b` and `λ⁻¹ c` is
`λ⁻¹` times that of `a` with `b` and `c` on `H¹(Ω)`. So the operators with coefficients `(a, b, c)`
and `(a', λ⁻¹ b, λ⁻¹ c)` have the same weak solutions, subsolutions and supersolutions. (The
construction takes `a'` equal to `λ⁻¹ a` almost everywhere on `Ω`.) -/
theorem exists_uniformlyEllipticOn_energyFormH1_eq
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega)) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
        (u v : W1p mu Omega 2),
        energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u v = lam⁻¹ * energyFormH1 a b c u v := by
  obtain ⟨a', haa', h'⟩ := (h.const_smul (inv_pos.2 h.pos)).exists_ae_eq_uniformlyEllipticOn
  rw [inv_mul_cancel₀ h.pos.ne', inv_mul_eq_div] at h'
  refine ⟨a', (h'.mono_set (subset_univ _)).mono_constants one_pos le_rfl
    ((div_le_iff₀ h.pos).2 hratio), (ha.const_smul lam⁻¹).congr haa', fun b c u v => ?_⟩
  rw [← energyFormH1_smul_coefficients]
  exact energyFormH1_congr_ae haa'.symm .rfl .rfl u v

/-- **Weak solutions for a normalized coefficient field.** Let `a` be measurable and
inverse-coercive on `Ω` with constants `λ, Λ`, `Λ ≤ ratio · λ`. A weak solution `u ∈ H¹(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`, that is `a(u, v) = 0` for every `v ∈ H¹₀(Ω)`, is also a weak
solution of the equation with drift `λ⁻¹ b` and mass coefficient `λ⁻¹ c` for a measurable field
`a'` satisfying the pointwise operator-bound predicate on `Ω` with constants `1` and `ratio`. -/
theorem exists_uniformlyEllipticOn_energyFormH1_eq_zero
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) = 0 := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  exact ⟨a', h', ha', fun v => by rw [heq, hu v, mul_zero]⟩

/-- **Weak subsolutions for a normalized coefficient field.** Let `a` be measurable and
inverse-coercive on `Ω` with constants `λ, Λ`, `Λ ≤ ratio · λ`. A weak subsolution `u ∈ H¹(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≤ 0`, that is `a(u, v) ≤ 0` for every nonnegative `v ∈ H¹₀(Ω)`, is
also a weak subsolution of the equation with drift `λ⁻¹ b` and mass coefficient `λ⁻¹ c` for a
measurable field `a'` satisfying the pointwise operator-bound predicate on `Ω` with constants `1`
and `ratio`. -/
theorem exists_uniformlyEllipticOn_energyFormH1_nonpos
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) ≤ 0 := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  exact ⟨a', h', ha', fun v hv => by
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 h.pos.le) (hu v hv)⟩

/-- **Weak supersolutions for a normalized coefficient field.** Let `a` be measurable and
inverse-coercive on `Ω` with constants `λ, Λ`, `Λ ≤ ratio · λ`. A weak supersolution
`u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ 0`, that is `a(u, v) ≥ 0` for every nonnegative
`v ∈ H¹₀(Ω)`, is also a weak supersolution of the equation with drift `λ⁻¹ b` and mass coefficient
`λ⁻¹ c` for a measurable field `a'` satisfying the pointwise operator-bound predicate on `Ω` with
constants `1` and `ratio`. -/
theorem exists_uniformlyEllipticOn_energyFormH1_nonneg
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2)) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  exact ⟨a', h', ha', fun v hv => by
    rw [heq]
    exact mul_nonneg (inv_nonneg.2 h.pos.le) (hu v hv)⟩

/-- **Divergence-form equations for a normalized coefficient field.** Let `a` be measurable and
inverse-coercive on `Ω` with constants `λ, Λ`, `Λ ≤ ratio · λ`. A weak solution `u ∈ H¹(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = ∂ᵢFⁱ`, that is `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`, is
a weak solution of `-∂ᵢ(a'ⁱʲ ∂ⱼu) + λ⁻¹ bⁱ ∂ᵢu + λ⁻¹ c u = ∂ᵢ(λ⁻¹ F)ⁱ` for a measurable field `a'`
satisfying the pointwise operator-bound predicate on `Ω` with constants `1` and `ratio`. -/
theorem exists_uniformlyEllipticOn_energyFormH1_eq_divergence
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪lam⁻¹ • F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  refine ⟨a', h', ha', fun v => ?_⟩
  simp only [heq, hu v, inner_smul_left, RCLike.conj_to_real, integral_const_mul, mul_neg]

/-- **Weak solutions with a right-hand side for a normalized coefficient field.** Let `a` be
measurable and inverse-coercive on `Ω` with constants `λ, Λ`, `Λ ≤ ratio · λ`. A weak solution
`u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`, that is
`a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`, is a weak solution of
`-∂ᵢ(a'ⁱʲ ∂ⱼu) + λ⁻¹ bⁱ ∂ᵢu + λ⁻¹ c u = λ⁻¹ f + ∂ᵢ(λ⁻¹ Fⁱ)` for a measurable field `a'` satisfying
the pointwise operator-bound predicate on `Ω` with constants `1` and `ratio`. -/
theorem exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
        ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) =
        ∫ x in Omega, (lam⁻¹ • f) x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪(lam⁻¹ • F) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  refine ⟨a', h', ha', fun v => ?_⟩
  simp only [heq, hu v, Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc,
    integral_const_mul, mul_sub]

/-- **Weak supersolutions with a right-hand side for a normalized coefficient field.** Let `a` be
measurable and inverse-coercive on `Ω` with constants `λ, Λ`, `Λ ≤ ratio · λ`. A weak supersolution
`u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ f + ∂ᵢFⁱ`, that is
`∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every nonnegative `v ∈ H¹₀(Ω)`, is a weak supersolution of
`-∂ᵢ(a'ⁱʲ ∂ⱼu) + λ⁻¹ bⁱ ∂ᵢu + λ⁻¹ c u ≥ λ⁻¹ f + ∂ᵢ(λ⁻¹ Fⁱ)` for a measurable field `a'` satisfying
the pointwise operator-bound predicate on `Ω` with constants `1` and `ratio`. -/
theorem exists_uniformlyEllipticOn_setIntegral_sub_setIntegral_le_energyFormH1
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu ≤
            energyFormH1 a b c u (v : W1p mu Omega 2)) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          ∫ x in Omega, (lam⁻¹ • f) x * W1p.value (v : W1p mu Omega 2) x ∂mu -
            ∫ x in Omega, ⟪(lam⁻¹ • F) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu ≤
              energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  refine ⟨a', h', ha', fun v hv => ?_⟩
  simp only [heq, Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
    ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hu v hv) (inv_nonneg.2 h.pos.le)

/-! ### Pointwise bounds on all coefficients -/

/-- **From almost-everywhere to pointwise bounds on the coefficients.** Let `a`, `b`, `c` be
measurable on `Ω`, with `a` inverse-coercive with constants `λ, Λ`, and `‖b‖ ≤ β`, `|c| ≤ γ` and
`δ ≤ c` almost everywhere on `Ω`. Then there are measurable coefficients `a'`, `b'`, `c'` with the
same energy form on `H¹(Ω)` which satisfy these bounds at every point of `Ω`, with the same
constants; for `a'` this is the pointwise operator-bound predicate. With `δ = 0` the sign condition
`0 ≤ c` is kept, and `δ = -γ` imposes no condition beyond `|c| ≤ γ`. -/
theorem exists_uniformlyEllipticOn_and_bounds_and_energyFormH1_eq {beta gamma delta : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hc_lower : ∀ᵐ x ∂mu.restrict Omega, delta ≤ c x) :
    ∃ (a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (c' : EuclideanSpace ℝ ι → ℝ),
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' lam Lam ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      AEStronglyMeasurable b' (mu.restrict Omega) ∧
      AEStronglyMeasurable c' (mu.restrict Omega) ∧
      (∀ x ∈ Omega, ‖b' x‖ ≤ beta) ∧ (∀ x ∈ Omega, ‖c' x‖ ≤ gamma) ∧
      (∀ x ∈ Omega, delta ≤ c' x) ∧
      ∀ u v : W1p mu Omega 2, energyFormH1 a' b' c' u v = energyFormH1 a b c u v := by
  obtain ⟨a', haa', h'⟩ := h.exists_ae_eq_uniformlyEllipticOn
  have hell := h'.mono_set (subset_univ (Omega : Set (EuclideanSpace ℝ ι)))
  obtain hempty | hne := (Omega : Set (EuclideanSpace ℝ ι)).eq_empty_or_nonempty
  · have hnot : ∀ x, x ∉ Omega := fun x hx ↦ (hempty.subset hx).elim
    exact ⟨a', b, c, hell, ha.congr haa', hb, hc, fun x hx ↦ (hnot x hx).elim,
      fun x hx ↦ (hnot x hx).elim, fun x hx ↦ (hnot x hx).elim,
      energyFormH1_congr_ae haa'.symm .rfl .rfl⟩
  -- On a nonempty `Ω` the bounds hold somewhere, so the sets of admissible values are nonempty.
  have : (ae (mu.restrict Omega)).NeBot :=
    ae_restrict_neBot.2 (Omega.isOpen.measure_pos mu hne).ne'
  have hb_mem : ∀ᵐ x ∂mu.restrict Omega, b x ∈ Metric.closedBall 0 beta :=
    hb_bound.mono fun _ hx ↦ mem_closedBall_zero_iff.2 hx
  have hc_mem : ∀ᵐ x ∂mu.restrict Omega, c x ∈ Ici delta ∩ Metric.closedBall 0 gamma := by
    filter_upwards [hc_lower, hc_bound] with x h₁ h₂
    exact ⟨h₁, mem_closedBall_zero_iff.2 h₂⟩
  obtain ⟨b', hb', hb'_mem, hbb'⟩ := hb.exists_stronglyMeasurable_range_subset
    Metric.isClosed_closedBall.measurableSet (hb_mem.exists.imp' b fun _ hx ↦ hx) hb_mem
  obtain ⟨c', hc', hc'_mem, hcc'⟩ := hc.exists_stronglyMeasurable_range_subset
    (measurableSet_Ici.inter Metric.isClosed_closedBall.measurableSet)
    (hc_mem.exists.imp' c fun _ hx ↦ hx) hc_mem
  exact ⟨a', b', c', hell, ha.congr haa', hb'.aestronglyMeasurable, hc'.aestronglyMeasurable,
    fun x _ ↦ mem_closedBall_zero_iff.1 (hb'_mem x),
    fun x _ ↦ mem_closedBall_zero_iff.1 (hc'_mem x).2, fun x _ ↦ (hc'_mem x).1,
    energyFormH1_congr_ae haa'.symm hbb'.symm hcc'.symm⟩

/-- **From almost-everywhere to pointwise bounds on time-dependent coefficients.** Let
`a(t, ·)`, `b(t, ·)`, `c(t, ·)` be jointly measurable on `T × Ω`, and for almost every `t` let
`a(t, ·)` be inverse-coercive on `Ω` with constants `λ, Λ`, and `‖b(t, ·)‖ ≤ β` and
`|c(t, ·)| ≤ γ` almost everywhere on `Ω`. Then there are jointly measurable coefficients
`a'`, `b'`, `c'` which satisfy these bounds at every point of `Ω` for almost every `t`, with the
same constants, and agree with `a`, `b`, `c` almost everywhere on `Ω` for almost every `t`; for
`a'` the bound is the pointwise operator-bound predicate. -/
theorem exists_uniformlyEllipticOn_and_bounds_and_ae_ae_eq {T : Type*} [MeasurableSpace T]
    {ν : Measure T} {a : T → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : T → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : T → EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
    (ha : AEStronglyMeasurable (Function.uncurry a) (ν.prod (mu.restrict Omega)))
    (hb : AEStronglyMeasurable (Function.uncurry b) (ν.prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c) (ν.prod (mu.restrict Omega)))
    (hell : ∀ᵐ t ∂ν, IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hb_bound : ∀ᵐ t ∂ν, ∀ᵐ x ∂mu.restrict Omega, ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂ν, ∀ᵐ x ∂mu.restrict Omega, ‖c t x‖ ≤ gamma) :
    ∃ (a' : T → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
      (b' : T → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c' : T → EuclideanSpace ℝ ι → ℝ),
      AEStronglyMeasurable (Function.uncurry a') (ν.prod (mu.restrict Omega)) ∧
      AEStronglyMeasurable (Function.uncurry b') (ν.prod (mu.restrict Omega)) ∧
      AEStronglyMeasurable (Function.uncurry c') (ν.prod (mu.restrict Omega)) ∧
      (∀ᵐ t ∂ν, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a' t) lam Lam) ∧
      (∀ᵐ t ∂ν, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b' t x‖ ≤ beta) ∧
      (∀ᵐ t ∂ν, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c' t x‖ ≤ gamma) ∧
      ∀ᵐ t ∂ν, a t =ᵐ[mu.restrict Omega] a' t ∧ b t =ᵐ[mu.restrict Omega] b' t ∧
        c t =ᵐ[mu.restrict Omega] c' t := by
  obtain rfl | hν := eq_or_ne ν 0
  · exact ⟨a, b, c, ha, hb, hc, by simp⟩
  have : (ae ν).NeBot := ae_neBot.2 hν
  obtain ⟨t₀, h₀⟩ := hell.exists
  obtain ⟨a', ha', hell', haa'⟩ := exists_forall_uniformlyEllipticOn_univ_and_ae_ae_eq h₀.pos h₀.le
    ha (hell.mono fun t ht ↦ ht.ae_uniformlyEllipticOn_singleton)
  obtain ⟨b', hb', hb'_bound, hbb'⟩ := hb.exists_uncurry_forall_mem_norm_le hb_bound
  obtain ⟨c', hc', hc'_bound, hcc'⟩ := hc.exists_uncurry_forall_mem_norm_le hc_bound
  refine ⟨a', b', c', ha', hb', hc', ae_of_all _ fun t ↦ (hell' t).mono_set (subset_univ _),
    hb'_bound, hc'_bound, ?_⟩
  filter_upwards [haa', hbb', hcc'] with t h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

/-! ### Diagonal lower bounds without drift -/

/-- The drift-free energy dominates the Dirichlet energy: `λ ‖∇u‖²_{L²} ≤ a(u, u)` for every
`u ∈ H¹(Ω)`, under the hypotheses of the two bounds below. -/
private theorem mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x) (u : W1p mu Omega 2) :
    lam * ‖W1p.gradient u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  -- Normalize `a` to a pointwise uniformly elliptic field `a'` with constant `1` and
  -- `a'(u, v) = λ⁻¹ a(u, v)`.
  obtain ⟨a', ha', ha'm, ha'eq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq
    (ratio := Lam / lam) (by rw [div_mul_cancel₀ _ h.pos.ne']) ha
  have hgrad := ha'.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0)
    (gamma := 0) ha'm aestronglyMeasurable_const (fun _ _ => rfl) (fun _ _ => by simp)
    (fun _ _ => le_rfl) u
  have h0 := ha'eq 0 0 u u
  rw [smul_zero, smul_zero] at h0
  rw [h0, one_mul, ← energyFormH1_congr_ae .rfl hb .rfl u u] at hgrad
  calc lam * ‖W1p.gradient u‖ ^ 2 ≤ lam * (lam⁻¹ * energyFormH1 a b 0 u u) :=
        mul_le_mul_of_nonneg_left hgrad h.pos.le
    _ = energyFormH1 a b 0 u u := mul_inv_cancel_left₀ h.pos.ne' _
    _ ≤ energyFormH1 a b c u u :=
        energyFormH1_le_energyFormH1_of_mass_nonneg_ae hcoeff hc hc_nonneg u

/-- **An `H¹`-norm lower bound from a Poincaré inequality, for an inverse-coercive principal
coefficient.** For a measurable inverse-coercive principal coefficient `a` with lower constant
`λ`, a drift vanishing almost everywhere on `Ω` and an essentially bounded mass coefficient
`c ≥ 0` almost everywhere on `Ω`, if `‖u‖_{L²} ≤ P ‖∇u‖_{L²}`, then

`λ/(P² + 1) · ‖u‖²_{H¹} ≤ a(u, u)`. -/
theorem div_mul_norm_sq_le_energyFormH1_self_of_zero_drift {P : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x) {u : W1p mu Omega 2}
    (hu : ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    lam / (P ^ 2 + 1) * ‖u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have key := h.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift ha hcoeff hc hb
    hc_nonneg u
  simpa using W1p.mul_norm_sq_le_of_gradient_sub_value_bound (P := P) (by simpa using h.pos.le)
    (A := lam) (B := 0) (by simpa using key) hu

/-- **An `H¹`-norm lower bound from a mass floor, for an inverse-coercive principal
coefficient.** For a measurable inverse-coercive principal coefficient `a` with lower constant
`λ`, a drift vanishing almost everywhere on `Ω` and an essentially bounded mass coefficient with
`δ ≤ c` almost everywhere on `Ω`,

`min λ δ · ‖u‖²_{H¹} ≤ a(u, u)`

for every `u ∈ H¹(Ω)`: the ellipticity floor controls the gradient and the mass floor controls
the value. For `δ > 0` this is coercivity on all of `H¹(Ω)`, with no Poincaré inequality and no
boundary condition. -/
theorem min_mul_norm_sq_le_energyFormH1_self_of_zero_drift {delta : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb : b =ᵐ[mu.restrict Omega] 0)
    (hc_lower : ∀ᵐ x ∂mu.restrict Omega, delta ≤ c x) (u : W1p mu Omega 2) :
    min lam delta * ‖u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  -- Split off the mass floor: `a(u, u) = a_{c - δ}(u, u) + δ ‖u‖²_{L²}`, where the shifted mass
  -- `c - δ` is nonnegative almost everywhere, so the shifted form dominates `λ ‖∇u‖²`.
  have hgrad := h.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift ha
    (memLp_energyIntegrand_mass_sub_const hcoeff delta) (hc.sub (memLp_top_const delta)) hb
    (hc_lower.mono fun x hx => sub_nonneg.2 hx) u
  rw [energyFormH1_mass_sub_const hcoeff delta, real_inner_self_eq_norm_sq] at hgrad
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  nlinarith [min_le_left lam delta, min_le_right lam delta, sq_nonneg ‖W1p.value u‖,
    sq_nonneg ‖W1p.gradient u‖]

/-! ### Boundedness and Gårding's inequality with lower-order terms -/

variable {beta gamma : ℝ}

omit [mu.IsAddHaarMeasure] in
/-- **Inverse-coercive coefficients have an essentially bounded energy density.** For a
measurable inverse-coercive principal coefficient `a` with upper constant `Λ` and measurable
lower-order coefficients with `‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere on `Ω`, the pointwise
energy forms are bounded by `Λ + β + γ` almost everywhere on `Ω`. -/
theorem memLp_energyIntegrand
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) :
    MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_ae_bounds (h.pos.le.trans h.le) ha hb hc h.ae_upper_bound hb_bound
    hc_bound

omit [mu.IsAddHaarMeasure] in
/-- **Drift-free inverse-coercive coefficients have an essentially bounded energy density.** For a
measurable inverse-coercive principal coefficient `a`, a drift vanishing almost everywhere on `Ω`
and an essentially bounded mass coefficient `c`, the pointwise energy forms are essentially bounded
on `Ω`. -/
theorem memLp_energyIntegrand_of_drift_ae_eq_zero
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    (hb : b =ᵐ[mu.restrict Omega] 0) :
    MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
  h.memLp_energyIntegrand ha (aestronglyMeasurable_const.congr hb.symm) hc.aestronglyMeasurable
    (beta := 0) (hb.mono fun x hx => by simp [hx]) (ae_le_lpNorm_exponent_top hc)

/-- **Boundedness of the energy form for inverse-coercive coefficients.** For an inverse-coercive
principal coefficient with upper constant `Λ` and lower-order coefficients with `‖b‖ ≤ β` and
`|c| ≤ γ` almost everywhere on `Ω`,

`|a(u, v)| ≤ (Λ + β + γ) ‖u‖_{H¹} ‖v‖_{H¹}`

for all `u, v ∈ H¹(Ω)`. The constant is the inverse-coercive `Λ` itself, through the mixed bound
`|η ⬝ a(x) ξ| ≤ Λ ‖η‖ ‖ξ‖` (`TauCeti.PDE.IsUniformlyEllipticAE.ae_upper_bound`). -/
theorem norm_energyFormH1_le
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) (u v : W1p mu Omega 2) :
    ‖energyFormH1 a b c u v‖ ≤ (Lam + beta + gamma) * (‖u‖ * ‖v‖) :=
  norm_energyFormH1_le_of_bounds (h.pos.le.trans h.le) h.ae_upper_bound hb_bound hc_bound u v

/-- **Gårding's inequality for inverse-coercive coefficients.** For a measurable inverse-coercive
principal coefficient `a` with lower constant `λ`, not necessarily symmetric, and measurable
lower-order coefficients with `‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere on `Ω`, of either sign,

`(λ/2)‖u‖²_{H¹} - (λ/2 + γ + β²/(2λ))‖u‖²_{L²} ≤ a(u, u)`

for every `u ∈ H¹(Ω)`, in particular on `H¹₀(Ω)`. The lower constant enters through
`λ‖ξ‖² ≤ ξ ⬝ a(x) ξ` alone; the upper constant only makes the energy density bounded. -/
theorem garding_energyFormH1_self_norm_of_norm_le
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) (u : W1p mu Omega 2) :
    lam / 2 * ‖u‖ ^ 2 - (lam / 2 + gamma + beta ^ 2 / (2 * lam)) * ‖W1p.value u‖ ^ 2
      ≤ energyFormH1 a b c u u := by
  have key := garding_energyFormH1_self_of_mass_lower_bound_with_parameter (delta := -gamma)
    (h.memLp_energyIntegrand ha hb hc hb_bound hc_bound) (h.ae_bounds.mono fun _ hx => hx.1)
    hb_bound (hc_bound.mono fun _ hx => neg_le_of_abs_le ((Real.norm_eq_abs _).symm.trans_le hx))
    (half_pos h.pos) u
  have hconst : beta ^ 2 / (4 * (lam / 2)) = beta ^ 2 / (2 * lam) := by ring
  rw [hconst] at key
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  linarith

end IsUniformlyEllipticAE

/-- **Gårding's inequality in `H¹`-norm form, without a sign condition on `c`.** For a uniformly
elliptic principal coefficient with lower constant `λ` and a mass coefficient bounded by `γ`, of
either sign,

`(λ/2)‖u‖²_{H¹} - (λ/2 + γ + β²/2λ)‖u‖²_{L²} ≤ a(u,u)`.

This is the inverse-coercive version
`TauCeti.PDE.IsUniformlyEllipticAE.garding_energyFormH1_self_norm_of_norm_le`, whose constants do
not involve the upper ellipticity constant. -/
theorem UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) (u : W1p mu Omega 2) :
    lam / 2 * ‖u‖ ^ 2 - (lam / 2 + gamma + beta ^ 2 / (2 * lam)) * ‖W1p.value u‖ ^ 2
      ≤ energyFormH1 a b c u u := by
  have hΩ := Omega.isOpen.measurableSet
  have hAE := h.isUniformlyEllipticAE (mu := mu) hΩ.nullMeasurableSet
  exact hAE.garding_energyFormH1_self_norm_of_norm_le ha hb hc
    ((ae_restrict_mem hΩ).mono hb_bound) ((ae_restrict_mem hΩ).mono hc_bound) u

end TauCeti.PDE
