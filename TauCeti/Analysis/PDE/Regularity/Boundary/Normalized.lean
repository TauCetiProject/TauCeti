/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.GeneralData
public import TauCeti.Analysis.PDE.Regularity.Boundary.ScalarDivergence

/-!
# The global Hölder estimates for the Dirichlet problem, normalized by `λ`

Let `a` be measurable and uniformly elliptic on an open set `Ω ⊆ ℝⁿ` with constants `λ ≤ Λ`, and
let `u ∈ H¹(Ω)` be a weak solution of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` in `Ω`, `u = G` on `∂Ω`.

De Giorgi's global Hölder estimates (Gilbarg–Trudinger, Theorem 8.29) make `u` Hölder continuous
up to the boundary when the complement of `Ω` has uniform positive density at its points, in
particular on a bounded Lipschitz domain. In the forms
`TauCeti.PDE.exists_holderWith_preciseRepresentative_indicator_of_measureReal_ball_diff`,
`TauCeti.PDE.exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_divergence`,
`TauCeti.PDE.exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_add_divergence`,
`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence` and
`Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_add_divergence`, the exponent `α₀` and the
constant `C` are produced after the ellipticity constants `λ` and `Λ` are fixed, so they may depend
on both of them separately.

Dividing `a`, `f` and `F` by `λ > 0` does not change the weak solutions, and turns the ellipticity
constants into `1` and `Λ / λ`. So the estimates hold with `α₀` and `C` depending on `λ` and `Λ`
only through a bound `ratio` for `Λ / λ`, uniformly over all `λ > 0`, with the data `f` and `F`
entering divided by `λ`. The boundary values `G` are not divided by `λ`: they are part of the
solution, not of the equation, and their terms scale like `u`. This file proves these normalized
forms. In the `TauCeti.PDE` namespace:

* `exists_holderWith_preciseRepresentative_indicator_of_measureReal_ball_diff_of_le_mul`: zero
  boundary values and a scalar datum, on an open set of finite measure with uniform exterior
  density;
* `exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_divergence_of_le_mul`: Lipschitz
  boundary values and a divergence datum, under the same condition;
* `exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_add_divergence_of_le_mul`: all three
  kinds of data at once, on an open subset of a ball of `ℝⁿ⁺¹` with uniform exterior density.

On a bounded Lipschitz domain:

* `Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence_of_le_mul`: all three kinds
  of data;
* `Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_add_divergence_of_le_mul`: the same in the
  norm of the Hölder space `C^{0,α}(Ω)`.

The interior De Giorgi estimate has the same normalized form; in the `TauCeti.PDE` namespace it is
`exists_holderOnWith_preciseRepresentative_of_memLp_add_divergence_of_isUniformlyEllipticAE`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.29.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- Dividing the coefficient field by `λ` turns the hypotheses on `a` with ellipticity constants
`λ ≤ Λ ≤ ratio · λ` into those on `λ⁻¹ a` with constants `1` and `ratio`, and divides the energy
form by `λ`. -/
private theorem normalized_coefficients {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam ratio : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega)) :
    UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (lam⁻¹ • a) 1 ratio ∧
      AEStronglyMeasurable (lam⁻¹ • a) (mu.restrict Omega) ∧
      ∀ u v : W1p mu Omega 2, energyFormH1 (lam⁻¹ • a) 0 0 u v = lam⁻¹ * energyFormH1 a 0 0 u v :=
  ⟨h.inv_smul_of_le_mul hratio, ha.const_smul lam⁻¹, fun u v => by
    simpa only [smul_zero] using energyFormH1_smul_coefficients a 0 0 lam⁻¹ u v⟩

/-- **The global Hölder estimate for the Dirichlet problem under an exterior density condition,
normalized by the ellipticity constant.** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the
ellipticity ratio and a proportion `θ > 0`. There is an exponent `α₀ > 0`, depending only on
`ratio`, `θ`, `n` and the normalization of the additive Haar measure `mu`, with the following
property. Let `r > 1` with `r > n/2`, and let `0 < α < α₀` with `α < 2 - n/r`. There is `C > 0`,
depending only on these quantities, such that the following holds. Let `Ω` be open with finite
measure, let `a` be measurable and uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`,
let `f ∈ Lʳ(Ω)`, and let `u ∈ H¹₀(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f`, that is
`a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`. Suppose that the complement of `Ω` fills the proportion
`θ` of every ball `B(z, s)` with `z ∉ Ω` and `0 < s ≤ R`. Then the precise representative of the
extension of `u` by zero is Hölder continuous on the whole space with exponent `α` and constant

`C R^(-α) (|Ω|^(2/n - 1/r) + R^(2 - n/r)) ‖f‖_{Lʳ(Ω)} / λ`.

Compare `TauCeti.PDE.exists_holderWith_preciseRepresentative_indicator_of_measureReal_ball_diff`,
whose `α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_holderWith_preciseRepresentative_indicator_of_measureReal_ball_diff_of_le_mul
    [Nonempty ι] (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → ∀ {α : ℝ≥0}, 0 < α →
    (α : ℝ) < α₀ → (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {u : W1p mu Omega 2} {R : ℝ},
      mu (Omega : Set (EuclideanSpace ℝ ι)) ≠ ∞ →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      0 < R →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ s, 0 < s → s ≤ R →
        θ * mu.real (ball z s) ≤ mu.real (ball z s \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      HolderWith (C * R ^ (-(α : ℝ)) *
          (mu.real (Omega : Set (EuclideanSpace ℝ ι)) ^
              (2 / (Fintype.card ι : ℝ) - (r : ℝ)⁻¹) + R ^ (2 - (Fintype.card ι : ℝ) / r)) *
            (eLpNorm f r (mu.restrict Omega)).toReal / lam).toNNReal α
        (preciseRepresentative mu
          ((Omega : Set (EuclideanSpace ℝ ι)).indicator (W1p.value u))) := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_holderWith_preciseRepresentative_indicator_of_measureReal_ball_diff (mu := mu)
      (lam := 1) (Lam := ratio) hθ
  refine ⟨α₀, hα₀, fun {r} hr hrn {α} hα hαα₀ hαr => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hα hαα₀ hαr
  refine ⟨C, hC, fun {lam Lam Omega a f u R} hfin h hratio ha hf hu0 hu hR hext => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  have key := H hfin h' ha' (hf.const_smul lam⁻¹) hu0 (fun v => by
    rw [heq, hu v]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]) hR hext
  -- The normalized datum `λ⁻¹ f` has norm `‖f‖ / λ`.
  have hn : (eLpNorm (lam⁻¹ • f) r (mu.restrict Omega)).toReal =
      (eLpNorm f r (mu.restrict Omega)).toReal / lam := by
    simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
      Real.norm_of_nonneg h.pos.le]
    ring
  rwa [hn, div_one, ← mul_div_assoc] at key

/-- **The global Hölder estimate for the Dirichlet problem with Lipschitz boundary values and a
divergence datum, under an exterior density condition, normalized by the ellipticity constant.**
Let `n ≥ 1` be the dimension, fix a bound `ratio` for the ellipticity ratio and a proportion
`θ > 0`. There is an exponent `α₀ > 0`, depending only on `ratio`, `θ`, `n` and the normalization
of the additive Haar measure `mu`, with the following property. Let `q > 2` with `q > n`, and let
`0 < α < α₀` with `α < 1 - n/q`. There is `C > 0`, depending only on these quantities, such that
the following holds. Let `Ω` be open with finite measure, let `a` be measurable and uniformly
elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, let `F ∈ L^q(Ω; ℝⁿ)`, and let `G` be bounded by
`K₀` and `K₁`-Lipschitz on `Ω`. Let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` with
boundary values `G`: `a(u, v) = -∫_Ω F · ∇v` for every `v ∈ H¹₀(Ω)`, and `u - g ∈ H¹₀(Ω)` for some
`g ∈ H¹(Ω)` whose value is `G` almost everywhere on `Ω`. Suppose that the complement of `Ω` fills
the proportion `θ` of every ball `B(z, s)` with `z ∉ Ω` and `0 < s ≤ R`. Then `u` agrees almost
everywhere on `Ω` with a function that is `α`-Hölder on `Ω` with constant

`C R^(-α) ((|Ω|^(1/n - 1/q) + R^(1 - n/q)) (‖F‖_{L^q(Ω)} / λ + ratio K₁ |Ω|^(1/q)) + R K₁ + K₀)`.

Compare `TauCeti.PDE.exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_divergence`, whose
`α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_divergence_of_le_mul
    [Nonempty ι] (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {q : ℝ≥0}, 2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α →
    (α : ℝ) < α₀ → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0} {R : ℝ},
      mu (Omega : Set (EuclideanSpace ℝ ι)) ≠ ∞ →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
      0 < R →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ s, 0 < s → s ≤ R →
        θ * mu.real (ball z s) ≤ mu.real (ball z s \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      ∃ v : EuclideanSpace ℝ ι → ℝ, W1p.value u =ᵐ[mu.restrict Omega] v ∧
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          ((mu.real (Omega : Set (EuclideanSpace ℝ ι)) ^
                ((Fintype.card ι : ℝ)⁻¹ - (q : ℝ)⁻¹) + R ^ (1 - (Fintype.card ι : ℝ) / q)) *
              ((eLpNorm F q (mu.restrict Omega)).toReal / lam +
                ratio * K₁ * mu.real (Omega : Set (EuclideanSpace ℝ ι)) ^ (q : ℝ)⁻¹) +
            R * K₁ + K₀)).toNNReal α v Omega := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_divergence (mu := mu) (lam := 1)
      (Lam := ratio) hθ
  refine ⟨α₀, hα₀, fun {q} hq hqn {α} hα hαα₀ hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hq hqn hα hαα₀ hαq
  refine ⟨C, hC, fun {lam Lam Omega a F u g G K₀ K₁ R} hfin h hratio ha hF hug hu hgG hG hG0 hR
    hext => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  obtain ⟨v, huv, key⟩ := H hfin h' ha' (hF.const_smul lam⁻¹) hug (fun v => by
    rw [heq, hu v]
    simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul, mul_neg])
    hgG hG hG0 hR hext
  refine ⟨v, huv, ?_⟩
  -- The normalized datum `λ⁻¹ F` has norm `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le, div_one] at key
  exact key.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring)))

/-- **The global Hölder estimate for the Dirichlet problem with a scalar datum, a divergence
datum and Lipschitz boundary values, under an exterior density condition, normalized by the
ellipticity constant.** Fix a bound `ratio` for the ellipticity ratio and a proportion `θ > 0`.
There is an exponent `α₀ > 0`, depending only on `ratio`, `θ` and `n`, with the following property.
Let `R > 0` and `ρ` be radii, let `r > 1` with `2 r > n + 1`, let `q > 2` with `q > n + 1`, and let
`0 < α < α₀` with `α < 2 - (n + 1)/r` and `α < 1 - (n + 1)/q`. There is `C > 0`, depending only on
these quantities, such that the following holds on `ℝⁿ⁺¹`. Let `Ω ⊆ B(z, ρ)` be open, and suppose
that the complement of `Ω` fills the proportion `θ` of every ball `B(y, s)` with `y ∉ Ω` and
`0 < s ≤ R`. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, let `f ∈ L² ∩ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ⁺¹)`, and let `G` be bounded by `K₀`
and `K₁`-Lipschitz on `Ω`. Let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with
boundary values `G`: `a(u, v) = ∫_Ω f v - ∫_Ω F · ∇v` for every `v ∈ H¹₀(Ω)`, and
`u - g ∈ H¹₀(Ω)` for some `g ∈ H¹(Ω)` whose value is `G` almost everywhere on `Ω`. Then `u` agrees
almost everywhere on `Ω` with a function that is `α`-Hölder on `Ω` with constant

`C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)`.

Compare `TauCeti.PDE.exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_add_divergence`, whose
`α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_add_divergence_of_le_mul {n : ℕ}
    (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {R ρ : ℝ}, 0 < R → ∀ {r q : ℝ≥0}, 1 < r → (n : ℝ) + 1 < 2 * r →
    2 < (q : ℝ) → (n : ℝ) + 1 < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - ((n : ℝ) + 1) / r → (α : ℝ) < 1 - ((n : ℝ) + 1) / q →
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {z : EuclideanSpace ℝ (Fin (n + 1))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u g : W1p volume Omega 2} {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K₀ K₁ : ℝ≥0},
        (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z ρ →
        (∀ y ∉ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∀ s, 0 < s → s ≤ R →
          θ * volume.real (ball y s) ≤
            volume.real (ball y s \ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
        Lam ≤ ratio * lam →
        AEStronglyMeasurable a (volume.restrict Omega) →
        MemLp f 2 (volume.restrict Omega) →
        MemLp f r (volume.restrict Omega) →
        MemLp F q (volume.restrict Omega) →
        u - g ∈ w1p0Submodule volume Omega 2 →
        (∀ v : W1p0 volume Omega 2, energyFormH1 a 0 0 u (v : W1p volume Omega 2) =
          (∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x) -
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫) →
        W1p.value g =ᵐ[volume.restrict Omega] G →
        LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |G x| ≤ K₀) →
        ∃ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, W1p.value u =ᵐ[volume.restrict Omega] v ∧
          HolderOnWith (C * ((eLpNorm f r (volume.restrict Omega)).toReal / lam +
            (eLpNorm F q (volume.restrict Omega)).toReal / lam + K₀ + K₁)).toNNReal α v
            Omega := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_add_divergence (n := n) (lam := 1)
      (Lam := ratio) hθ
  refine ⟨α₀, hα₀, fun {R ρ} hR {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H (ρ := ρ) hR hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam Omega z a f F u g G K₀ K₁} hball hext h hratio ha hf2 hf hF hug hu
    hgG hG hG0 => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  obtain ⟨v, huv, key⟩ := H hball hext h' ha' (hf2.const_smul lam⁻¹) (hf.const_smul lam⁻¹)
    (hF.const_smul lam⁻¹) hug (fun v => by
      rw [heq, hu v]
      simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
        mul_sub])
    hgG hG hG0
  refine ⟨v, huv, ?_⟩
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le, div_one] at key
  exact key.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring)))

end PDE

end TauCeti

namespace Set.IsLipschitzDomain

open TauCeti TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The global Hölder estimate for the Dirichlet problem on a bounded Lipschitz domain,
normalized by the ellipticity constant.** Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded Lipschitz domain,
and fix a bound `ratio` for the ellipticity ratio. There is an exponent `α₀ > 0`, a boundary De
Giorgi exponent depending only on `Ω`, `ratio` and the normalization of the additive Haar measure
`mu`, with the following property. Let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let
`α` be any exponent with `0 < α < min α₀ (2 - n/r) (1 - n/q)`. There is `C > 0`, depending only on
these quantities, such that the following holds. Let `a` be measurable and uniformly elliptic on
`Ω` with constants `λ ≤ Λ ≤ ratio · λ`, let `f ∈ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ)`, and let `G` be
bounded by `K₀` and `K₁`-Lipschitz on `Ω`. Let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with boundary values `G`: `a(u, v) = ∫_Ω f v - ∫_Ω F · ∇v` for every
`v ∈ H¹₀(Ω)`, and `u - g ∈ H¹₀(Ω)` for some `g ∈ H¹(Ω)` whose value is `G` almost everywhere on
`Ω`. Then `u` agrees almost everywhere on `Ω` with a function that is `α`-Hölder on `Ω` with
constant `C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)`.

So the exponent and the constant are uniform over all coefficient fields whose ellipticity ratio
is at most `ratio`, whatever their ellipticity constant `λ`. Compare
`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence`, whose `α₀` and `C` depend on
`λ` and `Λ` separately. -/
theorem exists_ae_eq_and_holderOnWith_add_divergence_of_le_mul [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
      ∃ v : EuclideanSpace ℝ ι → ℝ, W1p.value u =ᵐ[mu.restrict Omega] v ∧
        HolderOnWith (C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
          (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁)).toNNReal α v Omega := by
  obtain ⟨α₀, hα₀, H⟩ :=
    hΩ.exists_ae_eq_and_holderOnWith_add_divergence (mu := mu) hb (lam := 1) (Lam := ratio)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam a f F u g G K₀ K₁} h hratio ha hf hF hug hu hgG hG hG0 => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  obtain ⟨v, huv, key⟩ := H h' ha' (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hug (fun v => by
      rw [heq, hu v]
      simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
        mul_sub])
    hgG hG hG0
  refine ⟨v, huv, ?_⟩
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le, div_one] at key
  exact key.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring)))

/-- **The global `C^{0,α}` estimate for the Dirichlet problem on a bounded Lipschitz domain,
normalized by the ellipticity constant.** Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded Lipschitz domain,
and fix a bound `ratio` for the ellipticity ratio. There is an exponent `α₀ > 0`, depending only on
`Ω`, `ratio` and the normalization of the additive Haar measure `mu`, with the following property.
Let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let `α` be any exponent with
`0 < α < min α₀ (2 - n/r) (1 - n/q)`. There is `C > 0`, depending only on these quantities, such
that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, and let `f`, `F`, `u`, `g` and `G` be as in
`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence_of_le_mul`, so that
`u ∈ H¹(Ω)` is a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with `u - g ∈ H¹₀(Ω)`, and the value
`G` of `g` is bounded by `K₀` and `K₁`-Lipschitz on `Ω`. Then `u` agrees almost everywhere on `Ω`
with an element `v` of the Hölder space `C^{0,α}(Ω)` with

`‖v‖_{C^{0,α}(Ω)} ≤ C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)`.

Compare `Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_add_divergence`, whose `α₀` and `C`
depend on `λ` and `Λ` separately. -/
theorem exists_ae_eq_extend_and_norm_le_add_divergence_of_le_mul [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
      ∃ v : CkHolderSpaceOn 0 α Omega ℝ, W1p.value u =ᵐ[mu.restrict Omega] v.extend ∧
        ‖v‖ ≤ C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
          (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁) := by
  obtain ⟨α₀, hα₀, H⟩ :=
    hΩ.exists_ae_eq_extend_and_norm_le_add_divergence (mu := mu) hb (lam := 1) (Lam := ratio)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam a f F u g G K₀ K₁} h hratio ha hf hF hug hu hgG hG hG0 => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  obtain ⟨v, huv, key⟩ := H h' ha' (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hug (fun v => by
      rw [heq, hu v]
      simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
        mul_sub])
    hgG hG hG0
  refine ⟨v, huv, ?_⟩
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le, div_one] at key
  exact key.trans_eq (by ring)

end Set.IsLipschitzDomain
