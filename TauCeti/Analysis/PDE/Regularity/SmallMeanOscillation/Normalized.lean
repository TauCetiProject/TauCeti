/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic

/-!
# The `W^{1,p}` estimates for coefficients of small mean oscillation, normalized by `λ`

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, bounded by `Λ`, of small mean oscillation:
on every ball `B` (of any radius, or of radius at most `r₀`) some constant matrix `A`, uniformly
elliptic with constants `λ ≤ Λ`, has mean deviation `⨍_B ‖a - A‖` from `a` below a threshold. For
`2 < p < ∞`, weak solutions of `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` satisfy `W^{1,p}` estimates whose constant
and threshold depend on `n`, `p`, `λ` and `Λ`
(`TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le` and its
companions in `TauCeti.Analysis.PDE.Regularity.SmallMeanOscillation` and
`TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic`).

Dividing `a` and `G` by `λ > 0` does not change the weak solutions. It turns the ellipticity
constants of the frozen matrices into `1` and `Λ / λ`, the bound `Λ` of `a` into `Λ / λ`, and a
mean deviation `δ λ` into `δ`. So each estimate holds with a constant `C` and a threshold `δ`
depending on `λ` and `Λ` only through a bound `ratio` for `Λ / λ`, once the mean deviation is
measured relative to `λ`, as `⨍_B ‖a - A‖ ≤ δ λ`, and the datum `G` enters as `‖G‖_{Lᵖ} / λ`. The
terms in `u` are not divided by `λ`, since they scale like the left side. The theorems of this file
are these normalized forms, all in the namespace `TauCeti.PDE`:

* `exists_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_setAverage_le_of_le_mul` and
  `exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le_of_le_mul`:
  `‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ} / λ` on `ℝ^{n+1}` for small mean oscillation at every scale, for
  solutions in `D^{1,2}(ℝ^{n+1})` and in `H¹(ℝ^{n+1})`;
* `exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_le_mul`: the same
  estimate for small mean oscillation below a radius `r₀`, when `∇u` vanishes outside a ball of
  radius `r₀ / 4`;
* `exists_eLpNorm_gradient_ball_le_of_setAverage_le_of_le_mul`,
  `exists_eLpNorm_gradient_ball_le_eLpNorm_two_of_setAverage_le_of_le_mul` and
  `exists_eLpNorm_gradient_ball_le_eLpNorm_value_of_setAverage_le_of_le_mul`: the
  interior estimates on a ball `B(x₀, R)` with `4R ≤ r₀`, with `‖G‖_{Lᵖ(B)} / λ` in place of
  `‖G‖_{Lᵖ(B)}`;
* `exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le_of_le_mul`: the
  whole-space estimate `‖∇u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} / λ + r₀⁻¹ ‖u‖_{Lᵖ})` for small mean oscillation
  below `r₀`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475.
* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) **10** (1996), 409–420.
-/

public section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- Dividing a coefficient matrix by `λ > 0` divides the operator norm of its bilinear form by `λ`.
-/
private theorem norm_matrixBilinearForm_inv_smul {lam : ℝ} (hlam : 0 < lam)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ‖matrixBilinearForm (lam⁻¹ • A)‖ = lam⁻¹ * ‖matrixBilinearForm A‖ := by
  -- Instance search does not find `NormSMulClass` on the space of bilinear forms, so it is passed
  -- explicitly.
  have h := @norm_smul _ _ _ _ _ NormedSpace.toNormSMulClass lam⁻¹ (matrixBilinearForm A)
  rwa [Real.norm_of_nonneg (inv_nonneg.2 hlam.le), ← matrixBilinearForm_smul] at h

/-- Dividing a coefficient matrix bounded by `Λ ≤ ratio · λ` by `λ > 0` gives one bounded by
`ratio`. -/
private theorem norm_matrixBilinearForm_inv_smul_le {lam Lam ratio : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hlam : 0 < lam)
    (hratio : Lam ≤ ratio * lam) (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ‖matrixBilinearForm ((lam⁻¹ • a) x)‖ ≤ ratio := by
  rw [Pi.smul_apply, norm_matrixBilinearForm_inv_smul hlam, inv_mul_le_iff₀ hlam, mul_comm]
  exact (hbd x).trans hratio

/-- Small mean oscillation with frozen matrices of ellipticity constants `λ ≤ Λ ≤ ratio · λ` and
mean deviation at most `δ λ`, on the balls whose radius satisfies `P`, gives small mean oscillation
of `λ⁻¹ a` with frozen matrices `λ⁻¹ A` of ellipticity constants `1, ratio` and mean deviation at
most `δ`, on the same balls. -/
private theorem forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le {P : ℝ → Prop}
    {lam Lam ratio δ : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hratio : Lam ≤ ratio * lam)
    (hosc : ∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → P r →
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
          ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ)
    (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) (hr : 0 < r) (hP : P r) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn (ball c r) (fun _ => A) 1 ratio ∧
        ⨍ x in ball c r, ‖matrixBilinearForm ((lam⁻¹ • a) x) - matrixBilinearForm A‖ ≤ δ := by
  obtain ⟨A, hA, havg⟩ := hosc c r hr hP
  have hlam := hA.pos
  refine ⟨lam⁻¹ • A, hA.inv_smul_of_le_mul hratio, ?_⟩
  have hnorm (x : EuclideanSpace ℝ (Fin (n + 1))) :
      ‖matrixBilinearForm ((lam⁻¹ • a) x) - matrixBilinearForm (lam⁻¹ • A)‖ =
        lam⁻¹ * ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ := by
    rw [Pi.smul_apply, ← matrixBilinearForm_sub, ← smul_sub, norm_matrixBilinearForm_inv_smul hlam,
      matrixBilinearForm_sub]
  simp only [hnorm]
  rw [average_const_mul, inv_mul_le_iff₀ hlam]
  exact havg

/-- Multiplying the coefficient matrix and the datum `G` of the weak equation
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` by the same scalar `t` preserves its solutions. -/
private theorem energyFormH1_smul_eq_integral_inner {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {u v : W1p volume Ω 2}
    {G F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {ν : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (t : ℝ)
    (h : energyFormH1 a 0 0 u v = ∫ x, ⟪G x, F x⟫_ℝ ∂ν) :
    energyFormH1 (t • a) 0 0 u v = ∫ x, ⟪(t • G) x, F x⟫_ℝ ∂ν := by
  have hsmul := energyFormH1_smul_coefficients a 0 0 t u v
  rw [smul_zero, smul_zero, h] at hsmul
  simp only [hsmul, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

/-- **The `W^{1,p}` estimate in `D^{1,2}(ℝ^{n+1})` for coefficients of small mean oscillation,
normalized by the ellipticity constant.** Let `2 < p < ∞` and fix `ratio`. There are constants `C`
and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following property. Let `a` be a
measurable coefficient matrix on `ℝ^{n+1}` bounded by `Λ`, with `Λ ≤ ratio · λ`, such that on
every ball `B` some constant matrix `A`, uniformly elliptic with constants `λ, Λ`, has mean
deviation `⨍_B ‖a - A‖ ≤ δ λ` from `a`. Let `u ∈ D^{1,2}_0(ℝ^{n+1})`, recorded by its gradient
field, solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly, with `G` and `∇u` in `Lᵖ`. Then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ} / λ`.

Compare `TauCeti.PDE.exists_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_setAverage_le`,
whose constant and threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_setAverage_le_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ (u : D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
            ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)
                ((u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1)))))) x) =
              ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1))))))
            p volume →
          MemLp G p volume →
          eLpNorm (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1))))))
            p volume ≤ C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_setAverage_le (n := n) hp
      hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a lam Lam} ham hbd hratio hosc u G hu hup hG => ?_⟩
  obtain ⟨A, hA, -⟩ := hosc 0 1 one_pos
  have hlam := hA.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (fun c r hr => forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le (P := fun _ => True)
      hratio (fun c r hr _ => hosc c r hr) c r hr trivial) u (lam⁻¹ • G)
    (fun φ => by
      simp only [Pi.smul_apply, matrixBilinearForm_smul_apply, real_inner_smul_left,
        integral_const_mul, hu φ])
    hup (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

/-- **The `W^{1,p}` estimate for coefficients of small mean oscillation, normalized by the
ellipticity constant.** Let `2 < p < ∞` and fix `ratio`. There are constants `C` and `δ > 0`,
depending only on `n`, `p` and `ratio`, with the following property. Let `a` be a measurable
coefficient matrix on `ℝ^{n+1}` bounded by `Λ`, with `Λ ≤ ratio · λ`, such that on every ball `B`
some constant matrix `A`, uniformly elliptic with constants `λ, Λ`, has mean deviation
`⨍_B ‖a - A‖ ≤ δ λ` from `a`. Let `u ∈ H¹(ℝ^{n+1})` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly, with
`G` and `∇u` in `Lᵖ`. Then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ} / λ`.

Compare `TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le`, whose
constant and threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ (u : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
            energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
              ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
            p volume →
          MemLp G p volume →
          eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1))) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le (n := n) hp hp_top 1
      ratio
  refine ⟨C, δ, hδ, fun {a lam Lam} ham hbd hratio hosc u G hu hup hG => ?_⟩
  obtain ⟨A, hA, -⟩ := hosc 0 1 one_pos
  have hlam := hA.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (fun c r hr => forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le (P := fun _ => True)
      hratio (fun c r hr _ => hosc c r hr) c r hr trivial) u (lam⁻¹ • G)
    (fun φ => energyFormH1_smul_eq_integral_inner lam⁻¹ (hu φ))
    hup (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

/-- **The `W^{1,p}` estimate for coefficients of small mean oscillation below a radius, normalized
by the ellipticity constant.** Let `2 < p < ∞` and fix `ratio`. There are constants `C` and
`δ > 0`, depending only on `n`, `p` and `ratio`, with the following property. Let `a` be a
measurable coefficient matrix on `ℝ^{n+1}` bounded by `Λ`, with `Λ ≤ ratio · λ`, such that on every
ball `B` of radius at most `r₀` some constant matrix `A`, uniformly elliptic with constants `λ, Λ`,
has mean deviation `⨍_B ‖a - A‖ ≤ δ λ` from `a`. Let `u ∈ H¹(ℝ^{n+1})` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly, with `G ∈ Lᵖ`, and let `∇u` lie in `Lᵖ` and vanish almost everywhere
outside a ball of radius `r₀ / 4`. Then

`‖∇u‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ} / λ`.

The constants depend on neither `r₀` nor `λ`. Compare
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero`, whose constant and
threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
          (u : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ᵐ x, x ∉ ball x₀ (r₀ / 4) → W1p.gradient u x = 0) →
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
            energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
              ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
            p volume →
          MemLp G p volume →
          eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1))) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} ham hbd hratio hosc x₀ u G h0 hu hup hG => ?_⟩
  rcases le_or_gt r₀ 0 with hr₀ | hr₀
  · -- For `r₀ ≤ 0` the ball is empty and the gradient vanishes almost everywhere.
    have hzero : (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume] 0 := by
      filter_upwards [h0] with x hx
      exact hx (by rw [ball_eq_empty.2 (by linarith)]; exact notMem_empty x)
    rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
    exact zero_le
  obtain ⟨A, hA, -⟩ := hosc 0 r₀ hr₀ le_rfl
  have hlam := hA.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le hratio hosc) x₀ u (lam⁻¹ • G)
    h0 (fun φ => energyFormH1_smul_eq_integral_inner lam⁻¹ (hu φ)) hup (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

/-- **The interior `W^{1,p}` estimate for coefficients of small mean oscillation below a radius,
normalized by the ellipticity constant.** Let `ℝ^{n+1}` have dimension at least two, let
`2 < p < ∞` and `1 / q = 1 / p + 1 / (n + 1)`, and fix `ratio`. There are constants `C` and
`δ > 0`, depending only on `n`, `p` and `ratio`, with the following property. Let `a` be a
measurable coefficient matrix on `ℝ^{n+1}` bounded by `Λ`, with `Λ ≤ ratio · λ`, such that on every
ball of radius at most `r₀` some constant matrix `A`, uniformly elliptic with constants `λ, Λ`, has
mean deviation `⨍_B ‖a - A‖ ≤ δ λ` from `a`. Let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly
in an open set `Ω`, and let `B = B(x₀, R) ⊆ Ω` with `4R ≤ r₀`. If `u`, `∇u` and `G` lie in
`Lᵖ(B)`, then for every constant `m`

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B)} / λ + R⁻¹ (‖u - m‖_{Lᵖ(B)} + ‖∇u‖_{L^q(B)}))`.

Compare `TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_setAverage_le`, whose constant and
threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_ball_le_of_setAverage_le_of_le_mul (hn : n ≠ 0) {p q : ℝ≥0}
    (hp : 2 < p) (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ + ((n : ℝ) + 1)⁻¹) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Ω 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (m : ℝ)
          (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ}, 0 < R → 4 * R ≤ r₀ →
          ball x₀ R ⊆ Ω →
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
            p (volume.restrict (ball x₀ R)) →
          MemLp (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) p
            (volume.restrict (ball x₀ R)) →
          MemLp G p (volume.restrict (ball x₀ R)) →
          eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
              EuclideanSpace ℝ (Fin (n + 1))) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R⁻¹ *
                (eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R)) +
                  eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
                    EuclideanSpace ℝ (Fin (n + 1))) q (volume.restrict (ball x₀ R)))) := by
  obtain ⟨C, δ, hδ, H⟩ := exists_eLpNorm_gradient_ball_le_of_setAverage_le hn hp hpq 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} ham hbd hratio hosc Ω u G m x₀ R hR hRr₀ hball hu hgrad
    hval hG => ?_⟩
  obtain ⟨A, hA, -⟩ := hosc x₀ (4 * R) (by positivity) hRr₀
  have hlam := hA.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le hratio hosc) u (lam⁻¹ • G) m x₀
    hR hRr₀ hball (fun φ => energyFormH1_smul_eq_integral_inner lam⁻¹ (hu φ)) hgrad hval
    (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

/-- **The interior `W^{1,p}` estimate for coefficients of small mean oscillation, normalized by the
ellipticity constant.** Let `2 < p < ∞` and fix `ratio`. There are constants `C` and `δ > 0`,
depending only on `n`, `p` and `ratio`, with the following property. Let `a` be a measurable
coefficient matrix on `ℝ^{n+1}` bounded by `Λ`, with `Λ ≤ ratio · λ`, such that on every ball `B`
of radius at most `r₀` some constant matrix `A`, uniformly elliptic with constants `λ, Λ`, has mean
deviation `⨍_B ‖a - A‖ ≤ δ λ` from `a`. Let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in
`Ω`, let `B(x₀, R) ⊆ Ω` with `4 R ≤ r₀`, and let `u`, `∇u` and `G` lie in `Lᵖ(B(x₀, R))`. Then

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, R))} / λ + |B(x₀, R)|^(1/p - 1/2) ‖∇u‖_{L²(B(x₀, R))})`.

Compare `TauCeti.PDE.exists_eLpNorm_gradient_ball_le_eLpNorm_two_of_setAverage_le`, whose constant
and threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_ball_le_eLpNorm_two_of_setAverage_le_of_le_mul {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
          {R : ℝ}, 0 < R → 4 * R ≤ r₀ → ball x₀ R ⊆ (Ω : Set _) →
        ∀ (u : W1p volume Ω 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (W1p.value u) p (volume.restrict (ball x₀ R)) →
          MemLp (W1p.gradient u) p (volume.restrict (ball x₀ R)) →
          MemLp G p (volume.restrict (ball x₀ R)) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict (ball x₀ R)) +
              volume (ball x₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
                eLpNorm (W1p.gradient u) 2 (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_gradient_ball_le_eLpNorm_two_of_setAverage_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} ham hbd hratio hosc Ω x₀ R hR hRr₀ hball u G hu hval hgrad
    hG => ?_⟩
  obtain ⟨A, hA, -⟩ := hosc x₀ (4 * R) (by positivity) hRr₀
  have hlam := hA.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le hratio hosc) hR hRr₀ hball u
    (lam⁻¹ • G) (fun φ => energyFormH1_smul_eq_integral_inner lam⁻¹ (hu φ)) hval hgrad
    (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

/-- **The interior `W^{1,p}` estimate for coefficients of small mean oscillation, with the `Lᵖ`
norm of `u` on the right, normalized by the ellipticity constant.** Let `2 < p < ∞` and fix
`ratio`. There are constants `C` and `δ > 0`, depending only on `n`, `p` and `ratio`, with the
following property. Let `a` be a measurable coefficient matrix on `ℝ^{n+1}` bounded by `Λ`, such
that on every ball `B` of radius at most `r₀` some constant matrix `A`, uniformly elliptic with
constants `λ, Λ`, has mean deviation `⨍_B ‖a - A‖ ≤ δ λ` from `a`. Let `u ∈ H¹(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, let `B(x₀, 2R) ⊆ Ω` with `4 R ≤ r₀`, let `a` be uniformly
elliptic with constants `λ ≤ Λ ≤ ratio · λ` on `B(x₀, 2R)`, and let `∇u` lie in `Lᵖ(B(x₀, R))`.
Then

`‖∇u‖_{Lᵖ(B(x₀, R/2))} ≤ C (‖G‖_{Lᵖ(B(x₀, 2R))} / λ + R⁻¹ ‖u‖_{Lᵖ(B(x₀, 2R))})`.

Compare `TauCeti.PDE.exists_eLpNorm_gradient_ball_le_eLpNorm_value_of_setAverage_le`, whose
constant and threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_ball_le_eLpNorm_value_of_setAverage_le_of_le_mul {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
          {R : ℝ}, UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam → Lam ≤ ratio * lam →
          4 * R ≤ r₀ → ball x₀ (2 * R) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        ∀ (u : W1p volume Ω 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u) p (volume.restrict (ball x₀ R)) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict (ball x₀ (2 * R))) +
              ENNReal.ofReal R⁻¹ *
                eLpNorm (W1p.value u) p (volume.restrict (ball x₀ (2 * R)))) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_gradient_ball_le_eLpNorm_value_of_setAverage_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} ham hbd hosc Ω x₀ R hell hratio hRr₀ hball u G hu hgrad =>
    ?_⟩
  have hlam := hell.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le hratio hosc)
    (hell.inv_smul_of_le_mul hratio) hRr₀ hball u (lam⁻¹ • G)
    (fun φ => energyFormH1_smul_eq_integral_inner lam⁻¹ (hu φ)) hgrad
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

/-- **The `W^{1,p}` estimate on `ℝ^{n+1}` for coefficients of small mean oscillation below a
radius, normalized by the ellipticity constant.** Let `2 < p < ∞` and fix `ratio`. There are
constants `C` and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following property.
Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`λ ≤ Λ ≤ ratio · λ`, such that on every ball `B` of radius at most `r₀ > 0` some constant matrix
`A`, uniformly elliptic with the same constants, has mean deviation `⨍_B ‖a - A‖ ≤ δ λ` from `a`.
Then every `u ∈ H¹(ℝ^{n+1})` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly, with `∇u ∈ Lᵖ`, satisfies

`‖∇u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} / λ + r₀⁻¹ ‖u‖_{Lᵖ})`.

Compare `TauCeti.PDE.exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le`, whose constant
and threshold depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le_of_le_mul {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {r₀ lam Lam : ℝ},
        0 < r₀ → AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ (u : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
            energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
              ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
            p volume →
          eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1))) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume + ENNReal.ofReal r₀⁻¹ *
              eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) p volume) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} hr₀ ham hell hratio hosc u G hu hgrad => ?_⟩
  have hlam := hell.pos
  have := H hr₀ (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le hratio hosc) u (lam⁻¹ • G)
    (fun φ => energyFormH1_smul_eq_integral_inner lam⁻¹ (hu φ)) hgrad
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

end PDE

end TauCeti
