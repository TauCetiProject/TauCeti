/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.FullRange
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.FullRange
import TauCeti.Analysis.PDE.Ellipticity.Integral

/-!
# The `W^{1,p}` Dirichlet problem under inverse-coercive ellipticity, `1 < p < ∞`

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set and let `a` be a coefficient field which is uniformly
elliptic on `Ω` in the almost-everywhere inverse-coercive sense
(`TauCeti.PDE.IsUniformlyEllipticAE`) with constants `0 < λ ≤ Λ ≤ K λ`: for almost every `x ∈ Ω` and
every `ξ`, `ξ · a(x)ξ ≥ λ‖ξ‖²` and `ξ · a(x)⁻¹ξ ≥ Λ⁻¹‖ξ‖²`, with no symmetry. This is the
ellipticity hypothesis of the divergence-form theory. This file treats the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`

under this hypothesis, for weak solutions `u ∈ W^{1,p}_0(Ω)` tested against `C_c^∞(Ω)`, at every
exponent `1 < p < ∞`. For bounded measurable coefficients the theory holds only near `p = 2`
(`TauCeti.Analysis.PDE.Regularity.InverseCoercive.Meyers`); the full range needs small oscillation
of the coefficients and a flat boundary. All declarations are in the namespace
`TauCeti.PDE.IsUniformlyEllipticAE`.

* **Reifenberg-flat domains, small mean oscillation.** Let `Ω` be `(δ, R₀)`-Reifenberg flat, and let
  every ball `B` of radius at most `R₀` have a constant matrix `A_B` with
  `⨍_B 1_Ω ‖a - A_B‖ ≤ δ λ`. Only the values of `a` on `Ω` matter, and `A_B` need not be elliptic.
  Then a weak solution `u ∈ W^{1,p}_0(Ω)` with `F ∈ Lʳ(Ω)` lies in `W^{1,r}_0(Ω)`, with
  `‖∇u‖_{Lʳ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lʳ(Ω)} / λ`
  (`exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_isReifenbergFlat`), and for `F ∈ Lᵖ(Ω)` there is
  exactly one weak solution in `W^{1,p}_0(Ω)`
  (`existsUnique_forall_testFunction_eq_and_eLpNorm_le_of_isReifenbergFlat`). The threshold `δ` and
  the constant `C` depend only on `n`, the exponents and `K`.
* **`C¹` domains, small VMO modulus.** Let `Ω` have `C¹` graph boundary, and let `a` be defined on
  `ℝ^{n+1}`, with VMO modulus at most `λ δ` at a scale `r₀`. The same conclusions hold, with `R₀`
  replaced by `min r₀ R` for a radius `R` depending only on `Ω`, `n`, the exponents and `K`
  (`exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph` and
  `existsUnique_forall_testFunction_eq_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`).
* **`C¹` domains, vanishing mean oscillation.** If `a` has vanishing mean oscillation on `ℝ^{n+1}`,
  there is such a scale `r₀`, so the problem is well posed in `W^{1,p}_0(Ω)`
  (`existsUnique_forall_testFunction_eq_divergence_of_memVMO_of_contDiff_graph`), with
  `‖∇u‖_{Lʳ(Ω)} ≤ C ‖F‖_{Lʳ(Ω)}`
  (`exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph`).

In the last two items `a` satisfies no ellipticity condition, and need not be bounded, off `Ω`.

## The argument

An inverse-coercive field with constants `(λ, Λ)` on `Ω` agrees almost everywhere on `ℝ^{n+1}` with
a field satisfying the pointwise operator-bound predicate `TauCeti.PDE.UniformlyEllipticOn` on `Ω`,
with the same constants (`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_and_uniformlyEllipticOn`).
The two fields have the same weak solutions and the same mean oscillation, so the statements are
their operator-bound counterparts in the namespace `TauCeti.PDE`, applied to the representative.
Those ask for elliptic matrices `A_B`; replacing `A_B` by the average of `a` over `B ∩ Ω`, which is
elliptic, at most doubles the oscillation
(`exists_uniformlyEllipticOn_const_and_forall_setAverage_indicator_le`, in the namespace
`TauCeti.PDE.UniformlyEllipticOn`).

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, Theorem 1.5.
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Unione Mat. Ital. Sez. B (8) **5** (2002), 487–509.
-/

public section

open MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti.PDE

namespace IsUniformlyEllipticAE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- Almost everywhere equal coefficient fields have the same weak solutions in `W^{1,p}(Ω)`. -/
private theorem forall_testFunction_eq_congr {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hab : a =ᵐ[volume] b) (u : W1p volume Ω p)
    (F : E → E) :
    (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) =
        -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) ↔
      ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (b x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) =
        -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ := by
  refine forall_congr' fun φ => Eq.congr_left (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae hab] with x hx
  rw [hx]

/-- The oscillation hypothesis with arbitrary constant matrices gives the one with elliptic
matrices, for an almost everywhere equal field elliptic on `Ω` and twice the bound. -/
private theorem forall_exists_uniformlyEllipticOn_and_setAverage_le {Ω : Set E}
    (hΩ : MeasurableSet Ω) {a b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hab : a =ᵐ[volume] b)
    {lam Lam δ R₀ : ℝ} (hb : UniformlyEllipticOn Ω b lam Lam)
    (hbm : AEStronglyMeasurable b (volume.restrict Ω))
    (hosc : ∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      ⨍ w in ball z ρ, Ω.indicator
        (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ / 2 * lam) :
    ∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn Ω (fun _ => A) lam Lam ∧
        ⨍ w in ball z ρ, Ω.indicator
          (fun w => ‖matrixBilinearForm (b w) - matrixBilinearForm A‖) w ≤ δ * lam := by
  intro z ρ hρ hρR
  obtain ⟨A₀, hA₀⟩ := hosc z ρ hρ hρR
  obtain ⟨A, hA, hle⟩ := hb.exists_uniformlyEllipticOn_const_and_forall_setAverage_indicator_le hΩ
    hbm (measure_ball_lt_top (x := z) (r := ρ)).ne
  refine ⟨A, hA.mono_set (subset_univ Ω), (hle A₀).trans ?_⟩
  have hcongr : ⨍ w in ball z ρ, Ω.indicator
        (fun w => ‖matrixBilinearForm (b w) - matrixBilinearForm A₀‖) w =
      ⨍ w in ball z ρ, Ω.indicator
        (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A₀‖) w := by
    refine average_congr ?_
    filter_upwards [ae_restrict_of_ae hab] with w hw
    by_cases hwΩ : w ∈ Ω <;> simp [hwΩ, hw]
  rw [hcongr]
  linarith

/-! ### Reifenberg-flat domains -/

/-- **Global `W^{1,r}` regularity of `W^{1,p}` solutions on Reifenberg-flat domains under
inverse-coercive ellipticity.** Let `1 < p ≤ ∞` and `1 < r < ∞`, and let `K` bound the ellipticity
ratio. There are constants `C` and `δ > 0`, depending only on `n`, `p`, `r` and `K`, with the
following property. Let `Ω ⊆ ℝ^{n+1}` be open, bounded and `(δ, R₀)`-Reifenberg flat for some
`R₀ > 0`. Let `a` be measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with
constants `λ, Λ`, `Λ ≤ K λ`, not necessarily symmetric, with mean oscillation at most `δ λ` relative
to `Ω` on every ball `B` of radius at most `R₀`: some constant matrix `A_B`, elliptic or not, has
`⨍_B 1_Ω ‖a - A_B‖ ≤ δ λ`. Let `u ∈ W^{1,p}_0(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`, that
is `∫_Ω ⟪∇φ, a ∇u⟫ = -∫_Ω ⟪F, ∇φ⟫` for every test function `φ`, with `F ∈ Lʳ(Ω; ℝ^{n+1})`. Then `u`
lies in `W^{1,r}_0(Ω)`: some `w ∈ W^{1,r}_0(Ω)` has its value and gradient, and

`‖∇u‖_{Lʳ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lʳ(Ω)} / λ`. -/
theorem exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_isReifenbergFlat {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : 1 < p) (hr : 1 < r) (hr_top : r ≠ ⊤) (K : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u : W1p0 volume Ω p} {R₀ lam Lam : ℝ},
      Bornology.IsBounded (Ω : Set E) → IsUniformlyEllipticAE volume (Ω : Set E) a lam Lam →
      Lam ≤ K * lam → AEStronglyMeasurable a (volume.restrict (Ω : Set E)) →
      0 < R₀ → (Ω : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        ⨍ w in ball z ρ, (Ω : Set E).indicator
          (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp F r (volume.restrict (Ω : Set E)) →
      (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      ∃ w : W1p0 volume Ω r,
        W1p.value (w : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
            W1p.value (u : W1p volume Ω p) ∧
          W1p.gradient (w : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
            W1p.gradient (u : W1p volume Ω p) ∧
          eLpNorm (W1p.gradient (u : W1p volume Ω p)) r (volume.restrict (Ω : Set E)) ≤
            C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm F r (volume.restrict (Ω : Set E)) / ENNReal.ofReal lam := by
  obtain ⟨C, δ, hδ, h⟩ :=
    PDE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_isReifenbergFlat (n := n) hp hr hr_top K
  refine ⟨C, δ / 2, half_pos hδ,
    fun {Ω a F u R₀ lam Lam} hΩ ha hK ham hR₀ hflat hosc hF hu => ?_⟩
  obtain ⟨b, hab, hb⟩ :=
    ha.exists_ae_eq_and_uniformlyEllipticOn Ω.isOpen.measurableSet.nullMeasurableSet
  have hbm := ham.congr (ae_restrict_of_ae hab)
  exact h hΩ hb hK hbm hR₀ (hflat.mono (half_le_self hδ.le) le_rfl)
    (forall_exists_uniformlyEllipticOn_and_setAverage_le Ω.isOpen.measurableSet hab hb hbm hosc) hF
    ((forall_testFunction_eq_congr hab _ F).1 hu)

/-- **Well-posedness of the Dirichlet problem on Reifenberg-flat domains under inverse-coercive
ellipticity, `1 < p < ∞`.** Let `1 < p < ∞` and let `K` bound the ellipticity ratio. There are
constants `C` and `δ > 0`, depending only on `n`, `p` and `K`, with the following property. Let
`Ω ⊆ ℝ^{n+1}` be open, bounded and `(δ, R₀)`-Reifenberg flat for some `R₀ > 0`, and let `a` be as in
`TauCeti.PDE.IsUniformlyEllipticAE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_isReifenbergFlat`.
For every `F ∈ Lᵖ(Ω; ℝ^{n+1})` the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has
exactly one weak solution `u ∈ W^{1,p}_0(Ω)`, and it obeys

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lᵖ(Ω)} / λ`. -/
theorem existsUnique_forall_testFunction_eq_and_eLpNorm_le_of_isReifenbergFlat {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (K : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {R₀ lam Lam : ℝ},
      Bornology.IsBounded (Ω : Set E) → IsUniformlyEllipticAE volume (Ω : Set E) a lam Lam →
      Lam ≤ K * lam → AEStronglyMeasurable a (volume.restrict (Ω : Set E)) →
      0 < R₀ → (Ω : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        ⨍ w in ball z ρ, (Ω : Set E).indicator
          (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp F p (volume.restrict (Ω : Set E)) →
      (∃! u : W1p0 volume Ω p, ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
          (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) ∧
        ∀ u : W1p0 volume Ω p, (∀ φ : 𝓓(Ω, ℝ),
          ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
            (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) →
          eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict (Ω : Set E)) ≤
            C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm F p (volume.restrict (Ω : Set E)) / ENNReal.ofReal lam := by
  obtain ⟨C, δ, hδ, h⟩ :=
    PDE.existsUnique_forall_testFunction_eq_and_eLpNorm_le_of_isReifenbergFlat (n := n) hp hp_top K
  refine ⟨C, δ / 2, half_pos hδ,
    fun {Ω a F R₀ lam Lam} hΩ ha hK ham hR₀ hflat hosc hF => ?_⟩
  obtain ⟨b, hab, hb⟩ :=
    ha.exists_ae_eq_and_uniformlyEllipticOn Ω.isOpen.measurableSet.nullMeasurableSet
  have hbm := ham.congr (ae_restrict_of_ae hab)
  simp only [forall_testFunction_eq_congr hab]
  exact h hΩ hb hK hbm hR₀ (hflat.mono (half_le_self hδ.le) le_rfl)
    (forall_exists_uniformlyEllipticOn_and_setAverage_le Ω.isOpen.measurableSet hab hb hbm hosc) hF

/-! ### Domains with `C¹` boundary -/

/-- **Global `W^{1,r}` regularity of `W^{1,p}` solutions on a bounded `C¹` domain under
inverse-coercive ellipticity, uniformly in the VMO modulus of the coefficients.** Let `1 < p ≤ ∞`
and `1 < r < ∞`, and let `K` bound the ellipticity ratio. There are constants `C` and `δ > 0`,
depending only on `n`, `p`, `r` and `K`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be a bounded
open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`). Then there is a radius `R > 0` such
that for every scale `r₀ > 0` and every coefficient matrix `a` on `ℝ^{n+1}`, measurable and
uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ K λ`, whose
operators `a(x)` have VMO modulus at most `λ δ` at the scale `r₀`, every weak solution
`u ∈ W^{1,p}_0(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` with `F ∈ Lʳ(Ω; ℝ^{n+1})` lies in `W^{1,r}_0(Ω)`: some
`w ∈ W^{1,r}_0(Ω)` has its value and gradient, and

`‖∇u‖_{Lʳ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖F‖_{Lʳ(Ω)} / λ`. -/
theorem exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : 1 < p) (hr : 1 < r) (hr_top : r ≠ ⊤)
    (K : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a (volume.restrict Ω) →
          IsUniformlyEllipticAE volume (Ω : Set E) a lam Lam → Lam ≤ K * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          ∀ (u : W1p0 volume Ω p) (F : E → E), MemLp F r (volume.restrict Ω) →
            (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
              (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) →
            ∃ w : W1p0 volume Ω r,
              W1p.value (w : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
                  W1p.value (u : W1p volume Ω p) ∧
                W1p.gradient (w : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
                  W1p.gradient (u : W1p volume Ω p) ∧
                eLpNorm (W1p.gradient (u : W1p volume Ω p)) r (volume.restrict Ω) ≤
                  C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                    eLpNorm F r (volume.restrict Ω) / ENNReal.ofReal lam := by
  obtain ⟨C, δ, hδ, h⟩ :=
    PDE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph (n := n) hp hr
      hr_top K
  refine ⟨C, δ, hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, h⟩ := h hΩ hbdry
  refine ⟨R, hR, fun {a r₀ lam Lam} hr₀ ham ha hK hη u F hF hu => ?_⟩
  obtain ⟨b, hab, hb⟩ :=
    ha.exists_ae_eq_and_uniformlyEllipticOn Ω.isOpen.measurableSet.nullMeasurableSet
  exact h hr₀ (ham.congr (ae_restrict_of_ae hab)) hb hK
    ((vmoModulus_congr_ae (hab.fun_comp _) r₀).symm.trans_le hη) u F hF
    ((forall_testFunction_eq_congr hab _ F).1 hu)

/-- **Well-posedness of the Dirichlet problem on a bounded `C¹` domain under inverse-coercive
ellipticity, for coefficients of small VMO modulus, `1 < p < ∞`.** Let `1 < p < ∞` and let `K` bound
the ellipticity ratio. There are constants `C` and `δ > 0`, depending only on `n`, `p` and `K`, with
the following property. Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`). Then there is a radius `R > 0` such that for every scale `r₀ > 0`, every
coefficient matrix `a` on `ℝ^{n+1}`, measurable and uniformly elliptic on `Ω` in the
inverse-coercive sense with constants `λ, Λ`, `Λ ≤ K λ`, whose operators `a(x)` have VMO modulus at
most `λ δ` at the scale `r₀`, and every `F ∈ Lᵖ(Ω; ℝ^{n+1})`, the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in
`Ω`, `u = 0` on `∂Ω`, has exactly one weak solution `u ∈ W^{1,p}_0(Ω)`, and it obeys

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖F‖_{Lᵖ(Ω)} / λ`. -/
theorem existsUnique_forall_testFunction_eq_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (K : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a (volume.restrict Ω) →
          IsUniformlyEllipticAE volume (Ω : Set E) a lam Lam → Lam ≤ K * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          MemLp F p (volume.restrict Ω) →
          (∃! u : W1p0 volume Ω p, ∀ φ : 𝓓(Ω, ℝ),
            ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
              (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) ∧
            ∀ u : W1p0 volume Ω p, (∀ φ : 𝓓(Ω, ℝ),
              ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
                (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) →
              eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
                C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                  eLpNorm F p (volume.restrict Ω) / ENNReal.ofReal lam := by
  obtain ⟨C, δ, hδ, h⟩ :=
    PDE.existsUnique_forall_testFunction_eq_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph
      (n := n) hp hp_top K
  refine ⟨C, δ, hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, h⟩ := h hΩ hbdry
  refine ⟨R, hR, fun {a F r₀ lam Lam} hr₀ ham ha hK hη hF => ?_⟩
  obtain ⟨b, hab, hb⟩ :=
    ha.exists_ae_eq_and_uniformlyEllipticOn Ω.isOpen.measurableSet.nullMeasurableSet
  simp only [forall_testFunction_eq_congr hab]
  exact h hr₀ (ham.congr (ae_restrict_of_ae hab)) hb hK
    ((vmoModulus_congr_ae (hab.fun_comp _) r₀).symm.trans_le hη) hF

/-- **Global `W^{1,r}` regularity of `W^{1,p}` solutions on a bounded `C¹` domain under
inverse-coercive ellipticity, for coefficients of vanishing mean oscillation.** Let `1 < p ≤ ∞` and
`1 < r < ∞`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`), and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic on
`Ω` in the inverse-coercive sense, whose operators `a(x)` have vanishing mean oscillation. There is
a constant `C` such that every weak solution `u ∈ W^{1,p}_0(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` with
`F ∈ Lʳ(Ω; ℝ^{n+1})` lies in `W^{1,r}_0(Ω)`: some `w ∈ W^{1,r}_0(Ω)` has its value and gradient, and
`‖∇u‖_{Lʳ(Ω)} ≤ C ‖F‖_{Lʳ(Ω)}`. For `p < 2` the solution is not assumed to have finite energy. -/
theorem exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : 1 < p) (hr : 1 < r) (hr_top : r ≠ ⊤) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : IsUniformlyEllipticAE volume (Ω : Set E) a lam Lam)
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) :
    ∃ C : ℝ≥0, ∀ (u : W1p0 volume Ω p) (F : E → E), MemLp F r (volume.restrict Ω) →
      (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      ∃ w : W1p0 volume Ω r,
        W1p.value (w : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
            W1p.value (u : W1p volume Ω p) ∧
          W1p.gradient (w : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
            W1p.gradient (u : W1p volume Ω p) ∧
          eLpNorm (W1p.gradient (u : W1p volume Ω p)) r (volume.restrict Ω) ≤
            C * eLpNorm F r (volume.restrict Ω) := by
  obtain ⟨b, hab, hb⟩ :=
    ha.exists_ae_eq_and_uniformlyEllipticOn Ω.isOpen.measurableSet.nullMeasurableSet
  simp only [forall_testFunction_eq_congr hab]
  exact PDE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph hp hr hr_top hΩ
    hbdry (hvmo.congr_ae (hab.fun_comp _)) hb

/-- **Well-posedness of the Dirichlet problem on a bounded `C¹` domain under inverse-coercive
ellipticity, for coefficients of vanishing mean oscillation, `1 < p < ∞`.** Let `1 < p < ∞`, let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`), and let `a`
be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic on `Ω` in the inverse-coercive sense, whose
operators `a(x)` have vanishing mean oscillation. For every `F ∈ Lᵖ(Ω; ℝ^{n+1})` the problem
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has exactly one weak solution `u ∈ W^{1,p}_0(Ω)`. It
obeys the estimate of `exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph`, in
the same namespace, with `r = p`. -/
theorem existsUnique_forall_testFunction_eq_divergence_of_memVMO_of_contDiff_graph {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : IsUniformlyEllipticAE volume (Ω : Set E) a lam Lam)
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {F : E → E}
    (hF : MemLp F p (volume.restrict Ω)) :
    ∃! u : W1p0 volume Ω p, ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ := by
  obtain ⟨b, hab, hb⟩ :=
    ha.exists_ae_eq_and_uniformlyEllipticOn Ω.isOpen.measurableSet.nullMeasurableSet
  simp only [forall_testFunction_eq_congr hab]
  exact PDE.existsUnique_forall_testFunction_eq_divergence_of_memVMO_of_contDiff_graph hp hp_top hΩ
    hbdry (hvmo.congr_ae (hab.fun_comp _)) hb hF

end IsUniformlyEllipticAE

end TauCeti.PDE
