/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.LowerRange
import TauCeti.Analysis.PDE.EnergyForm.HolderConjugate
import TauCeti.Analysis.Sobolev.W1p.Hardy
import TauCeti.Data.ENNReal.Holder

/-!
# The `W^{1,p}` Dirichlet problem on Reifenberg-flat domains, `1 < p < ∞`

Let `Ω ⊆ ℝ^{n+1}` be open, bounded and `(δ, R₀)`-Reifenberg flat (`Set.IsReifenbergFlat`), and let
`a` be measurable and uniformly elliptic on `Ω` with constants `0 < λ ≤ Λ`, not assumed symmetric
or continuous, with mean oscillation at most `δ λ` relative to `Ω` on every ball of radius at most
`R₀`. This file treats the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`,

for weak solutions `u ∈ W^{1,p}_0(Ω)` with `F ∈ Lᵖ(Ω; ℝ^{n+1})`, at every exponent `1 < p < ∞`. The
equation is tested against `C_c^∞(Ω)`: `∫_Ω ⟪∇φ, a ∇u⟫ = -∫_Ω ⟪F, ∇φ⟫`. For `p < 2` neither `u`
nor `F` need be square integrable.

* **Regularity.** Let `1 < p ≤ ∞` and `1 < r < ∞`. If `u ∈ W^{1,p}_0(Ω)` is a weak solution and
  `F ∈ Lʳ(Ω)`, then `u ∈ W^{1,r}_0(Ω)` and

  `‖∇u‖_{Lʳ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lʳ(Ω)} / λ`

  (`TauCeti.PDE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_isReifenbergFlat`). For `r = p` this is
  the a priori estimate for every weak solution in `W^{1,p}_0(Ω)`.
* **Well-posedness.** For every `F ∈ Lᵖ(Ω)` there is exactly one weak solution in `W^{1,p}_0(Ω)`
  (`TauCeti.PDE.existsUnique_forall_testFunction_eq_divergence_of_isReifenbergFlat`).

The threshold `δ` and the constant `C` depend only on `n`, the exponents and a bound for
`Λ / λ`.

For `p ≥ 2` a weak solution in `W^{1,p}_0(Ω)` is one in `H¹₀(Ω)`, and the regularity statement is
the global estimate of Byun and Wang
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat`). For `p < 2` the
solution is not known to have finite energy, and some regularity of the coefficients is needed: for
bounded measurable coefficients Serrin constructed weak solutions of the homogeneous equation, in
`W^{1,p}` for some `p < 2`, which are not in `H¹_loc`.

## The argument

* **Existence with the estimate.** For `r ≤ 2` this is
  `exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat_of_le_mul` in
  the `TauCeti.PDE` namespace. For `r > 2` the solution in `H¹₀(Ω)` has its gradient in `Lʳ(Ω)`,
  with the estimate, and lies in `W^{1,r}_0(Ω)` because the complement of a Reifenberg-flat set has
  positive density at its points
  (`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`).
* **Solutions at different exponents agree.** Let `u ∈ W^{1,p}_0(Ω)` and `w ∈ W^{1,r}_0(Ω)` be weak
  solutions with the same datum. Since `Ω` has finite measure, both are weak solutions in
  `W^{1,s}_0(Ω)` for `s = min (min p r) 2`, where solutions are unique
  (`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat_of_le_mul`).
* **Regularity.** Given `u ∈ W^{1,p}_0(Ω)` and `F ∈ Lʳ(Ω)`, the solution `w ∈ W^{1,r}_0(Ω)` with
  datum `F` agrees with `u`.

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, Theorem 1.5.
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Unione Mat. Ital. Sez. B (8) **5** (2002), 487–509.
* J. Serrin, *Pathological solutions of elliptic differential equations*, Ann. Scuola Norm. Sup.
  Pisa (3) **18** (1964), 385–387.
-/

public section

open MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Lowering the exponent of a weak solution.** On a set of finite measure, a weak solution
`u ∈ W^{1,p}_0(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`, tested against `C_c^∞(Ω)`, is for `s ≤ p` a solution
in `W^{1,s}_0(Ω)`, tested against `W^{1,t}_0(Ω)` for the exponent `t` conjugate to `s`. -/
private theorem forall_energyFormIntegral_ofExponentLEL_eq {Omega : Opens E}
    [IsFiniteMeasure (volume.restrict (Omega : Set E))] {p s t : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ s)] [Fact (1 ≤ t)] [s.HolderConjugate t] (hsp : s ≤ p)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set E) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set E))) {F : E → E}
    (hF : MemLp F s (volume.restrict (Omega : Set E))) {u : W1p0 volume Omega p}
    (hu : ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
      (W1p.gradient (u : W1p volume Omega p) x) = -∫ x in Omega, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ)
    (v : W1p0 volume Omega t) :
    energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
        (jetField (W1p0.ofExponentLEL hsp u : W1p volume Omega s))
        (jetField (v : W1p volume Omega t)) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega t) x⟫_ℝ :=
  (ha.forall_energyFormIntegral_eq_iff_forall_testFunction ham hF _).2 (fun φ => by
    rw [W1p0.coe_ofExponentLEL, W1p.coeFn_gradient_ofExponentLE, hu φ]) v

/-- **Weak solutions at different exponents agree.** Let `1 < p, r ≤ ∞` and fix `ratio`. There is
`δ > 0` such that, on a bounded `(δ, R₀)`-Reifenberg flat set and for coefficients with ellipticity
constants `λ ≤ Λ ≤ ratio · λ` and mean oscillation at most `δ λ` on balls of radius at most `R₀`,
weak solutions `u ∈ W^{1,p}_0(Ω)` and `w ∈ W^{1,r}_0(Ω)` with the same datum `F ∈ Lʳ(Ω)` have the
same value and gradient: both are solutions in `W^{1,s}_0(Ω)` for `s = min (min p r) 2`. -/
private theorem exists_forall_value_ae_eq_and_gradient_ae_eq {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ r)] (hp : 1 < p) (hr : 1 < r) (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u : W1p0 volume Omega p} {w : W1p0 volume Omega r} {R₀ lam Lam : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      Lam ≤ ratio * lam → AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp F r (volume.restrict (Omega : Set E)) →
      (∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient (u : W1p volume Omega p) x) = -∫ x in Omega, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      (∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient (w : W1p volume Omega r) x) = -∫ x in Omega, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      W1p.value (w : W1p volume Omega r) =ᵐ[volume.restrict (Omega : Set E)]
          W1p.value (u : W1p volume Omega p) ∧
        W1p.gradient (w : W1p volume Omega r) =ᵐ[volume.restrict (Omega : Set E)]
          W1p.gradient (u : W1p volume Omega p) := by
  obtain ⟨s, hs⟩ : ∃ s, s = min (min p r) 2 := ⟨_, rfl⟩
  have hs1 : 1 < s := hs ▸ lt_min (lt_min hp hr) ENNReal.one_lt_two
  have hsp : s ≤ p := hs ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hsr : s ≤ r := hs ▸ (min_le_left _ _).trans (min_le_right _ _)
  have : Fact (1 ≤ s) := ⟨hs1.le⟩
  have : s.HolderConjugate s.conjExponent := .conjExponent hs1.le
  have : Fact (1 ≤ s.conjExponent) := ⟨ENNReal.HolderConjugate.one_le s.conjExponent s⟩
  obtain ⟨δ, hδ, huniq⟩ :=
    eq_of_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat_of_le_mul (n := n)
      (q := s.conjExponent) hs1 (hs ▸ min_le_right _ _) ratio
  refine ⟨δ, hδ, fun {Omega a F u w R₀ lam Lam} hb ha hratio ham hR₀ hflat hosc hF hu hw => ?_⟩
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hFs := hF.mono_exponent hsr
  have heq : W1p.ofExponentLE hsr (w : W1p volume Omega r) =
      W1p.ofExponentLE hsp (u : W1p volume Omega p) := by
    simpa only [W1p0.coe_ofExponentLEL] using congrArg Subtype.val
      (huniq hb ha hratio ham hR₀ hflat hosc
        (forall_energyFormIntegral_ofExponentLEL_eq hsr ha ham hFs hw)
        (forall_energyFormIntegral_ofExponentLEL_eq hsp ha ham hFs hu))
  constructor
  · rw [← W1p.coeFn_value_ofExponentLE hsr, heq, W1p.coeFn_value_ofExponentLE]
  · rw [← W1p.coeFn_gradient_ofExponentLE hsr, heq, W1p.coeFn_gradient_ofExponentLE]

/-- **Existence with the estimate above `2`.** For `2 < r < ∞` the solution in `H¹₀(Ω)` with datum
`F ∈ Lʳ(Ω)` has its gradient in `Lʳ(Ω)`, with the estimate of
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat_of_le_mul`, and it lies in
`W^{1,r}_0(Ω)` by the exterior density of Reifenberg-flat sets. -/
private theorem exists_forall_testFunction_and_eLpNorm_le_of_two_lt {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : 2 < r) (hr_top : r ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {R₀ lam Lam : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      Lam ≤ ratio * lam → AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      ∀ F : E → E, MemLp F r (volume.restrict (Omega : Set E)) →
        ∃ w : W1p0 volume Omega r,
          (∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
            (W1p.gradient (w : W1p volume Omega r) x) =
              -∫ x in Omega, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) ∧
          eLpNorm (W1p.gradient (w : W1p volume Omega r)) r (volume.restrict (Omega : Set E)) ≤
            C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm F r (volume.restrict (Omega : Set E)) / ENNReal.ofReal lam := by
  obtain ⟨C, δ, hδ, hreg⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat_of_le_mul (n := n) hr hr_top ratio
  refine ⟨C, min δ (1 / 2), lt_min hδ (by norm_num),
    fun {Omega a R₀ lam Lam} hb ha hratio ham hR₀ hflat hosc F hF => ?_⟩
  have hfin : volume (Omega : Set E) ≠ ⊤ := hb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
  have hF2 := hF.mono_exponent hr.le
  obtain ⟨v, hv⟩ := ha.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top ham hfin hF2
  obtain ⟨hmem, hle⟩ := hreg (G := -F) (u := v) ha hratio ham hfin
    (fun z => by simp only [hv z, Pi.neg_apply, inner_neg_left, integral_neg]) hR₀
    (hflat.mono (min_le_left _ _) le_rfl)
    (forall_exists_uniformlyEllipticOn_and_setAverage_le_of_le ha.pos.le (min_le_left _ _) hosc)
    hF.neg
  have hδ1 : min δ (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨w, hw0, -, hw⟩ :=
    W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff hr_top hb
      (pow_pos (div_pos (sub_pos.2 hδ1) four_pos) _) (mul_pos two_pos hR₀)
      (fun z hz ρ hρ hρR => hflat.mul_measureReal_ball_le_measureReal_ball_diff_of_notMem volume
        (lt_min hδ (by norm_num)).le hδ1 hz hρ hρR) v.property hmem
  refine ⟨⟨w, hw0⟩, fun φ => ?_, ?_⟩
  · -- The equation of `v`, tested against `φ`.
    have hvφ := (ha.forall_energyFormIntegral_eq_iff_forall_testFunction (q := 2) ham hF2
      (v : W1p volume Omega 2)).1 (fun z => by
        rw [energyFormIntegral_jetField_eq_setIntegral, ← energyFormH1_zero_zero_eq_setIntegral,
          hv z]) φ
    rw [← hvφ]
    refine integral_congr_ae ?_
    filter_upwards [hw] with x hx
    rw [hx]
  · rwa [eLpNorm_congr_ae hw, ← eLpNorm_neg F]

/-- **Existence with the estimate, `1 < r < ∞`.** The cases `r ≤ 2` and `r > 2` are
`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat_of_le_mul` (in
the `TauCeti.PDE` namespace) and the preceding theorem. -/
private theorem exists_forall_testFunction_and_eLpNorm_le {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : 1 < r) (hr_top : r ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {R₀ lam Lam : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      Lam ≤ ratio * lam → AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      ∀ F : E → E, MemLp F r (volume.restrict (Omega : Set E)) →
        ∃ w : W1p0 volume Omega r,
          (∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
            (W1p.gradient (w : W1p volume Omega r) x) =
              -∫ x in Omega, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) ∧
          eLpNorm (W1p.gradient (w : W1p volume Omega r)) r (volume.restrict (Omega : Set E)) ≤
            C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm F r (volume.restrict (Omega : Set E)) / ENNReal.ofReal lam := by
  rcases le_or_gt r 2 with hr2 | hr2
  · have : r.HolderConjugate r.conjExponent := .conjExponent hr.le
    have : Fact (1 ≤ r.conjExponent) := ⟨ENNReal.HolderConjugate.one_le r.conjExponent r⟩
    obtain ⟨C, δ, hδ, hex⟩ :=
      exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat_of_le_mul
        (n := n) (q := r.conjExponent) hr hr2 ratio
    refine ⟨C, δ, hδ, fun hb ha hratio ham hR₀ hflat hosc F hF => ?_⟩
    obtain ⟨w, hw, hle⟩ := hex ha hratio ham hb.measure_lt_top.ne hR₀ hflat hosc F hF
    exact ⟨w, (ha.forall_energyFormIntegral_eq_iff_forall_testFunction ham hF _).1 hw, hle⟩
  · exact exists_forall_testFunction_and_eLpNorm_le_of_two_lt hr2 hr_top ratio

/-- **Global `W^{1,r}` regularity of `W^{1,p}` solutions on Reifenberg-flat domains.** Let
`1 < p ≤ ∞` and `1 < r < ∞`, and fix `ratio`. There are constants `C` and `δ > 0`, depending only on
`n`, `p`, `r` and `ratio`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be open, bounded and
`(δ, R₀)`-Reifenberg flat for some `R₀ > 0`. Let `a` be measurable and uniformly elliptic on `Ω`
with constants `λ ≤ Λ ≤ ratio · λ`, with mean oscillation at most `δ λ` relative to `Ω` on every
ball `B` of radius at most `R₀`: some constant matrix `A_B`, uniformly elliptic on `Ω` with the same
constants, has `⨍_B 1_Ω ‖a - A_B‖ ≤ δ λ`. Let `u ∈ W^{1,p}_0(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`, that is `∫_Ω ⟪∇φ, a ∇u⟫ = -∫_Ω ⟪F, ∇φ⟫` for every test function `φ`, with
`F ∈ Lʳ(Ω; ℝ^{n+1})`. Then `u` lies in `W^{1,r}_0(Ω)`: some `w ∈ W^{1,r}_0(Ω)` has its value and
gradient, and

`‖∇u‖_{Lʳ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lʳ(Ω)} / λ`.

For `p < 2` the solution is not assumed to have finite energy. For `r = p` this is the a priori
estimate for every weak solution in `W^{1,p}_0(Ω)`. -/
theorem exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_isReifenbergFlat {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : 1 < p) (hr : 1 < r) (hr_top : r ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u : W1p0 volume Omega p} {R₀ lam Lam : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      Lam ≤ ratio * lam → AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp F r (volume.restrict (Omega : Set E)) →
      (∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient (u : W1p volume Omega p) x) = -∫ x in Omega, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      ∃ w : W1p0 volume Omega r,
        W1p.value (w : W1p volume Omega r) =ᵐ[volume.restrict (Omega : Set E)]
            W1p.value (u : W1p volume Omega p) ∧
          W1p.gradient (w : W1p volume Omega r) =ᵐ[volume.restrict (Omega : Set E)]
            W1p.gradient (u : W1p volume Omega p) ∧
          eLpNorm (W1p.gradient (u : W1p volume Omega p)) r (volume.restrict (Omega : Set E)) ≤
            C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm F r (volume.restrict (Omega : Set E)) / ENNReal.ofReal lam := by
  obtain ⟨C, δ₁, hδ₁, hex⟩ :=
    exists_forall_testFunction_and_eLpNorm_le (n := n) hr hr_top ratio
  obtain ⟨δ₂, hδ₂, hae⟩ := exists_forall_value_ae_eq_and_gradient_ae_eq (n := n) hp hr ratio
  refine ⟨C, min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun {Omega a F u R₀ lam Lam} hb ha hratio ham hR₀ hflat hosc hF hu => ?_⟩
  -- The solution in `W^{1,r}_0(Ω)` with datum `F` agrees with `u`.
  obtain ⟨w, hw, hle⟩ := hex hb ha hratio ham hR₀ (hflat.mono (min_le_left _ _) le_rfl)
    (forall_exists_uniformlyEllipticOn_and_setAverage_le_of_le ha.pos.le (min_le_left _ _) hosc)
    F hF
  obtain ⟨hval, hgrad⟩ := hae hb ha hratio ham hR₀ (hflat.mono (min_le_right _ _) le_rfl)
    (forall_exists_uniformlyEllipticOn_and_setAverage_le_of_le ha.pos.le (min_le_right _ _) hosc)
    hF hu hw
  exact ⟨w, hval, hgrad, eLpNorm_congr_ae hgrad ▸ hle⟩

/-- **Well-posedness of the Dirichlet problem on Reifenberg-flat domains, `1 < p < ∞`.** Let
`1 < p < ∞` and fix `ratio`. There is `δ > 0`, depending only on `n`, `p` and `ratio`, with the
following property. Let `Ω ⊆ ℝ^{n+1}` be open, bounded and `(δ, R₀)`-Reifenberg flat for some
`R₀ > 0`, and let `a` be as in
`TauCeti.PDE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_isReifenbergFlat`. For every
`F ∈ Lᵖ(Ω; ℝ^{n+1})` the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has exactly one weak
solution `u ∈ W^{1,p}_0(Ω)`. That theorem with `r = p` gives its estimate, for `δ` below the
thresholds of both theorems. -/
theorem existsUnique_forall_testFunction_eq_divergence_of_isReifenbergFlat {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {R₀ lam Lam : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      Lam ≤ ratio * lam → AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp F p (volume.restrict (Omega : Set E)) →
      ∃! u : W1p0 volume Omega p, ∀ φ : 𝓓(Omega, ℝ),
        ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
          (W1p.gradient (u : W1p volume Omega p) x) = -∫ x in Omega, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ := by
  obtain ⟨_, δ₁, hδ₁, hex⟩ :=
    exists_forall_testFunction_and_eLpNorm_le (n := n) hp hp_top ratio
  obtain ⟨δ₂, hδ₂, hae⟩ := exists_forall_value_ae_eq_and_gradient_ae_eq (n := n) hp hp ratio
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun {Omega a F R₀ lam Lam} hb ha hratio ham hR₀ hflat hosc hF => ?_⟩
  obtain ⟨u, hu, -⟩ := hex hb ha hratio ham hR₀ (hflat.mono (min_le_left _ _) le_rfl)
    (forall_exists_uniformlyEllipticOn_and_setAverage_le_of_le ha.pos.le (min_le_left _ _) hosc)
    F hF
  refine ⟨u, hu, fun w hw => Subtype.ext (W1p.ext_value (Lp.ext ?_))⟩
  exact (hae hb ha hratio ham hR₀ (hflat.mono (min_le_right _ _) le_rfl)
    (forall_exists_uniformlyEllipticOn_and_setAverage_le_of_le ha.pos.le (min_le_right _ _) hosc)
    hF hu hw).1

end PDE

end TauCeti
