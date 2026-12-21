/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.HyperplaneReflection
public import TauCeti.Analysis.PDE.Regularity.HolderContinuity
import TauCeti.Analysis.PDE.Regularity.InverseCoercive.LowerOrder

/-!
# De Giorgi's Hölder estimate up to a flat boundary

Let `H = {x | c₀ < ⟪x, ν⟫}` be an open half-space in `ℝⁿ`, `n ≥ 1`, let `ρ` be the reflection in
its boundary hyperplane, and let `U` be an open set with `ρ U ⊆ U`, such as a ball centred on the
hyperplane. Let `a` be measurable and uniformly elliptic with constants `λ, Λ` on the part of `U`
in the closed half-space, and let `u ∈ H¹(U)` vanish on `U ∖ H` and solve

`-∂ᵢ(aⁱʲ ∂ⱼu) = 0` in `U ∩ H`

weakly. So `u` is a weak solution on `U ∩ H` with zero boundary values on the flat part
`U ∩ ∂H` of the boundary. This file proves that `u` is Hölder continuous up to that flat part,
with De Giorgi's exponent `α` and constants depending only on a bound `ratio` for the ellipticity
ratio `Λ / λ`, the dimension and the normalization of the Haar measure
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL`). The same
holds for `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu = 0` with a bounded measurable drift `‖b‖ ≤ β`, on scales `R`
with `βR/λ` bounded
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_drift`).
Every estimate in this file is uniform over all `λ > 0` with `Λ ≤ ratio · λ`: the equations are
invariant under dividing the coefficients and the data by `λ`, and the lower-order coefficients
and the data enter only through `βR/λ`, `γR²/λ` and the data norms divided by `λ`.

With data, the Hölder exponent is limited only by De Giorgi's exponent `α₀` of the homogeneous
equation and by the Morrey gains of the data, as in the interior. For
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` with bounded measurable `‖b‖ ≤ β`, `|c| ≤ γ`, `c ≥ 0`,
`f ∈ L² ∩ Lʳ(U ∩ H)`, `r > 1`, `r > n/2`, and `F ∈ L² ∩ L^q(U ∩ H; ℝⁿ)`, `q > 2`, `q > n`, every
`0 < α < α₀` with `α ≤ 2 - n/r` and `α ≤ 1 - n/q` is a Hölder exponent of `u` up to the flat
part, on scales `R` with `βR/λ` bounded, by
`exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_lowerOrder_add_divergence`.
The cases without lower-order terms are the theorems for the datum `f + ∂ᵢFⁱ`
(`exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_of_memLp_add_divergence`),
for `f` alone
(`exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_of_memLp`, where only
`2 - n/r` limits `α`) and for `F` alone
(`exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_of_memLp_divergence`,
where only `1 - n/q` does).
The divergence datum is what subtracting boundary values produces: if `u = g` on the flat part
of the boundary, then `u - g` vanishes there and solves the equation with the extra datum
`∂ᵢ(aⁱʲ ∂ⱼg)`.

More precisely, for the homogeneous equation the precise representative of the odd reflection
`w = u - u ∘ ρ` is `α`-Hölder on every set `K` whose closed `R`-thickening lies in `U`, with
constant `C R^(-α - n/2) ‖w‖_{L²(U)}`, and `w` agrees with `u` on `U ∩ H`
(`TauCeti.W1p.value_sub_compHyperplaneReflectionL_ae`). With lower-order terms and both data the
constant is
`C R^(-α) (1 + γR²/λ) (R^(-n/2) ‖w‖_{L²(U)} + (R^(2 - n/r) ‖f‖_{Lʳ} + R^(1 - n/q) ‖F‖_{L^q}) / λ)`,
with the norms of `f` and `F` taken on `U ∩ H`.
The set `K` may meet the hyperplane: this is a boundary estimate, not an interior one.

## The argument

By the reflection principle for divergence-form equations
(`TauCeti.PDE.energyFormH1_reflectPrincipal_sub_compHyperplaneReflectionL`), `w` is a weak
solution on all of `U` of `-∂ᵢ(a'ⁱʲ ∂ⱼw) = 0` with the reflected coefficient `a'`, which is
measurable and uniformly elliptic with the same constants `λ, Λ`
(`TauCeti.PDE.UniformlyEllipticOn.reflectPrincipal`). A drift `b` is reflected to `R b(ρ x)`
below the hyperplane, which keeps the bound `‖b‖ ≤ β` (`TauCeti.PDE.norm_reflectDrift_le`). The
reflected coefficient is also uniformly elliptic in the inverse-coercive sense, with constants
`λ, Λ²/λ` (`TauCeti.PDE.UniformlyEllipticOn.isUniformlyEllipticAE`), whose ratio is at most
`ratio²`. So De Giorgi's interior theorem under inverse-coercive ellipticity
(`TauCeti.PDE.IsUniformlyEllipticAE.exists_holderOnWith_preciseRepresentative_lowerOrder`), whose
constants depend only on a bound for that ratio, applies to `w` on `U`. The reflected coefficients
are merely measurable and bounded, which is all that theorem needs.

The data are reflected too. A zeroth-order coefficient `c` is reflected to `c(ρ x)` below the
hyperplane, which keeps the bound `|c| ≤ γ` and the sign `c ≥ 0`
(`TauCeti.PDE.norm_reflectDensity_le`, `TauCeti.PDE.reflectDensity_nonneg`). A right-hand side
`f` is reflected oddly: `w` solves the reflected equation on `U` with right-hand side
`x ↦ 1_H f x - 1_H f (ρ x)`
(`energyFormH1_reflectPrincipal_sub_compHyperplaneReflectionL_eq_setIntegral_sub_setIntegral`),
whose `Lʳ(U)` norm is at most `2 ‖f‖_{Lʳ(U ∩ H)}`. A divergence
datum `F` is reflected to the field equal to `F` on `H` and to `-R F(ρ x)` on the other side,
where `R` is the linear part of `ρ`: testing `F` against the gradient of `φ - φ ∘ ρ` on `U ∩ H`
is testing this field against the gradient of `φ` on `U`
(`TauCeti.W1p0.setIntegral_inner_gradient_restrictSubCompHyperplaneReflectionL`). Its `L^q(U)`
norm is at most `2 ‖F‖_{L^q(U ∩ H)}`, since `R` is an isometry
(`TauCeti.memLp_indicator_sub_indicator_linearIsometry_comp_hyperplaneReflection`).
De Giorgi's interior theorem with lower-order terms and the datum `f + ∂ᵢFⁱ` under
inverse-coercive ellipticity (in the `TauCeti.PDE.IsUniformlyEllipticAE` namespace,
`exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence`) then applies to `w`
on `U`, with the same exponents.

The theorems without lower-order terms are its cases `b = 0`, `c = 0`. Among them, the theorem
with a right-hand side `f` alone is the case `F = 0` for a divergence exponent `q` large enough
that `1 - n/q ≥ α`, and the theorem with a divergence datum alone is the case `f = 0` with `r = q`,
so that no separate exponent `r` enters the constants.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.24 and 8.29 (interior and global Hölder estimates for weak solutions).
* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino 3 (1957), 25–43.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace InnerProductSpace TauCeti.MeasureTheory
open scoped NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- **De Giorgi's theorem with a drift up to a flat boundary.** Let `n ≥ 1` be the dimension, fix
a bound `ratio` for the ellipticity ratio and a bound `σ` for `βR/λ`. There are `α ∈ (0, 1]` and
`C > 0`, depending only on `ratio`, `σ`, the dimension and the normalization of the additive Haar
measure `mu`, such that the following holds. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `ρ` be
the reflection in the hyperplane `∂H` and let `U` be open with `ρ U ⊆ U`. Let `a` and `b` be
measurable on `U ∩ H`, with `a` uniformly elliptic with constants `λ, Λ`, `Λ ≤ ratio · λ`, and
`‖b‖ ≤ β` on the part of `U` in the closed half-space `{x | c₀ ≤ ⟪x, ν⟫}`. Let `u ∈ H¹(U)` vanish
on `U ∖ H` and let its restriction to `U ∩ H` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu = 0`.
If the closed `R`-thickening of a set `K` lies in `U` and `βR ≤ σλ`, then the precise
representative of the odd reflection `w = u - u ∘ ρ`, which agrees with `u` on `U ∩ H`, is
Hölder continuous on `K` with exponent `α` and constant `C R^(-α - n/2) ‖w‖_{L²(U)}`. -/
theorem exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_drift
    [Nonempty ι] (ratio σ : ℝ) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ}
      {U H : Opens (EuclideanSpace ℝ ι)} {ν : EuclideanSpace ℝ ι} {c₀ : ℝ}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {beta : ℝ}
      {u : W1p mu U 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ∀ hU : MapsTo (hyperplaneReflection ν c₀) U U,
      UniformlyEllipticOn {x | x ∈ U ∧ c₀ ≤ ⟪x, ν⟫_ℝ} a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict (U ⊓ H)) →
      AEStronglyMeasurable b (mu.restrict (U ⊓ H)) →
      (∀ x ∈ {x | x ∈ U ∧ c₀ ≤ ⟪x, ν⟫_ℝ}, ‖b x‖ ≤ beta) →
      (∀ᵐ x ∂mu.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 mu (U ⊓ H) 2,
        energyFormH1 a b 0 (W1p.restrictL (inf_le_left : U ⊓ H ≤ U) u)
          (v : W1p mu (U ⊓ H) 2) = 0) →
      0 < R → Metric.cthickening R K ⊆ (U : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ y in U, W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU
            u) y ^ 2 ∂mu))).toNNReal α
          (preciseRepresentative mu
            (W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU u))) K := by
  obtain ⟨α, C, hα, hα1, hC, hhol⟩ :=
    IsUniformlyEllipticAE.exists_holderOnWith_preciseRepresentative_lowerOrder (mu := mu)
      (ratio ^ 2) σ
  refine ⟨α, C, hα, hα1, hC,
    fun {lam Lam U H ν c₀ a b beta u K R} hν hH hU ha hratio ham hbm hb hu0 hu hR hRK hβR => ?_⟩
  have ha' : UniformlyEllipticOn (U : Set (EuclideanSpace ℝ ι)) (reflectPrincipal ν c₀ a) lam
      Lam := ha.reflectPrincipal hν hU
  have hae := ha'.isUniformlyEllipticAE (mu := mu) U.isOpen.measurableSet.nullMeasurableSet
  have ham' := aestronglyMeasurable_reflectPrincipal hν hH hU ham
  have hbm' := aestronglyMeasurable_reflectDrift hν hH hU hbm
  have hb' : ∀ x ∈ (U : Set (EuclideanSpace ℝ ι)), ‖reflectDrift ν c₀ b x‖ ≤ beta :=
    fun x hx => norm_reflectDrift_le hν hb hU hx
  -- The odd reflection solves the reflected equation on all of `U`.
  have hw : ∀ φ : W1p0 mu U 2, energyFormH1 (reflectPrincipal ν c₀ a) (reflectDrift ν c₀ b) 0
      (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU u) (φ : W1p mu U 2) = 0 := by
    intro φ
    have h := energyFormH1_reflectPrincipal_sub_compHyperplaneReflectionL hν hH hU
      (memLp_energyIntegrand_reflectPrincipal (c := 0) (gamma := 0) hν hH hU ha ham hbm
        aestronglyMeasurable_const hb (fun _ _ => by simp)) hu0
      (ℓ := 0) (fun v => by rw [zero_apply]; exact hu v) φ
    rwa [reflectDensity_zero] at h
  simpa only [zero_mul, zero_div, add_zero, mul_one] using
    hhol (gamma := 0) hae (ha'.sq_div_le_sq_mul_of_le_mul hratio) ham' hbm'
      aestronglyMeasurable_const hb' (fun _ _ => by simp) (fun _ _ => le_rfl) hw hR hRK hβR

/-- **De Giorgi's theorem up to a flat boundary.** Let `n ≥ 1` be the dimension and fix a bound
`ratio` for the ellipticity ratio. There are `α ∈ (0, 1]` and `C > 0`, depending only on `ratio`,
the dimension and the normalization of the additive Haar measure `mu`, such that the following
holds. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `ρ` be the reflection in the hyperplane `∂H`
and let `U` be open with `ρ U ⊆ U`. Let `a` be measurable on `U ∩ H` and uniformly elliptic with
constants `λ, Λ`, `Λ ≤ ratio · λ`, on the part of `U` in the closed half-space
`{x | c₀ ≤ ⟪x, ν⟫}`. Let `u ∈ H¹(U)` vanish on `U ∖ H` and let its restriction to `U ∩ H` be a
weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = 0`. If the closed `R`-thickening of a set `K` lies in `U`, then
the precise representative of the odd reflection `w = u - u ∘ ρ`, which agrees with `u` on
`U ∩ H`, is Hölder continuous on `K` with exponent `α` and constant `C R^(-α - n/2) ‖w‖_{L²(U)}`.
This is the case `b = 0` of
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_drift`. -/
theorem exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL [Nonempty ι]
    (ratio : ℝ) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ}
      {U H : Opens (EuclideanSpace ℝ ι)} {ν : EuclideanSpace ℝ ι} {c₀ : ℝ}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {u : W1p mu U 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ∀ hU : MapsTo (hyperplaneReflection ν c₀) U U,
      UniformlyEllipticOn {x | x ∈ U ∧ c₀ ≤ ⟪x, ν⟫_ℝ} a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict (U ⊓ H)) →
      (∀ᵐ x ∂mu.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 mu (U ⊓ H) 2,
        energyFormH1 a 0 0 (W1p.restrictL (inf_le_left : U ⊓ H ≤ U) u)
          (v : W1p mu (U ⊓ H) 2) = 0) →
      0 < R → Metric.cthickening R K ⊆ (U : Set (EuclideanSpace ℝ ι)) →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ y in U, W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU
            u) y ^ 2 ∂mu))).toNNReal α
          (preciseRepresentative mu
            (W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU u))) K := by
  obtain ⟨α, C, hα, hα1, hC, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_drift (mu := mu)
      (ι := ι) ratio 0
  exact ⟨α, C, hα, hα1, hC, fun hν hH hU ha hratio ham hu0 hu hR hRK =>
    hhol (beta := 0) hν hH hU ha hratio ham aestronglyMeasurable_const (fun _ _ => by simp) hu0 hu
      hR hRK (by simp)⟩

omit [DecidableEq ι] in
/-- The data of the reflected equation, as real numbers: if `‖g‖_{Lᵖ(U ∩ H)} = ‖f‖_{Lᵖ(U ∩ H)}`
is finite, then `x ↦ 1_H f x - 1_H g (ρ x)` has `Lᵖ(U)` norm at most `2 ‖f‖_{Lᵖ(U ∩ H)}`. -/
private theorem toReal_eLpNorm_indicator_sub_indicator_comp_le {E : Type*}
    [NormedAddCommGroup E] {U H : Opens (EuclideanSpace ℝ ι)} {ν : EuclideanSpace ℝ ι} {c₀ : ℝ}
    (hU : MapsTo (hyperplaneReflection ν c₀) U U) {p : ENNReal} (hp : 1 ≤ p)
    {f g : EuclideanSpace ℝ ι → E} (hf : MemLp f p (mu.restrict (U ⊓ H)))
    (hgf : eLpNorm g p (mu.restrict (U ⊓ H)) = eLpNorm f p (mu.restrict (U ⊓ H))) :
    (eLpNorm (fun x => (H : Set (EuclideanSpace ℝ ι)).indicator f x -
      (H : Set (EuclideanSpace ℝ ι)).indicator g (hyperplaneReflection ν c₀ x)) p
        (mu.restrict U)).toReal ≤ 2 * (eLpNorm f p (mu.restrict (U ⊓ H))).toReal := by
  have h := eLpNorm_indicator_sub_indicator_comp_hyperplaneReflection_le (μ := mu) (f := f)
    (g := g) hp H.isOpen.measurableSet U.isOpen.measurableSet hU
  rw [hgf, ← two_mul] at h
  rw [← ENNReal.toReal_ofNat, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf.eLpNorm_ne_top) h

/-- Absorbing the reflected data into the constant of a Hölder estimate: if `s ≤ 2 s'`, then
`K L M (A + s / λ) ≤ 2 K L M (A + s' / λ)` for `K L M ≥ 0`, `A ≥ 0` and `λ > 0`. -/
private theorem mul_mul_mul_add_div_le_two_mul_mul_mul_mul_add_div {K L M A s s' lam : ℝ}
    (hKLM : 0 ≤ K * L * M) (hA : 0 ≤ A) (hlam : 0 < lam) (hs : s ≤ 2 * s') :
    K * L * M * (A + s / lam) ≤ 2 * K * L * M * (A + s' / lam) := by
  have h : s / lam ≤ 2 * (s' / lam) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs hlam.le
  calc K * L * M * (A + s / lam) ≤ K * L * M * (2 * (A + s' / lam)) :=
        mul_le_mul_of_nonneg_left (by linarith) hKLM
    _ = 2 * K * L * M * (A + s' / lam) := by ring

/-- **De Giorgi's theorem with lower-order terms and a right-hand side `f + ∂ᵢFⁱ` up to a flat
boundary.** Let `n ≥ 1` be the dimension and fix a bound `ratio` for the ellipticity ratio. There is
an exponent `α₀ ∈ (0, 1]`, depending only on `ratio`, `n` and the normalization of the additive Haar
measure `mu`, with the following property. Let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, fix
a bound `σ` for `βR/λ`, and let `0 < α < α₀` with `α ≤ 2 - n/r` and `α ≤ 1 - n/q`. There is `C > 0`,
depending only on these quantities, such that the following holds. Let `H = {x | c₀ < ⟪x, ν⟫}` with
`ν ≠ 0`, let `ρ` be the reflection in the hyperplane `∂H` and let `U` be open with `ρ U ⊆ U`. Let
`a`, `b` and `c` be measurable on `U ∩ H`, with `a` uniformly elliptic with constants `λ, Λ`,
`Λ ≤ ratio · λ`, `‖b‖ ≤ β`, `|c| ≤ γ` and `0 ≤ c` on the part of `U` in the closed half-space
`{x | c₀ ≤ ⟪x, ν⟫}`, and let `f ∈ L²(U ∩ H) ∩ Lʳ(U ∩ H)` and `F ∈ L²(U ∩ H; ℝⁿ) ∩ L^q(U ∩ H; ℝⁿ)`.
Let `u ∈ H¹(U)` vanish on `U ∖ H` and let its restriction to `U ∩ H` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`, that is `a(u, v) = ∫_{U ∩ H} f v - ∫_{U ∩ H} ⟪F, ∇v⟫` for
every `v ∈ H¹₀(U ∩ H)`, where `a(·, ·)` is the energy form of `a`, `b` and `c`. If the closed
`R`-thickening of a set `K` lies in `U` and `βR ≤ σλ`, then the precise representative of the odd
reflection `w = u - u ∘ ρ`, which agrees with `u` on `U ∩ H`, is Hölder continuous on `K` with
exponent `α` and constant

`C R^(-α) (1 + γR²/λ) (R^(-n/2) ‖w‖_{L²(U)} + (R^(2 - n/r) ‖f‖_{Lʳ} + R^(1 - n/q) ‖F‖_{L^q}) / λ)`,

where the norms of `f` and `F` are taken on `U ∩ H`.

The set `K` may meet the hyperplane, so this is an estimate up to the flat part of the boundary
of `U ∩ H`, on which `u` vanishes. The lower-order coefficients enter only through the
dimensionless `βR/λ` and `γR²/λ`, each datum enters with its own Morrey gain, and these gains and
De Giorgi's exponent `α₀`, which depends neither on `r`, `q` nor `σ`, are the only limits on the
Hölder exponent, exactly as in the interior theorem
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence`. The
constants are uniform over all `λ > 0` with `Λ ≤ ratio · λ`. -/
theorem
  exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_lowerOrder_add_divergence
    [Nonempty ι] (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ (σ : ℝ) {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {U H : Opens (EuclideanSpace ℝ ι)}
      {ν : EuclideanSpace ℝ ι} {c₀ : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu U 2}
      {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ∀ hU : MapsTo (hyperplaneReflection ν c₀) U U,
      UniformlyEllipticOn {x | x ∈ U ∧ c₀ ≤ ⟪x, ν⟫_ℝ} a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict (U ⊓ H)) →
      AEStronglyMeasurable b (mu.restrict (U ⊓ H)) →
      AEStronglyMeasurable c (mu.restrict (U ⊓ H)) →
      (∀ x ∈ {x | x ∈ U ∧ c₀ ≤ ⟪x, ν⟫_ℝ}, ‖b x‖ ≤ beta) →
      (∀ x ∈ {x | x ∈ U ∧ c₀ ≤ ⟪x, ν⟫_ℝ}, ‖c x‖ ≤ gamma) →
      (∀ x ∈ {x | x ∈ U ∧ c₀ ≤ ⟪x, ν⟫_ℝ}, 0 ≤ c x) →
      MemLp f 2 (mu.restrict (U ⊓ H)) → MemLp f r (mu.restrict (U ⊓ H)) →
      MemLp F 2 (mu.restrict (U ⊓ H)) → MemLp F q (mu.restrict (U ⊓ H)) →
      (∀ᵐ x ∂mu.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 mu (U ⊓ H) 2,
        energyFormH1 a b c (W1p.restrictL (inf_le_left : U ⊓ H ≤ U) u)
          (v : W1p mu (U ⊓ H) 2) =
            ∫ x in U ⊓ H, f x * W1p.value (v : W1p mu (U ⊓ H) 2) x ∂mu -
              ∫ x in U ⊓ H, ⟪F x, W1p.gradient (v : W1p mu (U ⊓ H) 2) x⟫_ℝ ∂mu) →
      0 < R → Metric.cthickening R K ⊆ (U : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (1 + gamma * R ^ 2 / lam) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) *
            √(∫ y in U, W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀
              hU u) y ^ 2 ∂mu) + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
                (eLpNorm f r (mu.restrict (U ⊓ H))).toReal + R ^ (1 - (Fintype.card ι : ℝ) / q) *
                  (eLpNorm F q (mu.restrict (U ⊓ H))).toReal) / lam)).toNNReal α
          (preciseRepresentative mu
            (W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU u))) K := by
  -- De Giorgi's interior theorem under inverse-coercive ellipticity, at the ratio `ratio ^ 2`.
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
  IsUniformlyEllipticAE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence
    (mu := mu) (ratio ^ 2)
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn σ {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hhol⟩ := hhol hr.le hrn hq hqn σ hα hαα₀ hαr hαq
  refine ⟨2 * C, by positivity, fun {lam Lam U H ν c₀ a b c beta gamma f F u K R} hν hH hU ha
    hratio ham hbm hcm hb hc hc0 hf2 hfr hF2 hFq hu0 hu hR hRK hβR => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact holderOnWith_empty _ _ _
  have ha' := ha.reflectPrincipal hν hU
  have hlam := ha'.pos
  -- The bound `γ` is nonnegative, since it bounds the reflected coefficient at a point of `K`.
  have hgamma : 0 ≤ gamma := (norm_nonneg _).trans
    (norm_reflectDensity_le hν hc hU (hRK (Metric.self_subset_cthickening K hx₁)))
  -- The data of the reflected equation: the odd reflection `g` of `f`, and the field `G`, equal
  -- to `F` on `H` and to `-R F(ρ x)` on the other side, where `R` is the linear part of `ρ`.
  let g : EuclideanSpace ℝ ι → ℝ := fun x => (H : Set (EuclideanSpace ℝ ι)).indicator f x -
    (H : Set (EuclideanSpace ℝ ι)).indicator f (hyperplaneReflection ν c₀ x)
  let G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x =>
    (H : Set (EuclideanSpace ℝ ι)).indicator F x -
      (H : Set (EuclideanSpace ℝ ι)).indicator (fun y => (ℝ ∙ ν)ᗮ.reflection (F y))
        (hyperplaneReflection ν c₀ x)
  have hgf := toReal_eLpNorm_indicator_sub_indicator_comp_le hU (by exact_mod_cast hr.le) hfr
    (g := f) rfl
  obtain ⟨hGm, hGF'⟩ := memLp_indicator_sub_indicator_linearIsometry_comp_hyperplaneReflection
    (μ := mu) (by exact_mod_cast (one_lt_two.trans hq).le) H.isOpen.measurableSet
    U.isOpen.measurableSet hU (ℝ ∙ ν)ᗮ.reflection.toLinearIsometry hFq
  have hGF := (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hFq.eLpNorm_ne_top)
    hGF').trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat])
  -- The odd reflection solves the reflected equation on all of `U`.
  have hw : ∀ v : W1p0 mu U 2,
      energyFormH1 (reflectPrincipal ν c₀ a) (reflectDrift ν c₀ b) (reflectDensity ν c₀ c)
        (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU u) (v : W1p mu U 2) =
          ∫ x in U, g x * W1p.value (v : W1p mu U 2) x ∂mu -
            ∫ x in U, ⟪G x, W1p.gradient (v : W1p mu U 2) x⟫_ℝ ∂mu :=
    energyFormH1_reflectPrincipal_sub_compHyperplaneReflectionL_eq_setIntegral_sub_setIntegral
      hν hH hU (memLp_energyIntegrand_reflectPrincipal hν hH hU ha ham hbm hcm hb hc) hu0 hf2
      hF2 hu
  -- The constant: the reflected data have at most twice the norms of `f` and `F`.
  refine (hhol (ha'.isUniformlyEllipticAE U.isOpen.measurableSet.nullMeasurableSet)
    (ha'.sq_div_le_sq_mul_of_le_mul hratio) (aestronglyMeasurable_reflectPrincipal hν hH hU ham)
    (aestronglyMeasurable_reflectDrift hν hH hU hbm)
    (aestronglyMeasurable_reflectDensity hν hH hU hcm)
    (fun x hx => norm_reflectDrift_le hν hb hU hx) (fun x hx => norm_reflectDensity_le hν hc hU hx)
    (fun x hx => reflectDensity_nonneg hν hc0 hU hx)
    (memLp_indicator_sub_indicator_comp_hyperplaneReflection H.isOpen.measurableSet
      U.isOpen.measurableSet hU hfr hfr) hGm hw hR hRK hβR).mono_const (Real.toNNReal_le_toNNReal
      (mul_mul_mul_add_div_le_two_mul_mul_mul_mul_add_div (by positivity) (by positivity) hlam
        ?_))
  have hr0 : 0 ≤ R ^ (2 - (Fintype.card ι : ℝ) / r) := by positivity
  have hq0 : 0 ≤ R ^ (1 - (Fintype.card ι : ℝ) / q) := by positivity
  linarith [mul_le_mul_of_nonneg_left hgf hr0, mul_le_mul_of_nonneg_left hGF hq0]

/-- **De Giorgi's theorem with a right-hand side `f + ∂ᵢFⁱ` up to a flat boundary.** Let `n ≥ 1` be
the dimension and fix a bound `ratio` for the ellipticity ratio. There is an exponent `α₀ ∈ (0, 1]`,
depending only on `ratio`, `n` and the normalization of the additive Haar measure `mu`, with the
following property. Let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let `0 < α < α₀` with
`α ≤ 2 - n/r` and `α ≤ 1 - n/q`. There is `C > 0`, depending only on these quantities, such that the
following holds. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `ρ` be the reflection in the
hyperplane `∂H` and let `U` be open with `ρ U ⊆ U`. Let `a` be measurable on `U ∩ H` and uniformly
elliptic with constants `λ, Λ`, `Λ ≤ ratio · λ`, on the part of `U` in the closed half-space
`{x | c₀ ≤ ⟪x, ν⟫}`, and let `f ∈ L²(U ∩ H) ∩ Lʳ(U ∩ H)` and `F ∈ L²(U ∩ H; ℝⁿ) ∩ L^q(U ∩ H; ℝⁿ)`.
Let `u ∈ H¹(U)` vanish on `U ∖ H` and let its restriction to `U ∩ H` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ`, that is `a(u, v) = ∫_{U ∩ H} f v - ∫_{U ∩ H} ⟪F, ∇v⟫` for every
`v ∈ H¹₀(U ∩ H)`. If the closed `R`-thickening of a set `K` lies in `U`, then the precise
representative of the odd reflection `w = u - u ∘ ρ`, which agrees with `u` on `U ∩ H`, is Hölder
continuous on `K` with exponent `α` and constant

`C R^(-α) (R^(-n/2) ‖w‖_{L²(U)} + (R^(2 - n/r) ‖f‖_{Lʳ(U ∩ H)} + R^(1 - n/q) ‖F‖_{L^q}) / λ)`,

where `‖F‖_{L^q}` is the norm of `F` in `L^q(U ∩ H)`.

The set `K` may meet the hyperplane, so this is an estimate up to the flat part of the boundary
of `U ∩ H`, on which `u` vanishes. Each datum enters with its own Morrey gain, `2 - n/r` and
`1 - n/q`, and these gains and De Giorgi's exponent `α₀` are the only limits on the Hölder
exponent. This is the case `b = 0`, `c = 0` of
`exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_lowerOrder_add_divergence`.
-/
theorem
    exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_of_memLp_add_divergence
    [Nonempty ι] (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {U H : Opens (EuclideanSpace ℝ ι)}
      {ν : EuclideanSpace ℝ ι} {c₀ : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu U 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ∀ hU : MapsTo (hyperplaneReflection ν c₀) U U,
      UniformlyEllipticOn {x | x ∈ U ∧ c₀ ≤ ⟪x, ν⟫_ℝ} a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict (U ⊓ H)) →
      MemLp f 2 (mu.restrict (U ⊓ H)) → MemLp f r (mu.restrict (U ⊓ H)) →
      MemLp F 2 (mu.restrict (U ⊓ H)) → MemLp F q (mu.restrict (U ⊓ H)) →
      (∀ᵐ x ∂mu.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 mu (U ⊓ H) 2,
        energyFormH1 a 0 0 (W1p.restrictL (inf_le_left : U ⊓ H ≤ U) u)
          (v : W1p mu (U ⊓ H) 2) =
            ∫ x in U ⊓ H, f x * W1p.value (v : W1p mu (U ⊓ H) 2) x ∂mu -
              ∫ x in U ⊓ H, ⟪F x, W1p.gradient (v : W1p mu (U ⊓ H) 2) x⟫_ℝ ∂mu) →
      0 < R → Metric.cthickening R K ⊆ (U : Set (EuclideanSpace ℝ ι)) →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ y in U, W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU
            u) y ^ 2 ∂mu) + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (U ⊓ H))).toReal + R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict (U ⊓ H))).toReal) / lam)).toNNReal α
          (preciseRepresentative mu
            (W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU u))) K :=
  (exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_lowerOrder_add_divergence
    (mu := mu) ratio).imp fun _ ⟨hα₀, hα₀1, hhol⟩ => by
      refine ⟨hα₀, hα₀1, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
      obtain ⟨C, hC, hhol⟩ := hhol hr hrn hq hqn 0 hα hαα₀ hαr hαq
      refine ⟨C, hC, fun hν hH hU ha hratio ham hf2 hfr hF2 hFq hu0 hu hR hRK => ?_⟩
      have h := hhol (b := 0) (c := 0) (beta := 0) (gamma := 0) hν hH hU ha hratio ham
        aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ => by simp)
        (fun _ _ => by simp) (fun _ _ => le_rfl) hf2 hfr hF2 hFq hu0 hu hR hRK (by simp)
      simp only [zero_mul, zero_div, add_zero, mul_one] at h
      exact h

/-- **De Giorgi's theorem with a right-hand side up to a flat boundary.** Let `n ≥ 1` be the
dimension and fix a bound `ratio` for the ellipticity ratio. There is an exponent `α₀ ∈ (0, 1]`,
depending only on `ratio`, `n` and the normalization of the additive Haar measure `mu`, with the
following property. Let `r > 1` with `r > n/2`, and let `0 < α < α₀` with `α ≤ 2 - n/r`. There is
`C > 0`, depending only on these quantities, such that the following holds. Let
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `ρ` be the reflection in the hyperplane `∂H` and let `U`
be open with `ρ U ⊆ U`. Let `a` be measurable on `U ∩ H` and uniformly elliptic with constants
`λ, Λ`, `Λ ≤ ratio · λ`, on the part of `U` in the closed half-space `{x | c₀ ≤ ⟪x, ν⟫}`, and let
`f ∈ L²(U ∩ H) ∩ Lʳ(U ∩ H)`. Let `u ∈ H¹(U)` vanish on `U ∖ H` and let its restriction to `U ∩ H` be
a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f`, that is `a(u, v) = ∫_{U ∩ H} f v` for every `v ∈ H¹₀(U ∩ H)`.
If the closed `R`-thickening of a set `K` lies in `U`, then the precise representative of the odd
reflection `w = u - u ∘ ρ`, which agrees with `u` on `U ∩ H`, is Hölder continuous on `K` with
exponent `α` and constant

`C R^(-α) (R^(-n/2) ‖w‖_{L²(U)} + R^(2 - n/r) ‖f‖_{Lʳ(U ∩ H)} / λ)`.

The set `K` may meet the hyperplane, so this is an estimate up to the flat part of the boundary
of `U ∩ H`, on which `u` vanishes. The Hölder exponent is limited only by De Giorgi's exponent
`α₀` and the Morrey gain `2 - n/r`. This is the case `F = 0` of
`exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_of_memLp_add_divergence`.
-/
theorem exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_of_memLp
    [Nonempty ι] (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r →
    ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ → (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {U H : Opens (EuclideanSpace ℝ ι)}
      {ν : EuclideanSpace ℝ ι} {c₀ : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {u : W1p mu U 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ∀ hU : MapsTo (hyperplaneReflection ν c₀) U U,
      UniformlyEllipticOn {x | x ∈ U ∧ c₀ ≤ ⟪x, ν⟫_ℝ} a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict (U ⊓ H)) →
      MemLp f 2 (mu.restrict (U ⊓ H)) → MemLp f r (mu.restrict (U ⊓ H)) →
      (∀ᵐ x ∂mu.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 mu (U ⊓ H) 2,
        energyFormH1 a 0 0 (W1p.restrictL (inf_le_left : U ⊓ H ≤ U) u)
          (v : W1p mu (U ⊓ H) 2) =
            ∫ x in U ⊓ H, f x * W1p.value (v : W1p mu (U ⊓ H) 2) x ∂mu) →
      0 < R → Metric.cthickening R K ⊆ (U : Set (EuclideanSpace ℝ ι)) →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ y in U, W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU
            u) y ^ 2 ∂mu) + R ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (U ⊓ H))).toReal / lam)).toNNReal α
          (preciseRepresentative mu
            (W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU u))) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_of_memLp_add_divergence
      (mu := mu) ratio
  refine ⟨α₀, hα₀, hα₀1, fun {r} hr hrn {α} hα hαα₀ hαr => ?_⟩
  -- The case `F = 0` of the theorem with both data, for a divergence exponent `q` whose Morrey
  -- gain `1 - n/q` is at least `α`, which exists since `α < 1`.
  obtain ⟨q, hq2, hqn, hαq⟩ := exists_le_one_sub_div (Nat.cast_nonneg (Fintype.card ι))
    (NNReal.coe_pos.2 hα) (by linarith)
  obtain ⟨C, hC, hhol⟩ := hhol hr hrn hq2 hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun hν hH hU ha hratio ham hf2 hfr hu0 hu hR hRK => ?_⟩
  simpa only [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero] using
    hhol (F := 0) hν hH hU ha hratio ham hf2 hfr MemLp.zero MemLp.zero hu0
      (fun v => by rw [hu v]; simp only [Pi.zero_apply, inner_zero_left, integral_zero, sub_zero])
      hR hRK

/-- **De Giorgi's theorem with a right-hand side in divergence form up to a flat boundary.** Let
`n ≥ 1` be the dimension and fix a bound `ratio` for the ellipticity ratio. There is an exponent
`α₀ ∈ (0, 1]`, depending only on `ratio`, `n` and the normalization of the additive Haar measure
`mu`, with the following property. Let `q > 2` with `q > n`, and let `0 < α < α₀` with
`α ≤ 1 - n/q`. There is `C > 0`, depending only on these quantities, such that the following holds.
Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `ρ` be the reflection in the hyperplane `∂H` and let
`U` be open with `ρ U ⊆ U`. Let `a` be measurable on `U ∩ H` and uniformly elliptic with constants
`λ, Λ`, `Λ ≤ ratio · λ`, on the part of `U` in the closed half-space `{x | c₀ ≤ ⟪x, ν⟫}`, and let
`F ∈ L²(U ∩ H; ℝⁿ) ∩ L^q(U ∩ H; ℝⁿ)`. Let `u ∈ H¹(U)` vanish on `U ∖ H` and let its restriction to
`U ∩ H` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`, that is `a(u, v) = -∫_{U ∩ H} ⟪F, ∇v⟫` for
every `v ∈ H¹₀(U ∩ H)`. If the closed `R`-thickening of a set `K` lies in `U`, then the precise
representative of the odd reflection `w = u - u ∘ ρ`, which agrees with `u` on `U ∩ H`, is Hölder
continuous on `K` with exponent `α` and constant

`C R^(-α) (R^(-n/2) ‖w‖_{L²(U)} + R^(1 - n/q) ‖F‖_{L^q(U ∩ H)} / λ)`.

The set `K` may meet the hyperplane, so this is an estimate up to the flat part of the boundary
of `U ∩ H`, on which `u` vanishes. The Hölder exponent is limited only by De Giorgi's exponent
`α₀` and the Morrey gain `1 - n/q`. This is the case `f = 0`, `r = q` of
`exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_of_memLp_add_divergence`.
-/
theorem exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_of_memLp_divergence
    [Nonempty ι] (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {q : ℝ≥0}, 2 < (q : ℝ) → (Fintype.card ι : ℝ) < q →
    ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {U H : Opens (EuclideanSpace ℝ ι)}
      {ν : EuclideanSpace ℝ ι} {c₀ : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu U 2}
      {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ∀ hU : MapsTo (hyperplaneReflection ν c₀) U U,
      UniformlyEllipticOn {x | x ∈ U ∧ c₀ ≤ ⟪x, ν⟫_ℝ} a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict (U ⊓ H)) →
      MemLp F 2 (mu.restrict (U ⊓ H)) → MemLp F q (mu.restrict (U ⊓ H)) →
      (∀ᵐ x ∂mu.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 mu (U ⊓ H) 2,
        energyFormH1 a 0 0 (W1p.restrictL (inf_le_left : U ⊓ H ≤ U) u)
          (v : W1p mu (U ⊓ H) 2) =
            -∫ x in U ⊓ H, ⟪F x, W1p.gradient (v : W1p mu (U ⊓ H) 2) x⟫_ℝ ∂mu) →
      0 < R → Metric.cthickening R K ⊆ (U : Set (EuclideanSpace ℝ ι)) →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ y in U, W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU
            u) y ^ 2 ∂mu) + R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (U ⊓ H))).toReal / lam)).toNNReal α
          (preciseRepresentative mu
            (W1p.value (u - W1p.compHyperplaneReflectionL ENNReal.ofNat_ne_top ν c₀ hU u))) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_sub_compHyperplaneReflectionL_of_memLp_add_divergence
      (mu := mu) ratio
  refine ⟨α₀, hα₀, hα₀1, fun {q} hq hqn {α} hα hαα₀ hαq => ?_⟩
  -- The case `f = 0`, `r = q` of the theorem with both data.
  obtain ⟨C, hC, hhol⟩ := hhol (r := q) (by exact_mod_cast one_lt_two.trans hq) (by linarith) hq
    hqn hα hαα₀ (by linarith) hαq
  refine ⟨C, hC, fun hν hH hU ha hratio ham hF2 hFq hu0 hu hR hRK => ?_⟩
  simpa only [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, zero_add] using
    hhol (f := 0) hν hH hU ha hratio ham MemLp.zero MemLp.zero hF2 hFq hu0
      (fun v => by rw [hu v]; simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub]) hR hRK

end PDE

end TauCeti
