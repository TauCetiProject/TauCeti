/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.Parabolic.NonsymmetricCoefficient
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Prod

/-!
# Improved regularity for the parabolic Dirichlet problem with inverse-coercive coefficients

Let `Ω ⊆ ℝⁿ` be open and let

`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u`

where every `a(t, ·)`, `t ∈ [t₀, t₁]`, not necessarily symmetric, is uniformly elliptic on `Ω` in
the almost-everywhere inverse-coercive sense (`TauCeti.PDE.IsUniformlyEllipticAE`) with constants
`λ, Λ`, and `b`, `c` are jointly measurable in `(t, x)` with `‖b(t, ·)‖ ≤ β` and `|c(t, ·)| ≤ γ`
almost everywhere on `Ω` for almost every `t`. No bound is assumed at every point of `Ω`, as is
natural for coefficients in `L^∞`. Under such hypotheses the weak solutions of

`∂ₜu + L(t) u = f` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, `u(t₀) = u₀`

exist and are unique (`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`,
`TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`). This file shows that if
moreover `a` is Lipschitz in time, `f = F ∈ L²(t₀, t₁; L²(Ω))` and `u₀ ∈ H¹₀(Ω)`, the solution has
improved regularity:

* for symmetric `a`, with no regularity in `x`,
  `u ∈ L^∞(t₀, t₁; H¹₀(Ω))` and `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`;
* for `a` Lipschitz in `x` uniformly in `t`, symmetric or not, also
  `u ∈ L²(t₀, t₁; H²_loc(Ω))`;

in both cases with bounds by the data whose constants depend on `a` only through `λ, Λ` and the
Lipschitz constants.

## The argument

These are the theorems of `TauCeti.Analysis.PDE.Parabolic.DirichletProblem` and
`TauCeti.Analysis.PDE.Parabolic.NonsymmetricCoefficient`, proved there for coefficients bounded at
every point of `Ω`, with the pointwise operator-bound predicate
`TauCeti.PDE.UniformlyEllipticOn`, whose upper constant enters their bounds. The energy form of
`L(t)` only sees the coefficients almost everywhere. So `b` and `c` can be changed for almost every
`t` on a null subset of `Ω`, keeping joint a.e. strong measurability in `(t, x)`, so that their
bounds hold at every point with the same constants
(`MeasureTheory.AEStronglyMeasurable.exists_uncurry_forall_mem_norm_le`), and `a(t, ·)` can be
changed on a null set at each time so that it satisfies the operator bound at every point of `Ω`
with the same constants (`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`).
Where `a` is Lipschitz in `x`, it satisfies the operator bound at every point of `Ω` without any
change (`TauCeti.PDE.IsUniformlyEllipticAE.uniformlyEllipticOn_of_continuousOn`).

## Main declarations

All are in the namespace `TauCeti.PDE.IsUniformlyEllipticAE`.

* `exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz`: the
  time-regularity estimate for symmetric `a`.
* `exists_forall_norm_sq_add_integral_le_and_integral_norm_sq_le_of_lipschitz`: the improved
  regularity estimate for `a` Lipschitz in `x` and `t`.
* `exists_hasWeakLineDerivOn_memLp_top_and_lowerOrder_eq_restrictL_of_lipschitz`: existence of
  solutions with improved regularity.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.3, Theorem 5, for improved
  regularity.
* S. Armstrong and J. Kempe, *Formalization of De Giorgi–Nash–Moser theory in Lean*,
  arXiv:2604.05984, for the inverse-coercive convention.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Matrix NNReal

namespace TauCeti.PDE.IsUniformlyEllipticAE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
  W1p0.instStrongDualNormedAddCommGroup W1p0.instStrongDualNormedSpace

section

variable {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
  {t₀ t₁ lam Lam beta gamma : ℝ}

/-! ### Improved regularity -/

/-- **The time-regularity estimate for the parabolic Dirichlet problem for symmetric
inverse-coercive coefficients** (Evans, §7.1.3, Theorem 5, there for time-independent coefficients).
Let `L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u` on `[t₀, t₁]`, `t₀ ≤ t₁`, where for
every `t ∈ [t₀, t₁]` the principal coefficient `a(t, ·)` is measurable, inverse-coercive on `Ω` with
constants `λ, Λ` and symmetric almost everywhere, and `a` is Lipschitz in time with constant `L`:
`|ηᵀ (a(t, x) - a(s, x)) ξ| ≤ L |t - s| ‖η‖ ‖ξ‖` for almost every `x ∈ Ω`. Let `b` and `c` be
jointly measurable on `(t₀, t₁) × Ω`, with `‖b(t, ·)‖ ≤ β` and `|c(t, ·)| ≤ γ` almost everywhere on
`Ω` for almost every `t`. Let `u` be a weak solution of `∂ₜu + L(t) u = F` in `(t₀, t₁) × Ω`,
`u = 0` on `(t₀, t₁) × ∂Ω`, with forcing `F ∈ L²(t₀, t₁; L²(Ω))`, whose continuous `L²(Ω)`-valued
representative starts at `u₀ ∈ H¹₀(Ω)`. Then the `L²(Ω)`-valued map `t ↦ u(t)` has a weak time
derivative `d = ∂ₜu ∈ L²(t₀, t₁; L²(Ω))`, which represents `u'` through the `L²(Ω)` pairing, and
for almost every `t ∈ (t₀, t₁)`

`(λ/2) ‖u(t)‖²_{H¹} + ∫_{t₀}^{t₁} ‖∂ₜu‖²_{L²}`
`  ≤ 2 e^{2 L₊ T / λ} ((Λ + λ/2) ‖u₀‖²_{H¹} + 2 ‖F‖² + 2 K² I)`,

where `T = t₁ - t₀`, `L₊ = max L 0`, `‖F‖² = ∫_{t₀}^{t₁} ‖F‖²_{L²}`, `K = |β| + |γ| + λ/2`, and
`I = (λ/2)⁻¹ e^{2κT} (‖u₀‖²_{H¹} + (λ/2)⁻¹ ‖F‖²)` with `κ = λ/2 + |γ| + β²/(2λ)`. In particular
`u ∈ L^∞(t₀, t₁; H¹₀(Ω))`. No regularity of `a` in space is needed. -/
theorem exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz
    {L : ℝ} (ht : t₀ ≤ t₁)
    (ha : ∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega))
    (hell : ∀ t ∈ Icc t₀ t₁,
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hsymm : ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega, (a t x).IsSymm)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖)
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, ‖c t x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀) :
    ∃ d : ℝ → Lp ℝ 2 (mu.restrict Omega), MemLp d 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ (fun t => W1p0.valueL (u t)) d 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v = ⟪d t, W1p0.valueL v⟫_ℝ) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
        lam / 2 * ‖u t‖ ^ 2 + (∫ s in Ioo t₀ t₁, ‖d s‖ ^ 2) ≤
          2 * Real.exp (2 * max L 0 * (t₁ - t₀) / lam) *
            ((Lam + lam / 2) * ‖u₀‖ ^ 2 + 2 * (∫ s in Ioo t₀ t₁, ‖F s‖ ^ 2) +
              2 * (|beta| + |gamma| + lam / 2) ^ 2 * ((lam / 2)⁻¹ *
                Real.exp (2 * (lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) * (t₁ - t₀)) *
                  (‖u₀‖ ^ 2 + (lam / 2)⁻¹ * ∫ s in Ioo t₀ t₁, ‖F s‖ ^ 2))) := by
  -- Change `b` and `c` jointly in `(t, x)`.
  obtain ⟨b', hb', hb'_bound, hbb'⟩ := hb.exists_uncurry_forall_mem_norm_le hb_bound
  obtain ⟨c', hc', hc'_bound, hcc'⟩ := hc.exists_uncurry_forall_mem_norm_le hc_bound
  -- Change `a(t, ·)` on a null set at every `t ∈ [t₀, t₁]`; the hypotheses on `a` are stated at
  -- each time, so no joint measurability is needed.
  have hex (t : ℝ) : ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ, t ∈ Icc t₀ t₁ →
      a t =ᵐ[mu.restrict Omega] a' ∧
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' lam Lam := by
    by_cases htI : t ∈ Icc t₀ t₁
    · obtain ⟨a', haa', ha'⟩ := (hell t htI).exists_ae_eq_uniformlyEllipticOn
      exact ⟨a', fun _ ↦ ⟨haa', ha'.mono_set (subset_univ _)⟩⟩
    · exact ⟨0, fun h ↦ absurd h htI⟩
  choose a' ha' using hex
  refine
    PDE.exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz
    ht (fun t ht ↦ (ha t ht).congr (ha' t ht).1) (fun t ht ↦ (ha' t ht).2) (fun t ht ↦ ?_)
    (fun s hs t ht ↦ ?_) hb' hc' hb'_bound hc'_bound hF h hu hu' ?_ hw hae h₀
  · filter_upwards [hsymm t ht, (ha' t ht).1] with x hx hax using hax ▸ hx
  · filter_upwards [hLip s hs t ht, (ha' s hs).1, (ha' t ht).1] with x hx hs ht
    rwa [← hs, ← ht]
  · filter_upwards [heq, hbb', hcc', ae_restrict_mem measurableSet_Ioo] with t h h₂ h₃ ht v
    rw [← energyFormH1_congr_ae (ha' t (Ioo_subset_Icc_self ht)).1 h₂ h₃, h v]

end

/-- **The improved regularity estimate for the parabolic Dirichlet problem for inverse-coercive
coefficients** (Evans, §7.1.3, Theorem 5, in its interior form, for time-dependent and not
necessarily symmetric coefficients). Fix `λ, Λ, β, γ`, Lipschitz constants `K` in space and `L` in
time, a length `T` and `δ > 0`. There is a constant `C`, depending only on these numbers and on the
dimension `n`, with the following property. Let
`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u` on `[t₀, t₁]`, `t₀ ≤ t₁ ≤ t₀ + T`, where
for every `t ∈ [t₀, t₁]` the principal coefficient `a(t, ·)` is inverse-coercive on `Ω` with
constants `λ, Λ` and `K`-Lipschitz on `Ω` in the operator norm of the bilinear forms, and `a` is
Lipschitz in time with constant `L`. Let `b` and `c` be jointly measurable on `(t₀, t₁) × Ω`, with
`‖b(t, ·)‖ ≤ β` and `|c(t, ·)| ≤ γ` almost everywhere on `Ω` for almost every `t`. Let `u` be a weak
solution of `∂ₜu + L(t) u = F` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, with forcing
`F ∈ L²(t₀, t₁; L²(Ω))`, whose continuous `L²(Ω)`-valued representative starts at `u₀ ∈ H¹₀(Ω)`.
Then `u` has a weak time derivative `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`, with

`ess sup_t ‖u(t)‖²_{H¹} + ∫_{t₀}^{t₁} ‖∂ₜu‖²_{L²} ≤ C (‖u₀‖²_{H¹} + ∫_{t₀}^{t₁} ‖F‖²_{L²})`,

and on every open `V` whose `δ`-thickening is contained in `Ω` it lies in `L²(t₀, t₁; H²(V))`, with

`∫_{t₀}^{t₁} ‖u‖²_{W^{2,2}(V)} ≤ C (‖u₀‖²_{H¹} + ∫_{t₀}^{t₁} ‖F‖²_{L²})`.

No symmetry of `a`, no regularity of `∂Ω`, no boundedness of `Ω` or `V` and no sign condition on
`c` is needed. -/
theorem exists_forall_norm_sq_add_integral_le_and_integral_norm_sq_le_of_lipschitz
    (lam Lam beta gamma L T : ℝ) (K : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : ℝ → EuclideanSpace ℝ ι → ℝ⦄
      ⦃t₀ t₁ : ℝ⦄ ⦃F : ℝ → Lp ℝ 2 (mu.restrict Omega)⦄
      ⦃u₀ : W1p0 mu Omega 2⦄ ⦃u : ℝ → W1p0 mu Omega 2⦄ ⦃u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)⦄
      ⦃w : ℝ → Lp ℝ 2 (mu.restrict Omega)⦄, t₀ ≤ t₁ → t₁ - t₀ ≤ T →
      (∀ t ∈ Icc t₀ t₁,
        IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam) →
      (∀ t ∈ Icc t₀ t₁, LipschitzOnWith K (fun x => matrixBilinearForm (a t x)) Omega) →
      (∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
        ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖) →
      AEStronglyMeasurable (Function.uncurry b)
        ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)) →
      AEStronglyMeasurable (Function.uncurry c)
        ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
        ∀ᵐ x ∂mu.restrict Omega, ‖b t x‖ ≤ beta) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
        ∀ᵐ x ∂mu.restrict Omega, ‖c t x‖ ≤ gamma) →
      MemLp F 2 (volume.restrict (Ioo t₀ t₁)) →
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
        (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
          (W1p0.valueL (u t))) u' 1 →
      MemLp u 2 (volume.restrict (Ioo t₀ t₁)) → MemLp u' 2 (volume.restrict (Ioo t₀ t₁)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
          ⟪F t, W1p0.valueL v⟫_ℝ) →
      ContinuousOn w (Icc t₀ t₁) →
      (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w →
      w t₀ = W1p0.valueL u₀ →
      (∃ d : ℝ → Lp ℝ 2 (mu.restrict Omega), MemLp d 2 (volume.restrict (Ioo t₀ t₁)) ∧
        HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ (fun t => W1p0.valueL (u t)) d 1 ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
          u' t v = ⟪d t, W1p0.valueL v⟫_ℝ) ∧
        ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ‖u t‖ ^ 2 + (∫ s in Ioo t₀ t₁, ‖d s‖ ^ 2) ≤
          C * (‖u₀‖ ^ 2 + ∫ s in Ioo t₀ t₁, ‖F s‖ ^ 2)) ∧
      ∀ ⦃V : Opens (EuclideanSpace ℝ ι)⦄
        (hΩ : Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega),
        ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
            Wkp.lowerOrder 1 (U t) = W1p.restrictL (SetLike.coe_subset_coe.mp
              ((Metric.self_subset_thickening hδ _).trans hΩ)) (u t : W1p mu Omega 2)) ∧
          ∫ t in Ioo t₀ t₁, ‖U t‖ ^ 2 ≤ C * (‖u₀‖ ^ 2 + ∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ :=
    PDE.exists_forall_norm_sq_add_integral_le_and_integral_norm_sq_le_of_lipschitz
      (ι := ι) lam Lam beta gamma L T K hδ
  refine ⟨C, hC, fun mu _ Omega a b c t₀ t₁ F u₀ u u' w ht hT hell hK hLip hb hc hb_bound hc_bound
    hF hd hu hu' heq hw hae h₀ ↦ ?_⟩
  obtain ⟨b', hb', hb'_bound, hbb'⟩ := hb.exists_uncurry_forall_mem_norm_le hb_bound
  obtain ⟨c', hc', hc'_bound, hcc'⟩ := hc.exists_uncurry_forall_mem_norm_le hc_bound
  refine h mu ht hT (fun t ht ↦ (hell t ht).uniformlyEllipticOn_of_continuousOn Omega.isOpen
    subset_rfl subset_closure (hK t ht).continuousOn) hK hLip hb' hc' hb'_bound hc'_bound hF hd hu
    hu' ?_ hw hae h₀
  filter_upwards [heq, hbb', hcc'] with t h h₂ h₃ v
  rw [← energyFormH1_congr_ae .rfl h₂ h₃, h v]

/-- **Existence with improved regularity for the parabolic Dirichlet problem for inverse-coercive
coefficients** (Evans, §7.1.3, Theorem 5, in its interior form, for time-dependent and not
necessarily symmetric coefficients). Let
`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u`, where every `a(t, ·)`, `t ∈ [t₀, t₁]`, is
inverse-coercive on `Ω` with constants `λ, Λ` and `K`-Lipschitz on `Ω` in the operator norm of the
bilinear forms, `a` is `L`-Lipschitz in time, and `b`, `c` are jointly measurable, with
`‖b(t, ·)‖ ≤ β` and `|c(t, ·)| ≤ γ` almost everywhere on `Ω` for almost every `t`. For every
`F ∈ L²(t₀, t₁; L²(Ω))` and `u₀ ∈ H¹₀(Ω)` the problem `∂ₜu + L(t) u = F` in `(t₀, t₁) × Ω`, `u = 0`
on `(t₀, t₁) × ∂Ω`, `u(t₀) = u₀`, has a weak solution
`u ∈ L^∞(t₀, t₁; H¹₀(Ω)) ∩ L²(t₀, t₁; H²_loc(Ω))` with `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`. The weak solution
is unique (`TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`), and its
norms in these spaces are bounded by the data
(`exists_forall_norm_sq_add_integral_le_and_integral_norm_sq_le_of_lipschitz`, in the same
namespace). -/
theorem exists_hasWeakLineDerivOn_memLp_top_and_lowerOrder_eq_restrictL_of_lipschitz
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {t₀ t₁ lam Lam beta gamma L : ℝ} {K : ℝ≥0} {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
    (ht : t₀ < t₁)
    (hell : ∀ t ∈ Icc t₀ t₁,
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hK : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith K (fun x => matrixBilinearForm (a t x)) Omega)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖)
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ᵐ x ∂mu.restrict Omega, ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ᵐ x ∂mu.restrict Omega, ‖c t x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    (u₀ : W1p0 mu Omega 2) :
    ∃ u : ℝ → W1p0 mu Omega 2, ∃ d w : ℝ → Lp ℝ 2 (mu.restrict Omega),
      MemLp u ⊤ (volume.restrict (Ioo t₀ t₁)) ∧ MemLp d 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ (fun t => W1p0.valueL (u t)) d 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, ⟪d t, W1p0.valueL v⟫_ℝ +
        energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
          ⟪F t, W1p0.valueL v⟫_ℝ) ∧
      ContinuousOn w (Icc t₀ t₁) ∧
      (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w ∧ w t₀ = W1p0.valueL u₀ ∧
      ∀ ⦃V : Opens (EuclideanSpace ℝ ι)⦄, IsCompact (closure (V : Set (EuclideanSpace ℝ ι))) →
        ∀ hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega,
        ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), Wkp.lowerOrder 1 (U t) =
            W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ))
              (u t : W1p mu Omega 2) := by
  obtain ⟨b', hb', hb'_bound, hbb'⟩ := hb.exists_uncurry_forall_mem_norm_le hb_bound
  obtain ⟨c', hc', hc'_bound, hcc'⟩ := hc.exists_uncurry_forall_mem_norm_le hc_bound
  obtain ⟨u, d, w, hu, hd, hdd, heq, h⟩ :=
    PDE.exists_hasWeakLineDerivOn_memLp_top_and_lowerOrder_eq_restrictL_of_lipschitz ht
      (fun t ht ↦ (hell t ht).uniformlyEllipticOn_of_continuousOn Omega.isOpen subset_rfl
        subset_closure (hK t ht).continuousOn) hK hLip hb' hc' hb'_bound hc'_bound hF u₀
  refine ⟨u, d, w, hu, hd, hdd, ?_, h⟩
  filter_upwards [heq, hbb', hcc'] with t h h₂ h₃ v
  rw [energyFormH1_congr_ae .rfl h₂ h₃, h v]

end TauCeti.PDE.IsUniformlyEllipticAE
