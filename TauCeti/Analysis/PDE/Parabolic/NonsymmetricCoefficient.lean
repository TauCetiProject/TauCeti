/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.InteriorRegularity
import TauCeti.Analysis.Calculus.FDeriv.RowDivergence
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Antisymmetric
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Instances.Matrix

/-!
# Improved regularity for parabolic equations with nonsymmetric principal coefficients

Let `Ω ⊆ ℝⁿ` be open and let `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` have coefficients independent of
time, with `a` inverse-coercive on `Ω` (`TauCeti.PDE.IsUniformlyEllipticAE`) but not necessarily
symmetric, and `b`, `c` measurable and essentially bounded on `Ω`. Let `u` be a weak solution of

`∂ₜu + L u = F` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, `u(t₀) = u₀`,

with `F ∈ L²(t₀, t₁; L²(Ω))` and `u₀ ∈ H¹₀(Ω)`. Write `aₛ = (a + aᵀ) / 2` for the symmetric part of
`a` (`TauCeti.PDE.coefficientSymmetricPart`), so that `a - aₛ = (a - aᵀ) / 2` is its antisymmetric
part. This file proves the improved regularity of Evans, §7.1.3, Theorem 5, without assuming `a`
symmetric, when `a - aₛ` is Lipschitz on `Ω`:

* `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`, and `u` has a representative continuous on `[t₀, t₁]` with values in
  `H¹₀(Ω)` starting at `u₀`, so `u ∈ L^∞(t₀, t₁; H¹₀(Ω))`
  (`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith`);
* if moreover `aₛ` is locally Lipschitz on `Ω`, then `u ∈ L²(t₀, t₁; H²_loc(Ω))`: on every open
  `V` whose closure is compact and contained in `Ω`, `u ∈ L²(t₀, t₁; H²(V))`
  (`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith`).

Both hypotheses hold for `a` Lipschitz on `Ω`, with the same Lipschitz constant
(`LipschitzOnWith.matrixBilinearForm_sub_coefficientSymmetricPart` and
`LipschitzOnWith.matrixBilinearForm_coefficientSymmetricPart`). For `a` symmetric on `Ω` the first
is trivial (`a - aₛ = 0`), and the statements reduce to
`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm` and
`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_isSymm`, the `H²` one still requiring `a`
locally Lipschitz. As there, no regularity of `∂Ω`, no boundedness of `Ω` and no sign condition
on `c` is needed.

The same holds for coefficients depending on time,
`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u`, when `a` is Lipschitz in time,
`|ηᵀ (a(t, x) - a(s, x)) ξ| ≤ L |t - s| ‖η‖ ‖ξ‖` (as when `∂ₜa` is bounded), every
`a(t, ·) - aₛ(t, ·)` is Lipschitz on `Ω` with one constant, and `b`, `c` are jointly measurable and
essentially bounded on `Ω`:

* `∂ₜu ∈ L²(t₀, t₁; L²(Ω))` and `u ∈ L^∞(t₀, t₁; H¹₀(Ω))`
  (`exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith_of_lipschitz`);
* if moreover every `aₛ(t, ·)` is locally Lipschitz on `Ω`, uniformly in time, then
  `u ∈ L²(t₀, t₁; H²_loc(Ω))`
  (`exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith_of_lipschitz`).

These are the time-dependent theorems
`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm_of_lipschitz` and
`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_isSymm_of_lipschitz` without the symmetry of
`a`.

## Estimates in terms of the data

Both conclusions are quantitative. Let every `a(t, ·)`, `t ∈ [t₀, t₁]`, be inverse-coercive on `Ω`
with constants `λ, Λ` and `K`-Lipschitz in space, let `a` be `L`-Lipschitz in time, and let
`‖b‖ ≤ β`, `|c| ≤ γ` almost everywhere, and `t₁ - t₀ ≤ T`. Then

`ess sup_t ‖u(t)‖²_{H¹} + ∫ ‖∂ₜu‖²_{L²} ≤ C (‖u₀‖²_{H¹} + ∫ ‖F‖²_{L²})` and
`∫ ‖u‖²_{W^{2,2}(V)} ≤ C (‖u₀‖²_{H¹} + ∫ ‖F‖²_{L²})`

for every open `V` whose `δ`-thickening lies in `Ω`, with one constant `C` depending only on `n`,
`λ`, `Λ`, `β`, `γ`, `K`, `L`, `T` and `δ`
(`exists_forall_norm_sq_add_integral_le_and_integral_norm_sq_le_of_lipschitz`), so the sum of the
three terms on the left is at most `2 C (‖u₀‖²_{H¹} + ∫ ‖F‖²_{L²})`. For such
coefficients the weak solution with these properties exists for all data `u₀ ∈ H¹₀(Ω)` and
`F ∈ L²(t₀, t₁; L²(Ω))`
(`exists_hasWeakLineDerivOn_memLp_top_and_lowerOrder_eq_restrictL_of_lipschitz`). The constants are
explicit, and need only the antisymmetric part of `a` to be Lipschitz on all of `Ω`, in

* `exists_hasWeakLineDerivOn_and_ae_mul_norm_sq_add_integral_le_of_lipschitzOnWith_of_lipschitz` for
  `∂ₜu` and `ess sup_t ‖u(t)‖_{H¹}`;
* `exists_memLp_lowerOrder_eq_restrictL_and_integral_norm_sq_le_of_lipschitzOnWith_of_lipschitz` for
  the `L²(H²)` norm.

The upper constant `Λ` in them is that of the symmetric part `aₛ`, which is at most the
inverse-coercive constant of `a` and also at most an operator bound of `a`. They are the constants
for symmetric coefficients with the drift bound `β` replaced by `β + n² N`, where `N` is the
Lipschitz constant of `a - aₛ`.

## The argument

The second energy estimate, which gives `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`, tests the equation against `∂ₜu`,
and it needs the symmetry of the principal part: `∫ a ∇u · ∇∂ₜu` is `(1/2) d/dt ∫ a ∇u · ∇u` only
for symmetric `a`. The antisymmetric part `a - aₛ` is a drift: for `a - aₛ` with Lipschitz entries
and bounded row divergence `gᵢ = ∑ⱼ ∂ⱼ (a - aₛ)ᵢⱼ`, `∫ (a - aₛ) ∇u · ∇v = ∫ ⟪g, ∇u⟫ v` on
`H¹(Ω) × H¹₀(Ω)` (`TauCeti.PDE.energyFormH1_eq_of_transpose_eq_neg`). Rademacher's theorem gives `g`
almost everywhere, and the Lipschitz constant `N` of `a - aₛ` bounds it by `n² N`. So `u` is a weak
solution of the equation with the symmetric principal coefficient `aₛ`, which is inverse-coercive
with the same constants (`TauCeti.PDE.IsUniformlyEllipticAE.coefficientSymmetricPart`), the bounded
drift `b + g` and the same `c` (`TauCeti.PDE.exists_energyFormH1_eq_coefficientSymmetricPart`), and
the theorems for symmetric coefficients apply to it.

For coefficients depending on time the drift `g(t, x)` must moreover be jointly measurable in
`(t, x)`, which the theorems for symmetric coefficients require of the drift. The antisymmetric
part `a - aₛ` is Lipschitz in time almost everywhere in space, hence everywhere in `Ω` by its
continuity in space, so it is continuous on `[t₀, t₁] × Ω`, and extended by `0` it is jointly
measurable. Its row divergence is then represented by a jointly measurable field, the limit of
difference quotients in the coordinate directions
(`TauCeti.exists_stronglyMeasurable_uncurry_eq_sum_fderiv`), which is the row divergence of
`a(t, ·) - aₛ(t, ·)` wherever that is differentiable, so almost everywhere in `Ω` for every `t`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.3, Theorem 5, stated there for
  smooth, time-independent, symmetric coefficients and a smooth boundary; this file removes the
  symmetry assumption.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace NNReal Topology ENNReal Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)} {t₀ t₁ lam Lam beta gamma : ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section TimeIndependent

variable {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

/-- **Time regularity for the parabolic Dirichlet problem with a nonsymmetric principal
coefficient** (Evans, §7.1.3, Theorem 5). Let the coefficients of
`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` be independent of time, with `a` measurable and inverse-coercive
on `Ω`, its antisymmetric part `a - aₛ = (a - aᵀ) / 2` Lipschitz on `Ω` in the operator norm of the
bilinear forms, and `b`, `c` measurable and essentially bounded on `Ω`. Let `u` be a weak solution
of `∂ₜu + L u = F` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, with forcing
`F ∈ L²(t₀, t₁; L²(Ω))`, whose continuous `L²(Ω)`-valued representative starts at `u₀ ∈ H¹₀(Ω)`.
Then `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`: the `L²(Ω)`-valued map `t ↦ u(t)` has a weak time derivative
`d ∈ L²(t₀, t₁; L²(Ω))`, which represents `u'` through the `L²(Ω)` pairing, and `u` has a
representative continuous on `[t₀, t₁]` with values in `H¹₀(Ω)` that starts at `u₀`; in particular
`u ∈ L^∞(t₀, t₁; H¹₀(Ω))`. No regularity of `∂Ω`, no continuity of the symmetric part of `a`, no
boundedness of `Ω` and no sign condition on `c` is needed. -/
theorem exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hell : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun x => matrixBilinearForm (a x - coefficientSymmetricPart (a x)))
      Omega)
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 a b c (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀) :
    ∃ d : ℝ → Lp ℝ 2 (mu.restrict Omega), MemLp d 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ (fun t => W1p0.valueL (u t)) d 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v = ⟪d t, W1p0.valueL v⟫_ℝ) ∧
      ∃ v : ℝ → W1p0 mu Omega 2, ContinuousOn v (Icc t₀ t₁) ∧
        u =ᵐ[volume.restrict (Ioo t₀ t₁)] v ∧ v t₀ = u₀ := by
  have hS : AEStronglyMeasurable (fun x => coefficientSymmetricPart (a x)) (mu.restrict Omega) :=
    ha.coefficientSymmetricPart
  obtain ⟨g, hgm, hgb, -, hform⟩ :=
    exists_energyFormH1_eq_coefficientSymmetricPart hS hell hL hb hc hb_bound hc_bound
  exact exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm hS (hb.add hgm) hc
    hell.coefficientSymmetricPart (ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a x))
    (by filter_upwards [hb_bound, ae_restrict_mem Omega.isOpen.measurableSet] with x hbx hx
        exact (norm_add_le (b x) (g x)).trans (add_le_add hbx (hgb x hx)))
    hc_bound hF h hu hu' (heq.mono fun t ht v => hform (u t) v ▸ ht v) hw hae h₀

/-- **Interior `H²` regularity in space for the parabolic Dirichlet problem with a nonsymmetric
principal coefficient** (Evans, §7.1.3, Theorem 5, in its interior form). Let the coefficients of
`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` be independent of time, with `a` inverse-coercive on `Ω`, its
symmetric part `aₛ = (a + aᵀ) / 2` locally Lipschitz on `Ω` and its antisymmetric part `a - aₛ`
Lipschitz on `Ω`, both in the operator norm of the bilinear forms, as when `a` is Lipschitz on `Ω`,
and `b`, `c` measurable and essentially bounded on `Ω`. Let `u` be a weak solution of
`∂ₜu + L u = F` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, with forcing `F ∈ L²(t₀, t₁; L²(Ω))`,
whose continuous `L²(Ω)`-valued representative starts at `u₀ ∈ H¹₀(Ω)`. Then
`u ∈ L²(t₀, t₁; H²_loc(Ω))`: on every open `V` whose closure is compact and contained in `Ω` there
is a family `t ↦ U(t) ∈ W^{2,2}(V)` in `L²(t₀, t₁)` whose first-order part is the restriction of
`u(t)` to `V` for almost every `t`. No regularity of `∂Ω`, no boundedness of `Ω` and no sign
condition on `c` is needed. -/
theorem exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith
    (hell : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι))
      fun x => matrixBilinearForm (coefficientSymmetricPart (a x)))
    {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun x => matrixBilinearForm (a x - coefficientSymmetricPart (a x)))
      Omega)
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 a b c (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), Wkp.lowerOrder 1 (U t) =
        W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ))
          (u t : W1p mu Omega 2) := by
  obtain ⟨g, hgm, hgb, -, hform⟩ := exists_energyFormH1_eq_coefficientSymmetricPart
    ((continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
      Omega.isOpen.measurableSet) hell hL hb hc hb_bound hc_bound
  exact exists_memLp_lowerOrder_eq_restrictL_of_isSymm hell.coefficientSymmetricPart hK
    (ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a x)) (hb.add hgm) hc
    (by filter_upwards [hb_bound, ae_restrict_mem Omega.isOpen.measurableSet] with x hbx hx
        exact (norm_add_le (b x) (g x)).trans (add_le_add hbx (hgb x hx)))
    hc_bound hF h hu hu' (heq.mono fun t ht v => hform (u t) v ▸ ht v) hw hae h₀ hV hVΩ

end TimeIndependent

section TimeDependent

variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}

omit [DecidableEq ι] [mu.IsAddHaarMeasure] in
/-- A bound `|ηᵀ (a(t, x) - a(s, x)) ξ| ≤ L |t - s| ‖η‖ ‖ξ‖` for the time increments of `a` holds
for those of its symmetric part. -/
private theorem coefficientSymmetricPart_lipschitz {L : ℝ}
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖) :
    ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ ((coefficientSymmetricPart (a t x) - coefficientSymmetricPart (a s x)) *ᵥ ξ)| ≤
        L * |t - s| * ‖η‖ * ‖ξ‖ := fun s hs t ht => (hLip s hs t ht).mono fun x hx η ξ => by
  rw [← coefficientSymmetricPart_sub]
  exact abs_dotProduct_coefficientSymmetricPart_mulVec_le hx η ξ

omit [DecidableEq ι] in
/-- If `a` is `L`-Lipschitz in time almost everywhere in space and every `a(t, ·)` is `K`-Lipschitz
on `Ω`, then each entry of `a` is continuous on `[t₀, t₁] × Ω`. -/
private theorem continuousOn_uncurry_apply_of_lipschitzOnWith {L : ℝ} {K : ℝ≥0}
    (hK : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith K (fun x => matrixBilinearForm (a t x)) Omega)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖)
    (i j : ι) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι => a p.1 p.2 i j)
      (Icc t₀ t₁ ×ˢ (Omega : Set (EuclideanSpace ℝ ι))) := by
  classical
  have hKN (t : ℝ) (ht : t ∈ Icc t₀ t₁) : LipschitzOnWith K (fun x => a t x i j) Omega :=
    lipschitzOnWith_apply_apply_of_matrixBilinearForm (hK t ht) i j
  -- In time, `|aᵢⱼ(t, x) - aᵢⱼ(s, x)| ≤ L |t - s|`, almost everywhere, so on `Ω` by continuity.
  have htime : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      |a t x i j - a s x i j| ≤ L * |t - s| := fun s hs t ht =>
    ContinuousOn.le_of_ae_le (μ := mu) Omega.isOpen
      ((hKN t ht).continuousOn.sub (hKN s hs).continuousOn).abs continuousOn_const <|
        (hLip s hs t ht).mono fun x hx => by
          simpa using hx (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  -- Continuous in space and uniformly Lipschitz in time, `aᵢⱼ` is jointly continuous.
  exact continuousOn_prod_of_continuousOn_lipschitzOnWith (fun p => a p.1 p.2 i j) L.toNNReal
    (fun t ht => (hKN t ht).continuousOn) fun x hx =>
      LipschitzOnWith.of_dist_le' fun t ht s hs => by
        rw [Real.dist_eq, Real.dist_eq]
        exact htime s hs t ht x hx

/-- If `a` is Lipschitz in time almost everywhere in space and every `a(t, ·) - aₛ(t, ·)` is
`N`-Lipschitz on `Ω`, the row divergence
`gᵢ = ∑ⱼ ∂ⱼ(a - aₛ)ᵢⱼ` of the antisymmetric part of `a(t, ·)` has a representative jointly
measurable in `(t, x)`, bounded on `[t₀, t₁] × Ω` by `n² N`, and equal to the row divergence almost
everywhere in `Ω` at every time of `[t₀, t₁]`. -/
private theorem exists_stronglyMeasurable_uncurry_eq_sum_fderiv_sub_coefficientSymmetricPart
    {L : ℝ} {N : ℝ≥0}
    (hN : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith N
      (fun x => matrixBilinearForm (a t x - coefficientSymmetricPart (a t x))) Omega)
    (hLip : ∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖) :
    ∃ g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, StronglyMeasurable (Function.uncurry g) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖g t x‖ ≤ Fintype.card ι ^ 2 * N) ∧
      ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega, ∀ i, g t x i = ∑ j,
        fderiv ℝ (fun y => (a t y - coefficientSymmetricPart (a t y)) i j) x
          (EuclideanSpace.single j 1) := by
  classical
  set K : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ :=
    fun t x => a t x - coefficientSymmetricPart (a t x)
  set D : Set (ℝ × EuclideanSpace ℝ ι) := Icc t₀ t₁ ×ˢ (Omega : Set (EuclideanSpace ℝ ι))
  -- Extended by `0` off `[t₀, t₁] × Ω`, the antisymmetric part is jointly measurable.
  set K' : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ :=
    fun t x => D.piecewise (fun p => K p.1 p.2) 0 (t, x)
  have hK'm (i j : ι) : Measurable fun p : ℝ × EuclideanSpace ℝ ι => K' p.1 p.2 i j := by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ ι => K' p.1 p.2 i j) =
        D.piecewise (fun p => K p.1 p.2 i j) 0 := by
      ext p
      by_cases hp : p ∈ D <;> simp [K', Set.piecewise, hp]
    rw [hfun]
    exact ContinuousOn.measurable_piecewise
      (continuousOn_uncurry_apply_of_lipschitzOnWith (a := K) hN (fun s hs t ht =>
        (hLip s hs t ht).mono fun x hx η ξ => by
          simpa only [K, sub_sub_sub_comm, coefficientSymmetricPart_sub] using
            abs_dotProduct_sub_coefficientSymmetricPart_mulVec_le hx η ξ) i j) continuousOn_const
      (measurableSet_Icc.prod Omega.isOpen.measurableSet)
  obtain ⟨g, hgm, hgdiff, hgb⟩ := exists_stronglyMeasurable_uncurry_eq_sum_fderiv hK'm
  have hK' : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), K' t x = K t x :=
    fun t ht x hx => Set.piecewise_eq_of_mem _ _ _ (Set.mk_mem_prod ht hx)
  have hKij (t : ℝ) (ht : t ∈ Icc t₀ t₁) (i j : ι) : LipschitzOnWith N (fun x => K t x i j) Omega :=
    lipschitzOnWith_apply_apply_of_matrixBilinearForm (hN t ht) i j
  have hloc (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : EuclideanSpace ℝ ι) (hx : x ∈ Omega) (i j : ι) :
      (fun y => K' t y i j) =ᶠ[𝓝 x] fun y => K t y i j :=
    Filter.eventuallyEq_of_mem (Omega.isOpen.mem_nhds hx) fun y hy => by simp only [hK' t ht y hy]
  refine ⟨g, hgm, fun t ht x hx => hgb t x (Omega.isOpen.mem_nhds hx) fun i j =>
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_, fun t ht => ?_⟩
  · simpa only [hK' t ht y hy, hK' t ht z hz] using (hKij t ht i j).dist_le_mul y hy z hz
  -- By Rademacher's theorem, `g(t, ·)` is the row divergence of `K(t, ·)` almost everywhere.
  have hdiff : ∀ᵐ x ∂mu, ∀ i j, x ∈ (Omega : Set (EuclideanSpace ℝ ι)) →
      DifferentiableWithinAt ℝ (fun y => K t y i j) Omega x := by
    simpa only [ae_all_iff] using fun i j => (hKij t ht i j).ae_differentiableWithinAt_of_mem
  filter_upwards [ae_restrict_of_ae hdiff, ae_restrict_mem Omega.isOpen.measurableSet]
    with x hx hxΩ i
  rw [hgdiff t x fun i j => ((hx i j hxΩ).differentiableAt
    (Omega.isOpen.mem_nhds hxΩ)).congr_of_eventuallyEq (hloc t ht x hxΩ i j)]
  exact Finset.sum_congr rfl fun j _ => by rw [(hloc t ht x hxΩ i j).fderiv_eq]

/-- **The antisymmetric part of a time-dependent principal coefficient is a jointly measurable
drift.** Let `a` be inverse-coercive on `Ω` at every time of `[t₀, t₁]`, with measurable symmetric
part, Lipschitz in time almost everywhere in space, and with antisymmetric part `a - aₛ`
`N`-Lipschitz on `Ω` at every time; let `b`, `c` be jointly measurable and bounded by `β`, `γ`
almost everywhere on `Ω` for almost every `t`. There is a jointly measurable field `g` such that
`b + g` is bounded by `β + n² N` in the same sense and every weak solution `u` of `∂ₜu + L(t) u = F`
is one of the equation with coefficients `(aₛ, b + g, c)`: at almost every time the energy form of
`(a, b, c)` on `H¹(Ω) × H¹₀(Ω)` is that of `(aₛ, b + g, c)`. -/
private theorem exists_energyFormH1_eq_coefficientSymmetricPart_of_lipschitz {L : ℝ} {N : ℝ≥0}
    (hS : ∀ t ∈ Icc t₀ t₁,
      AEStronglyMeasurable (fun x => coefficientSymmetricPart (a t x)) (mu.restrict Omega))
    (hell : ∀ t ∈ Icc t₀ t₁,
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hN : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith N
      (fun x => matrixBilinearForm (a t x - coefficientSymmetricPart (a t x))) Omega)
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
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ) :
    ∃ g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, StronglyMeasurable (Function.uncurry g) ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega,
        ‖(b + g) t x‖ ≤ beta + Fintype.card ι ^ 2 * N) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v + energyFormH1 (fun x => coefficientSymmetricPart (a t x)) ((b + g) t) (c t)
          (u t : W1p mu Omega 2) (v : W1p mu Omega 2) = ⟪F t, W1p0.valueL v⟫_ℝ := by
  obtain ⟨g, hgm, hgbound, hgdiv⟩ :=
    exists_stronglyMeasurable_uncurry_eq_sum_fderiv_sub_coefficientSymmetricPart hN hLip
  refine ⟨g, hgm, ?_, ?_⟩
  · filter_upwards [hb_bound, ae_restrict_mem measurableSet_Ioo] with t hbt ht
    filter_upwards [hbt, ae_restrict_mem Omega.isOpen.measurableSet] with x hbx hx
    exact (norm_add_le (b t x) (g t x)).trans
      (add_le_add hbx (hgbound t (Ioo_subset_Icc_self ht) x hx))
  filter_upwards [heq, ae_restrict_mem measurableSet_Ioo, hb.prodMk_left, hc.prodMk_left, hb_bound,
    hc_bound] with t hequ ht hbt hct hbt' hct' v
  have htI : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht
  obtain ⟨g₀, -, -, hg₀, hform₀⟩ := exists_energyFormH1_eq_coefficientSymmetricPart (hS t htI)
    (hell t htI) (hN t htI) hbt hct hbt' hct'
  have hbg : b t + g₀ =ᵐ[mu.restrict Omega] (b + g) t :=
    (hgdiv t htI).mono fun x hx => by ext i; simp [hg₀, hx i]
  rw [← hequ v]
  congr 1
  exact ((hform₀ (u t) v).trans (energyFormH1_congr_ae .rfl hbg .rfl _ _)).symm

/-- **Time regularity for the parabolic Dirichlet problem with a time-dependent nonsymmetric
principal coefficient** (Evans, §7.1.3, Theorem 5). Let
`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u`, where for every `t ∈ [t₀, t₁]` the
principal coefficient `a(t, ·)` is measurable and inverse-coercive on `Ω` with constants `λ, Λ`, not
necessarily symmetric, its antisymmetric part `a(t, ·) - aₛ(t, ·) = (a(t, ·) - a(t, ·)ᵀ) / 2` is
`N`-Lipschitz on `Ω` in the operator norm of the bilinear forms, and `a` is Lipschitz in time with
constant `L`: `|ηᵀ (a(t, x) - a(s, x)) ξ| ≤ L |t - s| ‖η‖ ‖ξ‖` for almost every `x ∈ Ω`, as when
`∂ₜa` is bounded by `L`. Let `b` and `c` be jointly measurable on `(t₀, t₁) × Ω`, with
`‖b(t, ·)‖ ≤ β` and `|c(t, ·)| ≤ γ` almost everywhere on `Ω` for almost every `t`. Let `u` be a weak
solution of `∂ₜu + L(t) u = F` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, with forcing
`F ∈ L²(t₀, t₁; L²(Ω))`, whose continuous `L²(Ω)`-valued representative starts at `u₀ ∈ H¹₀(Ω)`.
Then `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`: the `L²(Ω)`-valued map `t ↦ u(t)` has a weak time derivative
`d ∈ L²(t₀, t₁; L²(Ω))`, which represents `u'` through the `L²(Ω)` pairing; and
`u ∈ L^∞(t₀, t₁; H¹₀(Ω))`. No regularity of `∂Ω`, no continuity of the symmetric part of `a` in
space, no boundedness of `Ω` and no sign condition on `c` is needed. -/
theorem exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith_of_lipschitz
    {L : ℝ} {N : ℝ≥0}
    (ha : ∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega))
    (hell : ∀ t ∈ Icc t₀ t₁,
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hN : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith N
      (fun x => matrixBilinearForm (a t x - coefficientSymmetricPart (a t x))) Omega)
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
      MemLp u ⊤ (volume.restrict (Ioo t₀ t₁)) := by
  have hS : ∀ t ∈ Icc t₀ t₁,
      AEStronglyMeasurable (fun x => coefficientSymmetricPart (a t x)) (mu.restrict Omega) :=
    fun t ht => (ha t ht).coefficientSymmetricPart
  obtain ⟨g, hgm, hgb, hform⟩ :=
    exists_energyFormH1_eq_coefficientSymmetricPart_of_lipschitz hS hell hN hLip hb hc hb_bound
      hc_bound heq
  exact exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm_of_lipschitz hS
    (fun t ht => (hell t ht).coefficientSymmetricPart)
    (fun t _ => ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a t x))
    (coefficientSymmetricPart_lipschitz hLip) (b := b + g) (hb.add hgm.aestronglyMeasurable) hc
    hgb hc_bound hF h hu hu' hform hw hae h₀

/-- **Interior `H²` regularity in space for the parabolic Dirichlet problem with a time-dependent
nonsymmetric principal coefficient** (Evans, §7.1.3, Theorem 5, in its interior form). Let
`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u`, where for every `t ∈ [t₀, t₁]` the
principal coefficient `a(t, ·)` is inverse-coercive on `Ω`, not necessarily symmetric, its
antisymmetric part `a(t, ·) - aₛ(t, ·)` is `N`-Lipschitz on `Ω`, its symmetric part
`aₛ(t, ·) = (a(t, ·) + a(t, ·)ᵀ) / 2` is locally Lipschitz on `Ω` uniformly in time (every point of
`Ω` has a neighbourhood on which every `aₛ(t, ·)` is `K`-Lipschitz, for one `K`), both in the
operator norm of the bilinear forms, as when `a` is Lipschitz in space uniformly in time, and `a` is
`L`-Lipschitz in time. Let `b`, `c` be jointly measurable, with `‖b(t, ·)‖ ≤ β` and `|c(t, ·)| ≤ γ`
almost everywhere on `Ω` for almost every `t`. Let `u` be a weak solution of `∂ₜu + L(t) u = F` in
`(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, with forcing `F ∈ L²(t₀, t₁; L²(Ω))`, whose continuous
`L²(Ω)`-valued representative starts at `u₀ ∈ H¹₀(Ω)`. Then `u ∈ L²(t₀, t₁; H²_loc(Ω))`: on every
open `V` whose closure is compact and contained in `Ω` there is a family `t ↦ U(t) ∈ W^{2,2}(V)` in
`L²(t₀, t₁)` whose first-order part is the restriction of `u(t)` to `V` for almost every `t`. No
regularity of `∂Ω`, no boundedness of `Ω` and no sign condition on `c` is needed. -/
theorem exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith_of_lipschitz {L : ℝ} {N : ℝ≥0}
    (hell : ∀ t ∈ Icc t₀ t₁,
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hK : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, ∀ t ∈ Icc t₀ t₁,
      LipschitzOnWith K (fun y => matrixBilinearForm (coefficientSymmetricPart (a t y))) s)
    (hN : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith N
      (fun x => matrixBilinearForm (a t x - coefficientSymmetricPart (a t x))) Omega)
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
    (h₀ : w t₀ = W1p0.valueL u₀)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), Wkp.lowerOrder 1 (U t) =
        W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ))
          (u t : W1p mu Omega 2) := by
  -- Each `aₛ(t, ·)` is locally Lipschitz, hence continuous and measurable, on `Ω`.
  have hS : ∀ t ∈ Icc t₀ t₁,
      AEStronglyMeasurable (fun x => coefficientSymmetricPart (a t x)) (mu.restrict Omega) :=
    fun t ht => (continuousOn_of_continuousOn_matrixBilinearForm (LocallyLipschitzOn.continuousOn
      fun x hx => let ⟨K, s, hs, hKs⟩ := hK x hx
        ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hKs t ht⟩)).aestronglyMeasurable
      Omega.isOpen.measurableSet
  obtain ⟨g, hgm, hgb, hform⟩ :=
    exists_energyFormH1_eq_coefficientSymmetricPart_of_lipschitz hS hell hN hLip hb hc hb_bound
      hc_bound heq
  exact exists_memLp_lowerOrder_eq_restrictL_of_isSymm_of_lipschitz
    (fun t ht => (hell t ht).coefficientSymmetricPart) hK
    (fun t _ => ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a t x))
    (coefficientSymmetricPart_lipschitz hLip) (b := b + g) (hb.add hgm.aestronglyMeasurable) hc
    hgb hc_bound hF h hu hu' hform hw hae h₀ hV hVΩ

/-- **The time-regularity estimate for the parabolic Dirichlet problem with a time-dependent
nonsymmetric principal coefficient** (Evans, §7.1.3, Theorem 5). Let
`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u` on `[t₀, t₁]`, `t₀ ≤ t₁`, where for every
`t ∈ [t₀, t₁]` the principal coefficient `a(t, ·)` is measurable and inverse-coercive on `Ω`, not
necessarily symmetric, its symmetric part `aₛ(t, ·)` is inverse-coercive on `Ω` with constants
`λ, Λ`, its antisymmetric part `a(t, ·) - aₛ(t, ·)` is `N`-Lipschitz on `Ω` in the operator norm of
the bilinear forms, and `a` is Lipschitz in time with constant `L`. Let `b` and `c` be jointly
measurable on `(t₀, t₁) × Ω`, with `‖b(t, ·)‖ ≤ β` and `|c(t, ·)| ≤ γ` almost everywhere on `Ω` for
almost every `t`. Let `u` be a weak solution of `∂ₜu + L(t) u = F` in `(t₀, t₁) × Ω`, `u = 0` on
`(t₀, t₁) × ∂Ω`, with forcing `F ∈ L²(t₀, t₁; L²(Ω))`, whose continuous `L²(Ω)`-valued
representative starts at `u₀ ∈ H¹₀(Ω)`. Then the `L²(Ω)`-valued map `t ↦ u(t)` has a weak time
derivative `d = ∂ₜu ∈ L²(t₀, t₁; L²(Ω))`, which represents `u'` through the `L²(Ω)` pairing, and for
almost every `t ∈ (t₀, t₁)`

`(λ/2) ‖u(t)‖²_{H¹} + ∫_{t₀}^{t₁} ‖∂ₜu‖²_{L²}`
`  ≤ 2 e^{2 L₊ T / λ} ((Λ + λ/2) ‖u₀‖²_{H¹} + 2 ‖F‖² + 2 (|B| + |γ| + λ/2)² I)`,

where `B = β + n² N`, `T = t₁ - t₀`, `L₊ = max L 0`, `‖F‖² = ∫_{t₀}^{t₁} ‖F‖²_{L²}`, and
`I = (λ/2)⁻¹ e^{2κT} (‖u₀‖²_{H¹} + (λ/2)⁻¹ ‖F‖²)` with `κ = λ/2 + |γ| + B²/(2λ)`. This is the
estimate for symmetric coefficients with the drift bound `β` replaced by `B`: the antisymmetric part
of `a` enters only through its Lipschitz constant `N`, as a drift of size at most `n² N`. The upper
constant `Λ'` of `a` itself does not enter. If `a(t, ·)` is inverse-coercive with constants `λ, Λ`,
so is `aₛ(t, ·)` (`TauCeti.PDE.IsUniformlyEllipticAE.coefficientSymmetricPart`); if it is uniformly
elliptic at every point with operator bound `Λ`, then again `aₛ(t, ·)` is inverse-coercive with
constants `λ, Λ` (`TauCeti.PDE.UniformlyEllipticOn.isUniformlyEllipticAE_of_ae_isSymm`). No
regularity of `∂Ω`, no continuity of the symmetric part of `a` in space, no boundedness of `Ω` and
no sign condition on `c` is needed. -/
theorem exists_hasWeakLineDerivOn_and_ae_mul_norm_sq_add_integral_le_of_lipschitzOnWith_of_lipschitz
    {L Lam' : ℝ} {N : ℝ≥0} (ht : t₀ ≤ t₁)
    (ha : ∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega))
    (hell : ∀ t ∈ Icc t₀ t₁,
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam')
    (hellS : ∀ t ∈ Icc t₀ t₁, IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι))
      (fun x => coefficientSymmetricPart (a t x)) lam Lam)
    (hN : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith N
      (fun x => matrixBilinearForm (a t x - coefficientSymmetricPart (a t x))) Omega)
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
              2 * (|beta + Fintype.card ι ^ 2 * N| + |gamma| + lam / 2) ^ 2 * ((lam / 2)⁻¹ *
                Real.exp (2 * (lam / 2 + |gamma| +
                  (beta + Fintype.card ι ^ 2 * N) ^ 2 / (2 * lam)) * (t₁ - t₀)) *
                    (‖u₀‖ ^ 2 + (lam / 2)⁻¹ * ∫ s in Ioo t₀ t₁, ‖F s‖ ^ 2))) := by
  have hS : ∀ t ∈ Icc t₀ t₁,
      AEStronglyMeasurable (fun x => coefficientSymmetricPart (a t x)) (mu.restrict Omega) :=
    fun t ht => (ha t ht).coefficientSymmetricPart
  obtain ⟨g, hgm, hgb, hform⟩ :=
    exists_energyFormH1_eq_coefficientSymmetricPart_of_lipschitz hS hell hN hLip hb hc hb_bound
      hc_bound heq
  exact exists_hasWeakLineDerivOn_valueL_and_ae_mul_norm_sq_add_integral_le_of_isSymm_of_lipschitz
    ht hS hellS
    (fun t _ => ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a t x))
    (coefficientSymmetricPart_lipschitz hLip) (b := b + g) (hb.add hgm.aestronglyMeasurable) hc
    hgb hc_bound hF h hu hu' hform hw hae h₀

end TimeDependent

/-- **The interior `L²(H²)` estimate for the parabolic Dirichlet problem with a time-dependent
nonsymmetric principal coefficient, in terms of the data** (Evans, §7.1.3, Theorem 5, in its
interior form). Fix `M`. There is a constant `C`, depending only on the dimension `n` and on `M`,
with the following property. Let `L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u` on
`[t₀, t₁]`, `t₀ ≤ t₁`, where for every `t ∈ [t₀, t₁]` the principal coefficient `a(t, ·)` is
measurable and inverse-coercive on `Ω`, not necessarily symmetric, with symmetric part `aₛ(t, ·)`
inverse-coercive on `Ω` with constants `λ, Λ` and antisymmetric part `a(t, ·) - aₛ(t, ·)`
`N`-Lipschitz on `Ω`, and `a` is Lipschitz in time with constant `L`. Let `b` and `c` be jointly
measurable on `(t₀, t₁) × Ω`, with `‖b(t, ·)‖ ≤ β` and `|c(t, ·)| ≤ γ` almost everywhere on `Ω` for
almost every `t`, and write `B = β + n² N`. Let `V` be open with its `δ`-thickening `V_δ` inside
`Ω`, let the symmetric part `aₛ(t, ·)` be `K`-Lipschitz on `V_δ` for almost every `t`, and suppose
that `Λ ≤ M λ`, `δ B ≤ M λ`, `δ K ≤ M λ` and `δ² γ ≤ M λ`. Lipschitz constants in space are for the
operator norm of the bilinear forms. Let `u` be a weak solution of `∂ₜu + L(t) u = F` in
`(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, with forcing `F ∈ L²(t₀, t₁; L²(Ω))`, whose continuous
`L²(Ω)`-valued representative starts at `u₀ ∈ H¹₀(Ω)`. Then there is a square integrable curve `U`
in `W^{2,2}(V)` whose first-order part at almost every time is the restriction of `u(t)` to `V`,
with

`∫_{t₀}^{t₁} ‖U‖²_{W^{2,2}(V)} ≤ 3 C² (1 + δ⁻²)² (δ⁴ λ⁻² (‖F‖² + E) + I)`,

where `‖F‖² = ∫_{t₀}^{t₁} ‖F‖²_{L²}`, `I = (λ/2)⁻¹ e^{2κT} (‖u₀‖²_{H¹} + (λ/2)⁻¹ ‖F‖²)` with
`T = t₁ - t₀` and `κ = λ/2 + |γ| + B²/(2λ)` is the energy-estimate quantity, which bounds
`∫_{t₀}^{t₁} ‖u‖²_{H¹}` for the symmetric coefficient `aₛ` with drift bound `B`, and
`E = 2 e^{2 L₊ T / λ} ((Λ + λ/2) ‖u₀‖²_{H¹} + 2 ‖F‖² + 2 (|B| + |γ| + λ/2)² I)` with
`L₊ = max L 0` is the bound on `(λ/2) ‖u(t)‖²_{H¹} + ∫_{t₀}^{t₁} ‖∂ₜu‖²_{L²}` of
`exists_hasWeakLineDerivOn_and_ae_mul_norm_sq_add_integral_le_of_lipschitzOnWith_of_lipschitz`. No
regularity of `∂Ω`, no boundedness of `Ω` or `V` and no sign condition on `c` is needed. -/
theorem exists_memLp_lowerOrder_eq_restrictL_and_integral_norm_sq_le_of_lipschitzOnWith_of_lipschitz
    (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega V : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : ℝ → EuclideanSpace ℝ ι → ℝ⦄
      ⦃t₀ t₁ δ lam Lam Lam' beta gamma L : ℝ⦄ ⦃K N : ℝ≥0⦄ ⦃F : ℝ → Lp ℝ 2 (mu.restrict Omega)⦄
      ⦃u₀ : W1p0 mu Omega 2⦄ ⦃u : ℝ → W1p0 mu Omega 2⦄ ⦃u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)⦄
      ⦃w : ℝ → Lp ℝ 2 (mu.restrict Omega)⦄ (_ : t₀ ≤ t₁) (hδ : 0 < δ)
      (hΩ : Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega),
      (∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega)) →
      (∀ t ∈ Icc t₀ t₁,
        IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam') →
      (∀ t ∈ Icc t₀ t₁, IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι))
        (fun x => coefficientSymmetricPart (a t x)) lam Lam) →
      (∀ t ∈ Icc t₀ t₁, LipschitzOnWith N
        (fun x => matrixBilinearForm (a t x - coefficientSymmetricPart (a t x))) Omega) →
      (∀ s ∈ Icc t₀ t₁, ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂mu.restrict Omega,
        ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ ((a t x - a s x) *ᵥ ξ)| ≤ L * |t - s| * ‖η‖ * ‖ξ‖) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), LipschitzOnWith K
        (fun x => matrixBilinearForm (coefficientSymmetricPart (a t x)))
          (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)))) →
      AEStronglyMeasurable (Function.uncurry b)
        ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)) →
      AEStronglyMeasurable (Function.uncurry c)
        ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
        ∀ᵐ x ∂mu.restrict Omega, ‖b t x‖ ≤ beta) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
        ∀ᵐ x ∂mu.restrict Omega, ‖c t x‖ ≤ gamma) →
      Lam ≤ M * lam → δ * (beta + Fintype.card ι ^ 2 * N) ≤ M * lam → δ * K ≤ M * lam →
      δ ^ 2 * gamma ≤ M * lam →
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
      ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
          Wkp.lowerOrder 1 (U t) = W1p.restrictL (SetLike.coe_subset_coe.mp
            ((Metric.self_subset_thickening hδ _).trans hΩ)) (u t : W1p mu Omega 2)) ∧
        ∫ t in Ioo t₀ t₁, ‖U t‖ ^ 2 ≤ 3 * (C * (1 + δ⁻¹ ^ 2)) ^ 2 *
          (δ ^ 4 / lam ^ 2 * ((∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2) +
            2 * Real.exp (2 * max L 0 * (t₁ - t₀) / lam) *
              ((Lam + lam / 2) * ‖u₀‖ ^ 2 + 2 * (∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2) +
                2 * (|beta + Fintype.card ι ^ 2 * N| + |gamma| + lam / 2) ^ 2 * ((lam / 2)⁻¹ *
                  Real.exp (2 * (lam / 2 + |gamma| +
                    (beta + Fintype.card ι ^ 2 * N) ^ 2 / (2 * lam)) * (t₁ - t₀)) *
                      (‖u₀‖ ^ 2 + (lam / 2)⁻¹ * ∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2)))) +
            (lam / 2)⁻¹ * Real.exp (2 * (lam / 2 + |gamma| +
              (beta + Fintype.card ι ^ 2 * N) ^ 2 / (2 * lam)) * (t₁ - t₀)) *
                (‖u₀‖ ^ 2 + (lam / 2)⁻¹ * ∫ t in Ioo t₀ t₁, ‖F t‖ ^ 2)) := by
  obtain ⟨C, hC, hest⟩ :=
    exists_memLp_lowerOrder_eq_restrictL_and_integral_norm_sq_le_of_isSymm_of_lipschitz (ι := ι) M
  refine ⟨C, hC, fun mu _ Omega V a b c t₀ t₁ δ lam Lam Lam' beta gamma L K N F u₀ u u' w ht hδ hΩ
    ha hell hellS hN hLip hK hb hc hb_bound hc_bound hMΛ hMβ hMK hMγ hF h hu hu' heq hw hae h₀ =>
    ?_⟩
  have hS : ∀ t ∈ Icc t₀ t₁,
      AEStronglyMeasurable (fun x => coefficientSymmetricPart (a t x)) (mu.restrict Omega) :=
    fun t ht => (ha t ht).coefficientSymmetricPart
  obtain ⟨g, hgm, hgb, hform⟩ :=
    exists_energyFormH1_eq_coefficientSymmetricPart_of_lipschitz hS hell hN hLip hb hc hb_bound
      hc_bound heq
  exact hest mu ht hδ hΩ hS hellS
    (fun t _ => ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a t x))
    (coefficientSymmetricPart_lipschitz hLip) hK (b := b + g) (hb.add hgm.aestronglyMeasurable) hc
    hgb hc_bound hMΛ hMβ hMK hMγ hF h hu hu' hform hw hae h₀

/-- The bounds `E` and `I` of the explicit improved-regularity estimates, as functions of the length
`s` of the time interval and of the data `X = ‖u₀‖²_{H¹}` and `Y = ∫ ‖F‖²_{L²}`, are at most
multiples of `X + Y`, uniformly for `s ≤ T`. -/
private theorem exists_forall_dataBound_le {lam : ℝ} (hlam : 0 < lam) (Lam B gamma L T : ℝ) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ ∀ ⦃s X Y : ℝ⦄, s ≤ T → 0 ≤ X → 0 ≤ Y →
      2 * Real.exp (2 * max L 0 * s / lam) * ((Lam + lam / 2) * X + 2 * Y +
        2 * (|B| + |gamma| + lam / 2) ^ 2 * ((lam / 2)⁻¹ *
          Real.exp (2 * (lam / 2 + |gamma| + B ^ 2 / (2 * lam)) * s) *
            (X + (lam / 2)⁻¹ * Y))) ≤ P * (X + Y) ∧
      (lam / 2)⁻¹ * Real.exp (2 * (lam / 2 + |gamma| + B ^ 2 / (2 * lam)) * s) *
        (X + (lam / 2)⁻¹ * Y) ≤ Q * (X + Y) := by
  set Q : ℝ := (lam / 2)⁻¹ * Real.exp (2 * (lam / 2 + |gamma| + B ^ 2 / (2 * lam)) * T) *
    (1 + (lam / 2)⁻¹)
  have hQ : 0 ≤ Q := by positivity
  refine ⟨2 * Real.exp (2 * max L 0 * T / lam) *
    (|Lam| + lam / 2 + 2 + 2 * (|B| + |gamma| + lam / 2) ^ 2 * Q), Q, by positivity, hQ,
    fun s X Y hs hX hY => ?_⟩
  have hI : (lam / 2)⁻¹ * Real.exp (2 * (lam / 2 + |gamma| + B ^ 2 / (2 * lam)) * s) *
      (X + (lam / 2)⁻¹ * Y) ≤ Q * (X + Y) := by
    simp only [Q, mul_assoc _ (1 + (lam / 2)⁻¹)]
    gcongr
    nlinarith [mul_nonneg (inv_pos.2 (half_pos hlam)).le hX]
  refine ⟨?_, hI⟩
  generalize (lam / 2)⁻¹ * Real.exp (2 * (lam / 2 + |gamma| + B ^ 2 / (2 * lam)) * s) *
    (X + (lam / 2)⁻¹ * Y) = I at hI
  rw [mul_assoc (2 * Real.exp (2 * max L 0 * T / lam))]
  have hsum : (Lam + lam / 2) * X + 2 * Y + 2 * (|B| + |gamma| + lam / 2) ^ 2 * I ≤
      (|Lam| + lam / 2 + 2 + 2 * (|B| + |gamma| + lam / 2) ^ 2 * Q) * (X + Y) := by
    have h₁ : 2 * (|B| + |gamma| + lam / 2) ^ 2 * I ≤
        2 * (|B| + |gamma| + lam / 2) ^ 2 * (Q * (X + Y)) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self Lam) hX, mul_nonneg (abs_nonneg Lam) hY,
      mul_nonneg hlam.le hY]
  calc _ ≤ 2 * Real.exp (2 * max L 0 * s / lam) *
        ((|Lam| + lam / 2 + 2 + 2 * (|B| + |gamma| + lam / 2) ^ 2 * Q) * (X + Y)) := by gcongr
    _ ≤ _ := by gcongr

/-- The explicit improved-regularity estimates imply bounds by a multiple of the data
`X = ‖u₀‖²_{H¹}` and `Y = ∫ ‖F‖²_{L²}`, uniformly for time intervals of length `s ≤ T`. Here `z`,
`D` and `W` stand for `‖u(t)‖²_{H¹}`, `∫ ‖∂ₜu‖²_{L²}` and `∫ ‖u‖²_{W^{2,2}(V)}`. -/
private theorem exists_forall_le_mul_data {lam δ : ℝ} (hlam : 0 < lam)
    (C₀ Lam B gamma L T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃s X Y E I : ℝ⦄, s ≤ T → 0 ≤ X → 0 ≤ Y →
      I = (lam / 2)⁻¹ * Real.exp (2 * (lam / 2 + |gamma| + B ^ 2 / (2 * lam)) * s) *
        (X + (lam / 2)⁻¹ * Y) →
      E = 2 * Real.exp (2 * max L 0 * s / lam) *
        ((Lam + lam / 2) * X + 2 * Y + 2 * (|B| + |gamma| + lam / 2) ^ 2 * I) →
      (∀ ⦃z D : ℝ⦄, 0 ≤ z → 0 ≤ D → lam / 2 * z + D ≤ E → z + D ≤ C * (X + Y)) ∧
      ∀ ⦃W : ℝ⦄, W ≤ 3 * (C₀ * (1 + δ⁻¹ ^ 2)) ^ 2 * (δ ^ 4 / lam ^ 2 * (Y + E) + I) →
        W ≤ C * (X + Y) := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_forall_dataBound_le hlam Lam B gamma L T
  set R : ℝ := 3 * (C₀ * (1 + δ⁻¹ ^ 2)) ^ 2
  refine ⟨(2 / lam + 1) * P + R * (δ ^ 4 / lam ^ 2 * (1 + P) + Q), by positivity,
    fun s X Y E I hs hX hY hI hE => ?_⟩
  obtain ⟨hEP, hIQ⟩ := hPQ hs hX hY
  rw [← hI] at hEP hIQ
  rw [← hE] at hEP
  refine ⟨fun z D hz hD hzD => ?_, fun W hW => hW.trans ?_⟩
  · have hle := hzD.trans hEP
    calc z + D = 2 / lam * (lam / 2 * z) + D := by field_simp
      _ ≤ 2 / lam * (P * (X + Y)) + P * (X + Y) := by
        gcongr 2 / lam * ?_ + ?_
        · linarith [hle]
        · linarith [hle, mul_nonneg (half_pos hlam).le hz]
      _ = (2 / lam + 1) * P * (X + Y) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · calc _ ≤ R * (δ ^ 4 / lam ^ 2 * (Y + P * (X + Y)) + Q * (X + Y)) := by gcongr
      _ ≤ R * (δ ^ 4 / lam ^ 2 * ((1 + P) * (X + Y)) + Q * (X + Y)) := by
        gcongr
        linarith
      _ = R * (δ ^ 4 / lam ^ 2 * (1 + P) + Q) * (X + Y) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

/-- **Improved regularity for the parabolic Dirichlet problem, in terms of the data** (Evans,
§7.1.3, Theorem 5, in its interior form, for time-dependent and not necessarily symmetric
coefficients). Fix `λ, Λ, β, γ`, Lipschitz constants `K` in space and `L` in time, a length `T` and
`δ > 0`. There is a constant `C`, depending only on these numbers and on the dimension `n`, with the
following property. Let `L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u` on `[t₀, t₁]`,
`t₀ ≤ t₁ ≤ t₀ + T`, where for every `t ∈ [t₀, t₁]` the principal coefficient `a(t, ·)` is
inverse-coercive on `Ω` with constants `λ, Λ` and `K`-Lipschitz on `Ω` in the operator norm of the
bilinear forms, and `a` is Lipschitz in time with constant `L`. Let `b` and `c` be jointly
measurable on `(t₀, t₁) × Ω`, with `‖b(t, ·)‖ ≤ β` and `|c(t, ·)| ≤ γ` almost everywhere on `Ω` for
almost every `t`. Let `u` be a weak solution of `∂ₜu + L(t) u = F` in `(t₀, t₁) × Ω`, `u = 0` on
`(t₀, t₁) × ∂Ω`, with forcing `F ∈ L²(t₀, t₁; L²(Ω))`, whose continuous `L²(Ω)`-valued
representative starts at `u₀ ∈ H¹₀(Ω)`. Then `u` has a weak time derivative
`∂ₜu ∈ L²(t₀, t₁; L²(Ω))`, with

`ess sup_t ‖u(t)‖²_{H¹} + ∫_{t₀}^{t₁} ‖∂ₜu‖²_{L²} ≤ C (‖u₀‖²_{H¹} + ∫_{t₀}^{t₁} ‖F‖²_{L²})`,

and on every open `V` whose `δ`-thickening is contained in `Ω` it lies in `L²(t₀, t₁; H²(V))`, with

`∫_{t₀}^{t₁} ‖u‖²_{W^{2,2}(V)} ≤ C (‖u₀‖²_{H¹} + ∫_{t₀}^{t₁} ‖F‖²_{L²})`.

No symmetry of `a`, no regularity of `∂Ω`, no boundedness of `Ω` or `V` and no sign condition on
`c` is needed. The dependence of the constants on the parameters is explicit in
`exists_hasWeakLineDerivOn_and_ae_mul_norm_sq_add_integral_le_of_lipschitzOnWith_of_lipschitz` and
`exists_memLp_lowerOrder_eq_restrictL_and_integral_norm_sq_le_of_lipschitzOnWith_of_lipschitz`. -/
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
  -- Without `0 < λ` there is no elliptic coefficient, and the statement is vacuous.
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, le_rfl, fun mu _ Omega a b c t₀ t₁ F u₀ u u' w ht _ hell =>
      absurd (hell t₀ (left_mem_Icc.2 ht)).pos hlam.not_gt⟩
  set B : ℝ := beta + Fintype.card ι ^ 2 * K
  set M : ℝ := (|Lam| + δ * |B| + δ * K + δ ^ 2 * |gamma|) / lam
  obtain ⟨C₀, -, hest⟩ :=
    exists_memLp_lowerOrder_eq_restrictL_and_integral_norm_sq_le_of_lipschitzOnWith_of_lipschitz
      (ι := ι) M
  obtain ⟨C, hC, hdata⟩ := exists_forall_le_mul_data (δ := δ) hlam C₀ Lam B gamma L T
  refine ⟨C, hC, fun mu _ Omega a b c t₀ t₁ F u₀ u u' w ht hT hell hK hLip hb hc hb_bound hc_bound
    hF h hu hu' heq hw hae h₀ => ?_⟩
  have ha : ∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega) := fun t ht =>
    (continuousOn_of_continuousOn_matrixBilinearForm (hK t ht).continuousOn).aestronglyMeasurable
      Omega.isOpen.measurableSet
  have hN := fun t ht => (hK t ht).matrixBilinearForm_sub_coefficientSymmetricPart
  obtain ⟨hzD, hW⟩ := hdata hT (sq_nonneg ‖u₀‖)
    (integral_nonneg (μ := volume.restrict (Ioo t₀ t₁)) fun s => sq_nonneg ‖F s‖) rfl rfl
  constructor
  · obtain ⟨d, hd, hdd, hu'd, hdE⟩ :=
      exists_hasWeakLineDerivOn_and_ae_mul_norm_sq_add_integral_le_of_lipschitzOnWith_of_lipschitz
        ht ha hell (fun t ht => (hell t ht).coefficientSymmetricPart) hN hLip hb hc hb_bound
        hc_bound hF h hu hu' heq hw hae h₀
    exact ⟨d, hd, hdd, hu'd, hdE.mono fun t htE =>
      hzD (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _) htE⟩
  · intro V hΩ
    have hM {x : ℝ} (hx : x ≤ |Lam| + δ * |B| + δ * K + δ ^ 2 * |gamma|) : x ≤ M * lam := by
      rwa [div_mul_cancel₀ _ hlam.ne']
    have h₁ := abs_nonneg Lam
    have h₂ := mul_nonneg hδ.le (abs_nonneg B)
    have h₃ := mul_nonneg hδ.le K.coe_nonneg
    have h₄ := mul_nonneg (sq_nonneg δ) (abs_nonneg gamma)
    obtain ⟨U, hUL, hU, hUE⟩ := hest mu ht hδ hΩ ha hell
      (fun t ht => (hell t ht).coefficientSymmetricPart) hN hLip
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
        ((hK t (Ioo_subset_Icc_self ht)).mono hΩ).matrixBilinearForm_coefficientSymmetricPart)
      hb hc hb_bound hc_bound (hM (by linarith [le_abs_self Lam]))
      (hM (by linarith [mul_le_mul_of_nonneg_left (le_abs_self B) hδ.le])) (hM (by linarith))
      (hM (by linarith [mul_le_mul_of_nonneg_left (le_abs_self gamma) (sq_nonneg δ)]))
      hF h hu hu' heq hw hae h₀
    exact ⟨U, hUL, hU, hW hUE⟩

attribute [local instance] W1p0.instStrongDualNormedAddCommGroup W1p0.instStrongDualNormedSpace

/-- **Existence with improved regularity for the parabolic Dirichlet problem** (Evans, §7.1.3,
Theorem 5, in its interior form, for time-dependent and not necessarily symmetric coefficients). Let
`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u`, where every `a(t, ·)`, `t ∈ [t₀, t₁]`, is
inverse-coercive on `Ω` with constants `λ, Λ` and `K`-Lipschitz on `Ω` in the operator norm of the
bilinear forms, `a` is `L`-Lipschitz in time, and `b`, `c` are jointly measurable, with
`‖b(t, ·)‖ ≤ β` and `|c(t, ·)| ≤ γ` almost everywhere on `Ω` for almost every `t`. For every
`F ∈ L²(t₀, t₁; L²(Ω))` and `u₀ ∈ H¹₀(Ω)` the problem `∂ₜu + L(t) u = F` in `(t₀, t₁) × Ω`, `u = 0`
on `(t₀, t₁) × ∂Ω`, `u(t₀) = u₀`, has a weak solution
`u ∈ L^∞(t₀, t₁; H¹₀(Ω)) ∩ L²(t₀, t₁; H²_loc(Ω))` with `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`. The weak solution
is unique (`TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`), and its norms in
these spaces are bounded by the data
(`exists_forall_norm_sq_add_integral_le_and_integral_norm_sq_le_of_lipschitz`). -/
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
  have hN := fun t ht => (hK t ht).matrixBilinearForm_sub_coefficientSymmetricPart
  have ha : ∀ t ∈ Icc t₀ t₁, AEStronglyMeasurable (a t) (mu.restrict Omega) := fun t ht =>
    (continuousOn_of_continuousOn_matrixBilinearForm (hK t ht).continuousOn).aestronglyMeasurable
      Omega.isOpen.measurableSet
  -- `a` is continuous, hence jointly measurable, on `[t₀, t₁] × Ω`.
  have ha' : AEStronglyMeasurable (Function.uncurry a)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)) := by
    rw [Measure.prod_restrict]
    exact ((continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      continuousOn_uncurry_apply_of_lipschitzOnWith hK hLip i j).mono
        (prod_mono_left Ioo_subset_Icc_self)).aestronglyMeasurable
          (measurableSet_Ioo.prod Omega.isOpen.measurableSet)
  have hf := (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual.comp_memLp' hF
  obtain ⟨u, u', w, hu, hu', h, heq, hw, hae, h₀⟩ :=
    exists_hasWeakLineDerivOn_gelfandDual_energyFormH1 ht ha' hb hc
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
        hell t (Ioo_subset_Icc_self ht)) hb_bound hc_bound hf (W1p0.valueL u₀)
  simp only [Function.comp_apply, ContinuousLinearMap.gelfandDual_apply] at heq
  obtain ⟨d, hd, hdd, hu'd, hu_top⟩ :=
    exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith_of_lipschitz ha hell hN
      hLip hb hc hb_bound hc_bound hF h hu hu' heq hw hae h₀
  refine ⟨u, d, w, hu_top, hd, hdd, ?_, hw, hae, h₀, fun V hV hVΩ => ?_⟩
  · filter_upwards [heq, hu'd] with t ht hdt v using hdt v ▸ ht v
  exact exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith_of_lipschitz hell
    (fun x hx => ⟨K, Omega, Omega.isOpen.mem_nhds hx, fun t ht =>
      (hK t ht).matrixBilinearForm_coefficientSymmetricPart⟩) hN hLip hb hc hb_bound hc_bound hF h
    hu hu' heq hw hae h₀ hV hVΩ

end PDE

end TauCeti
