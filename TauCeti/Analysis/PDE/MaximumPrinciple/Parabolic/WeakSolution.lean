/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.DirichletProblem
public import TauCeti.Analysis.Sobolev.EvolutionSpace.MaximumPrinciple
public import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak

/-!
# The weak maximum principle for parabolic equations in divergence form

Let `Ω ⊆ ℝⁿ` be open and let

`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u`

have, for almost every `t`, coefficients measurable on `Ω` with `a(t, ·)` uniformly elliptic in the
almost-everywhere inverse-coercive sense (`TauCeti.PDE.IsUniformlyEllipticAE`) and `b(t, ·)`,
`c(t, ·)` bounded almost everywhere on `Ω`, as in the uniqueness theorem for the parabolic
Dirichlet problem (`TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`). No bound at
every point of `Ω` is needed, so the coefficients may be any representatives of their classes in
`L^∞`, and joint measurability in `(t, x)`, which existence of solutions uses, is not needed. A
function `u ∈ L²(t₀, t₁; H¹₀(Ω))` whose image in `H⁻¹(Ω)` has a weak time derivative
`u' ∈ L²(t₀, t₁; H⁻¹(Ω))` is a **weak subsolution** of `∂ₜu + L(t) u = f`, `u = 0` on
`(t₀, t₁) × ∂Ω`, when

`u'(t)(v) + a_t(u(t), v) ≤ f(t)(v)` for every `v ∈ H¹₀(Ω)` with `v ≥ 0`, for almost every `t`,

where `a_t` is the energy form of `L(t)`; it is a weak supersolution when the reverse inequality
holds. The **weak maximum principle**
(`TauCeti.PDE.nonpos_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`) says that a weak subsolution
with `f = 0` whose continuous `L²(Ω)`-valued representative `w` satisfies `w(t₀) ≤ 0` has
`w(t) ≤ 0` almost everywhere in `Ω` for every `t ∈ [t₀, t₁]`. The **weak comparison principle**
(`TauCeti.PDE.le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`) says that a weak subsolution and a
weak supersolution of the same equation with ordered initial values stay ordered. No sign
condition on `c` and no smallness of the drift `b` is needed, and `Ω` need not be bounded or
regular. A nonpositive forcing term is covered by comparison with the solution `0`.

At a positive level the sign of `c` matters. If `c ≥ 0` and `k ≥ 0`, a weak subsolution with
`w(t₀) ≤ k` almost everywhere has `w(t) ≤ k` almost everywhere for every `t ∈ [t₀, t₁]`
(`TauCeti.PDE.ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`), and a weak supersolution
with `-k ≤ w(t₀)` has `-k ≤ w(t)`
(`TauCeti.PDE.ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`).
Since `u` vanishes on the lateral boundary, this bounds `u` above by the larger of `0` and its
supremum on the parabolic boundary. For a weak solution the two give the `L^∞` bound
`‖w(t)‖_∞ ≤ ‖w(t₀)‖_∞` (`TauCeti.PDE.ae_abs_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`).
Without the sign condition the bound fails: on `Ω = (0, π)` with `a = 1`, `b = 0` and `c = -2`,
the function `u(t, x) = eᵗ sin x` solves `∂ₜu - ∂ₓ²u - 2 u = 0` with `u(0) ≤ 1`, but
`u(t, π/2) = eᵗ > 1` for `t > 0`.

The principle at a level allows **nonzero values on the lateral boundary**. Let
`u ∈ L²(t₀, t₁; H¹(Ω))` have image in `H⁻¹(Ω)` with weak time derivative `u' ∈ L²(t₀, t₁; H⁻¹(Ω))`,
and let `u` be a weak subsolution, the inequality being tested on `v ∈ H¹₀(Ω)` with `v ≥ 0` as
before. If `c ≥ 0`, `u ≤ k` on `(t₀, t₁) × ∂Ω` in the sense that `(u(t) - k)⁺ ∈ H¹₀(Ω)` for almost
every `t`, and `w(t₀) ≤ k`, then `w(t) ≤ k` for every `t ∈ [t₀, t₁]`
(`TauCeti.PDE.ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem`); a weak
supersolution with `(-u(t) - k)⁺ ∈ H¹₀(Ω)` and `-k ≤ w(t₀)` has `-k ≤ w(t)`
(`TauCeti.PDE.ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem`). So a
weak subsolution is bounded above by the larger of `0` and its supremum on the parabolic boundary,
whatever its lateral boundary values. The principles for `u ∈ L²(t₀, t₁; H¹₀(Ω))` at a level are
the case of zero lateral values.

All of these are specializations of the abstract principles in a Gelfand triple
`V ↪ L²(ν) ↪ V*` with a truncation on `V` compatible with that of `L²(ν)`
(`TauCeti.HasWeakLineDerivOn.nonpos_of_gelfandDual`,
`TauCeti.HasWeakLineDerivOn.le_of_gelfandDual`, `TauCeti.HasWeakLineDerivOn.ae_le_of_gelfandDual`,
`TauCeti.HasWeakLineDerivOn.ae_neg_le_of_gelfandDual`), for a family of operators
`A(t) : V → V*` with `A(t)(v)((v - k)⁺) ≥ -β ‖(v - k)⁺‖²_{L²}` for some constant `β`. With lateral
values the triple is `H¹₀(Ω) ⊆ H¹(Ω) ↪ L²(Ω)`, with the orthogonal projection onto `H¹₀(Ω)`
(`TauCeti.HasWeakLineDerivOn.ae_le_of_gelfandDual_comp`,
`TauCeti.HasWeakLineDerivOn.ae_neg_le_of_gelfandDual_comp`), and the boundary bound places the
truncation in `H¹₀(Ω)`.

## The argument

The abstract principles test the inequality with `(u(t) - k)⁺` and close the estimate with
Grönwall's inequality, so it remains to verify the lower bound on `A(t)`. For the energy form,
`a_t(u, u⁺) = a_t(u⁺, u⁺)` (`TauCeti.PDE.energyFormH1_posPart_right`), since the integrand
vanishes where `u ≤ 0`, and Gårding's inequality bounds `a_t(u⁺, u⁺)` below by
`-β ‖u⁺‖²_{L²}`. A negative `c` only enters through `β`, which is why no sign condition is needed
at the level zero. At a level `k > 0`,
`a_t(u, (u - k)⁺) = a_t((u - k)⁺, (u - k)⁺) + k ∫ c (u - k)⁺`, and the last term is nonnegative
because `c ≥ 0`
(`TauCeti.PDE.energyFormH1_posPartAbove_self_le`). Gårding's inequality holds on all of `H¹(Ω)`,
so the same bound holds for `u ∈ H¹(Ω)`, which is what the case of lateral values uses.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1, for weak solutions of the
  parabolic Dirichlet problem.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter VI, for weak solutions of parabolic equations and their maximum principle.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace

namespace TauCeti

/-! ### Divergence-form operators on `H¹₀(Ω)` -/

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
  {t₀ t₁ lam Lam beta gamma : ℝ}

/-- The orthogonal projection onto `H¹₀(Ω)` fixes its elements. -/
private theorem subtypeL_orthogonalProjectionOnto_of_mem {v : W1p mu Omega 2}
    (hv : v ∈ w1p0Submodule mu Omega 2) :
    (w1p0Submodule mu Omega 2).toSubmodule.subtypeL
      ((w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto v) = v := by
  rw [Submodule.subtypeL_apply, ← Submodule.starProjection_apply]
  exact Submodule.starProjection_eq_self_iff.2 hv

/-- A truncation `(v - k)⁺` of `v ∈ H¹(Ω)` below an element of `H¹₀(Ω)` lies in `H¹₀(Ω)`, so the
orthogonal projection onto `H¹₀(Ω)` fixes it. -/
private theorem subtypeL_orthogonalProjectionOnto_posPartAbove_of_le {k : ℝ} (hk : 0 ≤ k)
    (v : W1p mu Omega 2) (v₀ : (w1p0Submodule mu Omega 2).toSubmodule)
    (hle : W1p.value (W1p.posPartAbove (by norm_num) hk v) ≤
      W1p.value ((w1p0Submodule mu Omega 2).toSubmodule.subtypeL v₀)) :
    (w1p0Submodule mu Omega 2).toSubmodule.subtypeL
        ((w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto
          (W1p.posPartAbove (by norm_num) hk v)) =
      W1p.posPartAbove (by norm_num) hk v := by
  simp only [Submodule.subtypeL_apply] at hle
  exact subtypeL_orthogonalProjectionOnto_of_mem
    (W1p.mem_w1p0Submodule_of_nonneg_of_le (by norm_num) v₀.property
      (W1p.value_posPartAbove_nonneg_ae _ hk v) ((Lp.coeFn_le _ _).2 hle))

section StandingHypotheses

variable [DecidableEq ι]
  (ha : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), AEStronglyMeasurable (a t) (mu.restrict Omega))
  (hb : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), AEStronglyMeasurable (b t) (mu.restrict Omega))
  (hc : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), AEStronglyMeasurable (c t) (mu.restrict Omega))
  (hell : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
    IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
  (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, ‖b t x‖ ≤ beta)
  (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, ‖c t x‖ ≤ gamma)

include ha hb hc hell hb_bound hc_bound

/-- Under the standing hypotheses on a nondegenerate interval, the energy forms of `L(t)` are the
values of a family of bounded operators `A(t) : H¹₀(Ω) → H⁻¹(Ω)` satisfying the lower bound
`-K ‖u⁺‖²_{L²} ≤ A(t)(u)(u⁺)` of `TauCeti.HasWeakLineDerivOn.nonpos_of_gelfandDual`, where
`K = λ/2 + |γ| + β²/(2λ)` is the Gårding constant and `β`, `γ` bound the drift and the
potential. -/
private theorem exists_ae_neg_mul_le_energyFormH1_posPart (ht : t₀ < t₁) :
    ∃ A : ℝ → W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (W1p0 mu Omega 2),
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ u v : W1p0 mu Omega 2,
        A t u v = energyFormH1 (a t) (b t) (c t) (u : W1p mu Omega 2) (v : W1p mu Omega 2)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        -(lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) *
            ‖W1p0.valueL (W1p0.posPart (by norm_num) v)‖ ^ 2 ≤
          A t v (W1p0.posPart (by norm_num) v) := by
  -- `have` then `obtain`: destructuring the application directly times out in elaboration.
  have hA := exists_ae_apply_eq_energyFormH1_of_lt ht hell hb_bound hc_bound ha hb hc
  obtain ⟨hlam, -, A, hA_apply⟩ := hA
  refine ⟨A, hA_apply, ?_⟩
  filter_upwards [hA_apply, ae_garding_energyFormH1 hell hb_bound hc_bound ha hb hc]
    with t hAt hgt v
  -- `a_t(v, v⁺) = a_t(v⁺, v⁺)`, which Gårding's inequality bounds below.
  have hg := hgt (W1p0.posPart (by norm_num) v)
  rw [W1p0.coe_posPart, ← energyFormH1_posPart_right] at hg
  rw [hAt, W1p0.coe_posPart]
  have : 0 ≤ lam / 2 * ‖W1p0.posPart (mu := mu) (Omega := Omega) (p := 2) (by norm_num) v‖ ^ 2 :=
    by positivity
  linarith

/-- **The weak maximum principle for the parabolic Dirichlet problem.** Under the standing
hypotheses on the coefficients of `TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`,
let `u ∈ L²(t₀, t₁; H¹₀(Ω))` have weak time derivative `u' ∈ L²(t₀, t₁; H⁻¹(Ω))` and be a weak
subsolution of `∂ₜu + L(t) u = 0`: `u'(t)(v) + a_t(u(t), v) ≤ 0` for every `v ∈ H¹₀(Ω)` with
`v ≥ 0`, for almost every `t`. If the continuous `L²(Ω)`-valued representative `w` of `u` satisfies
`w(t₀) ≤ 0`, then `w(t) ≤ 0` for every `t ∈ [t₀, t₁]`. No sign condition on `c` is needed. -/
theorem nonpos_of_hasWeakLineDerivOn_gelfandDual_energyFormH1 {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) ≤ 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w) (h₀ : w t₀ ≤ 0)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    w t ≤ 0 := by
  rcases le_or_gt t₁ t₀ with h10 | h01
  · rw [le_antisymm (ht.2.trans h10) ht.1]
    exact h₀
  obtain ⟨A, hA_apply, hA⟩ :=
    exists_ae_neg_mul_le_energyFormH1_posPart ha hb hc hell hb_bound hc_bound h01
  refine h.nonpos_of_gelfandDual (W1p0.continuous_posPart _) (W1p0.norm_posPart_le _)
    (W1p0.valueL_posPart _) hu hu' hA ?_ hw hae h₀ ht
  filter_upwards [hsub, hA_apply] with r hsubr hAr v hv
  rw [hAr (u r) v]
  exact hsubr v hv

/-- **The weak comparison principle for the parabolic Dirichlet problem.** Under the standing
hypotheses on the coefficients of `TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`,
let `u₁, u₂ ∈ L²(t₀, t₁; H¹₀(Ω))` have weak time derivatives `u₁', u₂' ∈ L²(t₀, t₁; H⁻¹(Ω))`, with
`u₁` a weak subsolution and `u₂` a weak supersolution of `∂ₜu + L(t) u = f`: for almost every `t`
and every `v ∈ H¹₀(Ω)` with `v ≥ 0`,

`u₁'(t)(v) + a_t(u₁(t), v) ≤ f(t)(v) ≤ u₂'(t)(v) + a_t(u₂(t), v)`.

If their continuous `L²(Ω)`-valued representatives satisfy `w₁(t₀) ≤ w₂(t₀)`, then
`w₁(t) ≤ w₂(t)` for every `t ∈ [t₀, t₁]`. No sign condition on `c` is needed. -/
theorem le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u₁ u₂ : ℝ → W1p0 mu Omega 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w₁ w₂ : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u₁' t v + energyFormH1 (a t) (b t) (c t) (u₁ t : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
        f t v)
    (hsup : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      f t v ≤
        u₂' t v + energyFormH1 (a t) (b t) (c t) (u₂ t : W1p mu Omega 2) (v : W1p mu Omega 2))
    (hw₁ : ContinuousOn w₁ (Icc t₀ t₁))
    (hae₁ : (fun t => W1p0.valueL (u₁ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc t₀ t₁))
    (hae₂ : (fun t => W1p0.valueL (u₂ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₂)
    (h₀ : w₁ t₀ ≤ w₂ t₀) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    w₁ t ≤ w₂ t := by
  rcases le_or_gt t₁ t₀ with h10 | h01
  · rw [le_antisymm (ht.2.trans h10) ht.1]
    exact h₀
  obtain ⟨A, hA_apply, hA⟩ :=
    exists_ae_neg_mul_le_energyFormH1_posPart ha hb hc hell hb_bound hc_bound h01
  have hsub' : ∀ᵐ r ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u₁' r v + A r (u₁ r) v ≤ f r v := by
    filter_upwards [hsub, hA_apply] with r hsubr hAr v hv
    rw [hAr (u₁ r) v]
    exact hsubr v hv
  have hsup' : ∀ᵐ r ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      f r v ≤ u₂' r v + A r (u₂ r) v := by
    filter_upwards [hsup, hA_apply] with r hsupr hAr v hv
    rw [hAr (u₂ r) v]
    exact hsupr v hv
  -- The implicit arguments are given explicitly: inferring them by unification times out.
  exact h₁.le_of_gelfandDual (f := f) (A := A) (P := W1p0.posPart (by norm_num))
    (β := lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) (W1p0.continuous_posPart _)
    (W1p0.norm_posPart_le _) (W1p0.valueL_posPart _) h₂ hu₁ hu₁' hu₂ hu₂' hA hsub' hsup' hw₁ hae₁
    hw₂ hae₂ h₀ ht

/-- Under the standing hypotheses, if moreover `c ≥ 0` and `k ≥ 0`, the energy forms of `L(t)`
satisfy `-K ‖(v - k)⁺‖²_{L²} ≤ a_t(v, (v - k)⁺)` for every `v ∈ H¹(Ω)` with `(v - k)⁺ ∈ H¹₀(Ω)`
and almost every `t`, with the Gårding constant `K = λ/2 + |γ| + β²/(2λ)`. This is the lower bound
of `TauCeti.HasWeakLineDerivOn.ae_le_of_gelfandDual_comp` for `H¹₀(Ω) ⊆ H¹(Ω)`. -/
private theorem ae_neg_mul_le_energyFormH1_posPartAbove
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p mu Omega 2,
      (w1p0Submodule mu Omega 2).toSubmodule.subtypeL
          ((w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto
            (W1p.posPartAbove (by norm_num) hk v)) = W1p.posPartAbove (by norm_num) hk v →
      -(lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) *
          ‖W1p.value (W1p.posPartAbove (by norm_num) hk v)‖ ^ 2 ≤
        energyFormH1 (a t) (b t) (c t) v
          ((w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto
            (W1p.posPartAbove (by norm_num) hk v) : W1p mu Omega 2) := by
  filter_upwards [ha, hb, hc, hell, hb_bound, hc_bound,
    ae_memLp_energyIntegrand_of_isUniformlyEllipticAE hell hb_bound hc_bound ha hb hc, hc_nonneg]
    with t hat hbt hct hellt hbt' hct' hint hcnt v hv
  rw [Submodule.subtypeL_apply] at hv
  rw [hv]
  -- `a_t((v - k)⁺, (v - k)⁺) ≤ a_t(v, (v - k)⁺)` since `c ≥ 0` and `k ≥ 0`, and Gårding's
  -- inequality on `H¹(Ω)` bounds the left side below.
  have hg := hellt.garding_energyFormH1_self_norm_of_norm_le hat hbt hct hbt'
    (hct'.mono fun x hx => hx.trans (le_abs_self _)) (W1p.posPartAbove (by norm_num) hk v)
  have hle := energyFormH1_posPartAbove_self_le hint hcnt hk v
  have : 0 ≤ lam / 2 *
      ‖W1p.posPartAbove (mu := mu) (Omega := Omega) (p := 2) (by norm_num) hk v‖ ^ 2 :=
    mul_nonneg (by linarith [hellt.pos]) (by positivity)
  linarith

/-- **The weak maximum principle at a level `k ≥ 0` with nonzero lateral boundary values.** Under
the standing hypotheses on the coefficients of
`TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose moreover that `c ≥ 0`.
Let `u ∈ L²(t₀, t₁; H¹(Ω))` be such that its image in `H⁻¹(Ω)` has a weak time derivative
`u' ∈ L²(t₀, t₁; H⁻¹(Ω))`, and let `u` be a weak subsolution of `∂ₜu + L(t) u = 0`:
`u'(t)(v) + a_t(u(t), v) ≤ 0` for every `v ∈ H¹₀(Ω)` with `v ≥ 0`, for almost every `t`. Suppose
that `u ≤ k` on the lateral boundary `(t₀, t₁) × ∂Ω`, in the sense that `(u(t) - k)⁺ ∈ H¹₀(Ω)` for
almost every `t`. If the continuous `L²(Ω)`-valued representative `w` of `u` satisfies `w(t₀) ≤ k`
almost everywhere in `Ω`, then `w(t) ≤ k` almost everywhere in `Ω` for every `t ∈ [t₀, t₁]`. -/
theorem ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) {u : ℝ → W1p mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p.value (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hbdry : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      W1p.posPartAbove (by norm_num) hk (u t) ∈ w1p0Submodule mu Omega 2)
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u' t v + energyFormH1 (a t) (b t) (c t) (u t) (v : W1p mu Omega 2) ≤ 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p.value (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, w t₀ x ≤ k) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, w t x ≤ k := by
  -- `H¹₀(Ω) ⊆ H¹(Ω)` with the orthogonal projection, and the truncation `(v - k)⁺` on `H¹(Ω)`.
  refine HasWeakLineDerivOn.ae_le_of_gelfandDual_comp (ι := W1p.value)
    (j := (w1p0Submodule mu Omega 2).toSubmodule.subtypeL)
    (π := (w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto)
    (A := fun t v v₀ => energyFormH1 (a t) (b t) (c t) v (v₀ : W1p mu Omega 2))
    (P := W1p.posPartAbove (by norm_num) hk)
    (β := lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) hk (W1p.continuous_posPartAbove _ hk)
    (W1p.norm_posPartAbove_le _ hk) (fun v => by simp [W1p.value_posPartAbove]) ?_
    (by rwa [← W1p0.valueL_eq_comp]) hu hu' ?_ ?_ ?_ hw hae h₀ ht
  · exact subtypeL_orthogonalProjectionOnto_posPartAbove_of_le hk
  · exact hbdry.mono fun r hr => subtypeL_orthogonalProjectionOnto_of_mem hr
  · exact ae_neg_mul_le_energyFormH1_posPartAbove ha hb hc hell hb_bound hc_bound hc_nonneg hk
  · filter_upwards [hsub] with r hr v₀ hv₀
    exact hr v₀ (by simpa using hv₀)

/-- **The weak minimum principle at a level `-k ≤ 0` with nonzero lateral boundary values.** Under
the standing hypotheses on the coefficients of
`TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose moreover that `c ≥ 0`.
Let `u ∈ L²(t₀, t₁; H¹(Ω))` be such that its image in `H⁻¹(Ω)` has a weak time derivative
`u' ∈ L²(t₀, t₁; H⁻¹(Ω))`, and let `u` be a weak supersolution of `∂ₜu + L(t) u = 0`:
`0 ≤ u'(t)(v) + a_t(u(t), v)` for every `v ∈ H¹₀(Ω)` with `v ≥ 0`, for almost every `t`. Suppose
that `-k ≤ u` on the lateral boundary `(t₀, t₁) × ∂Ω`, in the sense that `(-u(t) - k)⁺ ∈ H¹₀(Ω)`
for almost every `t`. If the continuous `L²(Ω)`-valued representative `w` of `u` satisfies
`-k ≤ w(t₀)` almost everywhere in `Ω`, then `-k ≤ w(t)` almost everywhere in `Ω` for every
`t ∈ [t₀, t₁]`. -/
theorem ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) {u : ℝ → W1p mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p.value (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hbdry : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      W1p.posPartAbove (by norm_num) hk (-u t) ∈ w1p0Submodule mu Omega 2)
    (hsup : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      0 ≤ u' t v + energyFormH1 (a t) (b t) (c t) (u t) (v : W1p mu Omega 2))
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p.value (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, -k ≤ w t₀ x) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, -k ≤ w t x := by
  -- `H¹₀(Ω) ⊆ H¹(Ω)` with the orthogonal projection, and the truncation `(v - k)⁺` on `H¹(Ω)`.
  refine HasWeakLineDerivOn.ae_neg_le_of_gelfandDual_comp (ι := W1p.value)
    (j := (w1p0Submodule mu Omega 2).toSubmodule.subtypeL)
    (π := (w1p0Submodule mu Omega 2).toSubmodule.orthogonalProjectionOnto)
    (A := fun t v v₀ => energyFormH1 (a t) (b t) (c t) v (v₀ : W1p mu Omega 2))
    (P := W1p.posPartAbove (by norm_num) hk)
    (β := lam / 2 + |gamma| + beta ^ 2 / (2 * lam)) hk (W1p.continuous_posPartAbove _ hk)
    (W1p.norm_posPartAbove_le _ hk) (fun v => by simp [W1p.value_posPartAbove]) ?_
    (by rwa [← W1p0.valueL_eq_comp]) hu hu' ?_ (fun t v v₀ => energyFormH1_neg_left _ _ _ v _) ?_
    ?_ hw hae h₀ ht
  · exact subtypeL_orthogonalProjectionOnto_posPartAbove_of_le hk
  · exact hbdry.mono fun r hr => subtypeL_orthogonalProjectionOnto_of_mem hr
  · exact ae_neg_mul_le_energyFormH1_posPartAbove ha hb hc hell hb_bound hc_bound hc_nonneg hk
  · filter_upwards [hsup] with r hr v₀ hv₀
    exact hr v₀ (by simpa using hv₀)

/-- **The weak maximum principle for the parabolic Dirichlet problem at a level `k ≥ 0`.** Under
the standing hypotheses on the coefficients of
`TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose moreover that `c ≥ 0`.
Let `u ∈ L²(t₀, t₁; H¹₀(Ω))` have weak time derivative `u' ∈ L²(t₀, t₁; H⁻¹(Ω))` and be a weak
subsolution of `∂ₜu + L(t) u = 0`: `u'(t)(v) + a_t(u(t), v) ≤ 0` for every `v ∈ H¹₀(Ω)` with
`v ≥ 0`, for almost every `t`. If the continuous `L²(Ω)`-valued representative `w` of `u` satisfies
`w(t₀) ≤ k` almost everywhere in `Ω`, then `w(t) ≤ k` almost everywhere in `Ω` for every
`t ∈ [t₀, t₁]`. That is, `u` is bounded above by the larger of `0` and its supremum on the
parabolic boundary. -/
theorem ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) ≤ 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, w t₀ x ≤ k) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, w t x ≤ k :=
  -- A function with zero boundary values is at most `k` on the lateral boundary.
  ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem ha hb hc hell hb_bound
    hc_bound hc_nonneg hk (u := fun t => (u t : W1p mu Omega 2))
    (by simpa only [W1p0.valueL_apply] using h)
    ((w1p0Submodule mu Omega 2).toSubmodule.subtypeL.comp_memLp' hu) hu'
    (Eventually.of_forall fun r => W1p.posPartAbove_mem_w1p0Submodule _ hk (u r).property) hsub hw
    (by simpa only [W1p0.valueL_apply] using hae) h₀ ht

/-- **The weak minimum principle for the parabolic Dirichlet problem at a level `-k ≤ 0`.** Under
the standing hypotheses on the coefficients of
`TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose moreover that `c ≥ 0`.
Let `u ∈ L²(t₀, t₁; H¹₀(Ω))` have weak time derivative `u' ∈ L²(t₀, t₁; H⁻¹(Ω))` and be a weak
supersolution of `∂ₜu + L(t) u = 0`: `0 ≤ u'(t)(v) + a_t(u(t), v)` for every `v ∈ H¹₀(Ω)` with
`v ≥ 0`, for almost every `t`. If the continuous `L²(Ω)`-valued representative `w` of `u` satisfies
`-k ≤ w(t₀)` almost everywhere in `Ω`, with `k ≥ 0`, then `-k ≤ w(t)` almost everywhere in `Ω` for
every `t ∈ [t₀, t₁]`. -/
theorem ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsup : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      0 ≤ u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2))
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, -k ≤ w t₀ x) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, -k ≤ w t x :=
  -- A function with zero boundary values is at least `-k` on the lateral boundary.
  ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem ha hb hc hell
    hb_bound hc_bound hc_nonneg hk (u := fun t => (u t : W1p mu Omega 2))
    (by simpa only [W1p0.valueL_apply] using h)
    ((w1p0Submodule mu Omega 2).toSubmodule.subtypeL.comp_memLp' hu) hu'
    (Eventually.of_forall fun r => W1p.posPartAbove_mem_w1p0Submodule _ hk (-(u r)).property)
    hsup hw
    (by simpa only [W1p0.valueL_apply] using hae) h₀ ht

/-- **The `L^∞` bound for the parabolic Dirichlet problem.** Under the standing hypotheses on the
coefficients of `TauCeti.PDE.eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose moreover
that `c ≥ 0`. Let `u ∈ L²(t₀, t₁; H¹₀(Ω))` have weak time derivative
`u' ∈ L²(t₀, t₁; H⁻¹(Ω))` and be a weak solution of `∂ₜu + L(t) u = 0`. If the continuous
`L²(Ω)`-valued representative `w` of `u` satisfies `|w(t₀)| ≤ k` almost everywhere in `Ω`, then
`|w(t)| ≤ k` almost everywhere in `Ω` for every `t ∈ [t₀, t₁]`: the solution operator does not
increase the essential supremum. -/
theorem ae_abs_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsol : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) = 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, |w t₀ x| ≤ k) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, |w t x| ≤ k := by
  -- The essential bound `k` is nonnegative unless `Ω` is null, in which case there is nothing to
  -- prove.
  rcases eq_zero_or_neZero (mu.restrict Omega) with hμ | hμ
  · simp [hμ]
  have hk : 0 ≤ k := by
    obtain ⟨x, hx⟩ := h₀.exists
    exact (abs_nonneg _).trans hx
  filter_upwards [ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1 ha hb hc hell hb_bound
      hc_bound hc_nonneg hk h hu hu' (hsol.mono fun r hr v _ => (hr v).le) hw hae
      (h₀.mono fun x hx => (abs_le.1 hx).2) ht,
    ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1 ha hb hc hell hb_bound hc_bound
      hc_nonneg hk h hu hu' (hsol.mono fun r hr v _ => (hr v).ge) hw hae
      (h₀.mono fun x hx => (abs_le.1 hx).1) ht] with x h₁ h₂
  exact abs_le.2 ⟨h₂, h₁⟩

end StandingHypotheses

end PDE

end TauCeti
