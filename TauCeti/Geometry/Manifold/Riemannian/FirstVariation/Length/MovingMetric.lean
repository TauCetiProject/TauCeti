/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VariationField
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curve
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Riemannian.Curve.MetricVariation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Speed and length variation of moving curves in a moving metric

For a family of curves `c` in a family of metrics `g`, the derivative of the squared
speed is the metric derivative on the velocity pair plus the covariant variation term.
At a regular slice it gives the derivative of the arc length.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §19.2.
* J. Morgan and G. Tian, *Correction to Section 19.2 of Ricci Flow and the Poincare Conjecture*,
  [arXiv:1512.00699](https://arxiv.org/abs/1512.00699).
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : ℝ → ℝ → M} {t u : ℝ}

variable [FiniteDimensional ℝ E]

section Speed

variable [IsManifold I 2 M] {n : ℕ∞ω}
  {g : ℝ → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}

/-- The squared-speed derivative is the sum of the metric derivative on the velocity pair
and twice the pairing of the covariant variation with the curve velocity. -/
theorem hasDerivAt_movingMetric_speed_sq {r : ℝ} (hn : 1 ≤ n)
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ c z.1 z.2) (t, u))
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (t, c t u))
    (hd : HasDerivAt (fun s ↦ (g s).inner (c t u)
      (curveVelocity I (c t) u) (curveVelocity I (c t) u)) r t) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn
    HasDerivAt (fun s ↦ (g s).inner (c s u) (curveVelocity I (c s) u) (curveVelocity I (c s) u))
      (r + 2 * Inner.inner ℝ
        (alongCurve (leviCivitaConnection I M) (c t)
          (fun x ↦ curveVelocity I (fun s ↦ c s x) t) u)
        (curveVelocity I (c t) u)) t := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  let G : ℝ × ℝ → ℝ := fun p ↦ (g p.1).inner (c p.2 u)
    (curveVelocity I (c p.2) u) (curveVelocity I (c p.2) u)
  have hG : DifferentiableAt ℝ G (t, t) :=
    (hc.contDiffAt_movingMetric_speed_sq (z := (t, t)) (c := c) (g := g)
      contDiffAt_fst (contDiff_snd.prodMk contDiff_const).contDiffAt hg).differentiableAt
        one_ne_zero
  have htime := (hasDerivAt_parameterCurve hG).unique hd
  have hfrozen := (g t).hasDerivAt_inner_curveVelocity_self hn hc
  have hcurve := (hasFDerivAt_timeSlice hG).hasDerivAt.unique hfrozen
  simpa only [id_eq, htime, hcurve] using
    TauCeti.hasDerivAt_comp_prodMk hG (hasDerivAt_id t)

end Speed

variable [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

/-- The length derivative of a regular moving curve is the integral of its speed derivative.
Both metric and curve hypotheses are local to the parameter interval and the central time. -/
theorem hasDerivAt_toReal_pathELength_movingMetric {a b : ℝ} {r : ℝ → ℝ} (hab : a ≤ b)
    (hc : ∀ x ∈ Icc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ c z.1 z.2) (t, x))
    (hg : ∀ x ∈ Icc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (t, c t x))
    (hvel : ∀ x ∈ Icc a b, curveVelocity I (c t) x ≠ 0)
    (hd : ∀ x ∈ Icc a b, HasDerivAt (fun s ↦ Real.sqrt ((g s).inner (c s x)
      (curveVelocity I (c s) x) (curveVelocity I (c s) x))) (r x) t) :
    HasDerivAt (fun s ↦ (Manifold.pathELength I
      (TauCeti.WithMetric.toWithMetric (g s) ∘ c s) a b).toReal)
      (∫ x in a..b, r x) t := by
  have hcentral : ∀ x ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ c z.1 z.2) (t, x) := by
    simpa only [uIcc_of_le hab] using hc
  have hi := TauCeti.hasDerivAt_intervalIntegral_of_contDiffAt
    (G := fun z : ℝ × ℝ ↦ Real.sqrt ((g z.1).inner (c z.1 z.2)
      (curveVelocity I (c z.1) z.2) (curveVelocity I (c z.1) z.2)))
    (fun x hx ↦ ((hcentral x hx).contDiffAt_movingMetric_speed_sq (z := (t, x))
      (c := c) (g := g) contDiffAt_fst contDiffAt_id (hg x (uIcc_of_le hab ▸ hx))).sqrt
        ((g t).pos _ _ (hvel x (uIcc_of_le hab ▸ hx))).ne')
    (by simpa only [uIcc_of_le hab] using hd)
  obtain ⟨U, V, hUo, hVo, htU, hV, hcUV⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn (I' := 𝓘(ℝ, ℝ × ℝ)) (J := I)
      isCompact_uIcc (by simp) hcentral
  apply hi.congr_of_eventuallyEq
  filter_upwards [hUo.mem_nhds htU] with s hs
  apply (g s).toReal_pathELength_toWithMetric_eq_integral hab
  intro x hx
  have hpoint : (s, x) ∈ U ×ˢ V := ⟨hs, hV (uIcc_of_le hab ▸ hx)⟩
  exact ((hcUV (s, x) hpoint).contMDiffAt ((hUo.prod hVo).mem_nhds hpoint)).of_le
    (by norm_num) |>.comp x (contDiff_prodMk_right s).contMDiff.contMDiffAt

end TauCeti.Manifold
