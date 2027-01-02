/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.Parameter.PowerSeries
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic

/-!
# The regularized Kummer function as a function of its parameters

Olver's regularized Kummer function `𝐌(a, b, z) = M(a, b, z) / Γ(b)` is Mathlib's
`Complex.regularizedHGFun {a} {b} z`, the sum of the series `∑ (a)ₙ zⁿ / (n! Γ(b + n))`. Since
`1 / Γ` is entire, every term of this series is an entire function of `a`, `b` and `z`, and the
series converges locally uniformly in all three variables (DLMF §13.2(i)). Hence `𝐌` is jointly
continuous and jointly holomorphic in `(a, b, z)`, and in particular entire in `a` and in `b`
separately; no parameter is excluded at the poles of `Γ(b)`.

The joint holomorphy is the case `p = q = 1` of
`Complex.analyticOnNhd_uncurry_regularizedHGFun`.

## Main results

* `Complex.differentiable_regularizedHGFun_singleton` — joint holomorphy of `𝐌` in `(a, b, z)`.
* `Complex.continuous_regularizedHGFun_singleton` — joint continuity of `𝐌` in `(a, b, z)`.
* `Continuous.regularizedHGFun_singleton` — `x ↦ 𝐌(f x, g x, h x)` is continuous for continuous
  `f`, `g` and `h`.
* `DifferentiableAt.regularizedHGFun_singleton`,
  `DifferentiableWithinAt.regularizedHGFun_singleton`,
  `DifferentiableOn.regularizedHGFun_singleton`, `Differentiable.regularizedHGFun_singleton` —
  `w ↦ 𝐌(f w, g w, h w)` is complex differentiable wherever `f`, `g` and `h` are, on any complex
  normed space.
* `Complex.differentiable_regularizedHGFun_singleton_left` and
  `Complex.differentiable_regularizedHGFun_singleton_right` — `𝐌` is entire in `a` and in `b`.
* `Complex.hasSum_deriv_regularizedHGFun_singleton_parameters`: the series of `𝐌(f t, g t, z)`
  may be differentiated term by term in `t`, for analytic `f` and `g`.

The statements and the composition lemmas are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Confluent/Regularized.lean`.
-/

public section

noncomputable section

open Filter

namespace Complex

/-- The regularized Kummer function `𝐌(a, b, z)` is jointly holomorphic in the parameters and the
argument. -/
theorem differentiable_regularizedHGFun_singleton :
    Differentiable ℂ fun p : ℂ × ℂ × ℂ => regularizedHGFun {p.1} {p.2.1} p.2.2 := fun p => by
  -- The `p = q = 1` case of the joint holomorphy of the generalized series.
  refine ((AnalyticAt.regularizedHGFun_map_univ (f := fun q : ℂ × ℂ × ℂ => ![q.1])
    (g := fun q => ![q.2.1]) (by omega) (.pi (Fin.forall_fin_one.2 analyticAt_fst))
    (.pi (Fin.forall_fin_one.2 (analyticAt_fst.comp analyticAt_snd)))
    (analyticAt_snd.comp analyticAt_snd) (by simp)).congr
    (Eventually.of_forall fun q => by simp)).differentiableAt

/-- The regularized Kummer function `𝐌(a, b, z)` is jointly continuous in the parameters and the
argument. -/
theorem continuous_regularizedHGFun_singleton :
    Continuous fun p : ℂ × ℂ × ℂ => regularizedHGFun {p.1} {p.2.1} p.2.2 :=
  differentiable_regularizedHGFun_singleton.continuous

/-- For continuous `f`, `g` and `h`, the function `x ↦ 𝐌(f x, g x, h x)` is continuous. -/
@[fun_prop]
theorem _root_.Continuous.regularizedHGFun_singleton {X : Type*} [TopologicalSpace X]
    {f g h : X → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => regularizedHGFun {f x} {g x} (h x) :=
  continuous_regularizedHGFun_singleton.comp (hf.prodMk (hg.prodMk hh))

section Comp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g h : E → ℂ} {s : Set E}
  {x : E}

/-- For `f`, `g` and `h` differentiable at `x` within `s`, so is `w ↦ 𝐌(f w, g w, h w)`. -/
@[fun_prop]
theorem _root_.DifferentiableWithinAt.regularizedHGFun_singleton
    (hf : DifferentiableWithinAt ℂ f s x) (hg : DifferentiableWithinAt ℂ g s x)
    (hh : DifferentiableWithinAt ℂ h s x) :
    DifferentiableWithinAt ℂ (fun w => regularizedHGFun {f w} {g w} (h w)) s x :=
  (differentiable_regularizedHGFun_singleton _).comp_differentiableWithinAt x
    (hf.prodMk (hg.prodMk hh))

/-- For `f`, `g` and `h` differentiable at `x`, so is `w ↦ 𝐌(f w, g w, h w)`. -/
@[fun_prop]
theorem _root_.DifferentiableAt.regularizedHGFun_singleton (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x) :
    DifferentiableAt ℂ (fun w => regularizedHGFun {f w} {g w} (h w)) x :=
  (differentiable_regularizedHGFun_singleton _).comp x (hf.prodMk (hg.prodMk hh))

/-- For `f`, `g` and `h` differentiable on `s`, so is `w ↦ 𝐌(f w, g w, h w)`. -/
@[fun_prop]
theorem _root_.DifferentiableOn.regularizedHGFun_singleton (hf : DifferentiableOn ℂ f s)
    (hg : DifferentiableOn ℂ g s) (hh : DifferentiableOn ℂ h s) :
    DifferentiableOn ℂ (fun w => regularizedHGFun {f w} {g w} (h w)) s := fun x hx =>
  (hf x hx).regularizedHGFun_singleton (hg x hx) (hh x hx)

/-- For differentiable `f`, `g` and `h`, the function `w ↦ 𝐌(f w, g w, h w)` is
differentiable. -/
@[fun_prop]
theorem _root_.Differentiable.regularizedHGFun_singleton (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) :
    Differentiable ℂ fun w => regularizedHGFun {f w} {g w} (h w) := fun x =>
  (hf x).regularizedHGFun_singleton (hg x) (hh x)

end Comp

/-- For fixed `b` and `z`, the regularized Kummer function `a ↦ 𝐌(a, b, z)` is entire. -/
theorem differentiable_regularizedHGFun_singleton_left (b z : ℂ) :
    Differentiable ℂ fun a => regularizedHGFun {a} {b} z :=
  differentiable_id.regularizedHGFun_singleton (differentiable_const b) (differentiable_const z)

/-- For fixed `a` and `z`, the regularized Kummer function `b ↦ 𝐌(a, b, z)` is entire. -/
theorem differentiable_regularizedHGFun_singleton_right (a z : ℂ) :
    Differentiable ℂ fun b => regularizedHGFun {a} {b} z :=
  (differentiable_const a).regularizedHGFun_singleton differentiable_id (differentiable_const z)

/-- **Term-by-term differentiation of `𝐌` in its parameters**: for `f` and `g` analytic at `x`, the
derivative of `t ↦ 𝐌(f t, g t, z)` at `x` is the sum of the derivatives of the terms
`(f t)ₖ zᵏ / (k! Γ(g t + k))`. -/
theorem hasSum_deriv_regularizedHGFun_singleton_parameters {f g : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (z : ℂ) :
    HasSum (fun k => deriv (fun t => regularizedHGFunCoeff {f t} {g t} k) x * z ^ k)
      (deriv (fun t => regularizedHGFun {f t} {g t} z) x) := by
  obtain ⟨U, hUfg, hU, hxU⟩ := eventually_nhds_iff.1
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  have hfU : DifferentiableOn ℂ f U := fun t ht =>
    (hUfg t ht).1.differentiableAt.differentiableWithinAt
  have hgU : DifferentiableOn ℂ g U := fun t ht =>
    (hUfg t ht).2.differentiableAt.differentiableWithinAt
  have h := TauCeti.hasSum_pow_smul_deriv_of_continuousOn
    (c := fun k t => regularizedHGFunCoeff {f t} {g t} k)
    (F := fun t y => regularizedHGFun {f t} {g t} y) (R := ‖z‖ + 1) (x := z) hU
    (fun k => ?_) ?_ (fun t _ y _ => ?_) hxU (by simp)
  · simpa only [smul_eq_mul, mul_comm (z ^ _)] using h
  · have hΓ : DifferentiableOn ℂ (fun t => (Gamma (g t + k))⁻¹) U :=
      differentiable_one_div_Gamma.comp_differentiableOn (hgU.add_const _)
    have hp : DifferentiableOn ℂ (fun t => (ascPochhammer ℂ k).eval (f t)) U :=
      (ascPochhammer ℂ k).differentiable.comp_differentiableOn hfU
    simp only [regularizedHGFunCoeff_singleton, div_eq_mul_inv, mul_inv]
    exact hp.mul (hΓ.const_mul _)
  · have h₁ : ContinuousOn (fun p : ℂ × ℂ => (f p.1, g p.1, p.2))
        (U ×ˢ Metric.ball 0 (‖z‖ + 1)) :=
      (hfU.continuousOn.comp continuousOn_fst Set.mapsTo_fst_prod).prodMk
        ((hgU.continuousOn.comp continuousOn_fst Set.mapsTo_fst_prod).prodMk continuousOn_snd)
    simpa only [Function.uncurry_def, Function.comp_def] using
      continuous_regularizedHGFun_singleton.comp_continuousOn h₁
  · simpa only [smul_eq_mul, mul_comm (y ^ _)] using
      hasSum_regularizedHGFun (a := {f t}) (b := {g t}) (by simp) y

end Complex
