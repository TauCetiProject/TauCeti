/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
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
* `Complex.hasSum_deriv_regularizedHGFun_singleton` — the series of `𝐌(f w, g w, h w)` may be
  differentiated term by term in `w`.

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

/-- **Termwise differentiation in the parameters.** For `f`, `g` and `h` differentiable at
`w₀`, the series of `𝐌(f w, g w, h w)` may be differentiated term by term at `w₀`. -/
theorem hasSum_deriv_regularizedHGFun_singleton {f g h : ℂ → ℂ} {w₀ : ℂ}
    (hf : DifferentiableAt ℂ f w₀) (hg : DifferentiableAt ℂ g w₀) (hh : DifferentiableAt ℂ h w₀) :
    HasSum (fun n => deriv (fun w => regularizedHGFunCoeff {f w} {g w} n * h w ^ n) w₀)
      (deriv (fun w => regularizedHGFun {f w} {g w} (h w)) w₀) := by
  simpa using hasSum_deriv_regularizedHGFun_map_univ (p := 1) (q := 1) (f := fun w => ![f w])
    (g := fun w => ![g w]) (by omega) (differentiableAt_pi.2 (Fin.forall_fin_one.2 hf))
    (differentiableAt_pi.2 (Fin.forall_fin_one.2 hg)) hh (by simp)

end Complex
