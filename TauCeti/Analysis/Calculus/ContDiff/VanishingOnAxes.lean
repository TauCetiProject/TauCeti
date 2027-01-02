/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.MeanValue.MixedDerivative

/-!
# Maps vanishing on the axes of a product

A map `g : E₁ × E₂ → F` that is `C²` at `0` and vanishes on both axes near `0` is bounded near
`0` by a multiple of the product of the norms of the coordinates:
`‖g (p, q)‖ ≤ C ‖p‖ ‖q‖`. For `‖q‖ ≤ ‖p‖` this is the two-point quadratic remainder bound
`ContDiffAt.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul` between `(p, q)` and `(p, 0)`, since
`g (p, 0) = 0` and the derivative of `g` at `0` vanishes on the second axis (it is the derivative of
the slice `q ↦ g (0, q)`, `TauCeti.fderiv_slice_right`, which is `0` near `0`); the other case is
symmetric.

Applied to `m x - x.1 - x.2`, this says that a `C²` map `m : E × E → E` with `m (p, 0) = p` and
`m (0, q) = q` near `0`, such as a group law written in a chart, satisfies
`‖m (p, q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`. For the law `(p, q) ↦ φ (ψ p + ψ q)` transported by
maps `φ : G → E` and `ψ : E → G` with `ψ 0 = 0` and `φ ∘ ψ = id` near `0`, the axis conditions
hold automatically. A law that is analytic at `0` with values in a complete space is `C²` there
(`AnalyticAt.contDiffAt`, and `ContDiffAt.restrict_scalars` for a complex law).

For a family `f (z, s, t)` of functions of two real variables which is `C³` and vanishes for
`t = 0` and for `s = 0`, the next term of the expansion is the mixed partial derivative
`m z = ∂ₜ ∂ₛ f (z, 0, 0)`: near a base point,
`‖f (z, s, t) - (s t) m z‖ ≤ C |s t| (|s| + |t|)` with `C` independent of `z`. The error is `|s t|`
times a term of first order, not only of third order in `(s, t)`. The proof is the mean value
inequality for a mixed second difference
(`Convex.norm_sub_sub_sub_sub_smul_le_of_norm_hasDerivWithin_sub_le`), since `∂ₜ ∂ₛ f` is
Lipschitz.

A `C¹` map `g` which vanishes at the points `(p, 0)` of the first axis is, near `(p₀, 0)`, bounded
by a multiple of `‖q‖` and approximated up to a small multiple of `‖q‖` by its derivative at
`(p, 0)` in the direction `(0, q)`. The vanishing is needed only at the point `(p, 0)` below the
given point `(p, q)`.

## Main results

* `ContDiffAt.exists_norm_le_mul_norm_mul_norm`: a `C²` map vanishing on both axes near `0` is
  `O(‖p‖ ‖q‖)` near `0`.
* `ContDiffAt.exists_norm_sub_sub_le_mul_norm_mul_norm`: a `C²` map `m` with `m (p, 0) = p` and
  `m (0, q) = q` near `0` satisfies `‖m (p, q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`.
* `ContDiffAt.exists_norm_comp_add_sub_sub_le_mul_norm_mul_norm`: the same bound for the law
  `(p, q) ↦ φ (ψ p + ψ q)` in a chart.
* `ContDiffAt.exists_norm_sub_smul_deriv_deriv_le`: the second-order expansion, with parameters, of
  a `C³` function of two real variables which vanishes on both axes.
* `ContDiffAt.eventually_norm_fderiv_sub_le_of_apply_zero`: the first-order estimate for a `C¹` map
  vanishing on the first axis.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file
  `src/Lib/Shimura/Uniformisation/LieExponential.lean` (`New.exists_lie_exponential`): the
  exponential of a compact commutative group with one chart at `0` in which the group law is
  analytic.
-/

public section

open Filter Metric Set
open scoped Topology

section Real

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `g : E₁ × E₂ → F` that is `C²` at `0` and vanishes on both axes near `0` satisfies
`‖g (p, q)‖ ≤ C ‖p‖ ‖q‖` near `0`, for some constant `C`. -/
theorem ContDiffAt.exists_norm_le_mul_norm_mul_norm {g : E₁ × E₂ → F}
    (hg : ContDiffAt ℝ 2 g 0) (h₁ : ∀ᶠ p in 𝓝 (0 : E₁), g (p, 0) = 0)
    (h₂ : ∀ᶠ q in 𝓝 (0 : E₂), g (0, q) = 0) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 (0 : E₁ × E₂), ‖g x‖ ≤ C * ‖x.1‖ * ‖x.2‖ := by
  set D := fderiv ℝ g 0
  -- The slice lemmas take the base point in the form `(0, 0)`.
  have hdiff : DifferentiableAt ℝ g ((0 : E₁), (0 : E₂)) := by
    rw [Prod.mk_zero_zero]
    exact hg.differentiableAt two_ne_zero
  -- The derivative at `0` vanishes on each axis, since the slices of `g` are `0` near `0`.
  have hD₁ : D.comp (.inl ℝ E₁ E₂) = 0 := by
    have h := TauCeti.fderiv_slice_left hdiff
    rw [Prod.mk_zero_zero, Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ (0 : F)) h₁,
      fderiv_const_apply] at h
    exact h.symm
  have hD₂ : D.comp (.inr ℝ E₁ E₂) = 0 := by
    have h := TauCeti.fderiv_slice_right hdiff
    rw [Prod.mk_zero_zero, Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ (0 : F)) h₂,
      fderiv_const_apply] at h
    exact h.symm
  obtain ⟨δ, hδ, L, hL⟩ := hg.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
  have key (a b : E₁ × E₂) (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ δ) :
      ‖g a - g b - D (a - b)‖ ≤ L * max ‖a‖ ‖b‖ * ‖a - b‖ := by
    simpa using hL a b ha hb
  refine ⟨L, ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : E₁ × E₂) hδ,
    (continuous_fst.tendsto' 0 0 rfl).eventually h₁,
    (continuous_snd.tendsto' 0 0 rfl).eventually h₂] with ⟨p, q⟩ hx hp hq
  rw [mem_closedBall_zero_iff] at hx
  rcases le_total ‖q‖ ‖p‖ with hqp | hpq
  · -- Compare `(p, q)` with `(p, 0)`.
    have h := key (p, q) (p, 0) hx (by simpa using (norm_fst_le (p, q)).trans hx)
    have hD : D (0, q) = 0 := by simpa using DFunLike.congr_fun hD₂ q
    simpa [hp, hD, Prod.norm_def, max_eq_left hqp] using h
  · -- Compare `(p, q)` with `(0, q)`.
    have h := key (p, q) (0, q) hx (by simpa using (norm_snd_le (p, q)).trans hx)
    have hD : D (p, 0) = 0 := by simpa using DFunLike.congr_fun hD₁ p
    simpa [hq, hD, Prod.norm_def, max_eq_right hpq, mul_right_comm L] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map `m : E × E → E` that is `C²` at `0`, with `m (p, 0) = p` and `m (0, q) = q` near `0`,
satisfies `‖m (p, q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`, for some constant `C`. -/
theorem ContDiffAt.exists_norm_sub_sub_le_mul_norm_mul_norm {m : E × E → E}
    (hm : ContDiffAt ℝ 2 m 0) (h₁ : ∀ᶠ p in 𝓝 (0 : E), m (p, 0) = p)
    (h₂ : ∀ᶠ q in 𝓝 (0 : E), m (0, q) = q) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 (0 : E × E), ‖m x - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖ :=
  ((hm.sub contDiffAt_fst).sub contDiffAt_snd).exists_norm_le_mul_norm_mul_norm
    (h₁.mono fun p hp ↦ by simp [hp]) (h₂.mono fun q hq ↦ by simp [hq])

/-- **The group law in a chart.** Let `φ : G → E` and `ψ : E → G` satisfy `ψ 0 = 0` and
`φ (ψ p) = p` near `0`. If the law `(p, q) ↦ φ (ψ p + ψ q)` is `C²` at `0`, then
`‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`, for some constant `C`. -/
theorem ContDiffAt.exists_norm_comp_add_sub_sub_le_mul_norm_mul_norm {G : Type*} [AddZeroClass G]
    {φ : G → E} {ψ : E → G} (hm : ContDiffAt ℝ 2 (fun x : E × E ↦ φ (ψ x.1 + ψ x.2)) 0)
    (hψ0 : ψ 0 = 0) (hφψ : ∀ᶠ p in 𝓝 (0 : E), φ (ψ p) = p) :
    ∃ C : ℝ, ∀ᶠ x : E × E in 𝓝 0, ‖φ (ψ x.1 + ψ x.2) - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖ :=
  hm.exists_norm_sub_sub_le_mul_norm_mul_norm (hφψ.mono fun p hp ↦ by simp [hψ0, hp])
    (hφψ.mono fun q hq ↦ by simp [hψ0, hq])

/-! ### The mixed partial derivative -/

section Mixed

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [NormedSpace ℝ Z] in
/-- The distance in `Z × ℝ × ℝ` from `(z, 0, 0)` to a point `(z, a, b)` of the rectangle with
opposite corners `(0, 0)` and `(s, t)` is at most `|s| + |t|`. -/
private theorem norm_mk_sub_mk_zero_le (z : Z) {a b s t : ℝ} (ha : a ∈ uIcc 0 s)
    (hb : b ∈ uIcc 0 t) : ‖(z, a, b) - (z, (0 : ℝ), (0 : ℝ))‖ ≤ |s| + |t| := by
  have ha' := abs_sub_left_of_mem_uIcc ha
  have hb' := abs_sub_left_of_mem_uIcc hb
  rw [sub_zero, sub_zero] at ha' hb'
  simp only [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, Real.norm_eq_abs]
  exact max_le (by positivity) (max_le (le_add_of_le_of_nonneg ha' (abs_nonneg t))
    (le_add_of_nonneg_of_le (abs_nonneg s) hb'))

/-- **Second-order expansion of a function vanishing on both axes.** Let `f (z, s, t)` be `C³` at
`(z₀, 0, 0)` and vanish near that point for `t = 0` and for `s = 0`. Then near `(z₀, 0, 0)` it is
the product `s t` times its mixed partial derivative `∂ₜ ∂ₛ f (z, 0, 0)`, up to an error at most
`C |s t| (|s| + |t|)`, with a constant `C` which does not depend on the parameter `z`. -/
theorem ContDiffAt.exists_norm_sub_smul_deriv_deriv_le {f : Z × ℝ × ℝ → F} {z₀ : Z}
    (hf : ContDiffAt ℝ 3 f (z₀, 0, 0))
    (h₁ : ∀ᶠ x : Z × ℝ × ℝ in 𝓝 (z₀, 0, 0), f (x.1, x.2.1, 0) = 0)
    (h₂ : ∀ᶠ x : Z × ℝ × ℝ in 𝓝 (z₀, 0, 0), f (x.1, 0, x.2.2) = 0) :
    ∃ C : ℝ, ∀ᶠ x : Z × ℝ × ℝ in 𝓝 (z₀, 0, 0),
      ‖f x - (x.2.1 * x.2.2) • deriv (fun t ↦ deriv (fun s ↦ f (x.1, s, t)) 0) 0‖ ≤
        C * (|x.2.1 * x.2.2| * (|x.2.1| + |x.2.2|)) := by
  -- The partial derivatives `D = ∂ₛ f` and `r = ∂ₜ ∂ₛ f`, the second of which is Lipschitz.
  set D : Z × ℝ × ℝ → F := fun x ↦ fderiv ℝ f x (0, 1, 0)
  set r : Z × ℝ × ℝ → F := fun x ↦ fderiv ℝ D x (0, 0, 1)
  have hD : ContDiffAt ℝ 2 D (z₀, 0, 0) :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hr : ContDiffAt ℝ 1 r (z₀, 0, 0) :=
    (hD.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  obtain ⟨L, U, hU, hL⟩ := hr.exists_lipschitzOnWith
  have hfd : ∀ᶠ x in 𝓝 (z₀, (0 : ℝ), (0 : ℝ)), DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by norm_num)
  have hDd : ∀ᶠ x in 𝓝 (z₀, (0 : ℝ), (0 : ℝ)), DifferentiableAt ℝ D x :=
    (hD.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_mem_set.2 hU).and (hfd.and (hDd.and (h₁.and h₂))))
  refine ⟨L, eventually_of_mem (ball_mem_nhds _ hδ) ?_⟩
  rintro ⟨z, s, t⟩ hx
  obtain ⟨hz, hs, ht⟩ : dist z z₀ < δ ∧ |s| < δ ∧ |t| < δ := by
    simpa only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] using hx
  have hmem {a b : ℝ} (ha : |a| < δ) (hb : |b| < δ) :
      (z, a, b) ∈ ball (z₀, (0 : ℝ), (0 : ℝ)) δ := by
    simpa only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] using ⟨hz, ha, hb⟩
  have h0 : |(0 : ℝ)| < δ := by rwa [abs_zero]
  have hnhds {a : ℝ} (ha : |a| < δ) : ∀ᶠ u in 𝓝 a, |u| < δ :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds ha
  have hfs {a b : ℝ} (ha : |a| < δ) (hb : |b| < δ) :
      HasDerivAt (fun u ↦ f (z, u, b)) (D (z, a, b)) a :=
    TauCeti.hasDerivAt_slice_right_left (hball _ (hmem ha hb)).2.1
  have hDt {a b : ℝ} (ha : |a| < δ) (hb : |b| < δ) :
      HasDerivAt (fun u ↦ D (z, a, u)) (r (z, a, b)) b :=
    TauCeti.hasDerivAt_slice_right_right (hball _ (hmem ha hb)).2.2.1
  have hm : deriv (fun t ↦ deriv (fun s ↦ f (z, s, t)) 0) 0 = r (z, 0, 0) :=
    ((hDt h0 h0).congr_of_eventuallyEq ((hnhds h0).mono fun u hu ↦ (hfs h0 hu).deriv)).deriv
  have hlt {a u : ℝ} (hu : |u| < δ) (ha : a ∈ uIcc 0 u) : |a| < δ := by
    simpa only [sub_zero] using (abs_sub_left_of_mem_uIcc ha).trans_lt (by rwa [sub_zero])
  -- The second difference of `f` over the rectangle is `f (z, s, t)`.
  have h := Convex.norm_sub_sub_sub_sub_smul_le_of_norm_hasDerivWithin_sub_le
    (convex_uIcc (𝕜 := ℝ) (0 : ℝ) s) (convex_uIcc (𝕜 := ℝ) (0 : ℝ) t)
    (f := fun a b ↦ f (z, a, b)) (D := fun a b ↦ D (z, a, b)) (r := fun a b ↦ r (z, a, b))
    (m := r (z, 0, 0)) (C := L * (|s| + |t|))
    (fun a ha b hb ↦ (hfs (hlt hs ha) (hlt ht hb)).hasDerivWithinAt)
    (fun a ha b hb ↦ (hDt (hlt hs ha) (hlt ht hb)).hasDerivWithinAt)
    (fun a ha b hb ↦ (hL.norm_sub_le (hball _ (hmem (hlt hs ha) (hlt ht hb))).1
      (hball _ (hmem h0 h0)).1).trans
        (mul_le_mul_of_nonneg_left (norm_mk_sub_mk_zero_le z ha hb) L.coe_nonneg))
    left_mem_uIcc right_mem_uIcc left_mem_uIcc right_mem_uIcc
  have h0t (b : ℝ) (hb : |b| < δ) : f (z, 0, b) = 0 := (hball _ (hmem h0 hb)).2.2.2.2
  simp only [(hball _ (hmem hs h0)).2.2.2.1, h0t t ht, h0t 0 h0, sub_zero, Real.norm_eq_abs] at h
  dsimp only
  rw [hm, abs_mul]
  exact h.trans_eq (by ring)

end Mixed

end Real

section RCLike

variable {𝕜 E₁ E₂ F : Type*} [RCLike 𝕜] [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A `C¹` map `g` of `(p, q)` is, near `(p₀, 0)` and wherever `g (p, 0) = 0`, bounded by a constant
times `‖q‖` and approximated by its partial derivative at `(p, 0)` up to `2 η ‖q‖`. -/
theorem ContDiffAt.eventually_norm_fderiv_sub_le_of_apply_zero {g : E₁ × E₂ → F} {p₀ : E₁}
    (hg : ContDiffAt 𝕜 1 g (p₀, 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : E₁ × E₂ in 𝓝 (p₀, 0), g (x.1, 0) = 0 →
      ‖fderiv 𝕜 g (x.1, 0) (0, x.2) - g x‖ ≤ 2 * η * ‖x.2‖ ∧
        ‖g x‖ ≤ (‖fderiv 𝕜 g (p₀, 0)‖ + η) * ‖x.2‖ := by
  set D := fderiv 𝕜 g (p₀, 0)
  have hbase : Tendsto (fun x : E₁ × E₂ ↦ ((x.1, 0) : E₁ × E₂)) (𝓝 (p₀, 0)) (𝓝 (p₀, 0)) :=
    (by fun_prop : Continuous fun x : E₁ × E₂ ↦ ((x.1, 0) : E₁ × E₂)).tendsto (p₀, 0)
  have hstrict := (hg.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.def hη
  filter_upwards [(tendsto_id.prodMk_nhds hbase).eventually hstrict,
    hbase.eventually ((hg.continuousAt_fderiv one_ne_zero).eventually
      (eventually_norm_sub_lt _ hη))] with ⟨p, q⟩ hs h1 h0
  simp only [id_eq] at hs h1 h0 ⊢
  have hq : ‖((0, q) : E₁ × E₂)‖ = ‖q‖ := by simp [Prod.norm_def]
  have hgr : ‖g (p, q) - D (0, q)‖ ≤ η * ‖q‖ := by
    rw [h0, sub_zero, Prod.mk_sub_mk, sub_self, sub_zero, hq] at hs
    exact hs
  have hgp : ‖fderiv 𝕜 g (p, 0) (0, q) - D (0, q)‖ ≤ η * ‖q‖ := by
    rw [← sub_apply, ← hq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  constructor
  · have := norm_sub_le_norm_sub_add_norm_sub (fderiv 𝕜 g (p, 0) (0, q)) (D (0, q)) (g (p, q))
    rw [norm_sub_rev (D (0, q))] at this
    linarith
  · have h2 : ‖D (0, q)‖ ≤ ‖D‖ * ‖q‖ := hq ▸ ContinuousLinearMap.le_opNorm D (0, q)
    have h3 := norm_le_norm_add_norm_sub' (g (p, q)) (D (0, q))
    linarith

end RCLike
