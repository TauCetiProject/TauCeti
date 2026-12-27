/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Analysis.Calculus.ContDiff.Integrable
public import TauCeti.Analysis.Convolution.Basic

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Function.Holder

/-!
# Smoothness of convolutions with dominated kernels

Mathlib differentiates a convolution `f ⋆ g` under the integral sign when one factor is `C^n`
with compact support (`HasCompactSupport.contDiff_convolution_right`). Kernels such as the heat
kernel are not compactly supported, but their derivatives decay fast enough to be dominated,
uniformly over unit translates, by integrable functions: for each order `n` there is an
integrable `φ` with `‖D^n g (z + h)‖ ≤ φ z` whenever `‖h‖ ≤ 1`. This file proves that if the
other factor is essentially bounded, then `f ⋆ g` is as smooth as `g`, and its derivatives are
computed by differentiating `g` under the integral. The first-order argument is that of Mathlib's
`HasCompactSupport.hasFDerivAt_convolution_right`, with the compact-support bound replaced by the
domination hypothesis.

The dominated results use a measure invariant under translations and negation. Translations,
negation and open sets are measurable. The continuity theorem needs a seminormed abelian
domain, any nontrivially normed scalar field, and second-countability of either the domain or
the kernel's codomain. The convolution codomain also carries the real normed-space structure
needed for the Bochner integral. The dominated derivative statements use a second-countable
real normed domain.

The iterated derivative of `f ⋆[L, μ] g` is a convolution against the iterated derivative of `g`,
for the bilinear map `L_n` sending `(a, B)` to the multilinear map `m ↦ L a (B m)`
(`ContinuousLinearMap.compContinuousMultilinearMapL` composed with `L`).

Without domination or compact support, the derivative can fall on a bounded differentiable factor
`g` with bounded, strongly measurable derivative when the other factor `f` is integrable, on a
second-countable real normed domain with its Borel σ-algebra: then `f` itself dominates the
difference quotients, and the measure need not be invariant. This applies to Gaussian-smoothed
densities, which are bounded with bounded gradient but not compactly supported.

For an integrable left kernel `f` with compact support, the right factor `g` can be differentiated
under the integral whenever open sets are measurable. At each point, continuity bounds the
derivatives of `g` on a neighbourhood of the translated support of `f`.

For a compactly supported `C^N` factor,
`HasCompactSupport.iteratedFDeriv_convolution_right` computes the `n`-th derivative for `n ≤ N`
on that factor, without a domination assumption, and
`HasCompactSupport.iteratedFDeriv_convolution_left` does the same with the factors swapped.
Applied to directions `v`, this is the convolution with the iterated directional derivative `∂^v`
of that factor. When the other factor is integrable and the compactly supported factor is `C¹`,
the `L¹`–`L∞` pairing bounds the derivative of the convolution by `‖L‖ * (∫ ‖f‖) * ⨆ ‖D g‖` (or
symmetrically with the factors swapped), making the convolution globally Lipschitz without any
boundedness assumption on the integrable factor or local finiteness of the measure.

For a compactly supported `C¹` factor `g`, the file also records the directional form
`∂ᵥ (f ⋆ g) = f ⋆ ∂ᵥ g` of Mathlib's rule `HasCompactSupport.hasFDerivAt_convolution_right`, in
which the derivative is a convolution with values in `F` rather than in a space of linear maps, and
its counterpart `∂ᵥ (f ⋆ g) = ∂ᵥ f ⋆ g` for a compactly supported `C¹` kernel `f`.

For mollification by a nonnegative compactly supported kernel `ρ` of integral `1`, the file
records two bounds that need no regularity of the mollified function `u`. One-sided bounds on the
forward differences of `u` in a direction pass to the directional derivative of `ρ ⋆ u`: this is
how a nonsmooth subsolution of a Hamilton–Jacobi inequality, such as a Hopf–Lax function, becomes
a smooth one. And a bounded `u` has a mollification with bounded derivatives of every order the
kernel allows, hence Lipschitz. A `C^n` compactly supported kernel also smooths a function that is
only locally integrable on an open set, at the points whose reflected translates of the support of
the kernel lie in that set.

## Main declarations

* `MeasureTheory.continuous_convolution_right_of_dominated`: continuity of `f ⋆ g`.
* `MeasureTheory.hasFDerivAt_convolution_right_of_dominated`: `D (f ⋆ g) = f ⋆ D g`.
* `MeasureTheory.hasFDerivAt_convolution_right_of_integrable_of_bounded`: `D (f ⋆ g) = f ⋆ D g`
  for integrable `f` and bounded differentiable `g` with bounded derivative.
* `MeasureTheory.iteratedFDeriv_convolution_right_of_dominated`: `D^n (f ⋆ g) = f ⋆ D^n g`.
* `MeasureTheory.contDiff_convolution_right_of_dominated`,
  `MeasureTheory.contDiff_convolution_left_of_dominated`: `f ⋆ g` is `C^N` when the smooth factor
  is.
* `MeasureTheory.iteratedFDeriv_convolution_left_of_dominated`: `D^n (f ⋆ g) = D^n f ⋆ g`.
* `HasCompactSupport.hasFDerivAt_convolution_right_of_integrable`,
  `HasCompactSupport.iteratedFDeriv_convolution_right_of_integrable`: derivatives on the right
  for an integrable, compactly supported left kernel.
* `HasCompactSupport.iteratedFDeriv_convolution_right`,
  `HasCompactSupport.iteratedFDeriv_convolution_left`: `D^n (f ⋆ g) = f ⋆ D^n g` for compactly
  supported `C^N` `g`, respectively `D^n (f ⋆ g) = D^n f ⋆ g` for compactly supported `C^N` `f`,
  and `n ≤ N`.
* `HasCompactSupport.norm_fderiv_convolution_right_le_of_integrable`,
  `HasCompactSupport.norm_fderiv_convolution_left_le_of_integrable`: derivative norm bound for the
  convolution of an integrable function and a compactly supported `C¹` factor.
* `HasCompactSupport.lipschitzWith_convolution_right_of_integrable`,
  `HasCompactSupport.lipschitzWith_convolution_left_of_integrable`: corresponding global Lipschitz
  bounds.
* `HasCompactSupport.fderiv_convolution_right_apply`: for `g` compactly supported, the
  directional derivative `∂ᵥ (f ⋆ g) = f ⋆ ∂ᵥ g`.
* `HasCompactSupport.fderiv_convolution_left_apply`: for `f` compactly supported, the
  directional derivative falls on the kernel, `∂ᵥ (f ⋆ g) = ∂ᵥ f ⋆ g`.
* `HasCompactSupport.iteratedFDeriv_convolution_right_apply`,
  `HasCompactSupport.iteratedFDeriv_convolution_left_apply`: the iterated directional derivatives
  `∂^v (f ⋆ g)` are `f ⋆ ∂^v g`, respectively `∂^v f ⋆ g`, on the compactly supported factor.
* `HasCompactSupport.fderiv_fderiv_convolution_right_apply`: the same for two directional
  derivatives, `∂ᵥ ∂ᵥ' (f ⋆ g) = f ⋆ ∂ᵥ ∂ᵥ' g`.
* `HasCompactSupport.fderiv_convolution_left_apply_le`: mollifying by a nonnegative kernel of
  integral `1` turns a one-sided bound `u (y + s • d) ≤ u y + s * c` on forward differences into
  the bound `∂_d (ρ ⋆ u) ≤ c` on the directional derivative.
* `HasCompactSupport.norm_fderiv_convolution_left_le`: the mollification of a function bounded by
  `M` has derivative bounded by `M * ∫ ‖Dρ‖`.
* `HasCompactSupport.norm_iteratedFDeriv_convolution_left_le`: its `n`-th derivative is bounded by
  `M * ∫ ‖Dⁿρ‖`.
* `HasCompactSupport.lipschitzWith_convolution_left`: so it is Lipschitz with constant
  `M * ∫ ‖Dρ‖`.
* `HasCompactSupport.contDiffAt_convolution_left_of_locallyIntegrableOn`: a `C^n` compactly
  supported `f` smooths a function `g` locally integrable on an open `U` containing
  `x - tsupport f`: `f ⋆ g` is `C^n` at `x`.
* `ContDiff.contDiffAt_convolution_left_of_locallyIntegrableOn`: its case of a real `C^n` kernel
  supported in `closedBall 0 r`, at every `x` with `closedBall x r ⊆ U`.
-/

public section

noncomputable section

namespace MeasureTheory

open ContinuousLinearMap Filter Metric Set
open scoped Convolution Topology

variable {G E E' F : Type*} {f : G → E} {g : G → E'} {φ : G → ℝ} {M : ℝ}

section

variable [SeminormedAddCommGroup G] [SeminormedAddGroup E]
  [SeminormedAddGroup E'] [Norm F] (L : E → E' → F)

/-- If `g` is dominated by `φ` on unit translates and `‖L a b‖ ≤ C ‖a‖ ‖b‖`, then for `x` within
distance one of `x₀`, the convolution integrand at `x` is dominated by `C M φ (x₀ - t)`. -/
private theorem norm_convolution_integrand_le {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ a b, ‖L a b‖ ≤ C * ‖a‖ * ‖b‖) (hgφ : ∀ z h, ‖h‖ ≤ 1 → ‖g (z + h)‖ ≤ φ z)
    {x₀ x t : G} (hx : x ∈ ball x₀ 1) (ht : ‖f t‖ ≤ M) :
    ‖L (f t) (g (x - t))‖ ≤ C * M * φ (x₀ - t) := by
  have hxt : x - t = (x₀ - t) + (x - x₀) := by abel
  have hφ := hgφ (x₀ - t) (x - x₀) (by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le)
  rw [hxt]
  refine (hL _ _).trans ?_
  have hM : 0 ≤ M := (norm_nonneg _).trans ht
  gcongr

end

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [MeasurableSpace G] {μ : Measure G}
  [SeminormedAddCommGroup G] [OpensMeasurableSpace G] [MeasurableAdd G] [MeasurableNeg G]
  [SecondCountableTopologyEither G E'] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (L : E →L[𝕜] E' →L[𝕜] F)

/-- The convolution of an essentially bounded function with a continuous function that is
dominated, uniformly on unit translates, by an integrable function is continuous. -/
theorem continuous_convolution_right_of_dominated (hf : AEStronglyMeasurable f μ)
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hg : Continuous g) (hφ : Integrable φ μ)
    (hgφ : ∀ z h, ‖h‖ ≤ 1 → ‖g (z + h)‖ ≤ φ z) : Continuous (f ⋆[L, μ] g) := by
  refine continuous_iff_continuousAt.2 fun x₀ => continuousAt_of_dominated
    (Eventually.of_forall fun x => L.aestronglyMeasurable_comp₂ hf
      (hg.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable) ?_
    ((hφ.comp_sub_left x₀).const_mul (‖L‖ * M)) (Eventually.of_forall fun t => ?_)
  · filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
    filter_upwards [hfM] with t ht
    exact norm_convolution_integrand_le (fun a b => L a b) (norm_nonneg L) L.le_opNorm₂ hgφ hx ht
  · exact ((L (f t)).continuous.comp (hg.comp (continuous_id.sub continuous_const))).continuousAt

end

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [MeasurableSpace G] {μ : Measure G} {N : ℕ∞} (L : E →L[𝕜] E' →L[𝕜] F)

/-- The common induction for iterated convolution derivatives, given each first derivative. -/
private theorem iteratedFDeriv_convolution_right_of_hasFDerivAt
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (hderiv : ∀ (n : ℕ), (n + 1 : ℕ) ≤ N → ∀ x,
      HasFDerivAt (𝕜 := 𝕜)
        (f ⋆[(compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L, μ]
          iteratedFDeriv 𝕜 n g)
        (convolution (𝕜 := 𝕜) f (fderiv 𝕜 (iteratedFDeriv 𝕜 n g))
          (((compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L).precompR G)
          μ x) x)
    {n : ℕ} (hn : n ≤ N) :
    iteratedFDeriv 𝕜 n (f ⋆[L, μ] g) =
      f ⋆[(compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L, μ]
        iteratedFDeriv 𝕜 n g := by
  induction n with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, convolution_def]
    refine ((continuousMultilinearCurryFin0 𝕜 G F).symm.toContinuousLinearEquiv.integral_comp_comm
      _).symm.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    ext m
    rfl
  | succ n ih =>
    have hn' : (n : ℕ∞) ≤ N := le_trans (by exact_mod_cast n.le_succ) hn
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih hn',
      (hderiv n hn x).fderiv,
      convolution_def, convolution_def]
    refine (ContinuousLinearEquiv.integral_comp_comm (𝕜 := 𝕜) (μ := μ)
      (E := G →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : Fin n => G) F)
      (F := ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) => G) F)
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) => G)
        F).symm.toContinuousLinearEquiv _).symm.trans
      (integral_congr_ae (ae_of_all _ fun t => ?_))
    ext m
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      continuousMultilinearCurryLeftEquiv_symm_apply, iteratedFDeriv_succ_eq_comp_left,
      Function.comp_apply, ContinuousLinearMap.comp_apply,
      compContinuousMultilinearMapL_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe]

section

variable [NormedAddCommGroup G] [NormedSpace 𝕜 G] [OpensMeasurableSpace G]

/-- Differentiate the right factor of a convolution against an integrable, compactly supported
left kernel. Only values of the derivative near the translated support enter the bound, so the
measure need not be translation invariant. -/
theorem _root_.HasCompactSupport.hasFDerivAt_convolution_right_of_integrable
    (hcf : HasCompactSupport f) (hf : Integrable f μ) (hg : ContDiff 𝕜 1 g) (x₀ : G) :
    HasFDerivAt (f ⋆[L, μ] g) ((f ⋆[L.precompR G, μ] fderiv 𝕜 g) x₀) x₀ := by
  have hc := hg.continuous_fderiv one_ne_zero
  have hK := hcf.isCompact.image ((continuous_const (y := x₀)).sub continuous_id)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open
    (isOpen_lt hc.norm (continuous_const (y := C + 1))) fun y hy ↦ (hC y hy).trans_lt
      (lt_add_one C)
  have hz : ∀ᵐ t ∂μ, t ∉ tsupport f → f t = 0 :=
    .of_forall fun _ ↦ image_eq_zero_of_notMem_tsupport
  have hi (x : G) := L.integrable_of_bilin_of_continuousOn hf.integrableOn hcf.isCompact hz
    (hg.continuous.comp ((continuous_const (y := x)).sub continuous_id)).continuousOn
  have hi' := (L.precompR G).integrable_of_bilin_of_continuousOn hf.integrableOn hcf.isCompact hz
    (hc.comp ((continuous_const (y := x₀)).sub continuous_id)).continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := 𝕜)
    (F := fun x t ↦ L (f t) (g (x - t)))
    (F' := fun x t ↦ L.precompR G (f t) (fderiv 𝕜 g (x - t))) (ball_mem_nhds x₀ hδ)
    (.of_forall fun x ↦ (hi x).aestronglyMeasurable) (hi x₀)
    hi'.aestronglyMeasurable ?_
    ((hf.norm.const_mul ‖L‖).mul_const (C + 1)) ?_
  · filter_upwards with t x hx
    by_cases ht : f t = 0
    · simp [ht]
    refine (opNorm_comp_le (L (f t)) (fderiv 𝕜 g (x - t))).trans ?_
    refine (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_of_lt (hsub (mem_thickening_iff.2
      ⟨x₀ - t, mem_image_of_mem _ (subset_closure ht), by simpa using hx⟩))
  · filter_upwards with t x _
    apply (L (f t)).hasFDerivAt.comp x
    simpa using! (hg.differentiable one_ne_zero (x - t)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const t)

/-- For an integrable, compactly supported left kernel, all available derivatives of the
right factor pass through convolution whenever open sets are measurable. -/
theorem _root_.HasCompactSupport.iteratedFDeriv_convolution_right_of_integrable
    (hcf : HasCompactSupport f) (hf : Integrable f μ) (hg : ContDiff 𝕜 N g)
    {n : ℕ} (hn : n ≤ N) :
    iteratedFDeriv 𝕜 n (f ⋆[L, μ] g) =
      f ⋆[(compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L, μ]
        iteratedFDeriv 𝕜 n g := by
  apply iteratedFDeriv_convolution_right_of_hasFDerivAt L _ hn
  intro k hk x
  have hD : ContDiff 𝕜 1 (iteratedFDeriv 𝕜 k g) :=
    hg.iteratedFDeriv_right (by rw [add_comm]; exact_mod_cast hk)
  exact hcf.hasFDerivAt_convolution_right_of_integrable _ hf hD x

end

variable [NormedAddCommGroup G] [NormedSpace 𝕜 G] [BorelSpace G] [SFinite μ]
  [μ.IsAddLeftInvariant]

/-- For a compactly supported `C^N` factor `g`, the `n`-th convolution derivative for
`n ≤ N` is computed on `g`. The other factor need only be locally integrable. -/
theorem _root_.HasCompactSupport.iteratedFDeriv_convolution_right (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f μ) (hg : ContDiff 𝕜 N g) {n : ℕ} (hn : n ≤ N) :
    iteratedFDeriv 𝕜 n (f ⋆[L, μ] g) =
      f ⋆[(compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L, μ]
        iteratedFDeriv 𝕜 n g := by
  apply iteratedFDeriv_convolution_right_of_hasFDerivAt L _ hn
  intro n hn x
  have hgn : ContDiff 𝕜 1 (iteratedFDeriv 𝕜 n g) :=
    hg.iteratedFDeriv_right (by rw [add_comm]; exact_mod_cast hn)
  exact (hcg.iteratedFDeriv n).hasFDerivAt_convolution_right _ hf hgn x

/-- For a compactly supported `C^N` factor `f`, the `n`-th convolution derivative for `n ≤ N` is
computed on `f`: `D^n (f ⋆[L] g) = D^n f ⋆[L'_n] g`, where `L'_n A b = (m ↦ L (A m) b)`. The other
factor need only be locally integrable. -/
theorem _root_.HasCompactSupport.iteratedFDeriv_convolution_left [μ.IsNegInvariant]
    (hcf : HasCompactSupport f) (hf : ContDiff 𝕜 N f) (hg : LocallyIntegrable g μ) {n : ℕ}
    (hn : n ≤ N) :
    iteratedFDeriv 𝕜 n (f ⋆[L, μ] g) =
      iteratedFDeriv 𝕜 n f ⋆[((compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E F).comp
        L.flip).flip, μ] g := by
  rw [← convolution_flip, hcf.iteratedFDeriv_convolution_right L.flip hg hf hn,
    ← convolution_flip]

/-- **Derivative bound for convolution of an integrable function with a compactly supported `C¹`
kernel.** If `f` is integrable and `g` is `C¹` with compact support, then
`‖fderiv 𝕜 (f ⋆[L, μ] g) x‖ ≤ ‖L‖ * (∫ y, ‖f y‖ ∂μ) * ⨆ y, ‖fderiv 𝕜 g y‖`. -/
theorem _root_.HasCompactSupport.norm_fderiv_convolution_right_le_of_integrable
    (hcg : HasCompactSupport g) (hf : Integrable f μ) (hg : ContDiff 𝕜 1 g) (x : G) :
    ‖fderiv 𝕜 (f ⋆[L, μ] g) x‖ ≤ ‖L‖ * (∫ y, ‖f y‖ ∂μ) * ⨆ y, ‖fderiv 𝕜 g y‖ := by
  have hbdd : BddAbove (range fun y ↦ ‖fderiv 𝕜 g y‖) :=
    (hg.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport (hcg.fderiv 𝕜).norm
  rw [(hcg.hasFDerivAt_convolution_right L hf.locallyIntegrable hg x).fderiv, convolution_def]
  refine (norm_integral_le_of_norm_le
    ((hf.norm.const_mul ‖L‖).mul_const (⨆ y, ‖fderiv 𝕜 g y‖))
    (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · calc ‖(L.precompR G) (f y) (fderiv 𝕜 g (x - y))‖
        ≤ ‖L (f y)‖ * ‖fderiv 𝕜 g (x - y)‖ := opNorm_comp_le _ _
      _ ≤ (‖L‖ * ‖f y‖) * ⨆ z, ‖fderiv 𝕜 g z‖ :=
          mul_le_mul (L.le_opNorm _) (le_ciSup hbdd _) (norm_nonneg _) (by positivity)
  · rw [integral_mul_const, integral_const_mul]

/-- **Lipschitz bound for convolution of an integrable function with a compactly supported `C¹`
kernel.** If `f` is integrable and `g` is `C¹` with compact support, then `f ⋆[L, μ] g` is
globally Lipschitz with constant `‖L‖ * (∫ y, ‖f y‖ ∂μ) * ⨆ y, ‖fderiv 𝕜 g y‖`. -/
theorem _root_.HasCompactSupport.lipschitzWith_convolution_right_of_integrable
    (hcg : HasCompactSupport g) (hf : Integrable f μ) (hg : ContDiff 𝕜 1 g) :
    LipschitzWith (‖L‖ * (∫ y, ‖f y‖ ∂μ) * ⨆ y, ‖fderiv 𝕜 g y‖).toNNReal (f ⋆[L, μ] g) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((hcg.contDiff_convolution_right L hf.locallyIntegrable hg).differentiable one_ne_zero)
    fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hcg.norm_fderiv_convolution_right_le_of_integrable L hf hg x).trans
    (Real.le_coe_toNNReal _)

/-- **Derivative bound for convolution of a compactly supported `C¹` kernel with an integrable
function.** Symmetric counterpart of
`HasCompactSupport.norm_fderiv_convolution_right_le_of_integrable`. -/
theorem _root_.HasCompactSupport.norm_fderiv_convolution_left_le_of_integrable [μ.IsNegInvariant]
    (hcf : HasCompactSupport f) (hf : ContDiff 𝕜 1 f) (hg : Integrable g μ) (x : G) :
    ‖fderiv 𝕜 (f ⋆[L, μ] g) x‖ ≤ ‖L‖ * (⨆ y, ‖fderiv 𝕜 f y‖) * ∫ y, ‖g y‖ ∂μ := by
  rw [← convolution_flip]
  simpa only [opNorm_flip, mul_right_comm] using
    hcf.norm_fderiv_convolution_right_le_of_integrable L.flip hg hf x

/-- **Lipschitz bound for convolution of a compactly supported `C¹` kernel with an integrable
function.** Symmetric counterpart of
`HasCompactSupport.lipschitzWith_convolution_right_of_integrable`. -/
theorem _root_.HasCompactSupport.lipschitzWith_convolution_left_of_integrable [μ.IsNegInvariant]
    (hcf : HasCompactSupport f) (hf : ContDiff 𝕜 1 f) (hg : Integrable g μ) :
    LipschitzWith (‖L‖ * (⨆ y, ‖fderiv 𝕜 f y‖) * ∫ y, ‖g y‖ ∂μ).toNNReal (f ⋆[L, μ] g) := by
  rw [← convolution_flip]
  simpa only [opNorm_flip, mul_right_comm] using
    hcf.lipschitzWith_convolution_right_of_integrable L.flip hg hf

omit [SFinite μ] in
/-- **Smoothing a function locally integrable on an open set.** Let `f` be `C^n` with compact
support and `g` locally integrable on the open set `U`. Then `f ⋆ g` is `C^n` at every point `x`
such that `x - t ∈ U` for every `t` in the support of `f`: near `x` it only reads `g` on a compact
subset of `U`. -/
theorem _root_.HasCompactSupport.contDiffAt_convolution_left_of_locallyIntegrableOn
    [μ.IsNegInvariant] [ProperSpace G] (hfc : HasCompactSupport f) {n : ℕ∞} (hf : ContDiff 𝕜 n f)
    {U : Set G} (hU : IsOpen U) (hg : LocallyIntegrableOn g U μ) {x : G}
    (hx : ∀ t ∈ tsupport f, x - t ∈ U) :
    ContDiffAt 𝕜 n (f ⋆[L, μ] g) x := by
  obtain ⟨δ, hw, heq⟩ := hfc.exists_convolution_eventuallyEq_indicator_cthickening L hU hg hx
  exact (hfc.contDiff_convolution_left L hf hw).contDiffAt.congr_of_eventuallyEq heq

end RCLike

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace G] {μ : Measure G} {N : ℕ∞} (L : E →L[ℝ] E' →L[ℝ] F)

section

variable [NormedAddCommGroup G] [NormedSpace ℝ G] [OpensMeasurableSpace G] [MeasurableAdd G]
  [MeasurableNeg G] [SecondCountableTopology G] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- **Differentiating a convolution under the integral.** Let `f` be essentially bounded and `g`
be `C¹` and integrable, with `D g` dominated, uniformly on unit translates, by an integrable
function. Then `D (f ⋆ g) = f ⋆ D g`. -/
theorem hasFDerivAt_convolution_right_of_dominated (hf : AEStronglyMeasurable f μ)
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hg : ContDiff ℝ 1 g) (hgi : Integrable g μ)
    (hφ : Integrable φ μ) (hgφ : ∀ z h, ‖h‖ ≤ 1 → ‖fderiv ℝ g (z + h)‖ ≤ φ z) (x₀ : G) :
    HasFDerivAt (f ⋆[L, μ] g) ((f ⋆[L.precompR G, μ] fderiv ℝ g) x₀) x₀ := by
  have hdiff : ∀ x t, HasFDerivAt (fun x => g (x - t)) (fderiv ℝ g (x - t)) x := fun x t => by
    simpa [Function.comp_def] using ((hg.differentiable one_ne_zero) (x - t)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const t)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => L.aestronglyMeasurable_comp₂ hf
      (hg.continuous.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable)
    (convolutionExists_of_ae_norm_le_of_integrable L hf hfM hgi x₀)
    ((L.precompR G).aestronglyMeasurable_comp₂ hf
      ((hg.continuous_fderiv one_ne_zero).comp
        ((continuous_const (y := x₀)).sub continuous_id)).aestronglyMeasurable)
    ?_ ((hφ.comp_sub_left x₀).const_mul (‖L‖ * M))
    (Eventually.of_forall fun t x _ => (L (f t)).hasFDerivAt.comp x (hdiff x t))
  filter_upwards [hfM] with t ht x hx
  -- `‖(L.precompR G) a B‖ = ‖(L a).comp B‖ ≤ ‖L‖ ‖a‖ ‖B‖`.
  refine norm_convolution_integrand_le (fun a B => (L.precompR G) a B) (norm_nonneg L)
    (fun a B => ?_) hgφ hx ht
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (L.le_opNorm a) (norm_nonneg _))

omit [OpensMeasurableSpace G] [MeasurableAdd G] [MeasurableNeg G] [μ.IsAddLeftInvariant]
  [μ.IsNegInvariant] in
/-- **The derivative of a convolution falls on a bounded differentiable factor.** If `f` is
integrable and `g` is differentiable with `g` and `Dg` bounded and `Dg` strongly measurable, then
`D(f ⋆[L] g) = f ⋆[L'] Dg`, where `L' a B = L a ∘ B`. Neither factor needs compact support, and
the measure need not be invariant. -/
theorem hasFDerivAt_convolution_right_of_integrable_of_bounded [BorelSpace G] {C : ℝ}
    (hf : Integrable f μ) (hg : Differentiable ℝ g) (hg' : StronglyMeasurable (fderiv ℝ g))
    (hgM : ∀ x, ‖g x‖ ≤ M) (hgC : ∀ x, ‖fderiv ℝ g x‖ ≤ C) (x₀ : G) :
    HasFDerivAt (f ⋆[L, μ] g) ((f ⋆[L.precompR G, μ] fderiv ℝ g) x₀) x₀ := by
  have hdiff (x t : G) : HasFDerivAt (fun x ↦ g (x - t)) (fderiv ℝ g (x - t)) x :=
    (hg (x - t)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)
  have hmeas (x : G) : AEStronglyMeasurable (fun t ↦ L (f t) (g (x - t))) μ :=
    L.aestronglyMeasurable_comp₂ hf.aestronglyMeasurable
      (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ one_pos)
    (.of_forall hmeas)
    (((hf.norm.const_mul ‖L‖).mul_const M).mono' (hmeas x₀) (.of_forall fun t ↦ ?_))
    ((L.precompR G).aestronglyMeasurable_comp₂ hf.aestronglyMeasurable
      (hg'.comp_measurable (continuous_const.sub continuous_id).measurable).aestronglyMeasurable)
    (.of_forall fun t x _ ↦ ?_) ((hf.norm.const_mul ‖L‖).mul_const C)
    (.of_forall fun t x _ ↦ (L (f t)).hasFDerivAt.comp x (hdiff x t))
  · exact (L.le_opNorm₂ _ _).trans (by gcongr; exact hgM _)
  · refine ((L.precompR G).le_opNorm₂ _ _).trans ?_
    gcongr
    exacts [norm_precompR_le G L, hgC _]

/-- **Iterated derivatives of a convolution.** Let `f` be essentially bounded and `g` be `C^N`,
with each derivative of order at most `N` dominated, uniformly on unit translates, by an
integrable function. Then for `n ≤ N`, `D^n (f ⋆[L] g) = f ⋆[L_n] D^n g`, where
`L_n a B = (m ↦ L a (B m))`. -/
theorem iteratedFDeriv_convolution_right_of_dominated (hf : AEStronglyMeasurable f μ)
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hg : ContDiff ℝ N g)
    (hgφ : ∀ n : ℕ, n ≤ N → ∃ φ : G → ℝ, Integrable φ μ ∧
      ∀ z h, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n g (z + h)‖ ≤ φ z) {n : ℕ} (hn : n ≤ N) :
    iteratedFDeriv ℝ n (f ⋆[L, μ] g) =
      f ⋆[(compContinuousMultilinearMapL ℝ (fun _ : Fin n => G) E' F).comp L, μ]
        iteratedFDeriv ℝ n g := by
  apply iteratedFDeriv_convolution_right_of_hasFDerivAt L _ hn
  intro n hn x
  obtain ⟨hgn, hgi, φ, hφ, hgφn⟩ := hg.iteratedFDeriv_dominated (μ := μ) hgφ hn
  exact hasFDerivAt_convolution_right_of_dominated _ hf hfM hgn hgi hφ hgφn x

/-- **Smoothness of a convolution.** Let `f` be essentially bounded and `g` be `C^N`, with each
derivative of order at most `N` dominated, uniformly on unit translates, by an integrable
function. Then `f ⋆ g` is `C^N`. -/
theorem contDiff_convolution_right_of_dominated (hf : AEStronglyMeasurable f μ)
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hg : ContDiff ℝ N g)
    (hgφ : ∀ n : ℕ, n ≤ N → ∃ φ : G → ℝ, Integrable φ μ ∧
      ∀ z h, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n g (z + h)‖ ≤ φ z) :
    ContDiff ℝ N (f ⋆[L, μ] g) := by
  refine contDiff_iff_continuous_differentiable.2 ⟨fun m hm => ?_, fun m hm x => ?_⟩
  · rw [iteratedFDeriv_convolution_right_of_dominated L hf hfM hg hgφ hm]
    obtain ⟨φ, hφ, hgφm⟩ := hgφ m hm
    exact continuous_convolution_right_of_dominated _ hf hfM
      (hg.continuous_iteratedFDeriv (by exact_mod_cast hm)) hφ hgφm
  · rw [iteratedFDeriv_convolution_right_of_dominated L hf hfM hg hgφ hm.le]
    obtain ⟨hgn, hgi, φ, hφ, hgφn⟩ :=
      hg.iteratedFDeriv_dominated (μ := μ) hgφ (Order.add_one_le_of_lt hm)
    exact (hasFDerivAt_convolution_right_of_dominated _ hf hfM hgn hgi hφ hgφn x).differentiableAt

/-- **Smoothness of a convolution**, with the smooth factor on the left. -/
theorem contDiff_convolution_left_of_dominated (hf : ContDiff ℝ N f)
    (hfφ : ∀ n : ℕ, n ≤ N → ∃ φ : G → ℝ, Integrable φ μ ∧
      ∀ z h, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n f (z + h)‖ ≤ φ z)
    (hg : AEStronglyMeasurable g μ) (hgM : ∀ᵐ t ∂μ, ‖g t‖ ≤ M) :
    ContDiff ℝ N (f ⋆[L, μ] g) := by
  rw [← convolution_flip]
  exact contDiff_convolution_right_of_dominated L.flip hg hgM hf hfφ

/-- **Iterated derivatives of a convolution**, with the smooth factor on the left:
`D^n (f ⋆[L] g) = D^n f ⋆[L'_n] g`, where `L'_n A b = (m ↦ L (A m) b)`. -/
theorem iteratedFDeriv_convolution_left_of_dominated (hf : ContDiff ℝ N f)
    (hfφ : ∀ n : ℕ, n ≤ N → ∃ φ : G → ℝ, Integrable φ μ ∧
      ∀ z h, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n f (z + h)‖ ≤ φ z)
    (hg : AEStronglyMeasurable g μ) (hgM : ∀ᵐ t ∂μ, ‖g t‖ ≤ M) {n : ℕ} (hn : n ≤ N) :
    iteratedFDeriv ℝ n (f ⋆[L, μ] g) =
      iteratedFDeriv ℝ n f ⋆[((compContinuousMultilinearMapL ℝ (fun _ : Fin n => G) E F).comp
        L.flip).flip, μ] g := by
  rw [← convolution_flip, iteratedFDeriv_convolution_right_of_dominated L.flip hg hgM hf hfφ hn,
    ← convolution_flip]

end

variable [NormedAddCommGroup G] [NormedSpace ℝ G] [BorelSpace G] [SFinite μ]
  [μ.IsAddLeftInvariant]

/-- **Directional derivatives of a convolution.** If `f` is locally integrable and `g` is `C¹`
with compact support, then the derivative of `f ⋆ g` in a direction `v` is the convolution of `f`
with the derivative of `g` in the direction `v`. -/
theorem _root_.HasCompactSupport.fderiv_convolution_right_apply (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ 1 g) (x v : G) :
    fderiv ℝ (f ⋆[L, μ] g) x v = (f ⋆[L, μ] fun y => fderiv ℝ g y v) x := by
  rw [(hcg.hasFDerivAt_convolution_right L hf hg x).fderiv,
    convolution_precompR_apply L hf (hcg.fderiv (𝕜 := ℝ)) (hg.continuous_fderiv one_ne_zero) x v]

/-- **Directional derivatives of a convolution, on the kernel.** If `f` is `C¹` with compact
support and `g` is locally integrable, then the derivative of `f ⋆ g` in a direction `v` is the
convolution of the derivative of `f` in the direction `v` with `g`. -/
theorem _root_.HasCompactSupport.fderiv_convolution_left_apply [μ.IsNegInvariant]
    (hcf : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (hg : LocallyIntegrable g μ) (x v : G) :
    fderiv ℝ (f ⋆[L, μ] g) x v = ((fun y => fderiv ℝ f y v) ⋆[L, μ] g) x := by
  rw [← convolution_flip, hcf.fderiv_convolution_right_apply L.flip hg hf, convolution_flip]

/-- **Iterated directional derivatives of a convolution fall on the compactly supported
factor.** If `f` is locally integrable and `g` is `C²` with compact support, then the derivative
in the direction `v` of the derivative of `f ⋆ g` in the direction `w` is the convolution of `f`
with the corresponding second derivative of `g`. -/
theorem _root_.HasCompactSupport.fderiv_fderiv_convolution_right_apply (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ 2 g) (x v w : G) :
    fderiv ℝ (fun y => fderiv ℝ (f ⋆[L, μ] g) y w) x v =
      (f ⋆[L, μ] fun y => fderiv ℝ (fun z => fderiv ℝ g z w) y v) x := by
  have hfw : ContDiff ℝ 1 fun y => fderiv ℝ g y w :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcw : HasCompactSupport fun y => fderiv ℝ g y w :=
    (hcg.fderiv (𝕜 := ℝ)).comp_left (g := fun A : G →L[ℝ] E' => A w) (zero_apply w)
  have h₁ : (fun y => fderiv ℝ (f ⋆[L, μ] g) y w) = f ⋆[L, μ] fun y => fderiv ℝ g y w :=
    funext fun y => hcg.fderiv_convolution_right_apply L hf (hg.of_le (by norm_num)) y w
  rw [h₁, hcw.fderiv_convolution_right_apply L hf hfw x v]

omit [BorelSpace G] [SFinite μ] [μ.IsAddLeftInvariant] in
/-- A convolution of multilinear-map-valued integrands, evaluated at directions `v`, is the
integral of the integrand evaluated at `v`. -/
private theorem convolution_apply_eq_integral {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {n : ℕ}
    {M : E₁ →L[ℝ] E₂ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => G) F} {u : G → E₁}
    {w : G → E₂} {x : G} (h : ConvolutionExistsAt u w x M μ) (v : Fin n → G) :
    (u ⋆[M, μ] w) x v = ∫ t, M (u t) (w (x - t)) v ∂μ := by
  rw [convolution_def, ContinuousMultilinearMap.integral_apply h]

/-- **Iterated directional derivatives of a convolution.** If `f` is locally integrable and `g` is
`C^N` with compact support, then for `n ≤ N` the `n`-th derivative of `f ⋆ g` applied to the
directions `v` is the convolution of `f` with the corresponding iterated derivative of `g`. -/
theorem _root_.HasCompactSupport.iteratedFDeriv_convolution_right_apply
    (hcg : HasCompactSupport g) (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ N g) {n : ℕ}
    (hn : n ≤ N) (x : G) (v : Fin n → G) :
    iteratedFDeriv ℝ n (f ⋆[L, μ] g) x v =
      (f ⋆[L, μ] fun y => iteratedFDeriv ℝ n g y v) x := by
  have hex := (hcg.iteratedFDeriv n).convolutionExists_right
    ((compContinuousMultilinearMapL ℝ (fun _ : Fin n => G) E' F).comp L) hf
    (hg.continuous_iteratedFDeriv (by exact_mod_cast hn)) x
  rw [hcg.iteratedFDeriv_convolution_right L hf hg hn, convolution_apply_eq_integral hex,
    convolution_def]
  simp only [ContinuousLinearMap.comp_apply, compContinuousMultilinearMapL_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-- **Iterated directional derivatives of a convolution, on the kernel.** If `f` is `C^N` with
compact support and `g` is locally integrable, then for `n ≤ N` the `n`-th derivative of `f ⋆ g`
applied to the directions `v` is the convolution of the corresponding iterated derivative of `f`
with `g`. -/
theorem _root_.HasCompactSupport.iteratedFDeriv_convolution_left_apply [μ.IsNegInvariant]
    (hcf : HasCompactSupport f) (hf : ContDiff ℝ N f) (hg : LocallyIntegrable g μ) {n : ℕ}
    (hn : n ≤ N) (x : G) (v : Fin n → G) :
    iteratedFDeriv ℝ n (f ⋆[L, μ] g) x v =
      ((fun y => iteratedFDeriv ℝ n f y v) ⋆[L, μ] g) x := by
  have hex := (hcf.iteratedFDeriv n).convolutionExists_left
    ((compContinuousMultilinearMapL ℝ (fun _ : Fin n => G) E F).comp L.flip).flip
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hn)) hg x
  rw [hcf.iteratedFDeriv_convolution_left L hf hg hn, convolution_apply_eq_integral hex,
    convolution_def]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    compContinuousMultilinearMapL_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply]

section Mollifier

variable [μ.IsNegInvariant] {ρ : G → ℝ}

/-- **Mollifying a one-sided difference bound.** Let `ρ` be a nonnegative `C¹` compactly supported
kernel of integral `1` and `u` a locally integrable function. If, for all small `s > 0`, the
forward difference `u (y + s • d) - u y` is at most `s * c` at every point `y = x - z` with
`z` in the support of `ρ`, then the derivative of the mollification `ρ ⋆ u` at `x` in the
direction `d` is at most `c`. No regularity of `u` is needed. -/
theorem _root_.HasCompactSupport.fderiv_convolution_left_apply_le (hρc : HasCompactSupport ρ)
    (hρ : ContDiff ℝ 1 ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) {u : G → ℝ}
    (hu : LocallyIntegrable u μ) {x d : G} {c : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ Function.support ρ, u (x - z + s • d) ≤ u (x - z) + s * c) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] u) x d ≤ c := by
  have hD := hρc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ hu x
  have hconv := hρc.convolutionExists_left (lsmul ℝ ℝ) hρ.continuous hu (μ := μ)
  have hρi : Integrable ρ μ := integrable_of_integral_eq_one hρ1
  have hi : Integrable (fun z ↦ ρ z * u (x - z)) μ := by simpa using (hconv x).integrable
  rw [hD.fderiv]
  refine le_of_tendsto (hD.hasLineDerivAt d).tendsto_slope_zero_right ?_
  filter_upwards [h, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
  -- Averaging the difference bound against `ρ`, of integral `1`.
  have hle : (ρ ⋆[lsmul ℝ ℝ, μ] u) (x + s • d) ≤ (ρ ⋆[lsmul ℝ ℝ, μ] u) x + s * c := by
    have h1 : (ρ ⋆[lsmul ℝ ℝ, μ] u) x + s * c = ∫ z, ρ z * u (x - z) + ρ z * (s * c) ∂μ := by
      rw [integral_add hi (hρi.mul_const _), integral_mul_const, hρ1, one_mul, convolution_def]
      simp
    rw [h1, convolution_def]
    refine integral_mono (hconv _).integrable (hi.add (hρi.mul_const _)) fun z ↦ ?_
    simp only [lsmul_apply, smul_eq_mul]
    by_cases hz : ρ z = 0
    · simp [hz]
    rw [show x + s • d - z = x - z + s • d by abel, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hs z hz) (hρ0 z)
  rw [smul_eq_mul, inv_mul_le_iff₀ hs0]
  linarith

omit [SFinite μ] in
/-- The mollification `ρ ⋆ u` of a function bounded by `M`, by a `C¹` compactly supported kernel
`ρ`, has derivative bounded by `M * ∫ ‖Dρ‖`, uniformly in the point. -/
theorem _root_.HasCompactSupport.norm_fderiv_convolution_left_le [IsFiniteMeasureOnCompacts μ]
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) {u : G → E'} (hu : LocallyIntegrable u μ)
    (huM : ∀ y, ‖u y‖ ≤ M) (x : G) :
    ‖fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] u) x‖ ≤ M * ∫ y, ‖fderiv ℝ ρ y‖ ∂μ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (huM 0)
  obtain rfl | hfd := hρc.eq_zero_or_finiteDimensional ℝ hρ.continuous
  · simp [zero_convolution]
  refine opNorm_le_bound _ (mul_nonneg hM (integral_nonneg fun y ↦ norm_nonneg _)) fun d ↦ ?_
  have hgi : Integrable (fun y ↦ ‖fderiv ℝ ρ y‖) μ :=
    (hρ.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (hρc.fderiv ℝ).norm
  rw [← convolution_flip, hρc.fderiv_convolution_right_apply _ hu hρ, convolution_def]
  refine (norm_integral_le_of_norm_le ((hgi.comp_sub_left x).mul_const (M * ‖d‖))
    (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · simp only [flip_apply, lsmul_apply, norm_smul]
    calc ‖fderiv ℝ ρ (x - y) d‖ * ‖u y‖ ≤ (‖fderiv ℝ ρ (x - y)‖ * ‖d‖) * M :=
          mul_le_mul ((fderiv ℝ ρ (x - y)).le_opNorm d) (huM y) (norm_nonneg _) (by positivity)
      _ = ‖fderiv ℝ ρ (x - y)‖ * (M * ‖d‖) := by ring
  · rw [integral_mul_const, integral_sub_left_eq_self (fun y ↦ ‖fderiv ℝ ρ y‖) μ x]
    ring

/-- The mollification `ρ ⋆ u` of a function bounded by `M`, by a `C^N` compactly supported kernel
`ρ`, has `n`-th derivative bounded by `M * ∫ ‖Dⁿρ‖` for every `n ≤ N`, uniformly in the point. -/
theorem _root_.HasCompactSupport.norm_iteratedFDeriv_convolution_left_le
    [IsFiniteMeasureOnCompacts μ] (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ N ρ) {n : ℕ}
    (hn : n ≤ N) {u : G → E'} (hu : LocallyIntegrable u μ) (huM : ∀ y, ‖u y‖ ≤ M) (x : G) :
    ‖iteratedFDeriv ℝ n (ρ ⋆[lsmul ℝ ℝ, μ] u) x‖ ≤
      M * ∫ y, ‖iteratedFDeriv ℝ n ρ y‖ ∂μ := by
  have hgi : Integrable (fun y ↦ ‖iteratedFDeriv ℝ n ρ y‖) μ :=
    (hρ.continuous_iteratedFDeriv (by exact_mod_cast hn)).norm.integrable_of_hasCompactSupport
      (hρc.iteratedFDeriv n).norm
  rw [← convolution_flip, hρc.iteratedFDeriv_convolution_right _ hu hρ hn, convolution_def]
  refine (norm_integral_le_of_norm_le ((hgi.comp_sub_left x).mul_const M)
    (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
  · calc _ ≤ ‖u y‖ * ‖iteratedFDeriv ℝ n ρ (x - y)‖ :=
          (norm_compContinuousMultilinearMap_le _ _).trans_eq (by simp)
      _ ≤ ‖iteratedFDeriv ℝ n ρ (x - y)‖ * M := by
          rw [mul_comm]
          gcongr
          exact huM y
  · rw [integral_mul_const, integral_sub_left_eq_self (fun y ↦ ‖iteratedFDeriv ℝ n ρ y‖) μ x,
      mul_comm]

omit [SFinite μ] in
/-- The mollification `ρ ⋆ u` of a function bounded by `M`, by a `C¹` compactly supported kernel
`ρ`, is Lipschitz with constant `M * ∫ ‖Dρ‖`. -/
theorem _root_.HasCompactSupport.lipschitzWith_convolution_left [IsFiniteMeasureOnCompacts μ]
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) {u : G → E'} (hu : LocallyIntegrable u μ)
    (huM : ∀ y, ‖u y‖ ≤ M) :
    LipschitzWith (M * ∫ y, ‖fderiv ℝ ρ y‖ ∂μ).toNNReal (ρ ⋆[lsmul ℝ ℝ, μ] u) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((hρc.contDiff_convolution_left (lsmul ℝ ℝ) hρ hu).differentiable one_ne_zero) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hρc.norm_fderiv_convolution_left_le hρ hu huM x).trans (Real.le_coe_toNNReal _)

omit [SFinite μ] in
/-- **Mollifying a function locally integrable on an open set.** Let `ρ` be `C^n` with support in
`closedBall 0 r`, and `u` locally integrable on an open set `U`. At every `x` with
`closedBall x r ⊆ U`, the convolution `ρ ⋆ u` is `C^n`: near `x` it only reads `u` on a compact
subset of `U`. -/
theorem _root_.ContDiff.contDiffAt_convolution_left_of_locallyIntegrableOn [ProperSpace G]
    {n : ℕ∞} (hρ : ContDiff ℝ n ρ) {r : ℝ} (hρr : Function.support ρ ⊆ closedBall 0 r)
    {U : Set G} (hU : IsOpen U) {u : G → E'} (hu : LocallyIntegrableOn u U μ) {x : G}
    (hx : closedBall x r ⊆ U) : ContDiffAt ℝ n (ρ ⋆[lsmul ℝ ℝ, μ] u) x :=
  (HasCompactSupport.intro (isCompact_closedBall 0 r) fun y hy ↦ by_contra fun h ↦ hy (hρr h)
    ).contDiffAt_convolution_left_of_locallyIntegrableOn (lsmul ℝ ℝ) hρ hU hu fun t ht ↦
    hx (by simpa [mem_closedBall_iff_norm] using closure_minimal hρr isClosed_closedBall ht)

end Mollifier

end MeasureTheory
