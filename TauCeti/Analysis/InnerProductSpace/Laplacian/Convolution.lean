/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Measure
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Group.Pointwise

/-!
# The Laplacian of a convolution

On a finite-dimensional real inner product space, convolution with a locally integrable function
commutes with the Laplacian on `C²` functions with compact support:

`Δ (f ⋆ g) = f ⋆ Δ g`.

Each second directional derivative passes onto `g` by the rule `∂ᵥ (f ⋆ g) = f ⋆ ∂ᵥ g`
(`HasCompactSupport.fderiv_convolution_right_apply`), and the Laplacian is their sum along an
orthonormal basis (`TauCeti.laplacian_eq_sum_fderiv_fderiv_apply`).

This is how a convolution against a fundamental solution, such as the Newtonian potential, is
shown to solve Poisson's equation: the Laplacian moves onto the smooth compactly supported
factor, where the distributional identity for the kernel applies
(`TauCeti.laplacian_convolution_eq_neg_of_integral_laplacian_mul`). For rough `f`, pairing with
`Δφ` and exchanging the integrals instead moves the Laplacian onto the kernel, so that
`-Δ (K ⋆ f) = f` in the sense of distributions
(`TauCeti.integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub`).

It is also how a distributional solution of `Δu = v` on an open set `Ω` is regularized: the
Laplacian of the mollification `ρ ⋆ u` at `y` is the pairing of `u` with the Laplacian of the
reflected translate `t ↦ ρ (y - t)` (`TauCeti.reflectTranslateTestFunction`), a test function on
`Ω` when `y - t ∈ Ω` for every `t` in the support of `ρ`. At such points
`Δ (ρ ⋆ u) y = (ρ ⋆ v) y`
(`TauCeti.laplacian_convolution_apply_eq_of_integral_laplacian_smul_eq`); when `Ω` is the whole
space, this holds everywhere.

The same holds when the distributional Laplacian of a function `u`, locally integrable on `Ω`, is a
measure `ν` on `Ω`, as for the Riesz measure of a subharmonic function: at such points
`Δ (ρ ⋆ u) y = ∫ ρ (y - t) dν(t)`
(`TauCeti.laplacian_convolution_apply_eq_integral_of_integral_laplacian_smul_eq`). If `ν` is finite
on compact sets, the Laplacians of the mollifications `ρ_ε ⋆ u` by smooth nonnegative kernels of
integral `1` with shrinking supports therefore converge to `ν` against every continuous function
with compact support in `Ω` (`TauCeti.tendsto_integral_laplacian_convolution_smul`), since the
mollifications of `ν` do (`MeasureTheory.tendsto_integral_integral_sub_smul`). The kernels may be
normalized bumps (`TauCeti.tendsto_integral_laplacian_normed_convolution_smul`) or radial, as
needed to mollify a subharmonic function from above. This is the convergence
`μ_{u ∗ ρ_ε} → μ_u` of the Riesz measures used to pass to the limit in Green's representation of
`u ∗ ρ_ε` (Demailly, Chapter I, Proposition 4.22). Paired with a continuous `L¹`-valued kernel,
such as the Green kernel of a ball as a function of its pole, the convergence takes place in `L¹`,
so the kernel potentials of the mollified measures converge almost everywhere along a subsequence
(`TauCeti.exists_seq_tendsto_ae_laplacian_convolution_of_integral_laplacian_smul_eq`).

## Main declarations

* `HasCompactSupport.laplacian_convolution_right`: `Δ (f ⋆[L, μ] g) = f ⋆[L, μ] Δ g`.
* `TauCeti.laplacian_convolution_eq_neg_of_integral_laplacian_mul`: if `-ΔK = δ` in the sense of
  distributions, then `-Δ (K ⋆ f) = f` for every `C²` function `f` with compact support.
* `TauCeti.integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub`: if
  `∫ Δφ (x) K(x - t) dx = -φ t` for every pole `t`, then `∫ Δφ (K ⋆ f) = -∫ φ f` for every
  integrable `f` with compact support.
* `TauCeti.laplacian_reflectTranslateTestFunction`: the Laplacian of the reflected translate
  `t ↦ ρ (y - t)` is `t ↦ Δρ (y - t)`.
* `TauCeti.laplacian_convolution_apply_eq_of_integral_laplacian_smul_eq`: if `Δu = v` in the sense
  of distributions on `Ω` and `ρ` is smooth with compact support, then
  `Δ (ρ ⋆ u) y = (ρ ⋆ v) y` whenever `y - t ∈ Ω` for every `t` in the support of `ρ`.
* `TauCeti.laplacian_convolution_apply_eq_integral_of_integral_laplacian_smul_eq`: if `Δu = ν` in
  the sense of distributions on `Ω` for a measure `ν` on `Ω`, then `Δ (ρ ⋆ u) y = ∫ ρ (y - t) dν(t)`
  at the same points.
* `TauCeti.eventually_continuousOn_laplacian_convolution`: for `u` locally integrable on an
  open `U`, the Laplacians of the mollifications `ρ_ε ⋆ u` are continuous on each compact subset of
  `U` once the support of `ρ_ε` is small enough.
* `TauCeti.tendsto_integral_laplacian_convolution_smul`: if moreover `ν` is finite on compact sets,
  then `∫ Δ (ρ_ε ⋆ u) • g → ∫ g dν` as the smooth nonnegative kernels `ρ_ε` of integral `1` shrink,
  for every continuous `g` with compact support in `Ω`;
  `TauCeti.tendsto_integral_laplacian_normed_convolution_smul` is the case of normalized bumps.
* `TauCeti.exists_seq_tendsto_ae_laplacian_convolution_of_integral_laplacian_smul_eq`: for `g` with
  values in `L¹`, the corresponding potentials converge almost everywhere along a subsequence.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Corollary 4.19 and
  Proposition 4.22).
-/

public section

open ContinuousLinearMap Filter InnerProductSpace Laplacian Metric MeasureTheory
open scoped ContDiff Convolution Distributions Topology

variable {E E₀ E' F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → E₀} {g : E → E'}

/-- **The Laplacian of a convolution.** If `f` is locally integrable and `g` is `C²` with compact
support, then `Δ (f ⋆ g) = f ⋆ Δ g`. -/
theorem HasCompactSupport.laplacian_convolution_right (L : E₀ →L[ℝ] E' →L[ℝ] F)
    (hcg : HasCompactSupport g) (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ 2 g) :
    Δ (f ⋆[L, μ] g) = f ⋆[L, μ] Δ g := by
  set b := stdOrthonormalBasis ℝ E
  -- The directional derivatives of `g` are again compactly supported, and `C¹`.
  have hdir : ∀ v : E, HasCompactSupport (fun y => fderiv ℝ g y v) ∧
      ContDiff ℝ 1 (fun y => fderiv ℝ g y v) := fun v =>
    ⟨(hcg.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E' => A v) (zero_apply v),
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const⟩
  -- Each second directional derivative of `f ⋆ g` is the convolution of `f` with that of `g`.
  have hterm : ∀ x v, fderiv ℝ (fun y => fderiv ℝ (f ⋆[L, μ] g) y v) x v =
      (f ⋆[L, μ] fun y => fderiv ℝ (fun z => fderiv ℝ g z v) y v) x := fun x v =>
    hcg.fderiv_fderiv_convolution_right_apply L hf hg x v v
  funext x
  have hu : DifferentiableAt ℝ (fderiv ℝ (f ⋆[L, μ] g)) x :=
    ((hcg.contDiff_convolution_right L hf hg).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x
  have hint : ∀ i ∈ Finset.univ, Integrable
      (fun t => L (f t) (fderiv ℝ (fun z => fderiv ℝ g z (b i)) (x - t) (b i))) μ := fun i _ =>
    ((hdir (b i)).1.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E' => A (b i))
      (zero_apply _) |>.convolutionExists_right L hf
      (((hdir (b i)).2.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
  simp_rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hu, hterm, convolution_def]
  rw [← integral_finsetSum _ hint]
  congr 1 with t
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x - t)), map_sum]

namespace TauCeti

/-- **Convolution with a fundamental solution solves Poisson's equation.** Let `K` be locally
integrable with `-ΔK = δ` in the sense of distributions, tested against real `C²` functions with
compact support: `∫ Δφ(y) K(x - y) dy = -φ x` for every such `φ` and every `x`. Then for every
`f` of class `C²` with compact support, `Δ (K ⋆ f) = -f`. -/
theorem laplacian_convolution_eq_neg_of_integral_laplacian_mul [μ.IsNegInvariant]
    [CompleteSpace F] {K : E → ℝ} {f : E → F} (hK : LocallyIntegrable K μ)
    (hKΔ : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ x,
      ∫ y, Δ φ y * K (x - y) ∂μ = -φ x)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) : Δ (K ⋆[lsmul ℝ ℝ, μ] f) = -f := by
  rw [hc.laplacian_convolution_right _ hK hf]
  funext x
  have hint := hc.laplacian.convolutionExists_right (lsmul ℝ ℝ) hK hf.continuous_laplacian x
  -- Test against every continuous linear functional `φ`, which reduces to real values.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => ?_
  have hφf : ContDiff ℝ 2 (φ ∘ f) := φ.contDiff.comp hf
  calc φ ((K ⋆[lsmul ℝ ℝ, μ] Δ f) x)
      = ∫ t, K t * φ (Δ f (x - t)) ∂μ := by
        rw [convolution_def, ← φ.integral_comp_comm hint]
        simp
    _ = ∫ y, Δ (φ ∘ f) y * K (x - y) ∂μ := by
        rw [← integral_sub_left_eq_self _ μ x]
        congr 1 with y
        rw [sub_sub_cancel, hf.contDiffAt.laplacian_CLM_comp_left, Function.comp_apply, mul_comm]
    _ = φ ((-f) x) := by
        rw [hKΔ _ hφf (hc.comp_left φ.map_zero) x]
        simp

/-- **Convolution with a fundamental solution solves Poisson's equation weakly.** Let `K` be
locally integrable and let `φ` be `C²` with compact support, with `∫ Δφ (x) K(x - t) dx = -φ t`
for every pole `t`, as when `-ΔK = δ` in the sense of distributions. Then for every integrable `f`
with compact support, `∫ Δφ (K ⋆ f) = -∫ φ f`: tested against `φ`, `-Δ (K ⋆ f) = f`. -/
theorem integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub
    [μ.IsNegInvariant] {K φ f : E → ℝ} (hK : LocallyIntegrable K μ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hΔ : ∀ t, ∫ x, Δ φ x * K (x - t) ∂μ = -φ t) (hf : Integrable f μ)
    (hfc : HasCompactSupport f) :
    ∫ x, Δ φ x * (K ⋆[lsmul ℝ ℝ, μ] f) x ∂μ = -∫ x, φ x * f x ∂μ := by
  rw [integral_mul_convolution_eq_integral_mul_integral_left_comp_sub hφ.continuous_laplacian
    hφc.laplacian hK hf hfc, ← integral_neg]
  simp_rw [hΔ, mul_neg, mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian of the reflected translate `t ↦ ρ (y - t)` is the reflected translate of the
Laplacian of `ρ`. -/
@[simp]
theorem laplacian_reflectTranslateTestFunction {Ω : TopologicalSpace.Opens E} (ρ : E → F)
    (y : E) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hy : ∀ t ∈ tsupport ρ, y - t ∈ Ω) (t : E) :
    Δ (reflectTranslateTestFunction ρ y hρ hρc hy : E → F) t = Δ ρ (y - t) := by
  have hcomp : (reflectTranslateTestFunction ρ y hρ hρc hy : E → F) = fun s ↦ ρ (y - s) := by
    ext s
    simp
  rw [hcomp]
  exact congrFun (laplacian_comp_sub_left ρ y) t

/-- **Mollifying a distributional solution of `Δu = v`.** Let `Δu = v` in the sense of
distributions on the open set `Ω`: `∫ Δφ • u = ∫ φ • v` for every test function `φ` on `Ω`. If `ρ`
is smooth with compact support and `y - t ∈ Ω` for every `t` in the support of `ρ`, then the
mollification `ρ ⋆ u` satisfies `Δ (ρ ⋆ u) y = (ρ ⋆ v) y`. -/
theorem laplacian_convolution_apply_eq_of_integral_laplacian_smul_eq [μ.IsNegInvariant]
    {Ω : TopologicalSpace.Opens E} {u v : E → F} (hu : LocallyIntegrable u μ)
    (huv : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, (φ : E → ℝ) x • v x ∂μ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {y : E}
    (hy : ∀ t ∈ tsupport ρ, y - t ∈ Ω) :
    Δ (ρ ⋆[lsmul ℝ ℝ, μ] u) y = (ρ ⋆[lsmul ℝ ℝ, μ] v) y := by
  rw [← convolution_flip, hρc.laplacian_convolution_right _ hu (hρ.of_le (by simp)),
    convolution_def, ← convolution_flip, convolution_def]
  simpa only [flip_apply, lsmul_apply, reflectTranslateTestFunction_apply,
    laplacian_reflectTranslateTestFunction] using huv (reflectTranslateTestFunction ρ y hρ hρc hy)

/-- **Mollifying a function whose distributional Laplacian is a measure.** Let `u` be locally
integrable on the open set `Ω`, with distributional Laplacian the measure `ν` on `Ω`:
`∫ Δφ • u = ∫ φ dν` for every test function `φ` on `Ω`. If `ρ` is smooth with compact support and
`y - t ∈ Ω` for every `t` in the support of `ρ`, then `Δ (ρ ⋆ u) y = ∫ ρ (y - t) dν(t)`. Only the
values of `u` near `y - tsupport ρ` enter, so `u` need not be integrable near the frontier of
`Ω`. -/
theorem laplacian_convolution_apply_eq_integral_of_integral_laplacian_smul_eq [μ.IsNegInvariant]
    {Ω : TopologicalSpace.Opens E} {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ) {ν : Measure Ω}
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ t, (φ : E → ℝ) t ∂ν)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {y : E}
    (hy : ∀ t ∈ tsupport ρ, y - t ∈ Ω) :
    Δ (ρ ⋆[lsmul ℝ ℝ, μ] u) y = ∫ t, ρ (y - t) ∂ν := by
  -- The reflected translate `y - tsupport ρ` has a compact neighbourhood `K` in `Ω`.
  have hK₀ : IsCompact ((y - ·) '' tsupport ρ) :=
    hρc.isCompact.image (continuous_const.sub continuous_id)
  obtain ⟨δ, hδ, hδΩ⟩ := hK₀.exists_cthickening_subset_open Ω.isOpen
    (Set.image_subset_iff.2 hy)
  set K := cthickening δ ((y - ·) '' tsupport ρ)
  have hK : IsCompact K := hK₀.cthickening
  -- Cutting `u` off outside `K` changes `ρ ⋆ u` nowhere near `y`.
  have hw : LocallyIntegrable (K.indicator u) μ :=
    ((integrable_indicator_iff hK.measurableSet).2
      (hu.integrableOn_compact_subset hδΩ hK)).locallyIntegrable
  have heq : ρ ⋆[lsmul ℝ ℝ, μ] u =ᶠ[𝓝 y] ρ ⋆[lsmul ℝ ℝ, μ] K.indicator u := by
    filter_upwards [ball_mem_nhds y hδ] with z hz
    exact (convolution_indicator_eq_of_forall_sub_mem _ fun t ht ↦
      mem_cthickening_of_dist_le (z - t) (y - t) δ ((y - ·) '' tsupport ρ)
        ⟨t, subset_tsupport _ ht, rfl⟩ (by rw [dist_sub_right]; exact (mem_ball.1 hz).le)).symm
  rw [(laplacian_congr_nhds heq).self_of_nhds, ← convolution_flip,
    hρc.laplacian_convolution_right _ hw (hρ.of_le (by simp)), convolution_def]
  have h := huν (reflectTranslateTestFunction ρ y hρ hρc hy)
  simp only [reflectTranslateTestFunction_apply, laplacian_reflectTranslateTestFunction] at h
  rw [← h]
  congr 1 with t
  simp only [flip_apply, lsmul_apply, smul_eq_mul]
  by_cases ht : t ∈ K
  · rw [Set.indicator_of_mem ht, mul_comm]
  · have hyt : y - t ∉ tsupport (Δ ρ) := fun h ↦
      ht (self_subset_cthickening _ ⟨y - t, tsupport_laplacian_subset ρ h, sub_sub_cancel y t⟩)
    simp [image_eq_zero_of_notMem_tsupport hyt]

omit [SFinite μ] in
/-- **Mollifications have continuous Laplacians on compact sets.** Let `u` be locally integrable on
the open set `U`, and let `ρ i` be smooth kernels whose supports shrink to `0`. Then for every
compact `K ⊆ U` the Laplacian of the mollification `ρ i ⋆ u` is eventually continuous on `K`. -/
theorem eventually_continuousOn_laplacian_convolution [μ.IsNegInvariant] {U K : Set E}
    (hU : IsOpen U) {u : E → F} (hu : LocallyIntegrableOn u U μ) (hK : IsCompact K) (hKU : K ⊆ U)
    {ι : Type*} {l : Filter ι} {ρ : ι → E → ℝ} (hρd : ∀ᶠ i in l, ContDiff ℝ 2 (ρ i))
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    ∀ᶠ i in l, ContinuousOn (Δ (ρ i ⋆[lsmul ℝ ℝ, μ] u)) K := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  filter_upwards [hρd, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hδ)] with i hd hi
  exact fun x hx ↦ (hd.contDiffAt_convolution_left_of_locallyIntegrableOn
    (hi.trans ball_subset_closedBall) hU hu
    ((closedBall_subset_cthickening hx δ).trans hδU)).continuousAt_laplacian.continuousWithinAt

omit [SFinite μ] [μ.IsAddLeftInvariant] in
/-- **The Laplacians of the mollifications converge to the Riesz measure.** Let `u` be locally
integrable on the open set `Ω`, with distributional Laplacian a measure `ν` on `Ω` that is finite on
compact sets: `∫ Δφ • u = ∫ φ dν` for every test function `φ` on `Ω`. If `ρ i` are smooth
nonnegative kernels of integral `1` whose supports shrink to `0`, then
`∫ Δ (ρ i ⋆ u) • g → ∫ g dν` for every continuous `g` with compact support in `Ω`, with values in
any Banach space. -/
theorem tendsto_integral_laplacian_convolution_smul [μ.IsAddHaarMeasure]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {Ω : TopologicalSpace.Opens E} {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ) {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν]
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ t, (φ : E → ℝ) t ∂ν)
    {g : E → G} (hg : Continuous g) (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω)
    {ι : Type*} {l : Filter ι} {ρ : ι → E → ℝ} (hρd : ∀ᶠ i in l, ContDiff ℝ ∞ (ρ i))
    (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x) (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x ∂μ = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i ↦ ∫ x, Δ (ρ i ⋆[lsmul ℝ ℝ, μ] u) x • g x ∂μ) l
      (𝓝 (∫ t, g t ∂ν)) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hgc.isCompact.exists_cthickening_subset_open Ω.isOpen hgΩ
  refine (tendsto_integral_integral_sub_smul (μ := μ) hg hgc hgΩ
    (hρd.mono fun i hi ↦ hi.continuous) hρ0 hρ1 hρs).congr' ?_
  filter_upwards [hρd, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hδ)] with i hd hi
  have hiδ : tsupport (ρ i) ⊆ closedBall 0 δ :=
    closure_minimal (hi.trans ball_subset_closedBall) isClosed_closedBall
  congr 1 with x
  by_cases hx : x ∈ tsupport g
  · -- Near the support of `g`, the mollification only reads `u` inside `Ω`.
    rw [laplacian_convolution_apply_eq_integral_of_integral_laplacian_smul_eq hu huν hd
      (.intro (isCompact_closedBall 0 δ) fun y hy ↦ image_eq_zero_of_notMem_tsupport
        fun h ↦ hy (hiδ h)) fun t ht ↦ hδΩ (sub_mem_cthickening hx (hiδ ht))]
  · simp [image_eq_zero_of_notMem_tsupport hx]

omit [SFinite μ] [μ.IsAddLeftInvariant] in
/-- **The Laplacians of the bump mollifications converge to the Riesz measure.** The case of
`TauCeti.tendsto_integral_laplacian_convolution_smul` for normalized bumps `ρ i` whose outer radii
tend to `0`. -/
theorem tendsto_integral_laplacian_normed_convolution_smul [μ.IsAddHaarMeasure]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {Ω : TopologicalSpace.Opens E} {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ) {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν]
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ t, (φ : E → ℝ) t ∂ν)
    {g : E → G} (hg : Continuous g) (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω)
    {ι : Type*} {l : Filter ι} {ρ : ι → ContDiffBump (0 : E)}
    (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, Δ ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] u) x • g x ∂μ) l
      (𝓝 (∫ t, g t ∂ν)) :=
  tendsto_integral_laplacian_convolution_smul hu huν hg hgc hgΩ
    (.of_forall fun i ↦ (ρ i).contDiff_normed) (.of_forall fun i ↦ (ρ i).nonneg_normed)
    (.of_forall fun i ↦ (ρ i).integral_normed) (ContDiffBump.tendsto_support_normed_smallSets hρ)

omit [SFinite μ] [μ.IsAddLeftInvariant] in
/-- **Potentials of the mollified measures converge almost everywhere along a subsequence.** Let
`u` be locally integrable on the open set `Ω`, with distributional Laplacian a measure `ν` on `Ω`
that is finite on compact sets, and let `g` be a continuous function with values in `L¹(m)` and
compact support in `Ω`. Suppose that the `L¹(m)`-valued integral of `g` against `ν` is the function
`P`, and that its integral against `w μ` is the function `Q w` for every `w` continuous on a
compact `K ⊆ Ω`. If `ρ k` are smooth nonnegative kernels of integral `1` whose supports shrink to
`0`, then along some subsequence `Q (Δ (ρ k ⋆ u))` tends to `P` at `m`-almost every point.

For `g` the Green kernel of a ball as an `L¹`-valued function of its pole, `P` and `Q w` are the
Green potentials of `ν` and of `w μ`. -/
theorem exists_seq_tendsto_ae_laplacian_convolution_of_integral_laplacian_smul_eq
    [μ.IsAddHaarMeasure] {X : Type*} {_ : MeasurableSpace X} {m : Measure X}
    {Ω : TopologicalSpace.Opens E} {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ) {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν]
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ t, (φ : E → ℝ) t ∂ν)
    {g : E → Lp ℝ 1 m} (hg : Continuous g) (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (P : X → ℝ) (Q : (E → ℝ) → X → ℝ)
    (hP : ⇑(∫ t, g t ∂ν) =ᵐ[m] P)
    (hQ : ∀ w : E → ℝ, ContinuousOn w K → ⇑(∫ y, w y • g y ∂μ) =ᵐ[m] Q w)
    {ρ : ℕ → E → ℝ} (hρd : ∀ᶠ k in atTop, ContDiff ℝ ∞ (ρ k))
    (hρ0 : ∀ᶠ k in atTop, ∀ x, 0 ≤ ρ k x) (hρ1 : ∀ᶠ k in atTop, ∫ x, ρ k x ∂μ = 1)
    (hρs : Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂m,
      Tendsto (fun j ↦ Q (Δ (ρ (ns j) ⋆[lsmul ℝ ℝ, μ] u)) x) atTop (𝓝 (P x)) := by
  -- Convergence in `L¹(m)` gives almost everywhere convergence along a subsequence.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_integral_laplacian_convolution_smul hu huν hg hgc hgΩ hρd hρ0 hρ1
      hρs)).exists_seq_tendsto_ae
  -- Once the Laplacians of the mollifications are continuous on `K`, the `L¹(m)`-valued integrals
  -- are the functions `Q (Δ (ρ k ⋆ u))`.
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (eventually_continuousOn_laplacian_convolution Ω.isOpen
    hu hK hKΩ (hρd.mono fun k hk ↦ hk.of_le (by simp)) hρs)
  have hid : ∀ᵐ x ∂m, ∀ k, k₀ ≤ k →
      (∫ y, Δ (ρ k ⋆[lsmul ℝ ℝ, μ] u) y • g y ∂μ) x = Q (Δ (ρ k ⋆[lsmul ℝ ℝ, μ] u)) x := by
    refine ae_all_iff.2 fun k ↦ ?_
    by_cases hk : k₀ ≤ k
    · filter_upwards [hQ _ (hk₀ k hk)] with x hx _ using hx
    · exact .of_forall fun x h ↦ absurd h hk
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, hid, hP] with x hx hxk hxP
  rw [← hxP]
  refine hx.congr' ?_
  filter_upwards [hns.tendsto_atTop.eventually (eventually_ge_atTop k₀)] with j hj
  exact hxk _ hj

end TauCeti
