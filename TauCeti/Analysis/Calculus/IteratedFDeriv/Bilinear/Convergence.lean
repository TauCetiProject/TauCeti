/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.PointwiseConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Uniform convergence of derivatives of bilinear expressions on compact patches

On a common domain with unique derivatives, the within-domain derivatives of a
bilinear expression are controlled by the Leibniz estimate. Applying it to the
difference of two bilinear expressions gives uniform derivative convergence on
compact subsets of the domain. The application to `dv ∘ J` keeps the derivatives
on the original domain, including at a flat boundary.

Bilinear pullback identities also pass to the limit when the coefficients, maps, and first
derivatives converge and the limiting target coefficients are continuous. The target coefficients
are evaluated at moving points.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 5.11.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Function Set
open scoped ContDiff Topology

variable {𝕜 E X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Uniform convergence of the derivatives of two families through order `n` on a compact
subset of a domain with unique derivatives implies uniform convergence of the order-`n`
derivatives of their pointwise bilinear composition. -/
theorem ContinuousLinearMap.tendstoUniformlyOn_iteratedFDerivWithin_bilinear_of_isCompact
    (B : X →L[𝕜] Y →L[𝕜] Z)
    {D K : Set E} (hD : UniqueDiffOn 𝕜 D) (hK : IsCompact K) (hKD : K ⊆ D)
    {ι : Type*} {l : Filter ι} {f : ι → E → X} {f₀ : E → X} {g : ι → E → Y} {g₀ : E → Y}
    {n : ℕ} (hf : ∀ᶠ i in l, ContDiffOn 𝕜 n (f i) D) (hf₀ : ContDiffOn 𝕜 n f₀ D)
    (hg : ∀ᶠ i in l, ContDiffOn 𝕜 n (g i) D) (hg₀ : ContDiffOn 𝕜 n g₀ D)
    (hF : ∀ j ≤ n, TendstoUniformlyOn (fun i => iteratedFDerivWithin 𝕜 j (f i) D)
      (iteratedFDerivWithin 𝕜 j f₀ D) l K)
    (hG : ∀ j ≤ n, TendstoUniformlyOn (fun i => iteratedFDerivWithin 𝕜 j (g i) D)
      (iteratedFDerivWithin 𝕜 j g₀ D) l K) :
    TendstoUniformlyOn (fun i => iteratedFDerivWithin 𝕜 n (fun y => B (f i y) (g i y)) D)
      (iteratedFDerivWithin 𝕜 n (fun y => B (f₀ y) (g₀ y)) D) l K := by
  obtain ⟨M, hM⟩ := hf₀.exists_bound_iteratedFDerivWithin hD hK hKD
  obtain ⟨N, hN⟩ := hg₀.exists_bound_iteratedFDerivWithin hD hK hKD
  let C := ‖B‖ * 2 ^ n * (|N| + 1 + |M|) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := min 1 (ε / (2 * C))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left ..
  have hδC : δ ≤ ε / (2 * C) := min_le_right ..
  have hFe := (Set.finite_Iic n).eventually_all.2 fun j hj =>
    Metric.tendstoUniformlyOn_iff.1 (hF j hj) δ hδ
  have hGe := (Set.finite_Iic n).eventually_all.2 fun j hj =>
    Metric.tendstoUniformlyOn_iff.1 (hG j hj) δ hδ
  filter_upwards [hf, hg, hFe, hGe] with i hfi hgi hδF hδG x hx
  have hδF' (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDerivWithin 𝕜 j (f i) D x - iteratedFDerivWithin 𝕜 j f₀ D x‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]; exact (hδF j hj x hx).le
  have hδG' (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDerivWithin 𝕜 j (g i) D x - iteratedFDerivWithin 𝕜 j g₀ D x‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]; exact (hδG j hj x hx).le
  have hNi (j : ℕ) (hj : j ≤ n) : ‖iteratedFDerivWithin 𝕜 j (g i) D x‖ ≤ |N| + 1 :=
    (norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add ((hN j hj x hx).trans (le_abs_self _)) ((hδG' j hj).trans hδ₁))
  rw [dist_comm, dist_eq_norm]
  refine (B.norm_iteratedFDerivWithin_sub_le_of_bilinear hD (hKD hx) hfi hf₀ hgi hg₀
    hδF' hNi (fun j hj ↦ (hM j hj x hx).trans (le_abs_self _)) hδG').trans_lt ?_
  calc
    _ = (C - 1) * δ := by dsimp [C]; ring
    _ ≤ C * δ := by gcongr; linarith
    _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hδC hC.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

namespace TauCeti

/-- Uniform derivatives of `v` through order `n+1` and of `J` through order `n` on a compact
patch give uniform order-`n` convergence of the pointwise continuous-linear compositions
`(fderivWithin 𝕜 v D).comp J`. Derivatives are taken within the common domain. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_fderivWithin_clm_comp_of_isCompact
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {D K : Set E} (hD : UniqueDiffOn 𝕜 D) (hK : IsCompact K) (hKD : K ⊆ D)
    {ι : Type*} {l : Filter ι} {v : ι → E → F} {v₀ : E → F}
    {J : ι → E → G →L[𝕜] E} {J₀ : E → G →L[𝕜] E} {n : ℕ}
    (hv : ∀ᶠ i in l, ContDiffOn 𝕜 (n + 1 : ℕ) (v i) D)
    (hv₀ : ContDiffOn 𝕜 (n + 1 : ℕ) v₀ D)
    (hJ : ∀ᶠ i in l, ContDiffOn 𝕜 n (J i) D) (hJ₀ : ContDiffOn 𝕜 n J₀ D)
    (hvj : ∀ j ≤ n, TendstoUniformlyOn (fun i => iteratedFDerivWithin 𝕜 (j + 1) (v i) D)
      (iteratedFDerivWithin 𝕜 (j + 1) v₀ D) l K)
    (hJj : ∀ j ≤ n, TendstoUniformlyOn (fun i => iteratedFDerivWithin 𝕜 j (J i) D)
      (iteratedFDerivWithin 𝕜 j J₀ D) l K) :
    TendstoUniformlyOn
      (fun i => iteratedFDerivWithin 𝕜 n (fun y => (fderivWithin 𝕜 (v i) D y).comp (J i y)) D)
      (iteratedFDerivWithin 𝕜 n (fun y => (fderivWithin 𝕜 v₀ D y).comp (J₀ y)) D) l K := by
  have hle : (n : WithTop ℕ∞) + 1 ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast le_rfl
  refine (ContinuousLinearMap.compL 𝕜 G E F)
    |>.tendstoUniformlyOn_iteratedFDerivWithin_bilinear_of_isCompact hD hK hKD
    (hv.mono fun _ hi => hi.fderivWithin hD hle) (hv₀.fderivWithin hD hle) hJ hJ₀ ?_ hJj
  intro j hj
  let e := continuousMultilinearCurryRightEquiv' 𝕜 j E F
  have himage := e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hvj j hj)
  have he (w : E → F) (x : E) (hx : x ∈ K) :
      e (iteratedFDerivWithin 𝕜 (j + 1) w D x) =
        iteratedFDerivWithin 𝕜 j (fderivWithin 𝕜 w D) D x := by
    simp only [iteratedFDerivWithin_succ_eq_comp_right hD (hKD hx), Function.comp_apply, e,
      LinearIsometryEquiv.apply_symm_apply]
  exact (himage.congr (.of_forall fun i x hx => he (v i) x hx)).congr_right
    fun x hx => he v₀ x hx

section Pullback

variable {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {l : Filter ι} [l.NeBot]
  {U : Set E} {V : Set F}

/-- A bilinear pullback identity passes to the limit when the coefficients, maps, and first
derivatives converge, and the limiting target coefficients are continuous. -/
theorem pullback_bilin_eq_of_tendsto
    {A : ι → E → E →L[𝕜] E →L[𝕜] G} {A₀ : E → E →L[𝕜] E →L[𝕜] G}
    {B : ι → F → F →L[𝕜] F →L[𝕜] G} {B₀ : F → F →L[𝕜] F →L[𝕜] G}
    {f : ι → E → F} {f₀ : E → F}
    (hA : ∀ x ∈ U, ∀ v w, Tendsto (fun i ↦ A i x v w) l (𝓝 (A₀ x v w)))
    (hB : TendstoLocallyUniformlyOn B B₀ l V) (hBc : ContinuousOn B₀ V)
    (hfV : MapsTo f₀ U V) (hf : ∀ x ∈ U, Tendsto (fun i ↦ f i x) l (𝓝[V] f₀ x))
    (hD : ∀ x ∈ U, ∀ v, Tendsto (fun i ↦ fderiv 𝕜 (f i) x v) l (𝓝 (fderiv 𝕜 f₀ x v)))
    (hmetric : ∀ x ∈ U, ∀ᶠ i in l, ∀ v w,
      B i (f i x) (fderiv 𝕜 (f i) x v) (fderiv 𝕜 (f i) x w) = A i x v w) :
    ∀ x ∈ U, ∀ v w, B₀ (f₀ x) (fderiv 𝕜 f₀ x v) (fderiv 𝕜 f₀ x w) = A₀ x v w := by
  intro x hx v w
  have hcoeff := hB.tendsto_comp (hBc _ (hfV hx)) (hfV hx) (hf x hx)
  have hfirst := isBoundedBilinearMap_apply.continuous.tendsto
    (B₀ (f₀ x), fderiv 𝕜 f₀ x v) |>.comp (hcoeff.prodMk_nhds (hD x hx v))
  have hvalue := isBoundedBilinearMap_apply.continuous.tendsto
    (B₀ (f₀ x) (fderiv 𝕜 f₀ x v), fderiv 𝕜 f₀ x w) |>.comp
      (hfirst.prodMk_nhds (hD x hx w))
  exact tendsto_nhds_unique hvalue
    ((hA x hx v w).congr' ((hmetric x hx).mono fun _ hi ↦ (hi v w).symm))

/-- Uniform convergence on compact sets of the coefficients, maps, and first derivatives
preserves the pullback identity when the limiting target coefficients are continuous. -/
theorem _root_.IsOpen.pullback_bilin_eq_of_tendstoUniformlyOn_iteratedFDeriv
    [LocallyCompactSpace F] (hV : IsOpen V)
    {A : ι → E → E →L[𝕜] E →L[𝕜] G} {A₀ : E → E →L[𝕜] E →L[𝕜] G}
    {B : ι → F → F →L[𝕜] F →L[𝕜] G} {B₀ : F → F →L[𝕜] F →L[𝕜] G}
    {f : ι → E → F} {f₀ : E → F}
    (hA : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv 𝕜 0 (A i)) (iteratedFDeriv 𝕜 0 A₀) l K)
    (hB : ∀ K, IsCompact K → K ⊆ V → TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv 𝕜 0 (B i)) (iteratedFDeriv 𝕜 0 B₀) l K)
    (hf : ∀ m : ℕ, m ≤ 1 → ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv 𝕜 m (f i)) (iteratedFDeriv 𝕜 m f₀) l K)
    (hBc : ContinuousOn B₀ V) (hfV : MapsTo f₀ U V)
    (hmetric : ∀ x ∈ U, ∀ᶠ i in l, ∀ v w,
      B i (f i x) (fderiv 𝕜 (f i) x v) (fderiv 𝕜 (f i) x w) = A i x v w) :
    ∀ x ∈ U, ∀ v w, B₀ (f₀ x) (fderiv 𝕜 f₀ x v) (fderiv 𝕜 f₀ x w) = A₀ x v w := by
  have hBlim : TendstoLocallyUniformlyOn B B₀ l V :=
    hV.tendstoLocallyUniformlyOn_of_forall_isCompact_iteratedFDeriv_zero hB
  refine pullback_bilin_eq_of_tendsto ?_ hBlim hBc hfV ?_ ?_ hmetric
  · intro x hx v w
    have h := (hA {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
      (mem_singleton x)
    exact (h.of_iteratedFDeriv_zero.eval_const v).eval_const w
  · intro x hx
    rw [hV.nhdsWithin_eq (hfV hx)]
    exact ((hf 0 zero_le_one {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
      (mem_singleton x)).of_iteratedFDeriv_zero
  · intro x hx v
    have h := (hf 1 le_rfl {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
      (mem_singleton x)
    simpa only [iteratedFDeriv_one_apply] using h.eval_const (fun _ : Fin 1 ↦ v)

end Pullback

end TauCeti
