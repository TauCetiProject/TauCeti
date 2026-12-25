/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.FrechetSubdifferential
public import TauCeti.Analysis.PDE.HopfLax.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Legendre.Basic
import TauCeti.Analysis.Convex.Superlinear

/-!
# Spatial derivatives and minimizers of the Hopf–Lax formula

Fix a time `t > 0`, a `K`-Lipschitz datum `g` and a lower semicontinuous Lagrangian `L`
on a finite-dimensional real inner product space. Assume `L` grows at least linearly
with slope greater than `K`. For `u x = inf_y (g y + t L ((x - y) / t))`,
the spatial derivative encodes the starting point of a minimizing segment. For `L = H*`
and a convex superlinear Hamiltonian `H` differentiable at `∇u x`, this point must be
`x - t • ∇H (∇u x)` whenever `u` is differentiable at `x`.

Conversely, if the minimizing point `y` is unique and `L` is continuously differentiable,
then `∇u x = ∇L ((x - y) / t)`. This recovers the spatial derivative needed for the
Lax–Oleinik formula without any time differentiability assumption. In fact the strict
derivative of `L` at the minimizing velocity suffices. The key is that every choice of
minimizers is continuous at a point of uniqueness. The compactness argument follows
`TauCeti.continuous_of_isMinOn_sub_inner` for tilted minima.

## Main results

* `LipschitzWith.isMinOn_hopfLax_legendreTransformToReal_iff` identifies the minimizer.
* `LipschitzWith.hasGradientAt_hopfLax_legendreTransformToReal_of_unique` gives the gradient.
* `LipschitzWith.differentiableAt_hopfLax_legendreTransformToReal_iff` characterizes spatial
  differentiability by uniqueness when `H` is strictly convex and differentiable at `∇u x`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §§3.3.2 and 3.4.2.
-/

public section

open Filter Set
open scoped NNReal Topology InnerProductSpace

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g L : E → ℝ} {t : ℝ} {x y : E}

/-- Every spatial Fréchet subgradient of the Hopf–Lax value is a Fréchet subgradient of
the Lagrangian at every minimizing velocity. No convexity or smoothness is required. -/
theorem frechetSubdifferential_hopfLax_subset (ht : 0 < t)
    (hb : ∀ᶠ z in 𝓝 x, BddBelow (range fun a ↦ g a + t * L (t⁻¹ • (z - a))))
    (hy : IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x - a))) univ y) :
    frechetSubdifferential (hopfLax L g t) x ⊆ frechetSubdifferential L (t⁻¹ • (x - y)) := by
  intro p hp
  set q := t⁻¹ • (x - y)
  have hxy : y + t • q = x := by simp [q, smul_inv_smul₀ ht.ne']
  have hlim : Tendsto (fun w ↦ y + t • w) (𝓝 q) (𝓝 x) :=
    hxy ▸ (continuous_const.add (continuous_const.smul continuous_id)).tendsto q
  have hlo := le_hopfLax (isMinOn_univ_iff.1 hy)
  refine mem_frechetSubdifferential_iff.2 fun ε hε ↦ ?_
  filter_upwards [hlim.eventually (mem_frechetSubdifferential_iff.1 hp ε hε),
    hlim.eventually hb] with w hw hwB
  have hhi := hopfLax_le hwB y
  rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne'] at hhi
  have hsub : y + t • w - x = t • (w - q) := by
    rw [← hxy, add_sub_add_left_eq_sub, smul_sub]
  rw [hsub, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le] at hw
  apply le_of_mul_le_mul_left _ ht
  linarith

end Normed

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {g L : E → ℝ} {K : ℝ≥0} {t : ℝ} {x y : E}

/-- If the lower semicontinuous Lagrangian grows at least linearly with slope greater
than the Lipschitz constant of the datum, any local selection of Hopf–Lax minimizers is continuous
at each endpoint where the minimizer is unique. -/
theorem _root_.LipschitzWith.continuousAt_of_isMinOn_hopfLax [ProperSpace E]
    (hg : LipschitzWith K g) (hLc : LowerSemicontinuous L) {K' M : ℝ}
    (hK : (K : ℝ) < K') (hL : ∀ w, K' * ‖w‖ - M ≤ L w) (ht : 0 < t) {Y : E → E}
    (hY : ∀ᶠ z in 𝓝 x, IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (z - a))) univ (Y z))
    (hu : ∃! a, IsMinOn (fun b ↦ g b + t * L (t⁻¹ • (x - b))) univ a) :
    ContinuousAt Y x := by
  let R := (M + L 0) / (K' - K)
  refine (isCompact_closedBall x (t * R + 1)).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one, hY] with z hz hmin
    exact Metric.mem_closedBall.2 ((dist_triangle _ z _).trans
      (add_le_add (hg.dist_le_of_isMinOn_hopfLax hK hL ht hmin) (Metric.mem_closedBall.1 hz)))
  intro a _ ha
  obtain ⟨z, hYz, hz⟩ := ha.exists_seq_tendsto
  -- The value is continuous by translation of competitors, so the limiting velocity
  -- and cost still lie in the closed epigraph of the Lagrangian.
  have hLK (w : E) : K * ‖w‖ - M ≤ L w :=
    (sub_le_sub (mul_le_mul_of_nonneg_right hK.le (norm_nonneg w)) le_rfl).trans (hL w)
  have huval := (hg.lipschitzWith_hopfLax hLK ht).continuous.continuousAt.tendsto.comp hz
  have hvel := (hz.sub hYz).const_smul t⁻¹
  have hcost := (huval.sub (hg.continuous.continuousAt.tendsto.comp hYz)).div_const t
  refine hu.unique (isMinOn_univ_iff.2 ?_) hY.self_of_nhds
  rw [← le_hopfLax_iff (hg.bddBelow_range_hopfLax_penalty hLK ht x),
    ← le_sub_iff_add_le', ← le_div_iff₀' ht]
  refine hLc.isClosed_epigraph.mem_of_tendsto (hvel.prodMk_nhds hcost) ?_
  filter_upwards [hz.eventually hY] with n hmin
  exact (le_div_iff₀' ht).2 (le_sub_iff_add_le'.2 (le_hopfLax (isMinOn_univ_iff.1 hmin)))

/-- If a local selection of minimizers is continuous at `x`, the spatial Hopf–Lax value inherits
the strict derivative of the Lagrangian at the selected velocity. -/
theorem hasStrictFDerivAt_hopfLax_of_continuousAt {Y : E → E} {p : E →L[ℝ] ℝ}
    (ht : 0 < t)
    (hY : ∀ᶠ z in 𝓝 x, IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (z - a))) univ (Y z))
    (hc : ContinuousAt Y x) (hd : HasStrictFDerivAt L p (t⁻¹ • (x - Y x))) :
    HasStrictFDerivAt (hopfLax L g t) p x := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  -- Use the minimizer at the second endpoint as a competitor at the first.
  have hle : ∀ᶠ z : E × E in 𝓝 (x, x),
      hopfLax L g t z.1 - hopfLax L g t z.2 - p (z.1 - z.2) ≤ ε * ‖z.1 - z.2‖ := by
    have hfst : Tendsto (@Prod.fst E E) (𝓝 (x, x)) (𝓝 x) := continuous_fst.tendsto _
    have hsnd : Tendsto (@Prod.snd E E) (𝓝 (x, x)) (𝓝 x) := continuous_snd.tendsto _
    have hY₂ := hc.tendsto.comp hsnd
    have hi : Tendsto (fun _ : E × E ↦ t⁻¹) (𝓝 (x, x)) (𝓝 t⁻¹) := tendsto_const_nhds
    have hpair := (hi.smul (hfst.sub hY₂)).prodMk_nhds (hi.smul (hsnd.sub hY₂))
    filter_upwards [hpair.eventually (hd.isLittleO.def hε), hfst.eventually hY,
      hsnd.eventually hY] with z hz hz₁ hz₂
    dsimp only [Function.comp_apply] at hz
    rw [← smul_sub, sub_sub_sub_cancel_right, map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg (inv_pos.2 ht).le, Real.norm_eq_abs] at hz
    have hb := hz₁.bddBelow
    rw [image_univ] at hb
    have hlo := le_hopfLax (isMinOn_univ_iff.1 hz₂)
    have hhi := hopfLax_le hb (Y z.2)
    have herr := mul_le_mul_of_nonneg_left (le_of_abs_le hz) ht.le
    rw [mul_sub, mul_inv_cancel_left₀ ht.ne', mul_left_comm t ε,
      mul_inv_cancel_left₀ ht.ne'] at herr
    linarith
  rw [nhds_prod_eq] at hle ⊢
  filter_upwards [hle, eventually_swap_iff.1 hle] with z hz hz'
  dsimp only [Prod.fst_swap, Prod.snd_swap] at hz'
  rw [norm_sub_rev, map_sub] at hz'
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, hz⟩
  rw [map_sub]
  linarith

/-- Suppose the lower semicontinuous Lagrangian grows at least linearly with slope greater
than the Lipschitz constant of the datum. At a point with a unique minimizer, the Hopf–Lax value
inherits the strict derivative of the Lagrangian at the minimizing velocity. -/
theorem _root_.LipschitzWith.hasStrictFDerivAt_hopfLax_of_unique [ProperSpace E]
    (hg : LipschitzWith K g) (hLc : LowerSemicontinuous L) {K' M : ℝ}
    (hK : (K : ℝ) < K') (hL : ∀ w, K' * ‖w‖ - M ≤ L w) (ht : 0 < t)
    (hy : IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x - a))) univ y)
    (hu : ∀ z, IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x - a))) univ z → z = y)
    {p : E →L[ℝ] ℝ} (hd : HasStrictFDerivAt L p (t⁻¹ • (x - y))) :
    HasStrictFDerivAt (hopfLax L g t) p x := by
  choose Y hY using fun z ↦
    (hg.exists_isMinOn_hopfLax_of_mul_norm_sub_le hLc hK hL ht z).imp fun _ h ↦ h.1
  have hc := hg.continuousAt_of_isMinOn_hopfLax hLc hK hL ht
    (Eventually.of_forall hY) ⟨y, hy, hu⟩
  exact hasStrictFDerivAt_hopfLax_of_continuousAt ht (Eventually.of_forall hY) hc
    (by rwa [hu _ (hY x)])

end Seminormed

section Hamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H g : E → ℝ} {K : ℝ≥0} {t : ℝ} {x y : E}

/-- For a lower semicontinuous convex Hamiltonian with everywhere finite conjugate,
the velocity of every minimizing segment belongs to the convex subdifferential of `H`
at each spatial Fréchet subgradient of the value. -/
theorem _root_.LipschitzWith.mem_subdifferential_of_isMinOn_hopfLax [CompleteSpace E]
    (hg : LipschitzWith K g) (hH : ConvexOn ℝ univ H) (hlsc : LowerSemicontinuous H)
    (hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤)
    (ht : 0 < t)
    (hy : IsMinOn (fun a ↦ g a + t * legendreTransformToReal H (t⁻¹ • (x - a))) univ y)
    {p : E}
    (hp : innerSL ℝ p ∈ frechetSubdifferential (hopfLax (legendreTransformToReal H) g t) x) :
    t⁻¹ • (x - y) ∈ subdifferential (innerₗ E) (fun z ↦ (H z : EReal)) p := by
  have hb := hy.bddBelow
  rw [image_univ] at hb
  rw [← add_legendreTransformToReal_eq_inner_iff_mem_subdifferential (hfin _),
    hH.add_legendreTransformToReal_eq_inner_iff_mem_subdifferential_legendreTransformToReal
      hlsc hfin,
    ← (convexOn_legendreTransformToReal hfin).innerSL_mem_frechetSubdifferential_iff]
  exact frechetSubdifferential_hopfLax_subset ht
    (Eventually.of_forall (hg.bddBelow_range_hopfLax_penalty_of_bddBelow hb)) hy hp

variable [FiniteDimensional ℝ E]

/-- **The spatial gradient determines the unique Hopf–Lax minimizer.** The Hamiltonian
need only be differentiable at the spatial gradient, and the Hopf–Lax value need only
be differentiable in space. -/
theorem _root_.LipschitzWith.isMinOn_hopfLax_legendreTransformToReal_iff
    (hg : LipschitzWith K g) (hH : ConvexOn ℝ univ H)
    (hHs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) (ht : 0 < t)
    (hd : DifferentiableAt ℝ (hopfLax (legendreTransformToReal H) g t) x)
    (hdH : DifferentiableAt ℝ H (gradient (hopfLax (legendreTransformToReal H) g t) x)) :
    IsMinOn (fun a ↦ g a + t * legendreTransformToReal H (t⁻¹ • (x - a))) univ y ↔
      y = x - t • gradient H (gradient (hopfLax (legendreTransformToReal H) g t) x) := by
  set u := hopfLax (legendreTransformToReal H) g t
  have hc : Continuous H := continuousOn_univ.1 (hH.continuousOn isOpen_univ)
  have hfin := hc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hHs
  have hp : innerSL ℝ (gradient u x) ∈ frechetSubdifferential u x :=
    hd.hasGradientAt.hasFDerivAt.mem_frechetSubdifferential
  have heq (z : E)
      (hz : IsMinOn (fun a ↦ g a + t * legendreTransformToReal H (t⁻¹ • (x - a))) univ z) :
      z = x - t • gradient H (gradient u x) := by
    have hsub := hg.mem_subdifferential_of_isMinOn_hopfLax hH hc.lowerSemicontinuous hfin ht hz hp
    have hgrad : gradient H (gradient u x) = t⁻¹ • (x - z) := by
      simpa only [EReal.toReal_coe] using gradient_toReal_eq_of_mem_subdifferential hsub
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hdH)
    rw [hgrad, smul_inv_smul₀ ht.ne', sub_sub_cancel]
  refine ⟨heq y, fun h ↦ ?_⟩
  obtain ⟨z, hz, -⟩ := hg.exists_isMinOn_hopfLax
    (continuous_legendreTransformToReal hfin).lowerSemicontinuous
    (hc.upperSemicontinuous.tendsto_legendreTransformToReal_div_norm_cocompact_atTop hfin) ht x
  rwa [h.trans (heq z hz).symm]

/-- **The unique Hopf–Lax minimizer determines the spatial gradient.** For a strictly
convex superlinear Hamiltonian the gradient is the gradient of the Lagrangian at the
minimizing velocity. Differentiability of the Hamiltonian is unnecessary. -/
theorem _root_.LipschitzWith.hasGradientAt_hopfLax_legendreTransformToReal_of_unique
    (hg : LipschitzWith K g) (hH : StrictConvexOn ℝ univ H)
    (hHs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) (ht : 0 < t)
    (hy : IsMinOn (fun a ↦ g a + t * legendreTransformToReal H (t⁻¹ • (x - a))) univ y)
    (hu : ∀ z, IsMinOn (fun a ↦ g a + t * legendreTransformToReal H (t⁻¹ • (x - a))) univ z →
      z = y) :
    HasGradientAt (hopfLax (legendreTransformToReal H) g t)
      (gradient (legendreTransformToReal H) (t⁻¹ • (x - y))) x := by
  have hc : Continuous H := continuousOn_univ.1 (hH.convexOn.continuousOn isOpen_univ)
  have hfin := hc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hHs
  have hLs := hc.upperSemicontinuous.tendsto_legendreTransformToReal_div_norm_cocompact_atTop hfin
  have hL := hH.contDiff_legendreTransformToReal_of_superlinear hHs
  have hLc := hL.continuous.lowerSemicontinuous
  obtain ⟨M, hM⟩ := hLc.exists_forall_mul_norm_sub_le_of_superlinear hLs ((K : ℝ) + 1)
  rw [hasGradientAt_iff_hasFDerivAt, toDual_gradient]
  exact (hg.hasStrictFDerivAt_hopfLax_of_unique hLc (lt_add_one _) hM ht hy hu
    (hL.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero)).hasFDerivAt

/-- If the strictly convex superlinear Hamiltonian is differentiable at the spatial gradient
of the Hopf–Lax value at `x`, spatial differentiability at `x` is equivalent to uniqueness
of the minimizer. -/
theorem _root_.LipschitzWith.differentiableAt_hopfLax_legendreTransformToReal_iff
    (hg : LipschitzWith K g) (hH : StrictConvexOn ℝ univ H)
    (hHs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) (ht : 0 < t)
    (hdH : DifferentiableAt ℝ H (gradient (hopfLax (legendreTransformToReal H) g t) x)) :
    DifferentiableAt ℝ (hopfLax (legendreTransformToReal H) g t) x ↔
      ∃! y, IsMinOn (fun a ↦ g a + t * legendreTransformToReal H (t⁻¹ • (x - a))) univ y := by
  constructor
  · intro hd
    simp [hg.isMinOn_hopfLax_legendreTransformToReal_iff hH.convexOn hHs ht hd hdH]
  · rintro ⟨y, hy, hu⟩
    exact (hg.hasGradientAt_hopfLax_legendreTransformToReal_of_unique
      hH hHs ht hy hu).differentiableAt

end Hamiltonian

end TauCeti
