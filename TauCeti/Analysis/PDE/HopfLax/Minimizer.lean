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

Fix a time `t > 0`, a Lipschitz datum `g` and a continuous superlinear Lagrangian `L`
on a finite-dimensional real inner product space. For `u x = inf_y (g y + t L ((x - y) / t))`,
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
  differentiability by uniqueness when `H` is differentiable and strictly convex.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §§3.3.2 and 3.4.2.
-/

public section

open Filter Set
open scoped NNReal Topology InnerProductSpace

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g L : E → ℝ} {K : ℝ≥0} {t : ℝ} {x y : E}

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

/-- A lower semicontinuous superlinear cost confines all minimizing starting points to a fixed
distance from their endpoints, uniformly in space. -/
private theorem exists_dist_le_of_isMinOn_hopfLax [ProperSpace E] (hg : LipschitzWith K g)
    (hLc : LowerSemicontinuous L)
    (hLs : Tendsto (fun w ↦ L w / ‖w‖) (cocompact E) atTop) (ht : 0 < t) :
    ∃ R, ∀ x y, IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x - a))) univ y → dist y x ≤ R := by
  obtain ⟨M, hM⟩ := hLc.exists_forall_mul_norm_sub_le_of_superlinear hLs ((K : ℝ) + 1)
  -- Charge one unit less per unit distance and use the lower bound for the cheaper cost.
  have hcost : ∀ w, K * ‖w‖ - M ≤ L w - ‖w‖ := fun w ↦ by linarith [hM w]
  refine ⟨t * (M + L 0), fun x y hy ↦ ?_⟩
  have hlo := (hg.sub_mul_le_hopfLax hcost ht x).trans
    (hopfLax_le (hg.bddBelow_range_hopfLax_penalty hcost ht x) y)
  have hhi := isMinOn_univ_iff.1 hy x
  rw [sub_self, smul_zero] at hhi
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 ht).le, mul_sub,
    mul_inv_cancel_left₀ ht.ne'] at hlo
  rw [dist_comm, dist_eq_norm]
  linarith

/-- Any local selection of Hopf–Lax minimizers is continuous at each endpoint where the
minimizer is unique. Uniqueness at nearby points is unnecessary. -/
theorem _root_.LipschitzWith.continuousAt_of_isMinOn_hopfLax [ProperSpace E]
    (hg : LipschitzWith K g) (hLc : Continuous L)
    (hLs : Tendsto (fun w ↦ L w / ‖w‖) (cocompact E) atTop) (ht : 0 < t) {Y : E → E}
    (hY : ∀ᶠ z in 𝓝 x, IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (z - a))) univ (Y z))
    (hu : ∃! a, IsMinOn (fun b ↦ g b + t * L (t⁻¹ • (x - b))) univ a) :
    ContinuousAt Y x := by
  obtain ⟨R, hR⟩ := exists_dist_le_of_isMinOn_hopfLax hg hLc.lowerSemicontinuous hLs ht
  refine (isCompact_closedBall x (R + 1)).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one, hY] with z hz hmin
    exact Metric.mem_closedBall.2 ((dist_triangle _ z _).trans
      (add_le_add (hR z _ hmin) (Metric.mem_closedBall.1 hz)))
  intro a _ ha
  obtain ⟨z, hYz, hz⟩ := ha.exists_seq_tendsto
  have hc : Continuous fun w : E × E ↦ g w.2 + t * L (t⁻¹ • (w.1 - w.2)) := by
    have := hg.continuous
    fun_prop
  refine hu.unique (isMinOn_univ_iff.2 fun b ↦ ?_) hY.self_of_nhds
  exact le_of_tendsto_of_tendsto
    ((hc.tendsto (x, a)).comp (hz.prodMk_nhds hYz))
    ((hc.tendsto (x, b)).comp (hz.prodMk_nhds tendsto_const_nhds))
    ((hz.eventually hY).mono fun _ hmin ↦ isMinOn_univ_iff.1 hmin b)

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

/-- A unique minimizing point gives strict spatial differentiability of the Hopf–Lax
value whenever the Lagrangian is strictly differentiable at the minimizing velocity. -/
theorem _root_.LipschitzWith.hasStrictFDerivAt_hopfLax_of_unique [ProperSpace E]
    (hg : LipschitzWith K g) (hLc : Continuous L)
    (hLs : Tendsto (fun w ↦ L w / ‖w‖) (cocompact E) atTop) (ht : 0 < t)
    (hy : IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x - a))) univ y)
    (hu : ∀ z, IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x - a))) univ z → z = y)
    {p : E →L[ℝ] ℝ} (hd : HasStrictFDerivAt L p (t⁻¹ • (x - y))) :
    HasStrictFDerivAt (hopfLax L g t) p x := by
  choose Y hY using fun z ↦ (hg.exists_isMinOn_hopfLax hLc hLs ht z).imp fun _ h ↦ h.1
  have hc := hg.continuousAt_of_isMinOn_hopfLax hLc hLs ht (Eventually.of_forall hY)
    ⟨y, hy, hu⟩
  exact hasStrictFDerivAt_hopfLax_of_continuousAt ht (Eventually.of_forall hY) hc
    (by rwa [hu _ (hY x)])

end Normed

section Hamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H g : E → ℝ} {K : ℝ≥0} {t : ℝ} {x y : E}

/-- For a convex superlinear Hamiltonian, the velocity of every minimizing segment belongs
to the convex subdifferential of `H` at each spatial Fréchet subgradient of the value. -/
theorem _root_.LipschitzWith.mem_subdifferential_of_isMinOn_hopfLax (hg : LipschitzWith K g)
    (hH : ConvexOn ℝ univ H) (hHs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop)
    (ht : 0 < t)
    (hy : IsMinOn (fun a ↦ g a + t * legendreTransformToReal H (t⁻¹ • (x - a))) univ y)
    {p : E}
    (hp : innerSL ℝ p ∈ frechetSubdifferential (hopfLax (legendreTransformToReal H) g t) x) :
    t⁻¹ • (x - y) ∈ subdifferential (innerₗ E) (fun z ↦ (H z : EReal)) p := by
  have hc : Continuous H := continuousOn_univ.1 (hH.continuousOn isOpen_univ)
  have hfin := hc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hHs
  have hb := hy.bddBelow
  rw [image_univ] at hb
  rw [← add_legendreTransformToReal_eq_inner_iff_mem_subdifferential (hfin _),
    hH.add_legendreTransformToReal_eq_inner_iff_mem_subdifferential_legendreTransformToReal
      hc.lowerSemicontinuous hfin,
    ← (convexOn_legendreTransformToReal hfin).innerSL_mem_frechetSubdifferential_iff]
  exact frechetSubdifferential_hopfLax_subset ht
    (Eventually.of_forall (hg.bddBelow_range_hopfLax_penalty_of_bddBelow hb)) hy hp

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
  have hp : innerSL ℝ (gradient u x) ∈ frechetSubdifferential u x := by
    rw [hd.frechetSubdifferential_eq, mem_singleton_iff]
    ext v
    rw [innerSL_apply_apply, inner_gradient_left]
  have heq (z : E)
      (hz : IsMinOn (fun a ↦ g a + t * legendreTransformToReal H (t⁻¹ • (x - a))) univ z) :
      z = x - t • gradient H (gradient u x) := by
    have hsub := hg.mem_subdifferential_of_isMinOn_hopfLax hH hHs ht hz hp
    have hgrad : gradient H (gradient u x) = t⁻¹ • (x - z) := by
      simpa only [EReal.toReal_coe] using gradient_toReal_eq_of_mem_subdifferential hsub
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hdH)
    rw [hgrad, smul_inv_smul₀ ht.ne', sub_sub_cancel]
  refine ⟨heq y, fun h ↦ ?_⟩
  have hc : Continuous H := continuousOn_univ.1 (hH.continuousOn isOpen_univ)
  have hfin := hc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hHs
  obtain ⟨z, hz, -⟩ := hg.exists_isMinOn_hopfLax (continuous_legendreTransformToReal hfin)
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
  rw [hasGradientAt_iff_hasFDerivAt, toDual_gradient]
  exact (hg.hasStrictFDerivAt_hopfLax_of_unique hL.continuous hLs ht hy hu
    (hL.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero)).hasFDerivAt

/-- For a differentiable strictly convex superlinear Hamiltonian, the Hopf–Lax value
is spatially differentiable exactly at the endpoints with a unique minimizer. -/
theorem _root_.LipschitzWith.differentiableAt_hopfLax_legendreTransformToReal_iff
    (hg : LipschitzWith K g) (hH : StrictConvexOn ℝ univ H)
    (hHs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) (hdH : Differentiable ℝ H)
    (ht : 0 < t) :
    DifferentiableAt ℝ (hopfLax (legendreTransformToReal H) g t) x ↔
      ∃! y, IsMinOn (fun a ↦ g a + t * legendreTransformToReal H (t⁻¹ • (x - a))) univ y := by
  constructor
  · intro hd
    simp [hg.isMinOn_hopfLax_legendreTransformToReal_iff hH.convexOn hHs ht hd (hdH _)]
  · rintro ⟨y, hy, hu⟩
    exact (hg.hasGradientAt_hopfLax_legendreTransformToReal_of_unique
      hH hHs ht hy hu).differentiableAt

end Hamiltonian

end TauCeti
