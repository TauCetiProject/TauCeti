/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Normed.Group.Prod

/-!
# Extending finite-dimensional smooth germs

A function smooth on an open set has a globally smooth, compactly supported representative
which agrees with it near a prescribed compact subset, has topological support in that open set,
and vanishes wherever the original function does. This allows local smooth fields to be used in
global integral identities, and lets cut-off vector fields keep the rest points of the original.
The same holds near a closed rather than compact subset, except that the representative need not
be compactly supported (`ContDiffOn.exists_contDiff_eventuallyEq_on_isClosed`).

A function which is smooth, of finite or infinite order, on a neighbourhood of a point of a
finite-dimensional real normed space agrees near that point with a globally smooth function of
the same order, and a function of finite order `n` which is `C^n` at every point of a compact set
agrees near that set with a globally `C^n` function (`IsCompact.exists_contDiff_eventuallyEq`).
The compact-set extension agrees with the original function on a single positive thickening
(`IsCompact.exists_contDiff_hasCompactSupport_eqOn_thickening`).
A smooth bump function performs the extension while preserving the original
function near the base point. Since the bump is compactly supported, so is the representative,
and a representative of order at least one is moreover globally Lipschitz. If the derivative at the
base point has norm less than `ε`, a representative can be chosen `ε`-Lipschitz
(`ContDiffOn.exists_lipschitzWith_contDiff_eventuallyEq_of_nnNorm_fderiv_lt`).

Dually, a function smooth outside a compact set agrees near every point outside a larger compact
set with a globally smooth function, obtained by cutting it off near the origin
(`TauCeti.exists_contDiff_eventually_eventuallyEq`). This lets estimates at infinity be proved for
globally smooth functions only. The same holds for a family of functions on a product `P × E`
which is smooth where `‖p‖ < r₁` and `‖z‖ > R₀`: it agrees near every point of a smaller such
region with a globally smooth family (`TauCeti.exists_contDiff_forall_eventuallyEq_prod`).

A function which is `C^n` at every point of a sphere can be filled in across the open ball it
bounds: it agrees near every point outside the ball with a function which is `C^n` at every point
of the closed ball (`TauCeti.exists_contDiffAt_closedBall_eventuallyEq`).

A family `f p` of functions which is `C^n`, `n ≠ 0`, in `(p, x)` near `{p₀} × closedBall x₀ R`
agrees near `{p₀} × closedBall x₀ R'`, for `R' < R`, with a compactly supported, globally `C^n` and
Lipschitz function with bounded derivatives (`TauCeti.exists_lipschitzWith_contDiff_eq_prod`).

These general calculus lemmas are used by the parameter-dependent ODE construction for the
Lie-group exponential, and by the construction of a local flow out of the global solution of a
globally Lipschitz field. Filling in a hole reduces Stokes' formula on a disc with
holes to Stokes' formula on a closed disc.
-/

public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function smooth on an open set has a globally smooth representative, with topological
support in that set, agreeing with it near every point of any prescribed closed subset of that set.
The representative vanishes wherever the function does. -/
theorem ContDiffOn.exists_contDiff_eventuallyEq_on_isClosed [FiniteDimensional ℝ E]
    {n : ℕ∞} {f : E → F} {K U : Set E} (hf : ContDiffOn ℝ n f U)
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g : E → F, ContDiff ℝ n g ∧ tsupport g ⊆ U ∧
      Function.support g ⊆ Function.support f ∧ ∀ x ∈ K, g =ᶠ[nhds x] f := by
  -- A cutoff `ψ`, equal to `1` on `cl O₁ ⊇ K` and to `0` off `O₂`, with `cl O₂ ⊆ U`.
  obtain ⟨O₁, hO₁, hKO₁, hO₁U⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨O₂, hO₂, hO₁O₂, hO₂U⟩ := normal_exists_closure_subset isClosed_closure hU hO₁U
  obtain ⟨ψ, hψ, -, hψ0, hψ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := n)
    hO₂.isClosed_compl isClosed_closure (Set.disjoint_compl_left_iff_subset.2 hO₁O₂)
  have hψsupp : tsupport ψ ⊆ U := (closure_mono fun x hx ↦ by
    by_contra h
    exact hx ((hψ0 x).1 h)).trans hO₂U
  refine ⟨fun x ↦ ψ x • f x, hf.contDiff_smul_of_tsupport_subset hU hψ.contDiffOn hψsupp,
    (tsupport_smul_subset_left ψ f).trans hψsupp,
    Function.support_smul_subset_right ψ f, fun x hx ↦ ?_⟩
  filter_upwards [hO₁.mem_nhds (hKO₁ hx)] with y hy
  simp only [(hψ1 y).1 (subset_closure hy), one_smul]

/-- A function smooth on an open set has a globally smooth, compactly supported representative
agreeing with it near every point of any prescribed compact subset of that set. The representative
vanishes wherever the function does. -/
theorem ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact [FiniteDimensional ℝ E]
    {n : ℕ∞} {f : E → F} {K U : Set E} (hf : ContDiffOn ℝ n f U)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g : E → F, ContDiff ℝ n g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      Function.support g ⊆ Function.support f ∧ ∀ x ∈ K, g =ᶠ[nhds x] f := by
  -- Cut off inside the bounded open set `U ∩ thickening 1 K`; closed and bounded is compact.
  obtain ⟨g, hg, hgU, hgf, hgK⟩ :=
    (hf.mono Set.inter_subset_left).exists_contDiff_eventuallyEq_on_isClosed hK.isClosed
      (hU.inter Metric.isOpen_thickening)
      (Set.subset_inter hKU (Metric.self_subset_thickening one_pos K))
  have : ProperSpace E := FiniteDimensional.proper_real E
  exact ⟨g, hg, Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport g)
    (hK.isBounded.thickening.subset fun _ hx ↦ (hgU hx).2), fun _ hx ↦ (hgU hx).1, hgf, hgK⟩

/-- A function which is smooth on a neighbourhood of a point of a finite-dimensional real normed
space agrees near that point with a compactly supported globally smooth function of the same
order. -/
theorem ContDiffOn.exists_contDiff_eventuallyEq_of_finiteDimensional
    [FiniteDimensional ℝ E] {n : ℕ∞} {f : E → F} {x : E} {s : Set E}
    (hfs : ContDiffOn ℝ n f s) (hs : s ∈ nhds x) :
    ∃ g : E → F, ContDiff ℝ n g ∧ HasCompactSupport g ∧ g =ᶠ[nhds x] f := by
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.mp hs
  obtain ⟨g, hg, hgc, -, -, hgf⟩ :=
    (hfs.mono hUs).exists_contDiff_eventuallyEq_on_isCompact isCompact_singleton hU
      (Set.singleton_subset_iff.mpr hxU)
  exact ⟨g, hg, hgc, hgf x (Set.mem_singleton x)⟩

/-- A finite-order smooth germ on a finite-dimensional real normed space has a compactly supported
globally smooth representative of the same order. -/
theorem ContDiffAt.exists_contDiff_eventuallyEq_of_finiteDimensional
    [FiniteDimensional ℝ E] (n : ℕ) {f : E → F} {x : E}
    (hf : ContDiffAt ℝ n f x) :
    ∃ g : E → F, ContDiff ℝ n g ∧ HasCompactSupport g ∧ g =ᶠ[nhds x] f :=
  let ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  hfs.exists_contDiff_eventuallyEq_of_finiteDimensional hs

/-- A function which is `C^n`, for a finite order `n`, at every point of a compact subset of a
finite-dimensional real normed space agrees near that compact set with a compactly supported
globally `C^n` function. -/
theorem IsCompact.exists_contDiff_eventuallyEq [FiniteDimensional ℝ E] (n : ℕ) {f : E → F}
    {K : Set E} (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) :
    ∃ g : E → F, ContDiff ℝ n g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[nhds x] f := by
  obtain ⟨U, hU, hKU, hfU⟩ := TauCeti.exists_isOpen_superset_contDiffOn (by simp) hf
  obtain ⟨g, hg, hgc, -, -, hgf⟩ := hfU.exists_contDiff_eventuallyEq_on_isCompact hK hU hKU
  exact ⟨g, hg, hgc, hgf⟩

/-- A function of class `C^n` at every point of a compact set has a compactly supported,
globally `C^n` representative agreeing with it on a positive thickening of the set. -/
theorem IsCompact.exists_contDiff_hasCompactSupport_eqOn_thickening [FiniteDimensional ℝ E]
    (n : ℕ) {f : E → F} {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) :
    ∃ (g : E → F) (δ : ℝ), 0 < δ ∧ ContDiff ℝ n g ∧ HasCompactSupport g ∧
      Set.EqOn g f (Metric.thickening δ K) := by
  obtain ⟨g, hg, hgc, hgf⟩ := hK.exists_contDiff_eventuallyEq n hf
  have hKsub : K ⊆ interior {x | g x = f x} :=
    fun x hx ↦ mem_interior_iff_mem_nhds.mpr (hgf x hx)
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open isOpen_interior hKsub
  exact ⟨g, δ, hδ, hg, hgc, fun _ hx ↦ interior_subset (hsub hx)⟩

/-- A function which is smooth of order at least one on a neighbourhood of a point of a
finite-dimensional real normed space agrees near that point with a globally smooth **and globally
Lipschitz** function of the same order: the compactly supported representative above has a bounded
derivative. -/
theorem ContDiffOn.exists_lipschitzWith_contDiff_eventuallyEq_of_finiteDimensional
    [FiniteDimensional ℝ E] {n : ℕ∞} {f : E → F} {x : E} {s : Set E}
    (hf : ContDiffOn ℝ (n + 1) f s) (hs : s ∈ nhds x) :
    ∃ (g : E → F) (K : NNReal), ContDiff ℝ (n + 1) g ∧ LipschitzWith K g ∧ g =ᶠ[nhds x] f := by
  obtain ⟨g, hg, hgsupp, hgf⟩ := hf.exists_contDiff_eventuallyEq_of_finiteDimensional hs
  obtain ⟨C, hC⟩ := hg.lipschitzWith_of_hasCompactSupport hgsupp (by simp)
  exact ⟨g, C, hg, hC, hgf⟩

section LipschitzConstant

open Filter Metric Topology
open scoped ContDiff NNReal

/-- A `C^n` map, `n ≥ 1`, vanishing with its derivative at the origin agrees near the origin with a
globally `C^n` map whose derivative has norm at most a given `ε > 0` everywhere. The map is cut off
where `‖z‖` is of order `r`: there the map is `o(r)` and the cutoff has derivative `O(1 / r)`. -/
private theorem exists_contDiff_nnNorm_fderiv_le_eventuallyEq
    [FiniteDimensional ℝ E] {n : ℕ∞} (hn : 1 ≤ n) {R : E → F}
    {s : Set E} (hR : ContDiffOn ℝ n R s) (hs : s ∈ 𝓝 0) (hR0 : R 0 = 0)
    (hR' : fderiv ℝ R 0 = 0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ n g ∧ (∀ z, ‖fderiv ℝ g z‖₊ ≤ ε) ∧ g =ᶠ[𝓝 0] R := by
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le hn').ne'
  let e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean (E := E)
  let e' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E := (toEuclidean (E := E)).symm
  have he (z : E) : ‖z‖ ≤ ‖e'‖ * ‖e z‖ := by simpa [e, e'] using e'.le_opNorm (e z)
  -- The derivative of `R` is at most `η` on a ball of radius `δ`.
  obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt (NNReal.coe_pos.2 hε) (1 + 4 * ‖e‖ * ‖e'‖)
  have hcont : ContinuousAt (fderiv ℝ R) 0 := (hR.contDiffAt hs).continuousAt_fderiv hn0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_mem_nhds_iff.2 hs).and
    (hcont.norm.eventually_lt_const (show ‖fderiv ℝ R 0‖ < η by simpa [hR'] using hη)))
  have hd (z : E) (hz : z ∈ ball 0 δ) : DifferentiableAt ℝ R z :=
    (hR.contDiffAt (hball z hz).1).differentiableAt hn0
  have hRz (z : E) (hz : z ∈ ball 0 δ) : ‖R z‖ ≤ η * ‖z‖ := by
    simpa [hR0] using (convex_ball (0 : E) δ).norm_image_sub_le_of_norm_fderiv_le hd
      (fun w hw ↦ (hball w hw).2.le) (mem_ball_self hδ) hz
  -- Cut `R` off by `χ`, equal to one where `‖e z‖ ≤ r` and supported where `‖e z‖ ≤ 2 r`.
  obtain ⟨r, hr, hrδ⟩ := exists_pos_mul_lt hδ (2 * ‖e'‖)
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0, -, -, hχ'⟩ :=
    TauCeti.exists_contDiff_cutoff_comp_continuousLinearMap e hr
  have hsupp : tsupport χ ⊆ {z | ‖e z‖ ≤ 2 * r} :=
    closure_minimal (fun z hz ↦ not_lt.1 fun h ↦ hz (hχ0 z h.le))
      (isClosed_le (by fun_prop) continuous_const)
  have hsuppδ {z : E} (hz : z ∈ tsupport χ) : z ∈ ball (0 : E) δ := by
    rw [mem_ball_zero_iff]
    calc ‖z‖ ≤ ‖e'‖ * ‖e z‖ := he z
      _ ≤ ‖e'‖ * (2 * r) := by gcongr; exact hsupp hz
      _ < δ := by linarith
  refine ⟨fun z ↦ χ z • R z, ?_, fun z ↦ ?_, ?_⟩
  · exact ContDiffOn.contDiff_smul_of_tsupport_subset (s := ball 0 δ)
      (fun z hz ↦ (hR.contDiffAt (hball z hz).1).contDiffWithinAt) isOpen_ball
      (hχ.of_le (by simp)).contDiffOn fun z hz ↦ hsuppδ hz
  · by_cases hz : z ∈ tsupport χ
    · rw [← NNReal.coe_le_coe, coe_nnNorm, fderiv_fun_smul (hχ.differentiable (by simp) z)
        (hd z (hsuppδ hz))]
      have hz2 : ‖z‖ ≤ ‖e'‖ * (2 * r) := (he z).trans (by gcongr; exact hsupp hz)
      calc _ ≤ ‖χ z • fderiv ℝ R z‖ + ‖(fderiv ℝ χ z).smulRight (R z)‖ := norm_add_le _ _
        _ ≤ 1 * η + 2 * ‖e‖ / r * (η * (‖e'‖ * (2 * r))) := by
            rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg (hχ01 z).1]
            gcongr
            exacts [(hχ01 z).2, (hball z (hsuppδ hz)).2.le, hχ' z,
              (hRz z (hsuppδ hz)).trans (by gcongr)]
        _ = (1 + 4 * ‖e‖ * ‖e'‖) * η := by field_simp; ring
        _ ≤ ε := hηε.le
    · have h : (fun z ↦ χ z • R z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
        simp [hw]
      simp [h.fderiv_eq]
  · filter_upwards [(e.continuous.norm.continuousAt (x := 0)).eventually_lt_const
      (show ‖e 0‖ < r by simpa using hr)] with z hz
    rw [hχ1 z hz.le, one_smul]

/-- **Smooth extension with control of the Lipschitz constant.** A `C^n` function, `n ≥ 1`, on a
neighbourhood of a point `x` of a finite-dimensional real normed space whose derivative at `x` has
norm less than `ε` agrees near `x` with a globally `C^n` and globally `ε`-Lipschitz function. This
is the global smooth form of `HasStrictFDerivAt.exists_lipschitzOnWith_of_nnNorm_lt`; compared with
`ContDiffOn.exists_lipschitzWith_contDiff_eventuallyEq_of_finiteDimensional`, the Lipschitz constant
is prescribed. -/
theorem ContDiffOn.exists_lipschitzWith_contDiff_eventuallyEq_of_nnNorm_fderiv_lt
    [FiniteDimensional ℝ E] {n : ℕ∞} (hn : 1 ≤ n) {f : E → F} {x : E}
    {s : Set E} (hf : ContDiffOn ℝ n f s) (hs : s ∈ 𝓝 x) {ε : ℝ≥0}
    (hε : ‖fderiv ℝ f x‖₊ < ε) :
    ∃ g : E → F, ContDiff ℝ n g ∧ LipschitzWith ε g ∧ g =ᶠ[𝓝 x] f := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  set L := fderiv ℝ f x
  have hcont : Tendsto (fun z : E ↦ x + z) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const_add x).tendsto (0 : E)
  have hfx : HasFDerivAt f L (x + 0) := by
    simpa using ((hf.contDiffAt hs).differentiableAt hn0).hasFDerivAt
  have hR' : HasFDerivAt (fun z ↦ f (x + z) - f x - L z) (0 : E →L[ℝ] F) 0 := by
    simpa using (((hasFDerivAt_comp_add_left x).2 hfx).sub_const (f x)).fun_sub L.hasFDerivAt
  -- Cut off the first-order remainder of `f` at `x`, a function of the displacement `z`.
  obtain ⟨g, hg, hg', hgR⟩ := exists_contDiff_nnNorm_fderiv_le_eventuallyEq hn
    (((hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ h ↦ h)).sub contDiffOn_const).sub
      L.contDiff.contDiffOn) (hcont hs) (by simp) hR'.fderiv (tsub_pos_of_lt hε)
  have hgL := L.lipschitzWith.add (lipschitzWith_of_nnNorm_fderiv_le (hg.differentiable hn0) hg')
  rw [add_tsub_cancel_of_le hε.le] at hgL
  refine ⟨fun y ↦ f x + (L (y - x) + g (y - x)), by fun_prop, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    simpa using hgL.dist_le_mul (y - x) (z - x)
  · have h : Tendsto (fun y ↦ y - x) (𝓝 x) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
    filter_upwards [h.eventually hgR] with y hy
    simp [hy]

end LipschitzConstant

namespace TauCeti

open Filter Topology

/-- A function smooth outside a compact set agrees, near every point outside a larger compact set,
with a globally smooth function. -/
theorem exists_contDiff_eventually_eventuallyEq [FiniteDimensional ℝ E] {n : ℕ∞} {f : E → F}
    (hf : ∀ᶠ x in cocompact E, ContDiffAt ℝ n f x) :
    ∃ g : E → F, ContDiff ℝ n g ∧ ∀ᶠ x in cocompact E, g =ᶠ[𝓝 x] f := by
  obtain ⟨R, -, hR⟩ :=
    hasBasis_cobounded_norm.eventually_iff.mp (Metric.cobounded_eq_cocompact (α := E) ▸ hf)
  set r := max R 0 + 1
  let b : ContDiffBump (0 : E) := ⟨r, r + 1, by positivity, by linarith⟩
  refine ⟨fun x ↦ (1 - b x) • f x, contDiff_iff_contDiffAt.2 fun x ↦ ?_, ?_⟩
  · by_cases hx : ‖x‖ < r
    · -- Near the ball of radius `r` the cutoff vanishes.
      refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      rw [b.one_of_mem_closedBall (by simpa using hy.le), sub_self, zero_smul]
    · exact (contDiffAt_const.sub b.contDiff.contDiffAt).smul
        (hR (Set.mem_ofPred.mpr (by linarith [le_max_left R 0, not_lt.mp hx])))
  · filter_upwards [(tendsto_norm_cocompact_atTop (E := E)).eventually_gt_atTop (r + 1)] with x hx
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    rw [b.zero_of_le_dist (by simpa using hy.le), sub_zero, one_smul]

/-- **Smoothing a family away from an edge.** A family of functions on a product `P × E` of
finite-dimensional spaces, smooth on the region `‖p‖ < r₁`, `‖z‖ > R₀`, agrees with a globally
smooth family near every point of a region `‖p‖ < r₂`, `‖z‖ > R₁`, for some `r < r₂ < r₁` and
`R₁ ≥ R₀`. -/
theorem exists_contDiff_forall_eventuallyEq_prod {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] {n : ℕ∞} {f : P × E → F}
    {r r₁ R₀ : ℝ} (hr₀ : 0 ≤ r) (hr : r < r₁)
    (hf : ∀ w : P × E, ‖w.1‖ < r₁ → R₀ < ‖w.2‖ → ContDiffAt ℝ n f w) :
    ∃ g : P × E → F, ContDiff ℝ n g ∧ ∃ r₂ R₁, r < r₂ ∧ r₂ < r₁ ∧ R₀ ≤ R₁ ∧
      ∀ w : P × E, ‖w.1‖ < r₂ → R₁ < ‖w.2‖ → g =ᶠ[𝓝 w] f := by
  obtain ⟨r₂, hr₂, hr₂₃⟩ : ∃ r₂, r < r₂ ∧ r₂ < (r + 3 * r₁) / 4 :=
    ⟨(r + r₁) / 2, by linarith, by linarith⟩
  obtain ⟨R, hR₀, hR⟩ : ∃ R, R₀ ≤ R ∧ 0 ≤ R := ⟨max R₀ 0, le_max_left _ _, le_max_right _ _⟩
  -- A smooth cutoff, equal to one where `‖p‖ ≤ r₂` and `‖z‖ ≥ R + 2`, and vanishing where
  -- `‖p‖ ≥ (r + 3 r₁) / 4` or `‖z‖ ≤ R + 1`.
  let bP : ContDiffBump (0 : P) := ⟨r₂, (r + 3 * r₁) / 4, by linarith, hr₂₃⟩
  let bE : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hχc : ContDiff ℝ n fun w : P × E ↦ bP w.1 * (1 - bE w.2) :=
    (bP.contDiff.comp contDiff_fst).mul (contDiff_const.sub (bE.contDiff.comp contDiff_snd))
  refine ⟨fun w ↦ (bP w.1 * (1 - bE w.2)) • f w, contDiff_iff_contDiffAt.2 fun w ↦ ?_, r₂,
    R + 2, hr₂, by linarith, by linarith, fun w hw₁ hw₂ ↦ ?_⟩
  · by_cases h₁ : ‖w.1‖ < r₁
    · by_cases h₂ : R₀ < ‖w.2‖
      · exact hχc.contDiffAt.smul (hf w h₁ h₂)
      -- Near `w` the cutoff in `z` vanishes.
      refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {v : P × E | ‖v.2‖ < R + 1} :=
        isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
      filter_upwards [hopen.mem_nhds (show ‖w.2‖ < R + 1 by linarith [not_lt.1 h₂])] with v hv
      rw [bE.one_of_mem_closedBall (by simpa using hv.le), sub_self, mul_zero, zero_smul]
    -- Near `w` the cutoff in `p` vanishes.
    refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {v : P × E | (r + 3 * r₁) / 4 < ‖v.1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    filter_upwards [hopen.mem_nhds (show (r + 3 * r₁) / 4 < ‖w.1‖ by linarith [not_lt.1 h₁])]
      with v hv
    rw [bP.zero_of_le_dist (by simpa using hv.le), zero_mul, zero_smul]
  · -- Near `w` the cutoff is one.
    filter_upwards [(isOpen_setOf_norm_fst_lt_and_lt_norm_snd r₂ (R + 2)).mem_nhds ⟨hw₁, hw₂⟩]
      with v hv
    rw [bP.one_of_mem_closedBall (by simpa using hv.1.le),
      bE.zero_of_le_dist (by simpa using hv.2.le), sub_zero, one_mul, one_smul]

open Metric

/-- **Filling a hole.** A function which is `C^n` at every point of the sphere `dist x c = r` of a
finite-dimensional real normed space agrees, near every point outside the open ball
`dist x c < r`, with a function which is `C^n` at every point of the closed ball. Nothing is
assumed about the function inside the ball: a bump function cuts it off there, away from the
sphere. -/
theorem exists_contDiffAt_closedBall_eventuallyEq [FiniteDimensional ℝ E] {n : ℕ} {f : E → F}
    {c : E} {r : ℝ} (hf : ∀ x ∈ sphere c r, ContDiffAt ℝ n f x) :
    ∃ g : E → F, (∀ x ∈ closedBall c r, ContDiffAt ℝ n g x) ∧
      ∀ x ∉ ball c r, g =ᶠ[nhds x] f := by
  rcases le_or_gt r 0 with hr | hr
  · -- A closed ball of nonpositive radius lies in its sphere.
    refine ⟨f, fun x hx ↦ hf x (mem_sphere.2 ?_), fun x _ ↦ .rfl⟩
    exact le_antisymm (mem_closedBall.1 hx) (hr.trans dist_nonneg)
  -- The points of the closed ball at which `f` is not `C^n` lie in a smaller concentric ball.
  have hU : IsOpen {x | ContDiffAt ℝ n f x} :=
    isOpen_iff_mem_nhds.2 fun x hx ↦ hx.eventually (by simp)
  obtain ⟨r', hr'r, hK⟩ := exists_lt_subset_ball (isClosed_closedBall.sdiff hU) fun x hx ↦
    mem_ball.2 <| (mem_closedBall.1 hx.1).lt_of_ne fun h ↦ hx.2 (hf x (mem_sphere.2 h))
  set a := max r' (r / 2)
  have ha : 0 < a := lt_max_of_lt_right (half_pos hr)
  have har : a < r := max_lt hr'r (half_lt_self hr)
  let χ : ContDiffBump c := ⟨a, (a + r) / 2, ha, by linarith⟩
  refine ⟨fun x ↦ (1 - χ x) • f x, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases lt_or_ge (dist x c) a with h | h
    · -- Deep inside the ball the cut-off function vanishes.
      refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 h)] with y hy
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), sub_self, zero_smul]
    · -- Elsewhere in the closed ball `f` is `C^n`.
      have hfx : ContDiffAt ℝ n f x := by
        by_contra hfx
        exact (mem_ball.1 (ball_subset_ball (le_max_left r' (r / 2)) (hK ⟨hx, hfx⟩))).not_ge h
      exact (contDiffAt_const.sub χ.contDiffAt).smul hfx
  · -- Outside the ball the bump vanishes.
    have hx' : (a + r) / 2 < dist x c := by
      rw [mem_ball, not_lt] at hx
      linarith
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
      hx'] with y hy
    rw [χ.zero_of_le_dist (x := y) hy.le, sub_zero, one_smul]

/-- **Cutting off a family.** Let `f p`, for `p` near `p₀` in a finite-dimensional space, be
functions on a finite-dimensional space which are `C^n`, `n ≠ 0`, in `(p, x)` at every point of
`{p} × closedBall x₀ R`. For some `r > 0` and every `R' < R`, a compactly supported, globally `C^n`
and Lipschitz function `g`, with bounded derivatives of every order up to `n`, agrees with `f` on
`closedBall p₀ r × closedBall x₀ R'`. -/
theorem exists_lipschitzWith_contDiff_eq_prod {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] {f : P → E → F} {p₀ : P}
    {x₀ : E} {R R' : ℝ} {n : ℕ} (hn : n ≠ 0) (hR : R' < R)
    (hf : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ closedBall x₀ R, ContDiffAt ℝ n (Function.uncurry f) (p, x)) :
    ∃ r > 0, ∃ g : P × E → F, ∃ L : NNReal, ContDiff ℝ n g ∧ HasCompactSupport g ∧
      LipschitzWith L g ∧ (∀ i ≤ n, ∃ C, ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ C) ∧
      ∀ p ∈ closedBall p₀ r, ∀ x ∈ closedBall x₀ R', g (p, x) = f p x := by
  obtain ⟨r, hr, hfr⟩ := eventually_nhds_iff_ball.1 hf
  have hfU : ContDiffOn ℝ (n : ℕ∞) (Function.uncurry f) (ball p₀ r ×ˢ ball x₀ R) :=
    fun v hv ↦ by exact_mod_cast (hfr v.1 hv.1 v.2 (ball_subset_closedBall hv.2)).contDiffWithinAt
  obtain ⟨g, hg, hgc, -, -, hgf⟩ := hfU.exists_contDiff_eventuallyEq_on_isCompact
    ((isCompact_closedBall p₀ (r / 2)).prod (isCompact_closedBall x₀ R'))
    (isOpen_ball.prod isOpen_ball)
    (Set.prod_mono (closedBall_subset_ball (by linarith)) (closedBall_subset_ball hR))
  have hg' : ContDiff ℝ n g := by exact_mod_cast hg
  obtain ⟨L, hgL⟩ := hg'.lipschitzWith_of_hasCompactSupport hgc (by exact_mod_cast hn)
  exact ⟨r / 2, by linarith, g, L, hg', hgc, hgL, fun i hi ↦
    (hg'.continuous_iteratedFDeriv (by exact_mod_cast hi)).bounded_above_of_compact_support
      (hgc.iteratedFDeriv i), fun p hp x hx ↦ (hgf (p, x) ⟨hp, hx⟩).eq_of_nhds⟩

end TauCeti
