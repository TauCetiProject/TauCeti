/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Boundary.SmoothConvergence
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Hofer.ClosedSet
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Bubbles at the boundary: rescaling gives a plane or a half-plane

Let `J` be a smooth almost complex structure, written as a matrix-valued function
`J : V → (V →L[ℝ] V)` on an open set `W` of a finite-dimensional real inner product space, let
`K ⊆ W` be compact with `J(x)² = -1` on `K`, and let `L ⊆ V` be a subspace of half the dimension of
`V` such that `J(p)` maps `L` into `Lᗮ` for `p ∈ L ∩ W`. Consider solutions `uₙ` of the
Cauchy–Riemann equation `∂ₜu = J(u) ∂ₛu` on `{0 ≤ im z} ∩ U`, `U ⊆ ℂ` open, `C¹` up to the real
axis, mapping the real points of `U` into `L` and `{0 ≤ im z} ∩ U` into `K`. Derivatives are taken
within the closed upper half-plane.

If the derivatives blow up, `‖duₙ(zₙ)‖ → ∞` at points `zₙ → z₀ ∈ U` of the closed upper half-plane,
rescaling produces a bubble
(`TauCeti.exists_plane_or_halfPlane_of_tendsto_norm_fderivWithin`). There are a subsequence,
centres `cₙ → z₀` and scales `εₙ → 0` such that the rescaled maps `w ↦ u_{φ n}(cₙ + εₙ w)` converge
with all their derivatives to a map `v` of one of two kinds:

* **a plane**: `v` is smooth on `ℂ`, `J`-holomorphic, with values in `K`. This happens when the
  centres are far from the real axis at the scale of the rescaling, `im cₙ / εₙ → ∞`, so that the
  rescaled domains exhaust the plane;
* **a half-plane**: the centres are real, `z₀` lies on the real axis, and `v` is smooth on the
  closed upper half-plane up to the real axis, `J`-holomorphic there, with values in `K` and
  boundary values in `L`.

In both cases `‖dv‖ = 1` at some point, so the bubble is not constant, and `‖dv‖ ≤ 2` everywhere.
The convergence is locally uniform on `ℂ` in the first case and on the closed upper half-plane,
up to the real axis, in the second.

## The argument

The centres and scales are chosen by Hofer's lemma within the closed upper half-plane
(`TauCeti.exists_tendsto_mul_rescale_le_of_isClosed`), applied to `‖duₙ‖`: the rescaled maps have
derivative of norm one at the origin and at most two on rescaled balls of radii `Rₙ → ∞`. Along a
subsequence the heights `im cₙ / εₙ` either tend to infinity or converge.

In the second case the maps are recentred at the real points `re cₙ`, so that their domains are the
closed upper half-plane itself, with the point of normalized derivative at `i (im cₙ / εₙ)`. A
rescaling `w ↦ a + ε w` with `0 ≤ im a` and `ε > 0` maps the closed upper half-plane into itself,
so a rescaled solution is again a solution, with boundary values in `L` when `a` is real. The
rescaled maps are `2`-Lipschitz on growing half-discs, so Arzelà–Ascoli
(`TauCeti.exists_subseq_tendstoLocallyUniformly_of_lipschitzOnWith_closedBall`, after projecting
the plane onto the closed upper half-plane) gives a pointwise limit `v`. On each bounded half-disc,
smooth compactness up to the boundary for a convergent sequence
(`TauCeti.contDiffOn_and_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_tendsto`) shows
that all derivatives converge, and the half-discs exhaust the closed upper half-plane.

In the first case the rescaled maps are defined on discs `‖w‖ < im cₙ / εₙ` about the origin, which
exhaust the plane. Translating a disc about the origin to one about a point high in the upper
half-plane, away from the real axis, the same smooth compactness theorem applies to it, with no
boundary condition.

The energy of the bubble, and the removal of its singularity at infinity that turns it into a
sphere or a disc, are not treated here.

## Main results

* `TauCeti.exists_plane_or_halfPlane_of_tendsto_norm_fderivWithin`: where the derivatives of
  `J`-holomorphic half-discs with boundary on `L` blow up, rescaling gives a nonconstant
  `J`-holomorphic plane, or a nonconstant `J`-holomorphic half-plane with boundary on `L`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.2 (rescaling where the derivatives blow up),
  Section 4.6 (bubbling, including discs at the boundary) and Appendix B.4.
* H. Hofer, *Pseudoholomorphic curves in symplectizations with applications to the Weinstein
  conjecture in dimension three*, Invent. Math. 114 (1993), 515–563, for the choice of the
  rescaling points.
-/

public section

open Complex Filter Metric Module Set Topology
open scoped ContDiff NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {J : V → V →L[ℝ] V} {W K : Set V} {L : Submodule ℝ V}

/-! ### Rescaling within the closed upper half-plane -/

/-- The imaginary part of `a + ε w` for real `ε`. -/
private theorem im_add_smul (a w : ℂ) (ε : ℝ) : (a + ε • w).im = a.im + ε * w.im := by
  simp

omit [FiniteDimensional ℝ V] in
/-- The derivative within the closed upper half-plane of a map rescaled about a point `a` of the
closed upper half-plane by `ε ≥ 0`: the rescaling maps the half-plane into itself, so the
derivative within it is `ε` times that of the map. -/
private theorem fderivWithin_comp_add_smul_of_im_nonneg {u : ℂ → V} {a w : ℂ} {ε : ℝ}
    (ha : 0 ≤ a.im) (hε : 0 ≤ ε) (hw : 0 ≤ w.im)
    (hu : DifferentiableWithinAt ℝ u {z | 0 ≤ z.im} (a + ε • w)) :
    fderivWithin ℝ (fun w ↦ u (a + ε • w)) {z | 0 ≤ z.im} w =
      ε • fderivWithin ℝ u {z | 0 ≤ z.im} (a + ε • w) := by
  have hg : HasFDerivAt (fun w : ℂ ↦ a + ε • w) (ε • ContinuousLinearMap.id ℝ ℂ) w :=
    ((hasFDerivAt_id w).const_smul ε).const_add a
  have hmaps : MapsTo (fun w : ℂ ↦ a + ε • w) {z | 0 ≤ z.im} {z | 0 ≤ z.im} := fun z hz ↦ by
    simp only [mem_ofPred_eq, im_add_smul] at hz ⊢
    positivity
  have hU := uniqueDiffOn_setOfPred_le_im 0 w hw
  refine (fderivWithin_comp w hu hg.differentiableAt.differentiableWithinAt hmaps hU).trans ?_
  rw [hg.hasFDerivWithinAt.fderivWithin hU]
  ext
  simp

omit [FiniteDimensional ℝ V] in
/-- A solution rescaled about a point `a` of the closed upper half-plane by `ε > 0` is a solution
on every set `Ω ∩ {0 ≤ im}` that the rescaling maps into the domain `U`, with boundary values in
`L` when `a` is real or `Ω` misses the real axis, and with derivatives `ε` times those of the
original solution. -/
private theorem rescale_isSolution {U : Set ℂ} (hU : IsOpen U) {u : ℂ → V}
    (hu : ContDiffOn ℝ 1 u ({z | 0 ≤ z.im} ∩ U))
    (hCR : ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U, fderivWithin ℝ u {z | 0 ≤ z.im} y I =
      J (u y) (fderivWithin ℝ u {z | 0 ≤ z.im} y 1))
    (huL : ∀ y ∈ U, y.im = 0 → u y ∈ L) (huK : MapsTo u ({z | 0 ≤ z.im} ∩ U) K)
    {a : ℂ} {ε : ℝ} (ha : 0 ≤ a.im) (hε : 0 < ε) {Ω : Set ℂ}
    (hΩU : ∀ w ∈ Ω ∩ {z | 0 ≤ z.im}, a + ε • w ∈ U) (haΩ : ∀ w ∈ Ω, w.im = 0 → a.im = 0)
    {M : ℝ}
    (hM : ∀ w ∈ Ω ∩ {z | 0 ≤ z.im}, ε * ‖fderivWithin ℝ u {z | 0 ≤ z.im} (a + ε • w)‖ ≤ M) :
    ContDiffOn ℝ 1 (fun w ↦ u (a + ε • w)) (Ω ∩ {z | 0 ≤ z.im}) ∧
      (∀ y ∈ Ω ∩ {z | 0 ≤ z.im}, fderivWithin ℝ (fun w ↦ u (a + ε • w)) {z | 0 ≤ z.im} y I =
        J (u (a + ε • y)) (fderivWithin ℝ (fun w ↦ u (a + ε • w)) {z | 0 ≤ z.im} y 1)) ∧
      (∀ y ∈ Ω, y.im = 0 → u (a + ε • y) ∈ L) ∧
      MapsTo (fun w ↦ u (a + ε • w)) (Ω ∩ {z | 0 ≤ z.im}) K ∧
      ∀ y ∈ Ω ∩ {z | 0 ≤ z.im},
        ‖fderivWithin ℝ (fun w ↦ u (a + ε • w)) {z | 0 ≤ z.im} y‖ ≤ M := by
  have hmem (w : ℂ) (hw : w ∈ Ω ∩ {z | 0 ≤ z.im}) : a + ε • w ∈ {z : ℂ | 0 ≤ z.im} ∩ U := by
    refine ⟨?_, hΩU w hw⟩
    have := hw.2
    simp only [mem_ofPred_eq, im_add_smul] at this ⊢
    positivity
  have hder (w : ℂ) (hw : w ∈ Ω ∩ {z | 0 ≤ z.im}) :=
    fderivWithin_comp_add_smul_of_im_nonneg ha hε.le hw.2
      ((differentiableWithinAt_inter (hU.mem_nhds (hΩU w hw))).1
        ((hu.differentiableOn one_ne_zero) _ (hmem w hw)))
  refine ⟨hu.comp (contDiff_const.add (contDiff_id.const_smul ε)).contDiffOn hmem,
    fun y hy ↦ ?_, fun y hy hy0 ↦ ?_, fun w hw ↦ huK (hmem w hw), fun y hy ↦ ?_⟩
  · rw [hder y hy]
    exact (congrArg (ε • ·) (hCR _ (hmem y hy))).trans (map_smul (J _) ε _).symm
  · have hyH : y ∈ Ω ∩ {z | 0 ≤ z.im} := ⟨hy, by simp [hy0]⟩
    exact huL _ (hΩU y hyH) (by simp [haΩ y hy hy0, hy0])
  · rw [hder y hy, norm_smul, Real.norm_of_nonneg hε.le]
    exact hM y hy

/-! ### Pointwise limits of rescaled maps -/

/-- The projection `x + i y ↦ x + i max y 0` of the plane onto the closed upper half-plane. -/
private def upperHalfProj (z : ℂ) : ℂ := ⟨z.re, max z.im 0⟩

@[simp] private theorem upperHalfProj_re (z : ℂ) : (upperHalfProj z).re = z.re := rfl

@[simp] private theorem upperHalfProj_im (z : ℂ) : (upperHalfProj z).im = max z.im 0 := rfl

/-- The projection onto the closed upper half-plane is `1`-Lipschitz. -/
private theorem norm_upperHalfProj_sub_le (z z' : ℂ) :
    ‖upperHalfProj z - upperHalfProj z'‖ ≤ ‖z - z'‖ := by
  simp only [norm_eq_sqrt_sq_add_sq, sub_re, sub_im, upperHalfProj]
  have := sq_le_sq.2 (by simpa using abs_max_sub_max_le_abs z.im z'.im 0)
  exact Real.sqrt_le_sqrt (by linarith)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **Arzelà–Ascoli along growing pieces of a closed set.** Let `P` be a `1`-Lipschitz retraction
of the plane onto a set `T`, not increasing norms, and let the maps `wₙ` eventually be
`2`-Lipschitz on `T ∩ closedBall 0 ρₙ`, with values there in a compact set, where `ρₙ → ∞`. Then a
subsequence converges pointwise on `T`. -/
private theorem exists_subseq_tendsto_of_lipschitzOnWith (hK : IsCompact K) {T : Set ℂ}
    {P : ℂ → ℂ} (hP : LipschitzWith 1 P) (hPT : ∀ w, P w ∈ T) (hPid : ∀ w ∈ T, P w = w)
    (hPn : ∀ w, ‖P w‖ ≤ ‖w‖) {w : ℕ → ℂ → V} {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop)
    (h : ∀ᶠ n in atTop, LipschitzOnWith 2 (w n) (T ∩ closedBall 0 (ρ n)) ∧
      MapsTo (w n) (T ∩ closedBall 0 (ρ n)) K) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → V), StrictMono φ ∧
      ∀ y ∈ T, Tendsto (fun n ↦ w (φ n) y) atTop (𝓝 (g y)) := by
  obtain ⟨N, hN⟩ := h.exists_forall_of_atTop
  -- The coordinates `ℝ × ℝ → ℂ` are `2`-Lipschitz for the sup norm.
  set e : ℝ × ℝ → ℂ := fun p ↦ equivRealProd.symm p
  have he : LipschitzWith 2 e := LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [Complex.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    calc ‖e p - e q‖ ≤ |(e p - e q).re| + |(e p - e q).im| := norm_le_abs_re_add_abs_im _
      _ = |p.1 - q.1| + |p.2 - q.2| := by simp [e]
      _ ≤ _ := by push_cast; linarith [le_max_left |p.1 - q.1| |p.2 - q.2|,
          le_max_right |p.1 - q.1| |p.2 - q.2|]
  have hen (p : ℝ × ℝ) : ‖e p‖ ≤ 2 * ‖p‖ := by
    simpa [e] using he.dist_le_mul p 0
  have hmaps (n : ℕ) : MapsTo (fun p ↦ P (e p)) (closedBall 0 (ρ (n + N) / 2))
      (T ∩ closedBall 0 (ρ (n + N))) := fun p hp ↦
    ⟨hPT _, mem_closedBall_zero_iff.2 ((hPn _).trans ((hen p).trans
      (by linarith [mem_closedBall_zero_iff.1 hp])))⟩
  obtain ⟨φ, hφ, g', hg'⟩ := exists_subseq_tendstoLocallyUniformly_of_lipschitzOnWith_closedBall
    (w := fun n p ↦ w (n + N) (P (e p))) (L := 4) hK
    (((tendsto_add_atTop_iff_nat N).2 hρ).atTop_div_const two_pos)
    (fun n ↦ (((hN _ (Nat.le_add_left N n)).1.comp ((hP.comp he).lipschitzOnWith)
      (hmaps n)).weaken (by norm_num)))
    fun n p hp ↦ (hN _ (Nat.le_add_left N n)).2 (hmaps n hp)
  refine ⟨fun n ↦ φ n + N, fun y ↦ g' (equivRealProd y),
    fun m n hmn ↦ Nat.add_lt_add_right (hφ hmn) N, fun y hy ↦ ?_⟩
  simpa [e, hPid y hy] using hg'.tendsto_at (equivRealProd y)

omit [FiniteDimensional ℝ V] in
/-- **Arzelà–Ascoli for half-discs.** Maps that are eventually `C¹` up to the real axis on the
half-discs `ball 0 ρₙ ∩ {0 ≤ im}`, with values there in a compact set and derivatives within the
closed upper half-plane of norm at most `2`, where `ρₙ → ∞`, have a subsequence converging
pointwise on the closed upper half-plane. -/
private theorem exists_subseq_tendsto_of_norm_fderivWithin_le (hK : IsCompact K)
    {v : ℕ → ℂ → V} {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop)
    (h : ∀ᶠ n in atTop, ContDiffOn ℝ 1 (v n) (ball 0 (ρ n) ∩ {z | 0 ≤ z.im}) ∧
      MapsTo (v n) (ball 0 (ρ n) ∩ {z | 0 ≤ z.im}) K ∧
      ∀ y ∈ ball 0 (ρ n) ∩ {z | 0 ≤ z.im}, ‖fderivWithin ℝ (v n) {z | 0 ≤ z.im} y‖ ≤ 2) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → V), StrictMono φ ∧
      ∀ y ∈ {z : ℂ | 0 ≤ z.im}, Tendsto (fun n ↦ v (φ n) y) atTop (𝓝 (g y)) := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  refine exists_subseq_tendsto_of_lipschitzOnWith hK (T := H) (P := upperHalfProj)
    (LipschitzWith.of_dist_le_mul fun z z' ↦ by
      simpa [dist_eq] using norm_upperHalfProj_sub_le z z')
    (fun w ↦ show 0 ≤ (upperHalfProj w).im by simp)
    (fun w hw ↦ Complex.ext rfl (by simp only [upperHalfProj_im]; exact max_eq_left hw))
    (fun w ↦ by simpa [show upperHalfProj 0 = 0 from Complex.ext (by simp) (by simp)] using
      norm_upperHalfProj_sub_le w 0)
    (tendsto_atTop_add_const_right _ (-1) hρ) (h.mono fun n ⟨hcd, hnK, hbd⟩ ↦ ?_)
  -- The maps are `2`-Lipschitz on the convex half-discs of radii `ρₙ - 1`.
  have hsub : H ∩ closedBall 0 (ρ n + -1) ⊆ ball 0 (ρ n) ∩ H :=
    fun w hw ↦ ⟨closedBall_subset_ball (by linarith) hw.2, hw.1⟩
  refine ⟨((convex_halfSpace_im_ge 0).inter
    (convex_closedBall _ _)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fderivWithin ℝ (v n) H) (fun w hw ↦ ?_) (fun w hw ↦ ?_), fun w hw ↦ hnK (hsub hw)⟩
  · have hd := (hcd.differentiableOn one_ne_zero) w (hsub hw)
    rw [inter_comm] at hd
    exact ((differentiableWithinAt_inter (isOpen_ball.mem_nhds (hsub hw).1)).1
      hd).hasFDerivWithinAt.mono inter_subset_left
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact_mod_cast hbd w (hsub hw)

/-! ### The half-plane bubble -/

omit [FiniteDimensional ℝ V] in
/-- Rescaling about real points. Let `cₙ` be points of the closed upper half-plane and `εₙ > 0`
scales with heights `im cₙ / εₙ` eventually at most `B`, such that eventually `εₙ ‖duₙ(cₙ)‖ = 1`,
and `y ∈ U` with `εₙ ‖duₙ(y)‖ ≤ 2` at the points `y` of the closed upper half-plane with
`‖y - cₙ‖ ≤ εₙ Rₙ`, where `Rₙ → ∞`. Then eventually the maps `w ↦ uₙ(re cₙ + εₙ w)` have
derivative of norm one at `i (im cₙ / εₙ)`, and are solutions with boundary values in `L` and
derivatives at most `2` on every half-disc about the origin of radius at most `Rₙ - B`. -/
private theorem eventually_rescale_re_isSolution {U : Set ℂ} (hU : IsOpen U) {u : ℕ → ℂ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) ({z | 0 ≤ z.im} ∩ U))
    (hCR : ∀ n, ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U, fderivWithin ℝ (u n) {z | 0 ≤ z.im} y I =
      J (u n y) (fderivWithin ℝ (u n) {z | 0 ≤ z.im} y 1))
    (huL : ∀ n, ∀ y ∈ U, y.im = 0 → u n y ∈ L) (huK : ∀ n, MapsTo (u n) ({z | 0 ≤ z.im} ∩ U) K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {B : ℝ} (hc : ∀ n, 0 ≤ (c n).im) (hε : ∀ n, 0 < ε n)
    (hR : Tendsto R atTop atTop) (hB : ∀ᶠ n in atTop, (c n).im / ε n ≤ B)
    (hev : ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} (c n)‖ = 1 ∧
      ∀ y, 0 ≤ y.im → ‖y - c n‖ ≤ ε n * R n →
        y ∈ U ∧ ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖ ≤ 2) :
    ∀ᶠ n in atTop, ‖fderivWithin ℝ (fun w ↦ u n ((c n).re + ε n • w)) {z | 0 ≤ z.im}
        (((c n).im / ε n : ℝ) * I)‖ = 1 ∧
      ∀ m : ℝ, m ≤ R n - B →
        ContDiffOn ℝ 1 (fun w ↦ u n ((c n).re + ε n • w)) (ball 0 m ∩ {z | 0 ≤ z.im}) ∧
        (∀ y ∈ ball 0 m ∩ {z | 0 ≤ z.im},
          fderivWithin ℝ (fun w ↦ u n ((c n).re + ε n • w)) {z | 0 ≤ z.im} y I =
            J (u n ((c n).re + ε n • y))
              (fderivWithin ℝ (fun w ↦ u n ((c n).re + ε n • w)) {z | 0 ≤ z.im} y 1)) ∧
        (∀ y ∈ ball (0 : ℂ) m, y.im = 0 → u n ((c n).re + ε n • y) ∈ L) ∧
        MapsTo (fun w ↦ u n ((c n).re + ε n • w)) (ball 0 m ∩ {z | 0 ≤ z.im}) K ∧
        ∀ y ∈ ball 0 m ∩ {z | 0 ≤ z.im},
          ‖fderivWithin ℝ (fun w ↦ u n ((c n).re + ε n • w)) {z | 0 ≤ z.im} y‖ ≤ 2 := by
  filter_upwards [hev, hB, hR.eventually_ge_atTop 0] with n ⟨hn1, hn⟩ hBn hR0
  set h : ℝ := (c n).im / ε n
  set a : ℂ := ((c n).re : ℂ)
  have hεn := hε n
  -- `c n = a + ε n • (i h)`, and rescaling about `a` scales distances to `c n` by `ε n`.
  have hsub (w : ℂ) : a + ε n • w - c n = ε n • (w - (h : ℂ) * I) := by
    apply Complex.ext <;> simp [a, h]
    field_simp
  have hc' : a + ε n • ((h : ℂ) * I) = c n := by
    rw [← sub_eq_zero, hsub, sub_self, smul_zero]
  have hgood (w : ℂ) (hw : 0 ≤ w.im) (hwR : ‖w - (h : ℂ) * I‖ ≤ R n) :
      a + ε n • w ∈ U ∧ ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} (a + ε n • w)‖ ≤ 2 := by
    refine hn _ (by simpa [a] using mul_nonneg hεn.le hw) ?_
    rw [hsub, norm_smul, Real.norm_of_nonneg hεn.le]
    exact mul_le_mul_of_nonneg_left hwR hεn.le
  have hcU : c n ∈ U := (hn (c n) (hc n) (by simpa using mul_nonneg hεn.le hR0)).1
  refine ⟨?_, fun m hm ↦ ?_⟩
  · have hdiff : DifferentiableWithinAt ℝ (u n) {z | 0 ≤ z.im} (a + ε n • ((h : ℂ) * I)) := by
      rw [hc']
      exact (differentiableWithinAt_inter (hU.mem_nhds hcU)).1
        ((hu n).differentiableOn one_ne_zero _ ⟨hc n, hcU⟩)
    rw [fderivWithin_comp_add_smul_of_im_nonneg (by simp [a]) hεn.le
      (by simpa [h] using div_nonneg (hc n) hεn.le) hdiff, norm_smul,
      Real.norm_of_nonneg hεn.le, hc', hn1]
  · have hh : ‖(h : ℂ) * I‖ ≤ B := by
      simpa [h, abs_of_nonneg (hc n), abs_of_pos hεn] using hBn
    have hin (w : ℂ) (hw : w ∈ ball 0 m ∩ {z | 0 ≤ z.im}) : ‖w - (h : ℂ) * I‖ ≤ R n :=
      (norm_sub_le _ _).trans (by linarith [mem_ball_zero_iff.1 hw.1])
    exact rescale_isSolution hU (hu n) (hCR n) (huL n) (huK n) (by simp [a]) hεn
      (fun w hw ↦ (hgood w hw.2 (hin w hw)).1) (fun _ _ _ ↦ by simp [a])
      fun w hw ↦ (hgood w hw.2 (hin w hw)).2

/-- Locally uniform convergence on the traces `ball 0 m ∩ s` of the discs about the origin gives
locally uniform convergence on `s`, as these traces are neighbourhoods within `s`. -/
private theorem tendstoLocallyUniformlyOn_of_forall_ball_inter {E : Type*} [UniformSpace E]
    {F : ℕ → ℂ → E} {f : ℂ → E} {s : Set ℂ}
    (h : ∀ m : ℕ, TendstoLocallyUniformlyOn F f atTop (ball 0 m ∩ s)) :
    TendstoLocallyUniformlyOn F f atTop s := fun U hU x hx ↦ by
  obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
  obtain ⟨t, ht, htev⟩ := h m U hU x ⟨mem_ball_zero_iff.2 hm, hx⟩
  exact ⟨t, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hm))) ▸ ht, htev⟩

/-- **The half-plane bubble.** Let `cₙ` be points of the closed upper half-plane and `εₙ > 0`
scales whose heights `im cₙ / εₙ` converge to `h₀`, such that eventually `εₙ ‖duₙ(cₙ)‖ = 1`, and
`y ∈ U` with `εₙ ‖duₙ(y)‖ ≤ 2` at the points `y` of the closed upper half-plane with
`‖y - cₙ‖ ≤ εₙ Rₙ`, where `Rₙ → ∞`. Then a subsequence of the maps `w ↦ uₙ(re cₙ + εₙ w)`,
rescaled about the real points `re cₙ`, converges with all its derivatives, locally uniformly on the
closed upper half-plane, to a smooth `J`-holomorphic half-plane `v` with boundary values in `L`,
values in `K`, `‖dv(i h₀)‖ = 1` and `‖dv‖ ≤ 2`. -/
private theorem exists_halfPlane_bubble (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W)
    (hK : IsCompact K) (hKW : K ⊆ W) (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hLV : finrank ℝ V = 2 * finrank ℝ L)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, inner ℝ v (J p w) = 0)
    {U : Set ℂ} (hU : IsOpen U) {u : ℕ → ℂ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) ({z | 0 ≤ z.im} ∩ U))
    (hCR : ∀ n, ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U, fderivWithin ℝ (u n) {z | 0 ≤ z.im} y I =
      J (u n y) (fderivWithin ℝ (u n) {z | 0 ≤ z.im} y 1))
    (huL : ∀ n, ∀ y ∈ U, y.im = 0 → u n y ∈ L) (huK : ∀ n, MapsTo (u n) ({z | 0 ≤ z.im} ∩ U) K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {h₀ : ℝ} (hc : ∀ n, 0 ≤ (c n).im) (hε : ∀ n, 0 < ε n)
    (hh : Tendsto (fun n ↦ (c n).im / ε n) atTop (𝓝 h₀)) (hR : Tendsto R atTop atTop)
    (hev : ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} (c n)‖ = 1 ∧
      ∀ y, 0 ≤ y.im → ‖y - c n‖ ≤ ε n * R n →
        y ∈ U ∧ ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖ ≤ 2) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧ ContDiffOn ℝ ∞ v {z | 0 ≤ z.im} ∧
      MapsTo v {z | 0 ≤ z.im} K ∧ (∀ s : ℝ, v s ∈ L) ∧
      (∀ y ∈ {z : ℂ | 0 ≤ z.im}, fderivWithin ℝ v {z | 0 ≤ z.im} y I =
        J (v y) (fderivWithin ℝ v {z | 0 ≤ z.im} y 1)) ∧
      ‖fderivWithin ℝ v {z | 0 ≤ z.im} (h₀ * I)‖ = 1 ∧
      (∀ y ∈ {z : ℂ | 0 ≤ z.im}, ‖fderivWithin ℝ v {z | 0 ≤ z.im} y‖ ≤ 2) ∧
      ∀ i : ℕ, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ i (fun w ↦ u (φ n) ((c (φ n)).re + ε (φ n) • w))
          {z | 0 ≤ z.im})
        (iteratedFDerivWithin ℝ i v {z | 0 ≤ z.im}) atTop {z | 0 ≤ z.im} := by
  set H : Set ℂ := {z | 0 ≤ z.im} with hH
  set v' : ℕ → ℂ → V := fun n w ↦ u n ((c n).re + ε n • w)
  have hsol := eventually_rescale_re_isSolution hU hu hCR huL huK hc hε hR (B := h₀ + 1)
    ((hh.eventually (Iio_mem_nhds (lt_add_one h₀))).mono fun _ hn ↦ hn.le) hev
  have hR' : Tendsto (fun n ↦ R n - (h₀ + 1)) atTop atTop := tendsto_atTop_add_const_right _ _ hR
  -- Along a subsequence the rescaled maps converge pointwise on the closed upper half-plane.
  obtain ⟨φ, g, hφ, hg⟩ := exists_subseq_tendsto_of_norm_fderivWithin_le hK hR'
    (hsol.mono fun n hn ↦ let h := hn.2 _ le_rfl; ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)
  -- On each half-disc of integer radius, the whole subsequence converges with all derivatives.
  have hm (m : ℕ) := contDiffOn_and_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_tendsto
    hW hJ hK hKW hJsq hLV hJL isOpen_ball (u := fun n ↦ v' (φ n)) (v := g) (M := 2)
    (hφ.tendsto_atTop.eventually ((hsol.and (hR'.eventually_ge_atTop (m : ℝ))).mono
      fun n hn ↦ hn.1.2 m hn.2)) fun y hy ↦ hg y hy.2
  have hball (x : ℂ) : ∃ m : ℕ, x ∈ ball (0 : ℂ) m :=
    (exists_nat_gt ‖x‖).imp fun _ hm ↦ mem_ball_zero_iff.2 hm
  have hv : ContDiffOn ℝ ∞ g H := contDiffOn_of_locally_contDiffOn fun x _ ↦
    let ⟨m, hxm⟩ := hball x
    ⟨_, isOpen_ball, hxm, by rw [inter_comm]; exact (hm m).1⟩
  have hconv (i : ℕ) := tendstoLocallyUniformlyOn_of_forall_ball_inter fun m ↦ (hm m).2.2.2.2 i
  have hnorm1 (f : ℂ → V) (y : ℂ) (hy : y ∈ H) :
      ‖iteratedFDerivWithin ℝ 1 f H y‖ = ‖fderivWithin ℝ f H y‖ :=
    norm_iteratedFDerivWithin_one f (uniqueDiffOn_setOfPred_le_im 0 y hy)
  -- The derivative of norm one at `i (im cₙ / εₙ)` passes to the limit at `i h₀`.
  have hh₀ : (h₀ : ℂ) * I ∈ H := by
    simpa [hH] using ge_of_tendsto hh (Eventually.of_forall fun n ↦ div_nonneg (hc n) (hε n).le)
  have hw₀ : Tendsto (fun n ↦ (((c (φ n)).im / ε (φ n) : ℝ) : ℂ) * I) atTop
      (𝓝[H] ((h₀ : ℂ) * I)) := tendsto_nhdsWithin_iff.2
    ⟨(((continuous_ofReal.tendsto _).comp (hh.comp hφ.tendsto_atTop)).mul_const I),
      Eventually.of_forall fun n ↦ by simpa [hH] using div_nonneg (hc (φ n)) (hε (φ n)).le⟩
  have h1 := (continuous_norm.tendsto _).comp ((hconv 1).tendsto_comp
    (hv.continuousOn_iteratedFDerivWithin (by simp) (uniqueDiffOn_setOfPred_le_im 0) _ hh₀) hh₀ hw₀)
  refine ⟨φ, g, hφ, hv, fun y hy ↦ ?_, fun s ↦ ?_, fun y hy ↦ ?_, ?_, fun y hy ↦ ?_, hconv⟩
  · exact (hball y).elim fun m hym ↦ (hm m).2.1 ⟨hym, hy⟩
  · exact (hball s).elim fun m hsm ↦ (hm m).2.2.1 s hsm (by simp)
  · exact (hball y).elim fun m hym ↦ (hm m).2.2.2.1 y ⟨hym, hy⟩
  · rw [← hnorm1 g _ hh₀]
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hφ.tendsto_atTop.eventually hsol] with n hn
    simp only [Function.comp_apply]
    rw [hnorm1 _ _ (by simpa [hH] using div_nonneg (hc (φ n)) (hε (φ n)).le), hn.1]
  · obtain ⟨m, hym⟩ := hball y
    rw [← hnorm1 g y hy]
    refine le_of_tendsto ((continuous_norm.tendsto _).comp ((hconv 1).tendsto_at hy)) ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hsol.and (hR'.eventually_ge_atTop (m : ℝ)))]
      with n hn
    simp only [Function.comp_apply]
    rw [hnorm1 _ y hy]
    exact (hn.1.2 m hn.2).2.2.2.2 y ⟨hym, hy⟩

/-! ### The plane bubble -/

omit [FiniteDimensional ℝ V] in
/-- Rescaling far from the real axis. Let `cₙ` be points of the closed upper half-plane and
`εₙ > 0` scales with heights `hₙ = im cₙ / εₙ → ∞`, such that eventually `εₙ ‖duₙ(cₙ)‖ = 1`, and
`y ∈ U` with `εₙ ‖duₙ(y)‖ ≤ 2` at the points `y` of the closed upper half-plane with
`‖y - cₙ‖ ≤ εₙ Rₙ`. Then eventually the maps `vₙ(w) = uₙ(cₙ + εₙ w)` have derivative of norm one at
the origin, and are differentiable with derivatives at most `2` and values in `K` on the disc of
radius `min Rₙ hₙ` about the origin. -/
private theorem eventually_rescale_differentiableAt {U : Set ℂ} (hU : IsOpen U)
    {u : ℕ → ℂ → V} (hu : ∀ n, ContDiffOn ℝ 1 (u n) ({z | 0 ≤ z.im} ∩ U))
    (huK : ∀ n, MapsTo (u n) ({z | 0 ≤ z.im} ∩ U) K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hh : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (hev : ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} (c n)‖ = 1 ∧
      ∀ y, 0 ≤ y.im → ‖y - c n‖ ≤ ε n * R n →
        y ∈ U ∧ ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖ ≤ 2) :
    ∀ᶠ n in atTop, ‖fderiv ℝ (fun w ↦ u n (c n + ε n • w)) 0‖ = 1 ∧
      ∀ w : ℂ, ‖w‖ < min (R n) ((c n).im / ε n) →
        DifferentiableAt ℝ (fun w ↦ u n (c n + ε n • w)) w ∧
        ‖fderiv ℝ (fun w ↦ u n (c n + ε n • w)) w‖ ≤ 2 ∧ u n (c n + ε n • w) ∈ K := by
  filter_upwards [hev, hh.eventually_gt_atTop 0] with n ⟨hn1, hn⟩ hh0
  have hεn := hε n
  refine ⟨?_, fun w hw ↦ ?_⟩
  · have hc0 : 0 < (c n).im := by simpa [hεn.ne'] using (div_pos_iff_of_pos_right hεn).1 hh0
    rw [fderiv_comp_add_smul, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg hεn.le,
      ← fderivWithin_of_mem_nhds (setOfPred_le_im_mem_nhds hc0), hn1]
  -- The point `cₙ + εₙ w` lies in the open upper half-plane, within `εₙ Rₙ` of `cₙ`.
  have hp : 0 < (c n + ε n • w).im := by
    have hw' := (lt_div_iff₀ hεn).1 (hw.trans_le (min_le_right _ _))
    rw [im_add_smul]
    nlinarith [neg_abs_le w.im, abs_im_le_norm w]
  obtain ⟨hpU, hp2⟩ := hn _ hp.le (by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hεn.le]
    exact mul_le_mul_of_nonneg_left (hw.le.trans (min_le_left _ _)) hεn.le)
  have hd := ((hu n).differentiableOn one_ne_zero _ ⟨hp.le, hpU⟩).differentiableAt
    (inter_mem (setOfPred_le_im_mem_nhds hp) (hU.mem_nhds hpU))
  refine ⟨hd.comp w (by fun_prop), ?_, huK n ⟨hp.le, hpU⟩⟩
  rw [fderiv_comp_add_smul, norm_smul, Real.norm_of_nonneg hεn.le,
    ← fderivWithin_of_mem_nhds (setOfPred_le_im_mem_nhds hp)]
  exact hp2

omit [FiniteDimensional ℝ V] in
/-- Translated rescalings far from the real axis. Under the hypotheses of
`eventually_rescale_differentiableAt`, eventually the maps `w ↦ uₙ(cₙ + εₙ (w - b))` translated by
`b = i (m + 1)` are solutions with derivatives at most `2` on the disc of radius `m` about `b`,
whenever `m + 1 ≤ min Rₙ hₙ`. This disc lies above the line `im = 1`. -/
private theorem eventually_rescale_sub_isSolution {U : Set ℂ} (hU : IsOpen U)
    {u : ℕ → ℂ → V} (hu : ∀ n, ContDiffOn ℝ 1 (u n) ({z | 0 ≤ z.im} ∩ U))
    (hCR : ∀ n, ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U, fderivWithin ℝ (u n) {z | 0 ≤ z.im} y I =
      J (u n y) (fderivWithin ℝ (u n) {z | 0 ≤ z.im} y 1))
    (huL : ∀ n, ∀ y ∈ U, y.im = 0 → u n y ∈ L) (huK : ∀ n, MapsTo (u n) ({z | 0 ≤ z.im} ∩ U) K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hev : ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} (c n)‖ = 1 ∧
      ∀ y, 0 ≤ y.im → ‖y - c n‖ ≤ ε n * R n →
        y ∈ U ∧ ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖ ≤ 2) :
    ∀ᶠ n in atTop, ∀ m : ℝ, m + 1 ≤ min (R n) ((c n).im / ε n) →
      ContDiffOn ℝ 1 (fun w ↦ u n (c n + ε n • (w - ((m + 1 : ℝ) : ℂ) * I)))
        (ball (((m + 1 : ℝ) : ℂ) * I) m ∩ {z | 0 ≤ z.im}) ∧
      (∀ y ∈ ball (((m + 1 : ℝ) : ℂ) * I) m ∩ {z | 0 ≤ z.im},
        fderivWithin ℝ (fun w ↦ u n (c n + ε n • (w - ((m + 1 : ℝ) : ℂ) * I))) {z | 0 ≤ z.im} y I =
          J (u n (c n + ε n • (y - ((m + 1 : ℝ) : ℂ) * I)))
            (fderivWithin ℝ (fun w ↦ u n (c n + ε n • (w - ((m + 1 : ℝ) : ℂ) * I)))
              {z | 0 ≤ z.im} y 1)) ∧
      (∀ y ∈ ball (((m + 1 : ℝ) : ℂ) * I) m, y.im = 0 →
        u n (c n + ε n • (y - ((m + 1 : ℝ) : ℂ) * I)) ∈ L) ∧
      MapsTo (fun w ↦ u n (c n + ε n • (w - ((m + 1 : ℝ) : ℂ) * I)))
        (ball (((m + 1 : ℝ) : ℂ) * I) m ∩ {z | 0 ≤ z.im}) K ∧
      ∀ y ∈ ball (((m + 1 : ℝ) : ℂ) * I) m ∩ {z | 0 ≤ z.im},
        ‖fderivWithin ℝ (fun w ↦ u n (c n + ε n • (w - ((m + 1 : ℝ) : ℂ) * I)))
          {z | 0 ≤ z.im} y‖ ≤ 2 := by
  filter_upwards [hev] with n ⟨_, hn⟩ m hm
  have hεn := hε n
  -- The translated maps rescale about `a = cₙ - εₙ b`, which lies in the closed upper half-plane.
  set b : ℂ := ((m + 1 : ℝ) : ℂ) * I
  have hab (w : ℂ) : c n - ε n • b + ε n • w = c n + ε n • (w - b) := by
    rw [smul_sub]; abel
  have ha : 0 ≤ (c n - ε n • b).im := by
    have := (le_div_iff₀ hεn).1 (hm.trans (min_le_right _ _))
    simp [b]
    linarith
  have hgood (w : ℂ) (hw : w ∈ ball b m ∩ {z | 0 ≤ z.im}) :
      c n - ε n • b + ε n • w ∈ U ∧
        ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} (c n - ε n • b + ε n • w)‖ ≤ 2 := by
    have hp : 0 ≤ (c n - ε n • b + ε n • w).im := by
      rw [im_add_smul]
      exact add_nonneg ha (mul_nonneg hεn.le hw.2)
    rw [hab] at hp ⊢
    refine hn _ hp ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hεn.le]
    exact mul_le_mul_of_nonneg_left
      (((mem_ball_iff_norm.1 hw.1).le.trans (by linarith)).trans (min_le_left _ _)) hεn.le
  have h := rescale_isSolution hU (hu n) (hCR n) (huL n) (huK n) ha hεn
    (fun w hw ↦ (hgood w hw).1) (fun w hw hw0 ↦ ?_) fun w hw ↦ (hgood w hw).2
  · simpa only [hab] using h
  -- The disc about `b` lies above the line `im = 1`, away from the real axis.
  exfalso
  have := (abs_im_le_norm (w - b)).trans_lt (mem_ball_iff_norm.1 hw)
  simp [b, hw0] at this
  linarith [neg_abs_le (-1 + -m)]

omit [FiniteDimensional ℝ V] in
/-- **Arzelà–Ascoli for discs.** Maps that are eventually differentiable on the discs `ball 0 ρₙ`,
with derivatives of norm at most `2` and values in a compact set there, where `ρₙ → ∞`, have a
subsequence converging pointwise on the plane. -/
private theorem exists_subseq_tendsto_of_norm_fderiv_le (hK : IsCompact K) {v : ℕ → ℂ → V}
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop)
    (h : ∀ᶠ n in atTop, ∀ w : ℂ, ‖w‖ < ρ n →
      DifferentiableAt ℝ (v n) w ∧ ‖fderiv ℝ (v n) w‖ ≤ 2 ∧ v n w ∈ K) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → V), StrictMono φ ∧ ∀ y, Tendsto (fun n ↦ v (φ n) y) atTop (𝓝 (g y)) := by
  obtain ⟨φ, g, hφ, hg⟩ := exists_subseq_tendsto_of_lipschitzOnWith hK (T := univ) (P := id)
    LipschitzWith.id (fun _ ↦ mem_univ _) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl)
    (hρ.atTop_div_const two_pos) ((h.and (hρ.eventually_gt_atTop 0)).mono fun n hn ↦ by
      -- The maps are `2`-Lipschitz on the discs of radii `ρₙ / 2`.
      have hlt (w : ℂ) (hw : w ∈ univ ∩ closedBall 0 (ρ n / 2)) : ‖w‖ < ρ n :=
        (mem_closedBall_zero_iff.1 hw.2).trans_lt (half_lt_self hn.2)
      refine ⟨(convex_univ.inter
        (convex_closedBall _ _)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderiv ℝ (v n))
        (fun w hw ↦ (hn.1 w (hlt w hw)).1.hasFDerivAt.hasFDerivWithinAt) (fun w hw ↦ ?_),
        fun w hw ↦ (hn.1 w (hlt w hw)).2.2⟩
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact_mod_cast (hn.1 w (hlt w hw)).2.1)
  exact ⟨φ, g, hφ, fun y ↦ hg y (mem_univ y)⟩

/-- **Smooth convergence on translated discs.** Let the maps `vₙ` converge pointwise on the plane to
`g`, and for every `m` let the translates `w ↦ vₙ(w - b)` by `b = i (m + 1)` eventually be
solutions with derivatives at most `2` on the disc of radius `m` about `b`, which lies in the open
upper half-plane. Then `g` is smooth and `J`-holomorphic with values in `K`, and the derivatives of
every order of the `vₙ` converge to those of `g`, locally uniformly on the plane. -/
private theorem contDiff_and_tendstoLocallyUniformly_of_translate (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ∞ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hLV : finrank ℝ V = 2 * finrank ℝ L)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, inner ℝ v (J p w) = 0)
    {v : ℕ → ℂ → V} {g : ℂ → V} (hg : ∀ y, Tendsto (fun n ↦ v n y) atTop (𝓝 (g y)))
    (h : ∀ m : ℕ, ∀ᶠ n in atTop,
      ContDiffOn ℝ 1 (fun w ↦ v n (w - (((m : ℝ) + 1 : ℝ) : ℂ) * I))
        (ball ((((m : ℝ) + 1 : ℝ) : ℂ) * I) m ∩ {z | 0 ≤ z.im}) ∧
      (∀ y ∈ ball ((((m : ℝ) + 1 : ℝ) : ℂ) * I) m ∩ {z | 0 ≤ z.im},
        fderivWithin ℝ (fun w ↦ v n (w - (((m : ℝ) + 1 : ℝ) : ℂ) * I)) {z | 0 ≤ z.im} y I =
          J (v n (y - (((m : ℝ) + 1 : ℝ) : ℂ) * I))
            (fderivWithin ℝ (fun w ↦ v n (w - (((m : ℝ) + 1 : ℝ) : ℂ) * I)) {z | 0 ≤ z.im} y 1)) ∧
      (∀ y ∈ ball ((((m : ℝ) + 1 : ℝ) : ℂ) * I) m, y.im = 0 →
        v n (y - (((m : ℝ) + 1 : ℝ) : ℂ) * I) ∈ L) ∧
      MapsTo (fun w ↦ v n (w - (((m : ℝ) + 1 : ℝ) : ℂ) * I))
        (ball ((((m : ℝ) + 1 : ℝ) : ℂ) * I) m ∩ {z | 0 ≤ z.im}) K ∧
      ∀ y ∈ ball ((((m : ℝ) + 1 : ℝ) : ℂ) * I) m ∩ {z | 0 ≤ z.im},
        ‖fderivWithin ℝ (fun w ↦ v n (w - (((m : ℝ) + 1 : ℝ) : ℂ) * I)) {z | 0 ≤ z.im} y‖ ≤ 2) :
    ContDiff ℝ ∞ g ∧ (∀ w, g w ∈ K) ∧ (∀ w, fderiv ℝ g w I = J (g w) (fderiv ℝ g w 1)) ∧
      ∀ i : ℕ, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ i (v n))
        (iteratedFDeriv ℝ i g) atTop := by
  set H : Set ℂ := {z | 0 ≤ z.im} with hH
  set b : ℕ → ℂ := fun m ↦ (((m : ℝ) + 1 : ℝ) : ℂ) * I
  have hbH (m : ℕ) : ball (b m) m ⊆ H := fun w hw ↦ by
    have := (abs_im_le_norm (w - b m)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [abs_lt] at this
    simp only [sub_im, b, mul_I_im, ofReal_re] at this
    simp only [hH, mem_ofPred_eq]
    linarith
  have hm (m : ℕ) := contDiffOn_and_forall_tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_tendsto
    hW hJ hK hKW hJsq hLV hJL isOpen_ball (M := 2) (v := fun w ↦ g (w - b m)) (h m)
    fun y _ ↦ hg (y - b m)
  -- On the disc about `b`, derivatives within the closed upper half-plane are derivatives.
  have hiter (F : ℂ → V) (m : ℕ) (x : ℂ) (hx : x ∈ ball (b m) m) (i : ℕ) :
      iteratedFDerivWithin ℝ i (fun w ↦ F (w - b m)) H x = iteratedFDeriv ℝ i F (x - b m) := by
    rw [← iteratedFDerivWithin_inter_open isOpen_ball hx, inter_eq_right.2 (hbH m),
      iteratedFDerivWithin_of_isOpen i isOpen_ball hx]
    simp [← iteratedFDerivWithin_univ, iteratedFDerivWithin_comp_sub]
  have hshift (m : ℕ) (x : ℂ) (hx : x ∈ ball (0 : ℂ) m) : x + b m ∈ ball (b m) m := by
    simpa [mem_ball_iff_norm] using hx
  -- Translating back, the derivatives converge on every disc about the origin.
  have hconv (i : ℕ) : TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ i (v n))
      (iteratedFDeriv ℝ i g) atTop := by
    rw [← tendstoLocallyUniformlyOn_univ, ← iUnion_ball_nat (0 : ℂ)]
    refine tendstoLocallyUniformlyOn_iUnion (fun m ↦ isOpen_ball) fun m ↦ ?_
    have h' := (hm m).2.2.2.2 i
    rw [inter_eq_left.2 (hbH m)] at h'
    simpa [Function.comp_def] using ((h'.congr fun n x hx ↦ hiter _ m x hx i).congr_right
      fun x hx ↦ hiter g m x hx i).comp (fun x ↦ x + b m) (hshift m)
        (continuous_id.add continuous_const).continuousOn
  have hball (x : ℂ) : ∃ m : ℕ, x + b m ∈ ball (b m) m ∧ H ∈ 𝓝 (x + b m) := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hx := hshift m x (mem_ball_zero_iff.2 hm)
    exact ⟨m, hx, mem_of_superset (isOpen_ball.mem_nhds hx) (hbH m)⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, hconv⟩
  · obtain ⟨m, hx, hHx⟩ := hball x
    have h1 : ContDiffAt ℝ ∞ (fun w ↦ g (w - b m)) (x + b m) :=
      (hm m).1.contDiffAt (inter_mem (isOpen_ball.mem_nhds hx) hHx)
    simpa [Function.comp_def] using
      h1.comp (f := fun x ↦ x + b m) x (contDiffAt_id.add contDiffAt_const)
  · obtain ⟨m, hx, -⟩ := hball x
    simpa using (hm m).2.1 ⟨hx, hbH m hx⟩
  · obtain ⟨m, hx, hHx⟩ := hball x
    have h1 := (hm m).2.2.2.1 (x + b m) ⟨hx, hbH m hx⟩
    rwa [fderivWithin_of_mem_nhds hHx, fderiv_comp_sub, add_sub_cancel_right] at h1

/-- **The plane bubble.** Let `cₙ` be points of the closed upper half-plane and `εₙ > 0` scales
whose heights `im cₙ / εₙ` tend to infinity, such that eventually `εₙ ‖duₙ(cₙ)‖ = 1`, and `y ∈ U`
with `εₙ ‖duₙ(y)‖ ≤ 2` at the points `y` of the closed upper half-plane with `‖y - cₙ‖ ≤ εₙ Rₙ`,
where `Rₙ → ∞`. Then a subsequence of the maps `w ↦ uₙ(cₙ + εₙ w)` converges with all its
derivatives, locally uniformly on the plane, to a smooth `J`-holomorphic plane `v` with values in
`K`, `‖dv(0)‖ = 1` and `‖dv‖ ≤ 2`. -/
private theorem exists_plane_bubble (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W)
    (hK : IsCompact K) (hKW : K ⊆ W) (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hLV : finrank ℝ V = 2 * finrank ℝ L)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, inner ℝ v (J p w) = 0)
    {U : Set ℂ} (hU : IsOpen U) {u : ℕ → ℂ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) ({z | 0 ≤ z.im} ∩ U))
    (hCR : ∀ n, ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U, fderivWithin ℝ (u n) {z | 0 ≤ z.im} y I =
      J (u n y) (fderivWithin ℝ (u n) {z | 0 ≤ z.im} y 1))
    (huL : ∀ n, ∀ y ∈ U, y.im = 0 → u n y ∈ L) (huK : ∀ n, MapsTo (u n) ({z | 0 ≤ z.im} ∩ U) K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hh : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop) (hR : Tendsto R atTop atTop)
    (hev : ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} (c n)‖ = 1 ∧
      ∀ y, 0 ≤ y.im → ‖y - c n‖ ≤ ε n * R n →
        y ∈ U ∧ ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖ ≤ 2) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧ ContDiff ℝ ∞ v ∧ (∀ w, v w ∈ K) ∧
      (∀ w, fderiv ℝ v w I = J (v w) (fderiv ℝ v w 1)) ∧ ‖fderiv ℝ v 0‖ = 1 ∧
      (∀ w, ‖fderiv ℝ v w‖ ≤ 2) ∧
      ∀ i : ℕ, TendstoLocallyUniformly
        (fun n ↦ iteratedFDeriv ℝ i (fun w ↦ u (φ n) (c (φ n) + ε (φ n) • w)))
        (iteratedFDeriv ℝ i v) atTop := by
  set ρ : ℕ → ℝ := fun n ↦ min (R n) ((c n).im / ε n)
  have hρ : Tendsto ρ atTop atTop := tendsto_atTop.2 fun r ↦
    ((hR.eventually_ge_atTop r).and (hh.eventually_ge_atTop r)).mono fun _ hn ↦ le_min hn.1 hn.2
  have hdisc := eventually_rescale_differentiableAt hU hu huK hε hh hev
  have hsub := eventually_rescale_sub_isSolution hU hu hCR huL huK hε hev
  -- Along a subsequence the rescaled maps converge pointwise on the plane, and then with all their
  -- derivatives, by smooth compactness on translated discs high in the upper half-plane.
  obtain ⟨φ, g, hφ, hg⟩ :=
    exists_subseq_tendsto_of_norm_fderiv_le hK hρ (hdisc.mono fun _ hn ↦ hn.2)
  obtain ⟨hv, hvK, hvCR, hconv⟩ := contDiff_and_tendstoLocallyUniformly_of_translate hW hJ hK hKW
    hJsq hLV hJL (v := fun n w ↦ u (φ n) (c (φ n) + ε (φ n) • w)) hg fun m ↦
      hφ.tendsto_atTop.eventually ((hsub.and (hρ.eventually_ge_atTop ((m : ℝ) + 1))).mono
        fun _ hn ↦ hn.1 m hn.2)
  have hnorm (w : ℂ) := (continuous_norm.tendsto _).comp ((hconv 1).tendsto_at w)
  refine ⟨φ, g, hφ, hv, hvK, hvCR, ?_, fun w ↦ ?_, hconv⟩
  · rw [← norm_iteratedFDeriv_one]
    refine tendsto_nhds_unique (hnorm 0) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hφ.tendsto_atTop.eventually hdisc] with n hn
    simp only [Function.comp_apply, norm_iteratedFDeriv_one]
    exact hn.1.symm
  · rw [← norm_iteratedFDeriv_one]
    refine le_of_tendsto (hnorm w) ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hdisc.and (hρ.eventually_gt_atTop ‖w‖))]
      with n hn
    simpa only [Function.comp_apply, norm_iteratedFDeriv_one] using (hn.1.2 w hn.2).2.1

/-! ### Bubbling at the boundary -/

omit [FiniteDimensional ℝ V] in
/-- Hofer's rescaling for solutions on `{0 ≤ im} ∩ U` whose derivatives blow up at points
`zₙ → z₀ ∈ U` of the closed upper half-plane: there are centres `cₙ → z₀` in the closed upper
half-plane, scales `εₙ → 0` and radii `Rₙ → ∞` such that eventually `εₙ ‖duₙ(cₙ)‖ = 1`, and `y ∈ U`
with `εₙ ‖duₙ(y)‖ ≤ 2` at the points `y` of the closed upper half-plane with `‖y - cₙ‖ ≤ εₙ Rₙ`. -/
private theorem exists_rescale_of_tendsto_norm_fderivWithin {U : Set ℂ} (hU : IsOpen U)
    {u : ℕ → ℂ → V} (hu : ∀ n, ContDiffOn ℝ 1 (u n) ({z | 0 ≤ z.im} ∩ U))
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, 0 ≤ (z n).im) (hz₀ : z₀ ∈ U)
    (hzz₀ : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦ ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} (z n)‖) atTop atTop) :
    ∃ (c : ℕ → ℂ) (ε R : ℕ → ℝ), (∀ n, 0 ≤ (c n).im) ∧ (∀ n, 0 < ε n) ∧
      Tendsto c atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} (c n)‖ = 1 ∧
        ∀ y, 0 ≤ y.im → ‖y - c n‖ ≤ ε n * R n →
          y ∈ U ∧ ε n * ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖ ≤ 2 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  have hz₀H : 0 ≤ z₀.im :=
    ge_of_tendsto ((continuous_im.tendsto _).comp hzz₀) (Eventually.of_forall hz)
  -- The norms of the derivatives within the half-plane are continuous on its trace on a ball.
  have hcont (n : ℕ) : ContinuousOn (fun y ↦ ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖)
      ({z | 0 ≤ z.im} ∩ closedBall z₀ (r / 2)) := by
    have hsub : {z : ℂ | 0 ≤ z.im} ∩ closedBall z₀ (r / 2) ⊆ {z | 0 ≤ z.im} ∩ U :=
      fun y hy ↦ ⟨hy.1, hrU (closedBall_subset_ball (half_lt_self hr) hy.2)⟩
    refine (((hu n).continuousOn_fderivWithin ((uniqueDiffOn_setOfPred_le_im 0).inter hU)
      le_rfl).norm.mono hsub).congr fun y hy ↦ ?_
    simp only [fderivWithin_inter (hU.mem_nhds (hsub hy).2)]
  obtain ⟨c, ε, R, hcH, hε, hc, hε0, hR, hεR, hev⟩ := exists_tendsto_mul_rescale_le_of_isClosed
    (Complex.isClosed_setOfPred_le_im 0) (half_pos hr) hz₀H hcont (fun _ _ _ ↦ norm_nonneg _) hz
    hzz₀ hblow
  -- Eventually the rescaled balls lie in the ball about `z₀` contained in `U`.
  have hball : ∀ᶠ n in atTop, dist (c n) z₀ + ε n * R n < r := by
    have := (tendsto_iff_dist_tendsto_zero.1 hc).add hεR
    rw [add_zero] at this
    exact this.eventually (gt_mem_nhds hr)
  refine ⟨c, ε, R, hcH, hε, hc, hε0, hR, ?_⟩
  filter_upwards [hev, hball] with n hn hbn
  refine ⟨hn.1, fun y hy hyc ↦ ⟨hrU ?_, hn.2 y hy (by rwa [dist_eq_norm])⟩⟩
  rw [mem_ball]
  linarith [dist_triangle y (c n) z₀, dist_eq_norm y (c n)]

/-- **Bubbling up to the boundary: a plane or a half-plane.** Let `J` be smooth on an open set `W`
containing a compact set `K`, with `J(x)² = -1` on `K`, and let `L` be a subspace of half the
dimension of `V` such that `J(p)` maps `L` into `Lᗮ` for every `p ∈ L ∩ W`. Let `uₙ` be solutions
of `∂ₜu = J(u) ∂ₛu` on `{0 ≤ im z} ∩ U`, `U ⊆ ℂ` open, `C¹` up to the real axis, mapping the real
points of `U` into `L` and `{0 ≤ im z} ∩ U` into `K`, whose derivatives within the closed upper
half-plane blow up at points `zₙ` of the closed upper half-plane tending to `z₀ ∈ U`. Then there
are a subsequence `φ`, centres `cₙ → z₀`, scales `εₙ > 0` with `εₙ → 0`, and a map `v` such that
one of the following holds.

* **A plane bubble.** The heights `im cₙ / εₙ` tend to infinity, and the rescaled maps
  `w ↦ u_{φ n}(cₙ + εₙ w)` converge with all their derivatives, locally uniformly on `ℂ`, to `v`,
  which is smooth, `J`-holomorphic, with values in `K`, `‖dv(0)‖ = 1` and `‖dv‖ ≤ 2`.
* **A half-plane bubble.** The point `z₀` and the centres `cₙ` are real, and the rescaled maps
  converge with all their derivatives, locally uniformly on the closed upper half-plane up to the
  real axis, to `v`, which is smooth there, `J`-holomorphic, with values in `K`, boundary values
  in `L`, `‖dv(w₀)‖ = 1` at some point `w₀` and `‖dv‖ ≤ 2`.

Derivatives on the closed upper half-plane are taken within it. In both cases the bubble is not
constant. -/
theorem exists_plane_or_halfPlane_of_tendsto_norm_fderivWithin (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ∞ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hLV : finrank ℝ V = 2 * finrank ℝ L)
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, inner ℝ v (J p w) = 0)
    {U : Set ℂ} (hU : IsOpen U) {u : ℕ → ℂ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) ({z | 0 ≤ z.im} ∩ U))
    (hCR : ∀ n, ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U, fderivWithin ℝ (u n) {z | 0 ≤ z.im} y I =
      J (u n y) (fderivWithin ℝ (u n) {z | 0 ≤ z.im} y 1))
    (huL : ∀ n, ∀ y ∈ U, y.im = 0 → u n y ∈ L) (huK : ∀ n, MapsTo (u n) ({z | 0 ≤ z.im} ∩ U) K)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, 0 ≤ (z n).im) (hz₀ : z₀ ∈ U)
    (hzz₀ : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦ ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} (z n)‖) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℂ) (ε : ℕ → ℝ) (v : ℂ → V), StrictMono φ ∧ (∀ n, 0 < ε n) ∧
      Tendsto c atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
      ((Tendsto (fun n ↦ (c n).im / ε n) atTop atTop ∧ ContDiff ℝ ∞ v ∧ (∀ w, v w ∈ K) ∧
          (∀ w, fderiv ℝ v w I = J (v w) (fderiv ℝ v w 1)) ∧ ‖fderiv ℝ v 0‖ = 1 ∧
          (∀ w, ‖fderiv ℝ v w‖ ≤ 2) ∧
          ∀ i : ℕ, TendstoLocallyUniformly
            (fun n ↦ iteratedFDeriv ℝ i (fun w ↦ u (φ n) (c n + ε n • w)))
            (iteratedFDeriv ℝ i v) atTop) ∨
        (z₀.im = 0 ∧ (∀ n, (c n).im = 0) ∧ ContDiffOn ℝ ∞ v {z | 0 ≤ z.im} ∧
          MapsTo v {z | 0 ≤ z.im} K ∧ (∀ s : ℝ, v s ∈ L) ∧
          (∀ y ∈ {z : ℂ | 0 ≤ z.im}, fderivWithin ℝ v {z | 0 ≤ z.im} y I =
            J (v y) (fderivWithin ℝ v {z | 0 ≤ z.im} y 1)) ∧
          (∃ w₀ ∈ {z : ℂ | 0 ≤ z.im}, ‖fderivWithin ℝ v {z | 0 ≤ z.im} w₀‖ = 1) ∧
          (∀ y ∈ {z : ℂ | 0 ≤ z.im}, ‖fderivWithin ℝ v {z | 0 ≤ z.im} y‖ ≤ 2) ∧
          ∀ i : ℕ, TendstoLocallyUniformlyOn
            (fun n ↦ iteratedFDerivWithin ℝ i (fun w ↦ u (φ n) (c n + ε n • w)) {z | 0 ≤ z.im})
            (iteratedFDerivWithin ℝ i v {z | 0 ≤ z.im}) atTop {z | 0 ≤ z.im})) := by
  obtain ⟨c, ε, R, hcH, hε, hc, hε0, hR, hev⟩ :=
    exists_rescale_of_tendsto_norm_fderivWithin hU hu hz hz₀ hzz₀ hblow
  -- Either the heights `im cₙ / εₙ` are frequently bounded, or they tend to infinity.
  by_cases hb : ∃ B, ∃ᶠ n in atTop, (c n).im / ε n ≤ B
  · -- A subsequence of heights converges: the bubble is a half-plane.
    obtain ⟨B, hB⟩ := hb
    obtain ⟨ψ, hψ, hψB⟩ := extraction_of_frequently_atTop hB
    obtain ⟨h₀, hh₀, χ, hχ, hh⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).tendsto_subseq
      (x := fun n ↦ (c (ψ n)).im / ε (ψ n)) fun n ↦ ⟨div_nonneg (hcH _) (hε _).le, hψB n⟩
    have hψχ : StrictMono (ψ ∘ χ) := hψ.comp hχ
    obtain ⟨φ, v, hφ, hv, hvK, hvL, hvCR, hv1, hv2, hconv⟩ := exists_halfPlane_bubble hW hJ hK
      hKW hJsq hLV hJL hU (fun n ↦ hu _) (fun n ↦ hCR _) (fun n ↦ huL _) (fun n ↦ huK _)
      (c := c ∘ ψ ∘ χ) (ε := ε ∘ ψ ∘ χ) (R := R ∘ ψ ∘ χ) (fun n ↦ hcH _) (fun n ↦ hε _) hh
      (hR.comp hψχ.tendsto_atTop) (hψχ.tendsto_atTop.eventually hev)
    have hsub : Tendsto (ψ ∘ χ ∘ φ) atTop atTop := (hψχ.comp hφ).tendsto_atTop
    -- The point `z₀` is real, since `im cₙ = εₙ (im cₙ / εₙ) → 0 · h₀`.
    have hz₀ : z₀.im = 0 := by
      rw [← zero_mul h₀]
      refine tendsto_nhds_unique ((continuous_im.tendsto _).comp (hc.comp hψχ.tendsto_atTop))
        (((hε0.comp hψχ.tendsto_atTop).mul hh).congr fun n ↦ ?_)
      exact mul_div_cancel₀ _ (hε _).ne'
    refine ⟨ψ ∘ χ ∘ φ, fun n ↦ ((c ((ψ ∘ χ ∘ φ) n)).re : ℂ), ε ∘ ψ ∘ χ ∘ φ, v, hψχ.comp hφ,
      fun n ↦ hε _, ?_, hε0.comp hsub, Or.inr ⟨hz₀, fun n ↦ ofReal_im _, hv, hvK, hvL, hvCR,
      ⟨(h₀ : ℂ) * I, by simpa using hh₀.1, hv1⟩, hv2, hconv⟩⟩
    have hre := (continuous_ofReal.tendsto _).comp ((continuous_re.tendsto _).comp (hc.comp hsub))
    rwa [show ((z₀.re : ℝ) : ℂ) = z₀ from Complex.ext (by simp) (by simp [hz₀])] at hre
  · -- The heights tend to infinity: the bubble is a plane.
    have hh : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop := tendsto_atTop.2 fun B ↦
      (not_frequently.1 fun h ↦ hb ⟨B, h⟩).mono fun _ hn ↦ (not_le.1 hn).le
    obtain ⟨φ, v, hφ, hv, hvK, hvCR, hv1, hv2, hconv⟩ :=
      exists_plane_bubble hW hJ hK hKW hJsq hLV hJL hU hu hCR huL huK hε hh hR hev
    exact ⟨φ, c ∘ φ, ε ∘ φ, v, hφ, fun n ↦ hε _, hc.comp hφ.tendsto_atTop,
      hε0.comp hφ.tendsto_atTop, Or.inl ⟨hh.comp hφ.tendsto_atTop, hv, hvK, hvCR, hv1, hv2,
        hconv⟩⟩

end TauCeti
