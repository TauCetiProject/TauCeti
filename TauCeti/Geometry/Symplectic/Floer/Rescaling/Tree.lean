/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Level
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The bubble tree at a bubbling point

Let `uₙ` be Floer solutions on a disc `B_ρ(z₀)` in a closed manifold `M` whose energy concentrates
a mass `m > 0` at `z₀`. Gromov compactness attaches to `z₀` a finite tree of pseudoholomorphic
spheres, for the structure `J₀ = J(z₀, ·)` frozen at `z₀`, found by rescaling the solutions there,
level by level. This file builds that tree, along a single subsequence of the solutions.

The solutions may belong to a family of Floer data over a parameter window: `uₙ` solves the Floer
equation for the data `K_{s,p}`, `K_{t,p}`, `J_p` at a parameter `pₙ`, with `pₙ → p₀`, as for the
members of the parameter families of the pair-of-pants product. The spheres of the tree are then
holomorphic for the structure `J₀ = J_{p₀}(z₀, ·)` frozen at the limit parameter, and the energies
recorded by the tree are those of the data of each `uₙ`: levels and trees
(`TauCeti.SmoothTwoForm.IsBubbleLevel`, `TauCeti.SmoothTwoForm.IsBubbleTree`) take the data
`K_{s,n}`, `K_{t,n}` of the `n`-th map as a sequence. Fixed data are a constant sequence.

**A level** (`TauCeti.SmoothTwoForm.IsBubbleLevel`). Let `w ↦ uₙ(sₙ + εₙ w)` be rescalings of the
solutions concentrating a mass at a point `w₀` of the rescaled plane. A level at `w₀` consists of
scales `ε'ₙ → 0⁺` and centres `s'ₙ → w₀` of the rescaled plane, a finite set `Z` of bubbling
points, a map `v` of the plane with a limit `q` at infinity, and masses `m'` on `Z`, such that,
for the composed rescalings `u'ₙ(w) = uₙ(sₙ + εₙ s'ₙ + εₙ ε'ₙ w)`,

* eventually, the energy of `uₙ` over the disc of radius `εₙ ε'ₙ` about `sₙ + εₙ s'ₙ`, which
  `u'ₙ` reads as the unit disc, is a fixed amount `a` (the normalisation of the soft rescaling);
* `v` is a finite-area `J₀`-holomorphic sphere: it is `C¹` and `J₀`-holomorphic on the plane, its
  area density is integrable, and its expression `y ↦ v(y⁻¹)` in the chart at infinity, filled
  with `q` at `0`, is smooth and `J₀`-holomorphic near `0`;
* off `Z` the maps `u'ₙ` converge to `v` locally uniformly through `e`, and with their derivatives
  in every chart;
* at `z ∈ Z`, for small `r > 0`, the energies of `uₙ` over the discs of radius `εₙ ε'ₙ r` about
  `sₙ + εₙ s'ₙ + εₙ ε'ₙ z` converge to `m' z` plus the area of `v` over `B_r(z)`.

The last condition is the concentration of the mass `m' z` at the point `z` of the plane rescaled
by `w ↦ sₙ + εₙ s'ₙ + εₙ ε'ₙ w`, in the form from which the next level at `z` is built.

**One level** (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleLevel`).
There is a threshold `δ > 0`, depending on the data near `p₀` and `z₀` and not on the level or
the parameters, such that
whenever the rescalings concentrate a mass `m` at `w₀` and `0 < a < m` with `m - a < δ`, a
subsequence carries a level at `w₀` normalised by `a` whose masses satisfy `δ ≤ m' z ≤ a`. It
combines the two constructions of `TauCeti.Geometry.Symplectic.Floer.Rescaling.Level` on the same
soft rescaling (all in the namespace `TauCeti.SmoothTwoForm`): the level on the window `B_3(0)`
(`IsNondegenerate.exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball_add_smul`), which
carries the masses, and the convergence on the whole plane to a sphere
(`IsNondegenerate.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq_parametric`), which
applies because the annuli about the composed centres carry less than `δ`
(`IsNondegenerate.eventually_setIntegral_ball_sdiff_ball_lt`). The map of the level is the limit
on the window inside `B_3(0)` and the sphere outside it. The bubbling points of the sphere lie in
the closed unit disc, so on the annulus `B_3(0) \ closedBall 0 1` both maps are limits of the same
rescalings away from the finitely many bubbling points of the window, where they therefore agree,
and by continuity they agree on the whole annulus.

**The tree** (`TauCeti.SmoothTwoForm.IsBubbleTree`,
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree`). A bubble tree with
mass gap `η` at `w₀` is a level at `w₀`, normalised by an energy `a > 0` with `m ≤ a + η`, whose
masses satisfy `η ≤ m' z ≤ m - η`, together with a bubble tree at every bubbling point `z` of the
level, for the composed centres and scales and the mass `m' z`. Being an inductive proposition
whose levels have finitely many bubbling points, a bubble tree is finite, and the mass drops by at
least `η` from a level to the next, so its depth is at most `m / η`. Its leaves are the levels
without bubbling points, along which the composed rescalings converge on the whole plane. For
every mass gap `0 < η ≤ δ / 2`, every concentration of a mass `m > 0` carries a bubble tree with
mass gap `η` along a subsequence: at each level the part of the mass kept in the unit disc is
`a = m - min η (m / 2)`, so the masses of the next level lie between `δ` and `m - η`, the
construction is repeated at each bubbling point by induction on `⌈m / η⌉`, and the subsequences
of the finitely many children are merged with `TauCeti.extraction_forall_mem_finset`. At a bubbling
point of the solutions themselves this is
`IsNondegenerate.exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball`, in the
namespace `TauCeti.SmoothTwoForm`. When the energy concentrates masses at the points of a finite
set, as at the bubbling points of Gromov–Floer compactness over a parameter window, one
subsequence carries a bubble tree at each of them, for the structure frozen there at the limit
parameter (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_strictMono_forall_mem_exists_isBubbleTree_parametric`), with mass gaps below prescribed
positive bounds: each tree is built on a closed disc about its point that meets the set only there,
and the subsequences of the finitely many points are merged. When the data are read on an open set
`W ⊇ {p₀} × Z` rather than on a product, the tube lemma first gives a product inside `W` about the
limit parameter and the set
(`exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset`, in the
same namespace). For fixed data this is
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree`.

The tree records the spheres, the energies of the unit discs of the composed rescalings and the
masses at their bubbling points. It does not record which levels are constant (ghost) spheres, that
no energy is lost on the necks between consecutive levels, or that the bubbles are attached at their
bubbling points. For fixed data and a small mass gap the last two hold. No energy is lost at a level
whose neck to its parent carries little energy: the mass of the parent's bubbling point is the area
of the sphere of the level plus the masses of its own bubbling points
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_integral_add_sum_of_isBubbleLevel`,
in `TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree.Energy`). Such a level is attached to its
parent at the bubbling point, and a bubble tree of small mass gap is a tree of spheres connected to
each other and to the limit at the bubbling point (`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`, in
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree.Attachment`).

## Main definitions

* `TauCeti.SmoothTwoForm.IsBubbleLevel`: a level of the bubble tree at a point of a rescaled plane.
* `TauCeti.SmoothTwoForm.IsBubbleTree`: a finite tree of such levels with a mass gap.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleLevel`: a concentration
  of mass carries a level along a subsequence.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree`: a concentration of
  mass carries a bubble tree along a subsequence.
* `IsNondegenerate.exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball`, in the
  namespace `TauCeti.SmoothTwoForm`: the same at a bubbling point of the solutions themselves.
* `IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_parametric`, in the namespace
  `TauCeti.SmoothTwoForm`: one subsequence of solutions of a family carries a bubble tree of small
  mass gap at every point of a finite set of bubbling points.
* `exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`: the same for data read on an open set
  containing `{p₀} × Z`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree`: the
  same for fixed data.
* `IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff`, in the
  namespace `TauCeti.SmoothTwoForm`: the same for Floer data on the whole plane, whose uniform
  tameness and bounds over compact sets of the domain are automatic on the compact manifold `M`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (the soft rescaling) and the proof of
  Theorem 5.3.1 (the induction on the levels of the bubble tree).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F]

/-! ### Levels -/

/-- **A level of the bubble tree.** Let `w ↦ uₙ(sₙ + εₙ w)` be rescalings of maps `uₙ`, and let
`w₀` be a point of the rescaled plane. A level at `w₀` with scales `ε'ₙ`, centres `s'ₙ`, bubbling
points `Z`, map `v`, point at infinity `q`, masses `m'` and normalisation `a` consists of:

* scales `ε'ₙ → 0⁺` and centres `s'ₙ → w₀` of the rescaled plane, normalised by `a`: eventually,
  the energy of `uₙ` over the disc of radius `εₙ ε'ₙ` about `sₙ + εₙ s'ₙ` is `a`;
* a finite-area `J₀`-holomorphic sphere `v`: `v` is `C¹` and `J₀`-holomorphic on the plane, with
  integrable area density, it has the limit `q` at infinity, and its expression `y ↦ v(y⁻¹)` in the
  chart at infinity, in complex coordinates, filled with `q` at `0`, is smooth and
  `J₀`-holomorphic on the disc `‖y‖ < 1 / 2`;
* off `Z`, the composed rescalings `u'ₙ(w) = uₙ(sₙ + εₙ s'ₙ + εₙ ε'ₙ w)` converge to `v` locally
  uniformly through `e`, and with their derivatives in every chart;
* at every `z ∈ Z` the mass `m' z` concentrates: for small `r > 0`, the energies of `uₙ` over the
  discs of radius `εₙ ε'ₙ r` about `sₙ + εₙ s'ₙ + εₙ ε'ₙ z` converge to `m' z` plus the area of `v`
  over `B_r(z)`.

The energy of `uₙ` is the one of its own Floer data `K_{s,n}`, `K_{t,n}`, which may depend on `n`,
as for the members of a family at a sequence of parameters; the area of `v` is its energy for the
zero perturbation. -/
structure IsBubbleLevel (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (u : ℕ → ℝ × ℝ → M) (s : ℕ → ℝ × ℝ)
    (ε : ℕ → ℝ) (w₀ : ℝ × ℝ) (ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ) (Z : Finset (ℝ × ℝ))
    (v : ℝ × ℝ → M) (q : M) (m' : ℝ × ℝ → ℝ) (a : ℝ) : Prop where
  /-- The scales of the level tend to `0⁺`. -/
  tendsto_scale : Tendsto ε' atTop (𝓝[>] 0)
  /-- The centres of the level tend to `w₀`. -/
  tendsto_center : Tendsto s' atTop (𝓝 w₀)
  /-- Eventually, the energy of `uₙ` over the composed unit disc, of radius `εₙ ε'ₙ` about
  `sₙ + εₙ s'ₙ`, is `a`. -/
  eventually_setIntegral_ball_eq : ∀ᶠ n in atTop,
    ∫ y in ball (s n + ε n • s' n) (ε n * ε' n), ω.floerEnergyDensity (Ks n) (Kt n) (u n) y = a
  /-- The map of the level is `C¹`. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v
  /-- The map of the level is `J₀`-holomorphic. -/
  isComplexLinearMap (y : ℝ × ℝ) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    (J₀.almostComplexStructureAt (v y))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap
  /-- The map of the level has integrable area density. -/
  integrable : Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v)
  /-- The map of the level tends to `q` at infinity. -/
  tendsto_cocompact : Tendsto v (cocompact (ℝ × ℝ)) (𝓝 q)
  /-- In the chart at infinity, the map of the level is smooth near `0`. -/
  contMDiffOn_inv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
    (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q)
    (Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹)
  /-- In the chart at infinity, the map of the level is `J₀`-holomorphic near `0`. -/
  isComplexLinearMap_inv : ∀ y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹,
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt
      (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) y).toLinearMap
  /-- Off the bubbling points, the composed rescalings converge to the map of the level. -/
  tendstoLocallyUniformlyOn : TendstoLocallyUniformlyOn
    (fun n ↦ e ∘ fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)) (e ∘ v) atTop (↑Z)ᶜ
  /-- Off the bubbling points, the derivatives of the composed rescalings in every chart converge
  to those of the map of the level. -/
  tendstoLocallyUniformlyOn_fderiv (α : M) : TendstoLocallyUniformlyOn
    (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
    (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)
  /-- Every bubbling point carries its mass. -/
  tendsto_setIntegral_ball : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto
    (fun n ↦ ∫ y in ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop
    (𝓝 (m' z + ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))

variable {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

section Sequence

variable {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}

/-- A level along a sequence is a level along every subsequence. -/
theorem IsBubbleLevel.comp_strictMono
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsBubbleLevel ω (Ks ∘ ψ) (Kt ∘ ψ) J₀ e (u ∘ ψ) (s ∘ ψ) (ε ∘ ψ) w₀ (ε' ∘ ψ) (s' ∘ ψ) Z v q m'
      a where
  tendsto_scale := h.tendsto_scale.comp hψ.tendsto_atTop
  tendsto_center := h.tendsto_center.comp hψ.tendsto_atTop
  eventually_setIntegral_ball_eq := hψ.tendsto_atTop.eventually h.eventually_setIntegral_ball_eq
  contMDiff := h.contMDiff
  isComplexLinearMap := h.isComplexLinearMap
  integrable := h.integrable
  tendsto_cocompact := h.tendsto_cocompact
  contMDiffOn_inv := h.contMDiffOn_inv
  isComplexLinearMap_inv := h.isComplexLinearMap_inv
  tendstoLocallyUniformlyOn := h.tendstoLocallyUniformlyOn.comp_tendsto hψ.tendsto_atTop
  tendstoLocallyUniformlyOn_fderiv α :=
    (h.tendstoLocallyUniformlyOn_fderiv α).comp_tendsto hψ.tendsto_atTop
  tendsto_setIntegral_ball z hz :=
    (h.tendsto_setIntegral_ball z hz).mono fun _ hr ↦ hr.comp hψ.tendsto_atTop

/-- The composed scales `εₙ ε'ₙ` of a level tend to `0⁺`, for eventually positive scales
`εₙ → ε₀`. -/
theorem IsBubbleLevel.tendsto_mul_scale
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {ε₀ : ℝ}
    (hε : ∀ᶠ n in atTop, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 ε₀)) :
    Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝[>] 0) :=
  tendsto_mul_nhdsGT_zero hε hε₀ h.tendsto_scale

/-- If `sₙ + εₙ w₀ → z₀` for scales `εₙ → ε₀`, the composed centres
`sₙ + εₙ s'ₙ + εₙ ε'ₙ z` of a level at `w₀` tend to `z₀` for every point `z` of the plane. -/
theorem IsBubbleLevel.tendsto_add_smul
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {ε₀ : ℝ} {z₀ : ℝ × ℝ}
    (hε₀ : Tendsto ε atTop (𝓝 ε₀)) (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀))
    (z : ℝ × ℝ) : Tendsto (fun n ↦ s n + ε n • s' n + (ε n * ε' n) • z) atTop (𝓝 z₀) := by
  have hk : Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝 0) := by
    simpa using hε₀.mul (tendsto_nhds_of_tendsto_nhdsWithin h.tendsto_scale)
  have h₁ := (tendsto_add_smul_of_tendsto_add_smul hε₀ hsw h.tendsto_center).add
    (hk.smul_const z)
  rwa [zero_smul, add_zero] at h₁

/-- Eventually, the closed square of radius `κₙ T` about the composed centre `cₙ = sₙ + εₙ s'ₙ` of a
level at `w₀` lies in the square of radius `εₙ r` about `sₙ + εₙ w₀`, for `r > 0`. -/
theorem IsBubbleLevel.eventually_closedBall_subset_ball
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hε : ∀ᶠ n in atTop, 0 < ε n) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, closedBall (s n + ε n • s' n) (ε n * ε' n * T) ⊆
      ball (s n + ε n • w₀) (ε n * r) := by
  have hlim : Tendsto (fun n ↦ ‖s' n - w₀‖ + ε' n * T) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n ↦ ‖s' n - w₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 h.tendsto_center
    simpa using h₁.add ((tendsto_nhds_of_tendsto_nhdsWithin h.tendsto_scale).mul_const T)
  filter_upwards [hε, hlim.eventually (gt_mem_nhds hr)] with n hεn hn y hy
  rw [mem_closedBall_iff_norm] at hy
  rw [mem_ball_iff_norm]
  have hcσ : ‖s n + ε n • s' n - (s n + ε n • w₀)‖ = ε n * ‖s' n - w₀‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hεn.le]
  calc ‖y - (s n + ε n • w₀)‖
      ≤ ‖y - (s n + ε n • s' n)‖ + ‖s n + ε n • s' n - (s n + ε n • w₀)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε n * (‖s' n - w₀‖ + ε' n * T) := by rw [hcσ]; nlinarith
    _ < ε n * r := by gcongr

/-- Every bubbling point `z` of a level carries its mass `m' z` in the form
`m' z + ∫_{B_r(z) \ {z}} f`, for the area density `f` of the map of the level: the form of a
concentration of mass from which a level at `z` is built. -/
theorem IsBubbleLevel.tendsto_setIntegral_ball_sdiff
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {z : ℝ × ℝ} (hz : z ∈ Z) :
    ∀ᶠ r in 𝓝[>] 0, Tendsto
      (fun n ↦ ∫ y in ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r),
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop
      (𝓝 (m' z + ∫ y in ball z r \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  filter_upwards [h.tendsto_setIntegral_ball z hz] with r hr
  rwa [setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton z))]

/-! ### Trees -/

/-- **A bubble tree with mass gap `η`.** Let `w ↦ uₙ(sₙ + εₙ w)` be rescalings of maps `uₙ`, `w₀`
a point of the rescaled plane and `m` a mass. A bubble tree at `w₀` of mass `m` with mass gap `η`
is a level at `w₀` (`TauCeti.SmoothTwoForm.IsBubbleLevel`), whose unit disc carries an energy
`a > 0` with `m ≤ a + η`, and whose masses satisfy `η ≤ m' z ≤ m - η` at its bubbling points `z`,
together with a bubble tree at each of them of mass `m' z`, for the rescalings
`w ↦ uₙ(sₙ + εₙ s'ₙ + εₙ ε'ₙ w)` composed with those of the level.

As an inductive proposition whose levels have finitely many bubbling points, a bubble tree is
finite; since the masses are at least `η` and drop by at least `η` from a level to the next, its
depth is at most `m / η`. -/
inductive IsBubbleTree (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (η : ℝ) (u : ℕ → ℝ × ℝ → M) :
    (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → ℝ → Prop
  /-- A bubble tree is a level whose unit disc keeps all but at most `η` of the mass and whose
  masses drop by at least `η`, with a bubble tree at each of its bubbling points. -/
  | intro {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} (ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ)
      (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (q : M) (m' : ℝ × ℝ → ℝ) (a : ℝ)
      (level : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
      (unit : 0 < a ∧ m ≤ a + η)
      (mass : ∀ z ∈ Z, η ≤ m' z ∧ m' z + η ≤ m)
      (child : ∀ z ∈ Z, IsBubbleTree ω Ks Kt J₀ e η u (fun n ↦ s n + ε n • s' n)
        (fun n ↦ ε n * ε' n) z (m' z)) :
      IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m

/-- A bubble tree along a sequence is a bubble tree along every subsequence. -/
theorem IsBubbleTree.comp_strictMono {η m : ℝ}
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsBubbleTree ω (Ks ∘ ψ) (Kt ∘ ψ) J₀ e η (u ∘ ψ) (s ∘ ψ) (ε ∘ ψ) w₀ m := by
  induction h with
  | intro ε' s' Z v q m' a hlevel hunit hmass _ ih =>
    exact .intro (ε' ∘ ψ) (s' ∘ ψ) Z v q m' a (hlevel.comp_strictMono hψ) hunit hmass ih

end Sequence

/-! ### Gluing a level from a disc and a sphere -/

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- Let `e` be continuous and injective, `w` continuous on `B_3(0)` and `v` continuous off
`closedBall 0 1`. If, through `e`, maps `gₙ` converge pointwise to `w` on `B_3(0)` off a finite
set `Z` and to `v` off `closedBall 0 1`, then `w` and `v` agree on the annulus
`B_3(0) \ closedBall 0 1`. -/
private theorem eq_of_tendsto_of_tendsto {g : ℕ → ℝ × ℝ → M}
    {w v : ℝ × ℝ → M} (hecont : Continuous e) (he_inj : Injective e)
    (hw : ContinuousOn w (ball 0 3)) (hv : ContinuousOn v (closedBall 0 1)ᶜ)
    (hgw : ∀ y ∈ ball (0 : ℝ × ℝ) 3 \ ↑Z, Tendsto (fun n ↦ e (g n y)) atTop (𝓝 (e (w y))))
    (hgv : ∀ y ∉ closedBall (0 : ℝ × ℝ) 1, Tendsto (fun n ↦ e (g n y)) atTop (𝓝 (e (v y))))
    {y : ℝ × ℝ} (hy : y ∈ ball (0 : ℝ × ℝ) 3) (hy₁ : y ∉ closedBall (0 : ℝ × ℝ) 1) : w y = v y :=
  -- The two continuous maps agree on the annulus minus the finite set `Z`, which is dense in it.
  he_inj (EqOn.of_subset_closure (f := e ∘ w) (g := e ∘ v)
    (s := ball (0 : ℝ × ℝ) 3 ∩ (closedBall 0 1)ᶜ ∩ (↑Z)ᶜ)
    (fun y hy ↦ tendsto_nhds_unique (hgw y ⟨hy.1.1, hy.2⟩) (hgv y hy.1.2))
    (hecont.comp_continuousOn (hw.mono inter_subset_left))
    (hecont.comp_continuousOn (hv.mono inter_subset_right)) inter_subset_left
    ((Set.Countable.dense_compl ℝ Z.countable_toSet).open_subset_closure_inter
      (isOpen_ball.inter isClosed_closedBall.isOpen_compl)) ⟨hy, hy₁⟩)

/-- **Gluing a disc and a sphere.** A `J₀`-holomorphic map `w` on `B_3(0)` with integrable area
density and a finite-area `J₀`-holomorphic sphere `v` off `closedBall 0 1` which agree on the
annulus `B_3(0) \ closedBall 0 1` glue to a finite-area `J₀`-holomorphic sphere `V` on the plane,
equal to `w` near every point of `B_3(0)` and to `v` near every point off `closedBall 0 1`. -/
private theorem exists_eventuallyEq_and_isSphere {w v : ℝ × ℝ → M} {q : M}
    (hwv : ∀ y ∈ ball (0 : ℝ × ℝ) 3, y ∉ closedBall (0 : ℝ × ℝ) 1 → w y = v y)
    (hwC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w (ball 0 3))
    (hwhol : ∀ y ∈ ball (0 : ℝ × ℝ) 3, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (w y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y).toLinearMap)
    (hwint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w) (ball 0 3))
    (hvC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (closedBall 0 1)ᶜ)
    (hvhol : ∀ y ∉ closedBall (0 : ℝ × ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (closedBall 0 1)ᶜ)
    (hq : Tendsto v (cocompact (ℝ × ℝ)) (𝓝 q))
    (hqC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q)
      (Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹))
    (hqhol : ∀ y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt
        (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) y).toLinearMap) :
    ∃ V : ℝ × ℝ → M, (∀ y ∈ ball (0 : ℝ × ℝ) 3, V =ᶠ[𝓝 y] w) ∧
      (∀ y ∉ closedBall (0 : ℝ × ℝ) 1, V =ᶠ[𝓝 y] v) ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 V ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (V y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) V y).toLinearMap) ∧
      Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) V) ∧
      Tendsto V (cocompact (ℝ × ℝ)) (𝓝 q) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
        (update (fun y ↦ V (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q)
        (Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹) ∧
      ∀ y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt
          (update (fun y ↦ V (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (update (fun y ↦ V (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) y).toLinearMap := by
  classical
  obtain ⟨V, hVw, hVv⟩ : ∃ V : ℝ × ℝ → M, (∀ y ∈ ball (0 : ℝ × ℝ) 3, V y = w y) ∧
      ∀ y ∉ closedBall (0 : ℝ × ℝ) 1, V y = v y := by
    refine ⟨fun y ↦ if y ∈ ball (0 : ℝ × ℝ) 3 then w y else v y,
      fun y hy ↦ by simp only [hy, ↓reduceIte], fun y hy ↦ ?_⟩
    by_cases h : y ∈ ball (0 : ℝ × ℝ) 3
    · simp only [h, ↓reduceIte, hwv y h hy]
    · simp only [h, ↓reduceIte]
  have hVw' (y : ℝ × ℝ) (hy : y ∈ ball (0 : ℝ × ℝ) 3) : V =ᶠ[𝓝 y] w :=
    eventually_of_mem (isOpen_ball.mem_nhds hy) hVw
  have hVv' (y : ℝ × ℝ) (hy : y ∉ closedBall (0 : ℝ × ℝ) 1) : V =ᶠ[𝓝 y] v :=
    eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy) hVv
  -- `B_3(0)` and the complement of `closedBall 0 1` cover the plane.
  have hcover (y : ℝ × ℝ) : y ∈ ball (0 : ℝ × ℝ) 3 ∨ y ∉ closedBall (0 : ℝ × ℝ) 1 :=
    (em (y ∈ closedBall (0 : ℝ × ℝ) 1)).imp (fun h ↦ closedBall_subset_ball (by norm_num) h) id
  -- In the chart at infinity `V` is `v`.
  have hinv (y : ℝ × ℝ) (hy : y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹) :
      update (fun y ↦ V (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y =
        update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y := by
    rcases eq_or_ne y 0 with rfl | hy₀
    · rw [update_self, update_self]
    · rw [update_of_ne hy₀, update_of_ne hy₀]
      exact hVv _ (Complex.realChart_inv_notMem_closedBall hy₀ (by simpa using hy))
  have hDo : IsOpen (Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹) :=
    isOpen_ball.preimage Complex.equivRealProdCLM.symm.continuous
  refine ⟨V, hVw', hVv', fun y ↦ (hcover y).elim
      (fun hy ↦ (hwC.contMDiffAt (isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq (hVw' y hy))
      fun hy ↦ (hvC.contMDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds
        hy)).congr_of_eventuallyEq (hVv' y hy),
    fun y ↦ (hcover y).elim
      (fun hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hVw' y hy) (hwhol y hy))
      fun hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hVv' y hy) (hvhol y hy),
    ?_, hq.congr' (eventually_of_mem (isCompact_closedBall (0 : ℝ × ℝ) 1).compl_mem_cocompact
      fun y hy ↦ (hVv y hy).symm), hqC.congr hinv, fun y hy ↦
      ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
        (eventually_of_mem (hDo.mem_nhds hy) hinv) (hqhol y hy)⟩
  -- The area density is integrable on `B_3(0)` and off `closedBall 0 1`.
  rw [← integrableOn_univ]
  refine ((hwint.congr_fun (fun y hy ↦ (ω.floerEnergyDensity_congr_of_eventuallyEq _ _
    (hVw' y hy)).symm) measurableSet_ball).union (hvint.congr_fun (fun y hy ↦
      (ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hVv' y hy)).symm)
        measurableSet_closedBall.compl)).mono_set fun y _ ↦ hcover y

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- **Gluing convergence on a disc and off a disc.** If maps `Gₙ` converge in `C¹` to `w` on
`B_3(0) \ Z` and to `v` off `closedBall 0 1` (through `e`, and with their derivatives in every
chart), they converge in the same sense, off `Z`, to a continuous map `V` equal to `w` near every
point of `B_3(0)` and to `v` near every point off `closedBall 0 1`. -/
private theorem tendstoLocallyUniformlyOn_compl_of_eventuallyEq {G : ℕ → ℝ × ℝ → M}
    {w v V : ℝ × ℝ → M} (hVw : ∀ y ∈ ball (0 : ℝ × ℝ) 3, V =ᶠ[𝓝 y] w)
    (hVv : ∀ y ∉ closedBall (0 : ℝ × ℝ) 1, V =ᶠ[𝓝 y] v) (hV : Continuous V)
    (hw : TendstoLocallyUniformlyOn (fun n ↦ e ∘ G n) (e ∘ w) atTop (ball 0 3 \ ↑Z))
    (hwd : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ G n))
      (fderiv ℝ (extChartAt I α ∘ w)) atTop ((ball 0 3 \ ↑Z) ∩ w ⁻¹' (extChartAt I α).source))
    (hv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ G n) (e ∘ v) atTop (closedBall 0 1)ᶜ)
    (hvd : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ G n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop ((closedBall 0 1)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) :
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ G n) (e ∘ V) atTop (↑Z)ᶜ ∧
      ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ G n))
        (fderiv ℝ (extChartAt I α ∘ V)) atTop ((↑Z)ᶜ ∩ V ⁻¹' (extChartAt I α).source) := by
  have hcover (y : ℝ × ℝ) : y ∈ ball (0 : ℝ × ℝ) 3 ∨ y ∉ closedBall (0 : ℝ × ℝ) 1 :=
    (em (y ∈ closedBall (0 : ℝ × ℝ) 1)).imp (fun h ↦ closedBall_subset_ball (by norm_num) h) id
  have hZo : IsOpen (ball (0 : ℝ × ℝ) 3 \ ↑Z) := isOpen_ball.sdiff Z.finite_toSet.isClosed
  refine ⟨(hw.congr_right fun y hy ↦ by simp only [comp_apply, (hVw y hy.1).eq_of_nhds]).union hZo
    isClosed_closedBall.isOpen_compl (hv.congr_right fun y hy ↦ by
      simp only [comp_apply, (hVv y hy).eq_of_nhds]) |>.mono fun y hy ↦
        (hcover y).imp (fun h ↦ ⟨h, hy⟩) id, fun α ↦ ?_⟩
  have hso : IsOpen (V ⁻¹' (extChartAt I α).source) :=
    (isOpen_extChartAt_source α).preimage hV
  -- On each piece, the chart derivatives of `V` are those of `w` and of `v`.
  refine (TendstoLocallyUniformlyOn.union (hZo.inter hso)
    (isClosed_closedBall.isOpen_compl.inter hso) ?_ ?_).mono fun y hy ↦
      (hcover y).imp (fun h ↦ ⟨⟨h, hy.1⟩, hy.2⟩) fun h ↦ ⟨h, hy.2⟩
  · refine ((hwd α).mono fun y (hy : y ∈ (ball 0 3 \ (Z : Set (ℝ × ℝ))) ∩
        V ⁻¹' (extChartAt I α).source) ↦ ⟨hy.1, ?_⟩).congr_right fun y hy ↦
      ((hVw y hy.1.1).fun_comp (extChartAt I α)).fderiv_eq.symm
    rw [mem_preimage, ← (hVw y hy.1.1).eq_of_nhds]
    exact hy.2
  · refine ((hvd α).mono fun y (hy : y ∈ (closedBall 0 1)ᶜ ∩ V ⁻¹' (extChartAt I α).source) ↦
      ⟨hy.1, ?_⟩).congr_right fun y hy ↦ ((hVv y hy.1).fun_comp (extChartAt I α)).fderiv_eq.symm
    rw [mem_preimage, ← (hVv y hy.1).eq_of_nhds]
    exact hy.2

/-! ### Constructing the levels and the tree -/

section Construction

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]

namespace IsNondegenerate

section Parametric

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Ks Kt : P → ℝ × ℝ → M → ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **One level of the bubble tree is a sphere carrying the masses of its bubbling points.** Let
`ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, and let the family of Floer
data `J_p`, `K_{s,p}`, `K_{t,p}` satisfy the hypotheses of
`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete` near `p₀` and
`closedBall z₀ ρ`, with the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter and at `z₀`
equal to a smooth almost complex structure `J₀`. There is a threshold `δ > 0` with the following
property.

Let `uₙ` be smooth solutions on `B_ρ(z₀)` of the Floer equation for the data at parameters
`pₙ → p₀`, with integrable energy densities of integral at most `A`. Let `w ↦ uₙ(sₙ + εₙ w)` be
rescalings of them, with eventually positive scales `εₙ → ε₀` and `sₙ + εₙ w₀ → z₀`, whose energy
concentrates a mass `m` at the point `w₀` of the rescaled plane: for small `r > 0` the energies of
`uₙ` over the discs `B_{εₙ r}(sₙ + εₙ w₀)` converge to `m + ∫_{B_r(w₀) \ {w₀}} f`, for a function
`f` integrable on `B_{ρ₁}(w₀) \ {w₀}`, `ρ₁ > 0`. Let `0 < a < m` with `m - a < δ`. Then along a
subsequence `φ` the rescalings carry a level at `w₀` (`TauCeti.SmoothTwoForm.IsBubbleLevel`)
normalised by `a`, for the energies of the data at the parameters `p_{φ n}`: eventually the
composed unit discs carry the energy `a`, and the composed rescalings converge off a finite set `Z`
to a finite-area `J₀`-holomorphic sphere `v`, the points of `Z` carrying masses `m'` with
`δ ≤ m' z ≤ a`. -/
theorem exists_pos_forall_exists_isBubbleLevel
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄
      ⦃A m a ε₀ ρ₁ : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀) →
      0 < ρ₁ → IntegrableOn f (ball w₀ ρ₁ \ {w₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball w₀ r \ {w₀}, f y))) →
      0 < a → a < m → m - a < δ →
      ∃ (φ : ℕ → ℕ) (ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (q : M)
        (m' : ℝ × ℝ → ℝ), StrictMono φ ∧
        IsBubbleLevel ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e (u ∘ φ) (s ∘ φ)
          (ε ∘ φ) w₀ ε' s' Z v q m' a ∧
        ∀ z ∈ Z, δ ≤ m' z ∧ m' z ≤ a := by
  obtain ⟨δw, hδw, hwin⟩ :=
    hω.exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball_add_smul he he_inj hW hC hρ
      three_pos hCW hJ hXs hXt hJt hc hJc hBs hBt J₀ hJ₀
  obtain ⟨δs, hδs, hsph⟩ :=
    hω.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq_parametric he he_inj hW hC hρ hCW
      hJ hXs hXt hJt hc hJc hBs hBt J₀ hJ₀
  refine ⟨min δw δs, lt_min hδw hδs, fun p u s ε w₀ A m a ε₀ ρ₁ f hu hfl hint hA hp hε hε₀ hsw hρ₁
    hf hm ha ham hmδ ↦ ?_⟩
  -- Eventually the parameters lie in `C`, where the data are tame.
  have hJtn : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      (hω.symplecticFormAt x).Tames (J (p n) z x) := (hp.eventually hC).mono fun n hn ↦ hJt _ hn
  -- The level on the window `B_3(0)`, which carries the masses.
  obtain ⟨ε', s', φ₁, Z, w, m', hε', hs', hunit, hφ₁, hZ, hm', hwC, hwhol, hwint, hwconv, hwd,
    hwmass, -⟩ := hwin hu hfl hint hA hp hε hε₀ hsw hρ₁ hf hm ha ham
  -- Along a further subsequence the same rescalings converge on the whole plane to a sphere,
  -- since the annuli about the composed centres carry less than `δ`.
  have hφ₁t := hφ₁.tendsto_atTop
  obtain ⟨φ₂, Zs, v, q, hφ₂, hZs, -, hvC, hvconv, -, hvd, hvhol, hvint, -, hq, hqC, hqhol⟩ :=
    hsph (p := p ∘ φ₁) (u := u ∘ φ₁) (ε := fun n ↦ ε (φ₁ n) * ε' (φ₁ n))
      (s := fun n ↦ s (φ₁ n) + ε (φ₁ n) • s' (φ₁ n)) (fun _ ↦ hu _) (fun _ ↦ hfl _)
      (fun _ ↦ hint _) (fun _ ↦ hA _) (hp.comp hφ₁t)
      ((tendsto_mul_nhdsGT_zero hε hε₀ hε').comp hφ₁t)
      ((tendsto_add_smul_of_tendsto_add_smul hε₀ hsw hs').comp hφ₁t) fun R ↦ hφ₁t.eventually
        (hω.eventually_setIntegral_ball_sdiff_ball_lt (J := fun n ↦ J (p n))
          (Ks := fun n ↦ Ks (p n)) (Kt := fun n ↦ Kt (p n)) hρ hJtn (.of_forall hfl)
          (.of_forall hint) hε hε₀ hsw hρ₁ hf hm hε' hs' hunit (hmδ.trans_le (min_le_right _ _)) R)
  have hφ₂t := hφ₂.tendsto_atTop
  have hwconv' := hwconv.comp_tendsto hφ₂t
  have hZsc : (closedBall (0 : ℝ × ℝ) 1)ᶜ ⊆ (↑Zs)ᶜ := compl_subset_compl.2 hZs
  -- The map of the level is the limit on the window inside `B_3(0)` and the sphere outside: on the
  -- annulus between, both are limits of the same rescalings.
  have hwC1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w (ball 0 3) := hwC.of_le (by norm_cast)
  obtain ⟨V, hVw, hVv, hVC, hVhol, hVint, hVq, hVqC, hVqhol⟩ :=
    exists_eventuallyEq_and_isSphere (fun y hy hy₁ ↦ eq_of_tendsto_of_tendsto
      (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj hwC1.continuousOn
      (hvC.continuousOn.mono hZsc) (fun y hy ↦ hwconv'.tendsto_at hy)
      (fun y hy ↦ hvconv.tendsto_at (hZsc hy)) hy hy₁) hwC1
      (fun y hy ↦ hJ₀ (w y) ▸ hwhol y hy) hwint (hvC.mono hZsc) (fun y hy ↦ hvhol y (hZsc hy))
      (hvint.mono_set hZsc) hq hqC hqhol
  obtain ⟨hVconv, hVd⟩ := tendstoLocallyUniformlyOn_compl_of_eventuallyEq
    (G := fun n w ↦ u (φ₁ (φ₂ n)) (s (φ₁ (φ₂ n)) + ε (φ₁ (φ₂ n)) • s' (φ₁ (φ₂ n)) +
      (ε (φ₁ (φ₂ n)) * ε' (φ₁ (φ₂ n))) • w)) hVw hVv hVC.continuous hwconv'
    (fun α ↦ (hwd α).comp_tendsto hφ₂t) (hvconv.mono hZsc)
    fun α ↦ (hvd α).mono fun y hy ↦ ⟨hZsc hy.1, hy.2⟩
  refine ⟨φ₁ ∘ φ₂, ε' ∘ φ₁ ∘ φ₂, s' ∘ φ₁ ∘ φ₂, Z, V, q, m', hφ₁.comp hφ₂,
    ⟨hε'.comp (hφ₁t.comp hφ₂t), hs'.comp (hφ₁t.comp hφ₂t), (hφ₁t.comp hφ₂t).eventually hunit,
      hVC, hVhol, hVint, hVq, hVqC, hVqhol, hVconv, hVd, fun z hz ↦ ?_⟩,
    fun z hz ↦ ⟨(min_le_left _ _).trans (hm' z hz).1, (hm' z hz).2⟩⟩
  -- For small `r` the disc `B_r(z)` lies in `B_3(0)`, where the map of the level is the limit on
  -- the window.
  obtain ⟨r₀, hr₀, hr₀3⟩ := Metric.isOpen_iff.1 isOpen_ball z (hZ hz)
  filter_upwards [hwmass z hz, Ioo_mem_nhdsGT hr₀] with r hr hrr
  rw [setIntegral_congr_fun measurableSet_ball fun y hy ↦
    ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hVw y (hr₀3 (ball_subset_ball hrr.2.le hy)))]
  exact hr.comp hφ₂t

/-- **The bubble tree at a concentration of mass, for a family of data.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, and let the family of Floer data
`J_p`, `K_{s,p}`, `K_{t,p}` satisfy the hypotheses of
`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete` near `p₀` and
`closedBall z₀ ρ`, with the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter and at `z₀`
equal to a smooth almost complex structure `J₀`. There is `η₀ > 0` such that every mass gap
`0 < η ≤ η₀` has the following property.

Let `uₙ` be smooth solutions on `B_ρ(z₀)` of the Floer equation for the data at parameters
`pₙ → p₀`, with integrable energy densities of integral at most `A`. Let `w ↦ uₙ(sₙ + εₙ w)` be
rescalings of them, with eventually positive scales `εₙ → ε₀` and `sₙ + εₙ w₀ → z₀`, whose energy
concentrates a mass `m > 0` at the point `w₀` of the rescaled plane: for small `r > 0` the energies
of `uₙ` over the discs `B_{εₙ r}(sₙ + εₙ w₀)` converge to `m + ∫_{B_r(w₀) \ {w₀}} f`, for a
function `f` integrable on `B_{ρ₁}(w₀) \ {w₀}`, `ρ₁ > 0`. Then along a subsequence `φ` the
rescalings carry a bubble tree at `w₀` of mass `m` with mass gap `η`
(`TauCeti.SmoothTwoForm.IsBubbleTree`), for the energies of the data at the parameters `p_{φ n}`:
a finite tree of finite-area `J₀`-holomorphic spheres, to which the successively composed
rescalings converge off the bubbling points of each level, the composed unit disc of each level
eventually carrying all but at most `η` of its mass, and the masses of the bubbling points being at
least `η` and dropping by at least `η` from a level to the next. -/
theorem exists_pos_forall_exists_isBubbleTree
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ η₀ > 0, ∀ η ∈ Ioc 0 η₀,
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄
      ⦃A m ε₀ ρ₁ : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀) →
      0 < ρ₁ → IntegrableOn f (ball w₀ ρ₁ \ {w₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball w₀ r \ {w₀}, f y))) →
      0 < m → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        IsBubbleTree ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η (u ∘ φ) (s ∘ φ)
          (ε ∘ φ) w₀ m := by
  obtain ⟨δ, hδ, hlevel⟩ := exists_pos_forall_exists_isBubbleLevel hω he he_inj hW hC hρ hCW hJ
    hXs hXt hJt hc hJc hBs hBt hJ₀
  refine ⟨δ / 2, half_pos hδ, fun η hη p u s ε w₀ A m ε₀ ρ₁ f hu hfl hint hA hp hε hε₀ hsw hρ₁ hf
    hm hm₀ ↦ ?_⟩
  obtain ⟨hη₀, hηδ⟩ := hη
  -- Induction on a bound `N η` of the mass, which drops by `η` from a level to the next.
  obtain ⟨N, hmN⟩ : ∃ N : ℕ, m ≤ N * η := ⟨⌈m / η⌉₊, (div_le_iff₀ hη₀).1 (Nat.le_ceil _)⟩
  induction N generalizing p u s ε w₀ m ε₀ ρ₁ f with
  | zero => exact (hm₀.not_ge (by simpa using hmN)).elim
  | succ N ih =>
    -- The level at `w₀` keeps the part `m - min η (m / 2)` of the mass in the unit disc.
    obtain ⟨φ, ε', s', Z, v, q, m', hφ, hL, hZm⟩ := hlevel hu hfl hint hA hp hε hε₀ hsw hρ₁ hf hm
      (a := m - min η (m / 2)) (by linarith [min_le_right η (m / 2)])
      (by linarith [lt_min hη₀ (half_pos hm₀)])
      (by linarith [min_le_left η (m / 2)])
    -- Its masses lie between `δ` and `m - η`.
    have hmass (z : ℝ × ℝ) (hz : z ∈ Z) : η ≤ m' z ∧ m' z + η ≤ m := by
      obtain ⟨h₁, h₂⟩ := hZm z hz
      refine ⟨by linarith, ?_⟩
      rcases min_cases η (m / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    -- The concentration at each bubbling point is of the form assumed, for the composed centres
    -- and scales, so the induction hypothesis applies there along every further subsequence.
    rw [Nat.cast_succ, add_mul, one_mul] at hmN
    have hchild (z : ℝ × ℝ) (hz : z ∈ Z) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
        ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ IsBubbleTree ω (fun n ↦ Ks (p (φ ((ψ ∘ ψ') n))))
          (fun n ↦ Kt (p (φ ((ψ ∘ ψ') n)))) J₀ e η (u ∘ φ ∘ (ψ ∘ ψ'))
          ((fun n ↦ s (φ n) + ε (φ n) • s' n) ∘ (ψ ∘ ψ'))
          ((fun n ↦ ε (φ n) * ε' n) ∘ (ψ ∘ ψ')) z (m' z) := by
      have hL' := hL.comp_strictMono hψ
      have hφψ := (hφ.comp hψ).tendsto_atTop
      have hE := hL'.tendsto_mul_scale (hφψ.eventually hε) (hε₀.comp hφψ)
      exact ih (p := p ∘ φ ∘ ψ) (u := u ∘ φ ∘ ψ)
        (s := fun n ↦ s (φ (ψ n)) + ε (φ (ψ n)) • s' (ψ n))
        (ε := fun n ↦ ε (φ (ψ n)) * ε' (ψ n)) (w₀ := z) (m := m' z) (ε₀ := 0)
        (ρ₁ := 1) (f := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (fun _ ↦ hu _)
        (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hA _) (hp.comp hφψ)
        (hE.eventually self_mem_nhdsWithin) (tendsto_nhds_of_tendsto_nhdsWithin hE)
        (hL'.tendsto_add_smul (hε₀.comp hφψ) (hsw.comp hφψ) z) one_pos
        hL.integrable.integrableOn (hL'.tendsto_setIntegral_ball_sdiff hz)
        (by linarith [hmass z hz]) (by linarith [hmass z hz])
    -- One subsequence carries the trees at all the finitely many bubbling points.
    obtain ⟨χ, hχ, hT⟩ := extraction_forall_mem_finset (s := Z)
      (P := fun z ψ ↦ IsBubbleTree ω (fun n ↦ Ks (p (φ (ψ n)))) (fun n ↦ Kt (p (φ (ψ n)))) J₀ e
        η (u ∘ φ ∘ ψ) ((fun n ↦ s (φ n) + ε (φ n) • s' n) ∘ ψ)
        ((fun n ↦ ε (φ n) * ε' n) ∘ ψ) z (m' z))
      hchild fun z _ ψ ψ' hψ' h ↦ h.comp_strictMono hψ'
    exact ⟨φ ∘ χ, hφ.comp hχ, .intro (ε' ∘ χ) (s' ∘ χ) Z v q m' _ (hL.comp_strictMono hχ)
      ⟨by linarith [min_le_right η (m / 2)], by linarith [min_le_left η (m / 2)]⟩
      hmass hT⟩

/-- **The bubble tree at a bubbling point of solutions of a family.** Let `ω` be a nondegenerate
two-form on a compact boundaryless manifold `M`, and let the family of Floer data `J_p`, `K_{s,p}`,
`K_{t,p}` satisfy the hypotheses of
`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete` near `p₀` and
`closedBall z₀ ρ`, with the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter and at `z₀`
equal to a smooth almost complex structure `J₀`. There is `η₀ > 0` such that every mass gap
`0 < η ≤ η₀` has the following property.

Let `uₙ` be smooth solutions on `B_ρ(z₀)` of the Floer equation for the data at parameters
`pₙ → p₀`, with integrable energy densities of integral at most `A`, whose energy concentrates a
mass `m > 0` at `z₀`: for small `r > 0`, the energies of `uₙ` over `B_r(z₀)` converge to
`m + ∫_{B_r(z₀) \ {z₀}} f`, for a function `f` integrable on `B_ρ(z₀) \ {z₀}`, as at each bubbling
point of Gromov–Floer compactness. Then along a subsequence `φ` the solutions carry a bubble tree
at `z₀` of mass `m` with mass gap `η` (`TauCeti.SmoothTwoForm.IsBubbleTree`), for the trivial
rescaling `w ↦ uₙ(0 + 1 • w)` and the energies of the data at the parameters `p_{φ n}`. -/
theorem exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ η₀ > 0, ∀ η ∈ Ioc 0 η₀, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A m : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) →
      IntegrableOn f (ball z₀ ρ \ {z₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ r,
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball z₀ r \ {z₀}, f y))) →
      0 < m → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        IsBubbleTree ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η (u ∘ φ) (fun _ ↦ 0)
          (fun _ ↦ 1) z₀ m := by
  obtain ⟨η₀, hη₀, htree⟩ := exists_pos_forall_exists_isBubbleTree hω he he_inj hW hC hρ hCW hJ hXs
    hXt hJt hc hJc hBs hBt hJ₀
  refine ⟨η₀, hη₀, fun η hη p u A m f hu hfl hint hA hp hf hm hm₀ ↦ ?_⟩
  -- The rescaling `w ↦ 0 + 1 • w` of the solutions themselves, concentrating at `z₀`.
  exact htree η hη (s := fun _ ↦ 0) (ε := fun _ ↦ 1) (w₀ := z₀) hu hfl hint hA hp
    (.of_forall fun _ ↦ one_pos) tendsto_const_nhds (by simp) hρ hf
    (by simpa only [zero_add, one_smul, one_mul] using hm) hm₀

/-- **Bubble trees at all the bubbling points at once, for a family of data.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, and let the family of Floer data
`J_p`, `K_{s,p}`, `K_{t,p}`, over a finite-dimensional normed space `P` of parameters, be jointly
`C²` in the charts of `M` on an open set `W` containing `C × U`, for an open set `U` of the plane
and a neighbourhood `C` of `p₀`. Let the structures be tamed by `ω` on `C × U`, and uniformly tame
with respect to `e`, with bounded Hamiltonian vector fields, over `C × D` for every compact subset
`D` of `U`. Let `uₙ` be smooth solutions on `U` of the Floer equation for the data at parameters
`pₙ → p₀`, with integrable energy densities, and let a finite set `Z ⊆ U`, at each point `z` of
which the structure `J_{p₀}(z, ·)` frozen at the limit parameter is a smooth almost complex
structure, carry masses `m z > 0`: for small `r > 0`, the energies of `uₙ` over `B_r(z)` converge
to `m z + ∫_{B_r(z) \ {z}} f` for a function `f` integrable on `U \ Z`, as at the bubbling points
of Gromov–Floer compactness over a parameter window, where `f` is the energy density of the limit.
Then along one subsequence `φ` every `z ∈ Z` carries a bubble tree of mass `m z`, for the structure
`J₀ = J_{p₀}(z, ·)` frozen at `z` and the energies of the data at the parameters `p_{φ n}`, with a
mass gap `η > 0` depending on `z` and smaller than a prescribed bound `θ z > 0`. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree_parametric (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))}
    {C : Set P} {p₀ : P} {U : Set (ℝ × ℝ)} (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hU : IsOpen U)
    (hCU : C ×ˢ U ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {p : ℕ → P} (hp : Tendsto p atTop (𝓝 p₀)) {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    {m f : ℝ × ℝ → ℝ} (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
      (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) U)
    (hZU : ↑Z ⊆ U)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p₀ z x v = J₀ x v)
    (hf : IntegrableOn f (U \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) {θ : ℝ × ℝ → ℝ} (hθ : ∀ z ∈ Z, 0 < θ z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J p₀ z x v = J₀ x v) ∧ ∃ η > 0, η < θ z ∧
        IsBubbleTree ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η (u ∘ φ) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m z) := by
  refine extraction_forall_mem_finset (fun z hz ψ hψ ↦ ?_) fun z _ ψ ψ' hψ' ↦ ?_
  · -- An open disc about `z` inside `U`, meeting `Z` only at `z`.
    obtain ⟨ρ', hρ', hρ'U⟩ := Metric.isOpen_iff.1
      (hU.sdiff ((Z.finite_toSet.subset sdiff_subset).isClosed (s := ↑Z \ {z})))
      z ⟨hZU hz, fun h ↦ h.2 rfl⟩
    -- A smaller closed disc, of a radius `ρ` at which the energies converge, on which the data
    -- are uniformly tame and bounded.
    obtain ⟨ρ, hmρ, hρ, hρρ'⟩ := ((hm z hz).and (Ioo_mem_nhdsGT hρ')).exists
    have hDU' : closedBall z ρ ⊆ U \ (↑Z \ {z}) := (closedBall_subset_ball hρρ').trans hρ'U
    have hDU : closedBall z ρ ⊆ U := hDU'.trans sdiff_subset
    have hBU : ball z ρ ⊆ U := ball_subset_closedBall.trans hDU
    have hBZ : ball z ρ \ {z} ⊆ U \ ↑Z := fun y hy ↦
      ⟨hBU hy.1, fun hyZ ↦ (hDU' (ball_subset_closedBall hy.1)).2 ⟨hyZ, hy.2⟩⟩
    obtain ⟨J₀, hJ₀z⟩ := hJ₀ z hz
    obtain ⟨c, hc, hJcD⟩ := hJc _ (isCompact_closedBall z _) hDU
    obtain ⟨B, hBD⟩ := hB _ (isCompact_closedBall z _) hDU
    obtain ⟨η₀, hη₀, htree⟩ := exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball hω
      he he_inj hW hC hρ ((prod_mono subset_rfl hDU).trans hCU) hJ hXs hXt
      (fun q hq y hy ↦ hJt q hq y (hDU hy)) hc hJcD (fun q hq y hy x ↦ (hBD q hq y hy x).1)
      (fun q hq y hy x ↦ (hBD q hq y hy x).2) fun x ↦ AlmostComplexStructure.ext fun v ↦ by
        rw [hJ₀z, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    -- A gap below both `η₀` and `θ z`.
    obtain ⟨η, hη, hηθ⟩ := exists_between (lt_min hη₀ (hθ z hz))
    obtain ⟨hηη₀, hηθ⟩ := lt_min_iff.1 hηθ
    -- The energies over the disc converge, so they are bounded.
    obtain ⟨A, hA⟩ := (hmρ.comp hψ.tendsto_atTop).bddAbove_range
    obtain ⟨ψ', hψ', hT⟩ := htree η ⟨hη, hηη₀.le⟩ (p := p ∘ ψ) (u := u ∘ ψ) (A := A)
      (m := m z) (f := f) (fun n ↦ (hu (ψ n)).mono hBU) (fun n y hy ↦ hfl (ψ n) y (hBU hy))
      (fun n ↦ (hint (ψ n)).mono_set hBU) (fun n ↦ hA ⟨n, rfl⟩) (hp.comp hψ.tendsto_atTop)
      (hf.mono_set hBZ) ((hm z hz).mono fun r hr ↦ hr.comp hψ.tendsto_atTop) (hm₀ z hz)
    exact ⟨ψ', hψ', J₀, hJ₀z, η, hη, hηθ, hT⟩
  · -- Bubble trees pass to subsequences.
    rintro ⟨J₀, hJ₀z, η, hη, hηθ, hT⟩
    exact ⟨J₀, hJ₀z, η, hη, hηθ, hT.comp_strictMono hψ'⟩

/-- **Bubble trees at all the bubbling points at once, for a family of data on an open set.** The
same as `exists_strictMono_forall_mem_exists_isBubbleTree_parametric`, with the hypotheses on the
data read on the open set `W` of pairs `(p, z)` itself rather than on a product `C × U` inside it:
`W` contains `{p₀} × Z`, the structures are tamed by `ω` at the points of `W` over `U`, and
uniformly tame with respect to `e`, with bounded Hamiltonian vector fields, over every compact
product `C × D ⊆ W` with `D ⊆ U`. This is the form in which the compactness theorems of the
parameter families read their data, which near the limit parameter may lie outside the parameter
window. The tube lemma gives a compact neighbourhood `C` of `p₀` and an open neighbourhood `V` of
`Z` inside `U`, with `C × V ⊆ W`, over which the theorem for products applies. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {W : Set (P × (ℝ × ℝ))} {U : Set (ℝ × ℝ)} (hW : IsOpen W) (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p z, (p, z) ∈ W → z ∈ U → ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ C D, IsCompact C → IsCompact D → C ×ˢ D ⊆ W → D ⊆ U → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ C D, IsCompact C → IsCompact D → C ×ˢ D ⊆ W → D ⊆ U → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀)) {u : ℕ → ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)} {m f : ℝ × ℝ → ℝ}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
      (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) U)
    (hZU : ↑Z ⊆ U) (hZW : {p₀} ×ˢ (Z : Set (ℝ × ℝ)) ⊆ W)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p₀ z x v = J₀ x v)
    (hf : IntegrableOn f (U \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) {θ : ℝ × ℝ → ℝ} (hθ : ∀ z ∈ Z, 0 < θ z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J p₀ z x v = J₀ x v) ∧ ∃ η > 0, η < θ z ∧
        IsBubbleTree ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η (u ∘ φ) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m z) := by
  -- By the tube lemma with compact neighbourhoods, a compact neighbourhood `C` of `p₀` and a
  -- compact neighbourhood `Q` of `Z` within `U` have `C × Q ⊆ W`; `Q` contains an open
  -- neighbourhood `V` of `Z` inside `U`.
  have := isOpen_univ.locallyCompactSpace (X := P)
  have := hU.locallyCompactSpace
  obtain ⟨C, hC, Q, hQ, hCc, -, -, -, hCQ⟩ := exists_mem_nhdsSetWithin_isCompact_prod_subset
    isCompact_singleton Z.finite_toSet.isCompact (subset_univ _) hZU
    (mem_nhdsSetWithin.2 ⟨W, hW, hZW, inter_subset_left⟩)
  rw [nhdsSetWithin_univ, nhdsSet_singleton] at hC
  obtain ⟨O, hO, hZO, hOQ⟩ := mem_nhdsSetWithin.1 hQ
  set V := O ∩ U
  have hVU : V ⊆ U := inter_subset_right
  have hCV : C ×ˢ V ⊆ W := (prod_mono subset_rfl hOQ).trans hCQ
  have hCD {D : Set (ℝ × ℝ)} (hDV : D ⊆ V) : C ×ˢ D ⊆ W := (prod_mono subset_rfl hDV).trans hCV
  exact hω.exists_strictMono_forall_mem_exists_isBubbleTree_parametric he he_inj hW hC
    (hO.inter hU) hCV hJ hXs hXt (fun p hp z hz ↦ hJt p z (hCV ⟨hp, hz⟩) (hVU hz))
    (fun D hD hDV ↦ hJc C D hCc hD (hCD hDV) (hDV.trans hVU))
    (fun D hD hDV ↦ hB C D hCc hD (hCD hDV) (hDV.trans hVU))
    hp (fun n ↦ (hu n).mono hVU) (fun n y hy ↦ hfl n y (hVU hy)) (fun n ↦ (hint n).mono_set hVU)
    (subset_inter hZO hZU) hJ₀ (hf.mono_set (sdiff_subset_sdiff_left hVU)) hm hm₀ hθ

end Parametric

variable {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {U : Set (ℝ × ℝ)}

/-- **Bubble trees at all the bubbling points at once.** Let `ω` be a nondegenerate two-form on a
compact boundaryless manifold `M`, and let the Floer data `J`, `K_s`, `K_t` on an open set `U` of
the plane be `C²` in the charts of `M`, tamed by `ω`, uniformly tame with respect to `e` and with
bounded Hamiltonian vector fields over every compact subset of `U`. Let `uₙ` be smooth Floer
solutions on `U` with integrable energy densities, and let a finite set `Z ⊆ U`, at each point `z`
of which the frozen structure `J(z, ·)` is a smooth almost complex structure, carry
masses `m z > 0`: for small `r > 0`, the energies of `uₙ` over `B_r(z)` converge to
`m z + ∫_{B_r(z) \ {z}} f` for a function `f` integrable on `U \ Z`, as at the bubbling points of
Gromov–Floer compactness, where `f` is the energy density of the limit. Then along one subsequence
`φ` every `z ∈ Z` carries a bubble tree of mass `m z`, for the structure `J₀ = J(z, ·)` frozen at
`z`, with a mass gap `η > 0` depending on `z`, below any prescribed positive bound `θ z`.

This is the case of a one-point parameter space of
`IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_parametric`. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)} {m f : ℝ × ℝ → ℝ}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) U) (hZU : ↑Z ⊆ U)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hf : IntegrableOn f (U \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity Ks Kt (u n) y) atTop (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) {θ : ℝ × ℝ → ℝ} (hθ : ∀ z ∈ Z, 0 < θ z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0, η < θ z ∧
        IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z
          (m z) := by
  -- The constant family over the one-point parameter space `Unit`, on `W = univ × U`.
  have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I α).target) (U ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  exact exists_strictMono_forall_mem_exists_isBubbleTree_parametric
    (J := fun (_ : Unit) ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (p₀ := ()) (p := fun _ ↦ ()) hω
    he he_inj
    (isOpen_univ.prod hU) univ_mem hU subset_rfl
    (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α) (hπ α))
    (fun _ _ ↦ hJt) (fun D hD hDU ↦ (hJc D hD hDU).imp fun _ h ↦ ⟨h.1, fun _ _ ↦ h.2⟩)
    (fun D hD hDU ↦ (hB D hD hDU).imp fun _ h _ _ ↦ h) tendsto_const_nhds hu hfl hint hZU hJ₀
    hf hm hm₀ hθ

/-- **Bubble trees at all the bubbling points at once, for Floer data on the whole plane.** Let `ω`
be a nondegenerate two-form on a compact boundaryless manifold `M`, let `K = K_s ds + K_t dt` be a
perturbation datum on the plane `ℝ × ℝ` with `C³` components, let `J(z, x)` be structures on the
tangent spaces of `M`, tamed by `ω` and `C²` read in the chart at every point of `M`, and let
`e : M → F` be an injective `C¹` map into a normed space. Then the conclusion of
`exists_strictMono_forall_mem_exists_isBubbleTree` holds for Floer solutions on any open set `U` of
the plane: on the compact manifold `M` the structures are uniformly tame with respect to `e`, and
the pushforwards by `e` of the Hamiltonian vector fields are bounded, over every compact subset of
the plane. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hU : IsOpen U) {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    {m f : ℝ × ℝ → ℝ} (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) U) (hZU : ↑Z ⊆ U)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hf : IntegrableOn f (U \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity Ks Kt (u n) y) atTop (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) {θ : ℝ × ℝ → ℝ} (hθ : ∀ z ∈ Z, 0 < θ z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0, η < θ z ∧
        IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z
          (m z) := by
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K))
      (α : M) :
      ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α K) (U ×ˢ (extChartAt I α).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ hK.contMDiffAt) α).mono
      (prod_mono (subset_univ _) subset_rfl)
  -- Over every compact set `D` of the domain, on the compact manifold `M`, the structures are
  -- uniformly tame and the pushforwards of the Hamiltonian vector fields are bounded.
  have hcB {D : Set (ℝ × ℝ)} (hD : IsCompact D) :=
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le hD isCompact_univ
      (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
      (fun α _ ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0)
        (fun _ _ _ ↦ hKs.contMDiffAt.of_le (by norm_num)) α).continuousOn.mono
          (prod_mono (subset_univ _) subset_rfl))
      (fun α _ ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0)
        (fun _ _ _ ↦ hKt.contMDiffAt.of_le (by norm_num)) α).continuousOn.mono
          (prod_mono (subset_univ _) subset_rfl))
      (fun z _ x _ ↦ hJt z x) he
  refine hω.exists_strictMono_forall_mem_exists_isBubbleTree
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hU
    (fun α ↦ (hJ α).mono (prod_mono (subset_univ _) subset_rfl)) (hX hKs) (hX hKt)
    (fun z _ ↦ hJt z) (fun D hD _ ↦ (hcB hD).imp fun _ ⟨hc, _, hJc, _⟩ ↦
      ⟨hc, fun z hz x ↦ hJc z hz x (mem_univ x)⟩)
    (fun D hD _ ↦ have ⟨_, _, B, _, hB⟩ := hcB hD
      ⟨B, fun z hz x ↦ hB z hz x (mem_univ x)⟩) hu hfl hint hZU hJ₀ hf hm hm₀ hθ

end IsNondegenerate

end Construction

end TauCeti.SmoothTwoForm
