/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Complex.ReImTopology
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod

/-!
# Tangent cones of linear subspaces and of curves

Basic facts about Mathlib's tangent cone `tangentConeAt` in topological modules.
The subspace calculation lets flattening charts identify their model subspaces with intrinsic
tangent spaces, while the curve lemma places velocities of invariant flows in the tangent cones
of their invariant sets. Polyhedral cones cut out by independent linear coordinates, and their
faces inside the kernels of the coordinates defining them, determine derivatives, so that corner
charts can test germs on a face. Differentials carry positive tangent cones into positive tangent
cones, which lets chart transitions of a manifold with corners compare the corners of the model.

## Main results

* `TauCeti.isClosed_tangentConeAt`: the tangent cone of any set at any point is closed.
* `Submodule.tangentConeAt_eq`: the tangent cone of a closed subspace at one of its points is the
  subspace itself.
* `TauCeti.uniqueDiffOn_pi_halfSpace`: a coordinate half-space is a set of unique differentiability.
* `ContinuousLinearMap.uniqueDiffOn_halfSpace`: a closed half-space `{a ≤ ℓ}` of a real normed
  space is a set of unique differentiability.
* `TauCeti.uniqueDiffOn_pi_Ici`: a closed coordinate orthant is a set of unique differentiability.
* `TauCeti.uniqueDiffOn_preimage_Ici_of_surjective`: so is its preimage under a surjective
  continuous linear map, and `TauCeti.uniqueDiffOn_ker_setOf_nonneg`: a face of such a cone has
  unique derivatives within the kernel of the coordinates defining the face.
* `TauCeti.uniqueDiffOn_setOfPred_le_im`: a closed half-plane `{z : ℂ | a ≤ z.im}` is a set of
  unique differentiability.
* `IsOpen.uniqueDiffOn_inter_setOf_im_nonneg`: so is its relatively open subset
  `Ω ∩ {z | 0 ≤ z.im}`, for an open `Ω`.
* `TauCeti.uniqueDiffOn_closedBall`: a closed ball of positive radius is a set of unique
  differentiability.
* `TauCeti.mem_tangentConeAt_setOf_im_eq`: a real direction is tangent to a horizontal line in `ℂ`.
* `IsPreconnected.uniqueDiffOn`: a preconnected set of reals containing two distinct points is a
  set of unique differentiability.
* `HasDerivAt.mem_tangentConeAt`: the velocity of a curve lying in a set is tangent to the set.
* `HasFDerivWithinAt.mapsTo_posTangentConeAt`: a differential carries positive tangent cones into
  positive tangent cones.
* `ContinuousLinearEquiv.mem_posTangentConeAt_image_iff`: a continuous linear equivalence carries
  positive tangent cones onto positive tangent cones.
* `HasDerivWithinAt.mem_posTangentConeAt`: the right derivative of a curve which frequently lies
  in a set, just after the base time, is a positive tangent vector of that set.
* `TauCeti.mem_posTangentConeAt_of_tendsto_inv_smul`: limits of positively rescaled points of a
  set lie in its positive tangent cone.
* `Convex.add_sub_mem_posTangentConeAt`: the positive tangent cone of a convex set `s` at `x` is
  stable under adding the directions `y - x` towards points `y ∈ s`.
* `TauCeti.fderiv_apply_eq_self_of_mem_tangentConeAt`: a map fixing a set has derivative the
  identity on the tangent cone of that set.
-/

public section

open Filter Set Topology
open scoped NNReal

variable {𝕜 E : Type*}

/-- The tangent cone of a set at a point is closed. -/
theorem TauCeti.isClosed_tangentConeAt [AddCommGroup E] [SMul 𝕜 E] [TopologicalSpace E] {s : Set E}
    {x : E} : IsClosed (tangentConeAt 𝕜 s x) := by
  rw [tangentConeAt_eq_biInter_closure]
  exact isClosed_biInter fun _ _ ↦ isClosed_closure

namespace Submodule

variable [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace 𝕜] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
  [(𝓝[≠] (0 : 𝕜)).NeBot]

/-- Over a division ring where `0` is not isolated, the tangent cone of a closed submodule
at one of its points is the submodule itself. -/
@[simp]
theorem tangentConeAt_eq (L : Submodule 𝕜 E) (hL : IsClosed (L : Set E)) {x : E} (hx : x ∈ L) :
    tangentConeAt 𝕜 (L : Set E) x = L := by
  refine Subset.antisymm (fun v hv ↦ ?_) fun v hv ↦ ?_
  · obtain ⟨ι, l, hl, c, d, -, hdL, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
    exact hL.mem_of_tendsto hcd (hdL.mono fun n hn ↦
      L.smul_mem _ ((L.add_mem_iff_right hx).1 hn))
  · exact mem_tangentConeAt_of_add_smul_mem (l := 𝓝[≠] (0 : 𝕜)) (c := id) tendsto_id
      (Eventually.of_forall fun c ↦ L.add_mem hx (L.smul_mem c hv))

end Submodule

variable [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]

/-- The velocity of a curve which stays in a set `S` near time `t` lies in the tangent cone of `S`
at the point reached at time `t`. -/
theorem HasDerivAt.mem_tangentConeAt {γ : 𝕜 → E} {v : E} {t : 𝕜} {S : Set E}
    (hγ : HasDerivAt γ v t) (hS : ∀ᶠ s in 𝓝 t, γ s ∈ S) : v ∈ tangentConeAt 𝕜 S (γ t) := by
  refine mem_tangentConeAt_of_seq (𝓝[≠] t) (fun s ↦ (s - t)⁻¹) (fun s ↦ γ s - γ t) ?_ ?_ ?_
  · simpa only [sub_eq_add_neg, add_neg_cancel] using
      (hγ.hasFDerivAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add_const (-(γ t))
  · simpa using hS.filter_mono nhdsWithin_le_nhds
  · have hd : Tendsto (fun s : 𝕜 ↦ s - t) (𝓝[≠] t) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[≠] t) (𝓝 t)).sub_const t
    have hcd : Tendsto (fun s : 𝕜 ↦ (s - t)⁻¹ • (s - t)) (𝓝[≠] t) (𝓝 (1 : 𝕜)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ by
        simp [smul_eq_mul, sub_ne_zero.mpr hs])
    simpa only [add_sub_cancel, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hγ.hasFDerivAt.hasFDerivWithinAt.lim hd
        (Eventually.of_forall fun _ ↦ mem_univ _) hcd

/-- A closed coordinate half-space has unique derivatives, including at its boundary. -/
theorem TauCeti.uniqueDiffOn_pi_halfSpace {ι : Type*} (i : ι) (a : ℝ) :
    UniqueDiffOn ℝ {x : ι → ℝ | a ≤ x i} := by
  have hlinear : IsLinearMap ℝ (fun x : ι → ℝ ↦ x i) :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  apply uniqueDiffOn_convex (convex_halfSpace_ge hlinear a)
  refine ⟨fun _ ↦ a + 1, mem_interior_iff_mem_nhds.mpr ?_⟩
  have ha : a < a + 1 := lt_add_one a
  exact mem_of_superset ((isOpen_lt continuous_const (continuous_apply i)).mem_nhds ha)
    fun x hx ↦ hx.le

/-- A closed half-space `{x | a ≤ ℓ x}` of a real normed space has unique derivatives, including
on its boundary hyperplane. -/
theorem ContinuousLinearMap.uniqueDiffOn_halfSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ) (a : ℝ) : UniqueDiffOn ℝ {x | a ≤ ℓ x} := by
  by_cases hℓ : ℓ = 0
  · by_cases ha : a ≤ 0
    · simp [hℓ, ha]
    · simp [hℓ, ha, uniqueDiffOn_empty]
  obtain ⟨w, hw⟩ := ContinuousLinearMap.exists_ne_zero hℓ
  -- The point `((a + 1) / ℓ w) • w` lies in the open half-space `{a < ℓ}`.
  refine uniqueDiffOn_convex ((convex_Ici a).linear_preimage ℓ.toLinearMap)
    ⟨((a + 1) / ℓ w) • w, mem_interior_iff_mem_nhds.2 <| mem_of_superset
      ((isOpen_lt continuous_const ℓ.continuous).mem_nhds ?_) fun x (hx : a < ℓ x) ↦ hx.le⟩
  simp [div_mul_cancel₀ _ hw]

/-- A closed coordinate orthant `{x | ∀ i, a i ≤ x i}` has unique derivatives, including at its
corners. -/
theorem TauCeti.uniqueDiffOn_pi_Ici {ι : Type*} (a : ι → ℝ) : UniqueDiffOn ℝ (Ici a) := by
  rw [← pi_univ_Ici]
  exact UniqueDiffOn.univ_pi fun i ↦ uniqueDiffOn_Ici (a i)

/-- The preimage of a closed orthant `{u | ∀ i, a i ≤ u i}` of finitely many real coordinates under
a surjective continuous linear map has unique derivatives, including at its corners. -/
theorem TauCeti.uniqueDiffOn_preimage_Ici_of_surjective {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] {q : E →L[ℝ] ι → ℝ} (hq : Function.Surjective q)
    (a : ι → ℝ) : UniqueDiffOn ℝ (q ⁻¹' Ici a) := by
  apply uniqueDiffOn_convex ((convex_Ici a).linear_preimage (q : E →ₗ[ℝ] ι → ℝ))
  obtain ⟨w, hw⟩ := hq (a + 1)
  -- Near `w` every coordinate of `q` stays above the corresponding coordinate of `a`.
  have hopen : IsOpen (q ⁻¹' univ.pi fun i ↦ Ioi (a i)) :=
    (isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioi).preimage q.continuous
  have hsub : q ⁻¹' univ.pi (fun i ↦ Ioi (a i)) ⊆ q ⁻¹' Ici a :=
    fun v hv i ↦ (hv i (mem_univ i)).le
  refine ⟨w, interior_maximal hsub hopen fun i _ ↦ ?_⟩
  simp [hw]

/-- Let `q` be a surjective continuous linear map to finitely many real coordinates and `t` a set
of these coordinates. In the kernel of the coordinates in `t`, the cone on which every coordinate
of `q` is nonnegative has unique derivatives, including at its vertex `0`. This cone is the face of
`q ⁻¹' Ici 0` on which the coordinates in `t` vanish. -/
theorem TauCeti.uniqueDiffOn_ker_setOf_nonneg {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] {q : E →L[ℝ] ι → ℝ} (hq : Function.Surjective q) (t : Set ι) :
    UniqueDiffOn ℝ
      {v : (ContinuousLinearMap.pi fun i : t ↦ (ContinuousLinearMap.proj (i : ι)).comp q).ker |
        ∀ i, 0 ≤ q v i} := by
  classical
  let qt := ContinuousLinearMap.pi fun i : t ↦ (ContinuousLinearMap.proj (i : ι)).comp q
  -- The coordinates off `t`, restricted to the kernel, are still surjective.
  let q' : qt.ker →L[ℝ] {i // i ∉ t} → ℝ := ContinuousLinearMap.pi fun i ↦
    ((ContinuousLinearMap.proj (i : ι)).comp q).comp qt.ker.subtypeL
  have hq' : Function.Surjective q' := fun u ↦ by
    obtain ⟨w, hw⟩ := hq fun i ↦ if h : i ∈ t then 0 else u ⟨i, h⟩
    refine ⟨⟨w, ContinuousLinearMap.mem_ker_pi_proj_comp.mpr fun i hi ↦ by simp [hw, hi]⟩, ?_⟩
    funext i
    simp [q', hw, i.property]
  convert uniqueDiffOn_preimage_Ici_of_surjective hq' 0 using 1
  -- On the kernel the coordinates in `t` vanish, so only the others constrain the cone.
  ext v
  refine ⟨fun h i ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ t
  · exact (ContinuousLinearMap.mem_ker_pi_proj_comp.mp v.property i hi).ge
  · exact h ⟨i, hi⟩

/-- A closed half-plane `{z : ℂ | a ≤ z.im}` has unique derivatives, including on its boundary. -/
theorem TauCeti.uniqueDiffOn_setOfPred_le_im (a : ℝ) : UniqueDiffOn ℝ {z : ℂ | a ≤ z.im} :=
  uniqueDiffOn_convex (convex_halfSpace_im_ge a)
    ⟨Complex.I * (a + 1), by rw [Complex.interior_setOfPred_le_im]; simp⟩

/-- The relatively open subset `Ω ∩ {z | 0 ≤ z.im}` of the closed upper half-plane, for an open
`Ω ⊆ ℂ`, is a set of unique differentiability. -/
theorem IsOpen.uniqueDiffOn_inter_setOf_im_nonneg {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    UniqueDiffOn ℝ (Ω ∩ {z | 0 ≤ z.im}) := by
  simpa only [Set.inter_comm] using (TauCeti.uniqueDiffOn_setOfPred_le_im 0).inter hΩ

/-- A closed ball of positive radius in a real normed space has unique derivatives, including on
its boundary sphere. -/
theorem TauCeti.uniqueDiffOn_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {r : ℝ} (hr : 0 < r) : UniqueDiffOn ℝ (Metric.closedBall x r) :=
  uniqueDiffOn_convex (convex_closedBall x r)
    ⟨x, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds x hr)⟩

/-- A real direction `v` is tangent to the horizontal line `{y : ℂ | y.im = c}` at each of its
points. -/
theorem TauCeti.mem_tangentConeAt_setOf_im_eq {c : ℝ} {v w : ℂ} (hw : w.im = c) (hv : v.im = 0) :
    v ∈ tangentConeAt ℝ {y : ℂ | y.im = c} w := by
  have hseg : segment ℝ w (w + v) ⊆ {y : ℂ | y.im = c} := by
    rw [segment_eq_image']
    rintro _ ⟨θ, -, rfl⟩
    simp [hw, hv]
  simpa using mem_tangentConeAt_of_segment_subset hseg

/-- A preconnected set of reals containing two distinct points has unique derivatives. -/
theorem IsPreconnected.uniqueDiffOn {s : Set ℝ} (hs : IsPreconnected s) {a b : ℝ} (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) : UniqueDiffOn ℝ s :=
  uniqueDiffOn_convex hs.convex <| (nonempty_Ioo.2 (min_lt_max.2 hab)).mono <| by
    simpa only [uIcc, interior_Icc] using interior_mono (hs.ordConnected.uIcc_subset ha hb)

/-- The differential of a map carries the positive tangent cone of a set into the positive tangent
cone of its image. This is the positive-cone form of `HasFDerivWithinAt.mapsTo_tangent_cone`. -/
-- The proof follows Mathlib's proof of `HasFDerivWithinAt.mapsTo_tangent_cone`.
theorem HasFDerivWithinAt.mapsTo_posTangentConeAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}
    {s : Set E} {x : E} (h : HasFDerivWithinAt f f' s x) :
    MapsTo f' (posTangentConeAt s x) (posTangentConeAt (f '' s) (f x)) := by
  intro y hy
  rcases exists_fun_of_mem_tangentConeAt hy with ⟨ι, l, hl, c, d, hd₀, hds, hcd⟩
  apply mem_tangentConeAt_of_seq l c (fun n ↦ f (x + d n) - f x)
  · rw [tendsto_sub_nhds_zero_iff]
    refine h.continuousWithinAt.tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, hds⟩
    simpa using tendsto_const_nhds.add hd₀
  · exact hds.mono fun n hn ↦ ⟨x + d n, hn, by simp⟩
  · exact h.lim hd₀ hds hcd

/-- A continuous linear equivalence `e` identifies the positive tangent cone of `e '' s` at `e x`
with the image of the positive tangent cone of `s` at `x`. -/
@[simp]
theorem ContinuousLinearEquiv.mem_posTangentConeAt_image_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {s : Set E}
    {x y : E} : e y ∈ posTangentConeAt (e '' s) (e x) ↔ y ∈ posTangentConeAt s x := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.hasFDerivAt.hasFDerivWithinAt.mapsTo_posTangentConeAt h⟩
  simpa [e.symm_image_image] using e.symm.hasFDerivAt.hasFDerivWithinAt.mapsTo_posTangentConeAt h

/-- If a curve `x` has right derivative `w` at `t` and lies in `s` at times arbitrarily close to
`t` from the right, then `w` is a positive tangent vector of `s` at `x t`. -/
theorem HasDerivWithinAt.mem_posTangentConeAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℝ → E} {w : E} {t : ℝ} {s : Set E}
    (hx : HasDerivWithinAt x w (Ici t) t) (hs : ∃ᶠ τ in 𝓝[>] t, x τ ∈ s) :
    w ∈ posTangentConeAt s (x t) := by
  have h1 : (1 : ℝ) ∈ posTangentConeAt (Ici t ∩ x ⁻¹' s) t :=
    one_mem_posTangentConeAt_iff_frequently.2 <| (hs.and_eventually self_mem_nhdsWithin).mono
      fun τ ⟨h, hτ⟩ ↦ ⟨le_of_lt hτ, h⟩
  refine posTangentConeAt_mono ((image_mono inter_subset_right).trans (image_preimage_subset x s))
    (by simpa using (hx.mono inter_subset_left).hasFDerivWithinAt.mapsTo_posTangentConeAt h1)

namespace TauCeti

/-- **Blow-up limits lie in the positive tangent cone.** If `z n ∈ S` eventually, `λ n → 0⁺` and
`(λ n)⁻¹ • (z n - x) → w`, then `w` belongs to the positive tangent cone of `S` at `x`. -/
theorem mem_posTangentConeAt_of_tendsto_inv_smul {P α : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {S : Set P} {x w : P} {l : Filter α} [l.NeBot] {lam : α → ℝ}
    {z : α → P} (hlam : Tendsto lam l (𝓝[>] 0)) (hz : ∀ᶠ n in l, z n ∈ S)
    (hw : Tendsto (fun n ↦ (lam n)⁻¹ • (z n - x)) l (𝓝 w)) : w ∈ posTangentConeAt S x := by
  have hpos : ∀ᶠ n in l, 0 < lam n := hlam.eventually self_mem_nhdsWithin
  have hlam0 : Tendsto lam l (𝓝 0) := hlam.mono_right nhdsWithin_le_nhds
  refine mem_tangentConeAt_of_seq l (fun n ↦ (lam n)⁻¹.toNNReal) (fun n ↦ z n - x) ?_
    (hz.mono fun n hn ↦ by simpa using hn) ?_
  · have h := hlam0.smul hw
    rw [zero_smul] at h
    refine h.congr' (hpos.mono fun n hn ↦ ?_)
    simp only
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  · refine hw.congr' (hpos.mono fun n hn ↦ ?_)
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 hn.le)]

end TauCeti

/-- The positive tangent cone of a convex set `s` at `x ∈ s` is stable under adding the direction
`y - x` towards any `y ∈ s`: if `v` is a positive tangent vector of `s` at `x`, so is
`v + (y - x)`. Together with the inclusion of `s - x`, this is the convex cone structure of the
positive tangent cone of a convex set. -/
theorem Convex.add_sub_mem_posTangentConeAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) {x y v : E} (hx : x ∈ s) (hy : y ∈ s)
    (hv : v ∈ posTangentConeAt s x) : v + (y - x) ∈ posTangentConeAt s x := by
  obtain ⟨α, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  -- Rescale `c n • d n + (y - x)` by `c' (n, k) = c n + k + 1`, which tends to infinity in `k`.
  set c' : α × ℕ → ℝ≥0 := fun p ↦ c p.1 + (p.2 + 1) with hc'
  have hc'_coe (p : α × ℕ) : (c' p : ℝ) = c p.1 + (p.2 + 1) := by
    simp only [hc', NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  have hc'pos (p : α × ℕ) : (0 : ℝ) < c' p := by rw [hc'_coe]; positivity
  have hcdR : Tendsto (fun n ↦ (c n : ℝ) • d n) l (𝓝 v) := by
    simpa only [NNReal.smul_def] using hcd
  have hcd' : Tendsto (fun p : α × ℕ ↦ (c p.1 : ℝ) • d p.1 + (y - x)) (l ×ˢ atTop)
      (𝓝 (v + (y - x))) :=
    (hcdR.comp tendsto_fst).add tendsto_const_nhds
  refine mem_tangentConeAt_of_seq (l ×ˢ atTop) c'
    (fun p ↦ (c' p : ℝ)⁻¹ • ((c p.1 : ℝ) • d p.1 + (y - x))) ?_ ?_ ?_
  · -- The rescaled increments tend to zero, since `c' (n, k)⁻¹ ≤ (k + 1)⁻¹`.
    have hinv : Tendsto (fun p : α × ℕ ↦ (c' p : ℝ)⁻¹) (l ×ˢ atTop) (𝓝 0) := by
      refine squeeze_zero (fun p ↦ (inv_pos.2 (hc'pos p)).le) (fun p ↦ ?_)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp tendsto_snd)
      rw [Function.comp_apply, one_div, hc'_coe]
      exact inv_anti₀ (by positivity) (by simp)
    simpa using hinv.smul hcd'
  · -- The increment from `x` is a convex combination of `x`, `x + d n` and `y`.
    filter_upwards [tendsto_fst.eventually hds] with p hp
    have hcp : (0 : ℝ) ≤ c p.1 := NNReal.coe_nonneg _
    have hsum : (c p.1 : ℝ) + 1 ≤ c' p := by
      rw [hc'_coe]; linarith [p.2.cast_nonneg (α := ℝ)]
    have hw : (c p.1 : ℝ) / c' p + (c' p : ℝ)⁻¹ ≤ 1 := by
      rw [← one_div, ← add_div, div_le_one (hc'pos p)]; exact hsum
    have hw₀ : 0 ≤ (c p.1 : ℝ) / c' p := div_nonneg hcp (hc'pos p).le
    have := hs.sum_mem (t := Finset.univ) (w := ![1 - (c p.1 : ℝ) / c' p - (c' p : ℝ)⁻¹,
      (c p.1 : ℝ) / c' p, (c' p : ℝ)⁻¹]) (z := ![x, x + d p.1, y])
      (fun i _ ↦ by fin_cases i <;> simp <;> linarith [inv_pos.2 (hc'pos p)])
      (by simp [Fin.sum_univ_three]; ring) (fun i _ ↦ by fin_cases i <;> simp [hx, hp, hy])
    convert this using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, div_eq_inv_mul]
    module
  · refine hcd'.congr fun p ↦ ?_
    rw [NNReal.smul_def, smul_smul, mul_inv_cancel₀ (hc'pos p).ne', one_smul]

/-- A map that is differentiable at `x ∈ s` and fixes every point of `s` has derivative the
identity on the tangent cone of `s` at `x`. -/
theorem TauCeti.fderiv_apply_eq_self_of_mem_tangentConeAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {r : E → E} {x v : E} (hr : DifferentiableAt 𝕜 r x)
    (hrs : EqOn r id s) (hx : x ∈ s) (hv : v ∈ tangentConeAt 𝕜 s x) : fderiv 𝕜 r x v = v :=
  hr.hasFDerivAt.hasFDerivWithinAt.unique_on
    ((hasFDerivWithinAt_id x s).congr (fun _ hy ↦ hrs hy) (hrs hx)) hv
