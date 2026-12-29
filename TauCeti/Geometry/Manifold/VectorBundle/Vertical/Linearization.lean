/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import TauCeti.Analysis.Calculus.FDeriv.Rescale
public import TauCeti.Geometry.Manifold.VectorBundle.Submersion
public import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Rescaling a map of a vector bundle to its linearization along the zero section

Let `V → B` be a real vector bundle over a manifold with boundaryless model, and let `T` be a map
of its total space which fixes the zero section and is `C¹` at each of its points. Its **vertical
linearization** at `b` (`TauCeti.verticalLinearization T b`) is the derivative at `0` of the
restriction of `T` to the fibre `V b`, read in the trivialization at `b`, as an endomorphism of
`V b`. It is the limit of the fibre rescalings `t⁻¹ • T (t • v)` as `t → 0`, as soon as `T`
fixes `0_b` and is differentiable there (`TauCeti.tendsto_verticalRescale`), so it does not
depend on the trivialization: the map `(t, v) ↦ t⁻¹ • T (t • v)`, extended at `t = 0` by the
vertical linearization (`TauCeti.verticalRescale`), deforms `T` (at `t = 1`) into a map which
is linear on each fibre (at `t = 0`). Near the zero section this deformation is jointly
continuous in `t ∈ [0, 1]` and `v`, and it stays in any prescribed neighbourhood of the zero
section (`TauCeti.exists_isOpen_continuousOn_verticalRescale`).

When `T` is the transition between two local coordinate systems near the zero section, such as
two Morse–Bott normal forms of the same critical submanifold, this is the rescaling step of
Milnor's comparison of the cells attached by two Morse charts, carried out over the whole zero
section at once. In the trivialization at a point, `T` is a family of maps of the model fibre
parametrized by the base, and its rescalings are the family rescalings
`TauCeti.derivativeRescale` of `TauCeti.continuousOn_derivativeRescale_family`.

## Main definitions

* `TauCeti.verticalLinearization T b`: the derivative of `T` along the fibre over `b` at `0_b`.
* `TauCeti.verticalRescale T t v`: the rescaling `t⁻¹ • T (t • v)`, and the vertical linearization
  of `T` at `t = 0`.

## Main results

* `TauCeti.tendsto_verticalRescale`: the rescalings tend to the vertical linearization.
* `TauCeti.exists_isOpen_continuousOn_verticalRescale`: on a neighbourhood of the zero section
  which is star-shaped in each fibre, the rescalings are jointly continuous in `t ∈ [0, 1]` and
  the vector, and they stay in a prescribed neighbourhood of the zero section.
* `TauCeti.verticalLinearization_eq_of_mem_baseSet`: the vertical linearization is the fibre
  derivative read in any linear trivialization.
* `TauCeti.continuous_verticalLinearization`: the vertical linearization is a continuous bundle
  endomorphism.
* `TauCeti.continuous_verticalLinearization_symm_comp`: in particular so is the vertical
  linearization of the transition `Θ₀⁻¹ ∘ Θ₁` between two partial diffeomorphisms which agree on
  the zero section.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
-/

public section

noncomputable section

open Bundle Filter Function Metric Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*} [∀ b, AddCommMonoid (V b)]
  [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- The **vertical linearization** of a map `T` of the total space of a vector bundle at the point
`0_b` of the zero section: the derivative at `0` of the restriction of `T` to the fibre over `b`,
read in the trivialization at `b`, as an endomorphism of the fibre `V b`. When `T` fixes the zero
vector `0_b` and is differentiable there, it is the limit of the rescalings `t⁻¹ • T (t • v)` as
`t → 0` (`TauCeti.tendsto_verticalRescale`). -/
def verticalLinearization (T : TotalSpace F V → TotalSpace F V) (b : B) : V b →L[ℝ] V b :=
  ((trivializationAt F V b).symmL ℝ b).comp
    ((fderiv ℝ (fun y : F ↦ (trivializationAt F V b (T ⟨b, (trivializationAt F V b).symm b y⟩)).2)
      0).comp ((trivializationAt F V b).continuousLinearMapAt ℝ b))

/-- The **vertical rescaling** of a map `T` of the total space of a vector bundle: for `t ≠ 0` the
vector `t⁻¹ • T (t • v)`, where `t • v` is scaled in the fibre of `v` and `t⁻¹` acts in the fibre of
`T (t • v)`, and at `t = 0` the vertical linearization of `T` applied to `v`. At `t = 1` it is `T`
(`TauCeti.verticalRescale_one`). -/
def verticalRescale (T : TotalSpace F V → TotalSpace F V) (t : ℝ) (v : TotalSpace F V) :
    TotalSpace F V := by
  classical
  exact if t = 0 then ⟨v.proj, verticalLinearization T v.proj v.snd⟩
    else ⟨(T ⟨v.proj, t • v.snd⟩).proj, t⁻¹ • (T ⟨v.proj, t • v.snd⟩).snd⟩

variable {T : TotalSpace F V → TotalSpace F V}

/-- At `t = 0` the vertical rescaling is the vertical linearization. -/
@[simp]
theorem verticalRescale_zero (T : TotalSpace F V → TotalSpace F V) (v : TotalSpace F V) :
    verticalRescale T 0 v = ⟨v.proj, verticalLinearization T v.proj v.snd⟩ := by
  simp [verticalRescale]

/-- At `t ≠ 0` the vertical rescaling is `t⁻¹ • T (t • v)`. -/
theorem verticalRescale_of_ne_zero (T : TotalSpace F V → TotalSpace F V) {t : ℝ} (ht : t ≠ 0)
    (v : TotalSpace F V) :
    verticalRescale T t v = ⟨(T ⟨v.proj, t • v.snd⟩).proj, t⁻¹ • (T ⟨v.proj, t • v.snd⟩).snd⟩ := by
  simp [verticalRescale, ht]

/-- At `t = 1` the vertical rescaling is the map itself. -/
@[simp]
theorem verticalRescale_one (T : TotalSpace F V → TotalSpace F V) (v : TotalSpace F V) :
    verticalRescale T 1 v = T v := by
  rw [verticalRescale_of_ne_zero T one_ne_zero, one_smul, inv_one, one_smul]

/-- A map fixing the zero vector `0_b` has every vertical rescaling fixing it. -/
theorem verticalRescale_zeroSection {b : B} (hT0 : T (zeroSection F V b) = zeroSection F V b)
    (t : ℝ) : verticalRescale T t (zeroSection F V b) = zeroSection F V b := by
  simp only [zeroSection] at hT0 ⊢
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [verticalRescale_of_ne_zero T ht]
    dsimp only
    rw [smul_zero, hT0, smul_zero]

/-- For `t ≠ 0`, the vertical rescaling of the vector of coordinate `y` over `x` in a linear
trivialization `e` has fibre coordinate the rescaling `TauCeti.derivativeRescale` of the fibre
coordinate of `T` in `e`, as long as `T` fixes `0_x` and `T (t • v)` lies in the source of `e`. -/
private theorem verticalRescale_mk_symm (e : Trivialization F (π F V)) [e.IsLinear ℝ] {x : B}
    (hxe : x ∈ e.baseSet) (hT0 : T (zeroSection F V x) = zeroSection F V x) (D : F →L[ℝ] F)
    {t : ℝ} (ht : t ≠ 0) {y : F} (hq : T ⟨x, e.symm x (t • y)⟩ ∈ e.source) :
    verticalRescale T t ⟨x, e.symm x y⟩ =
      ⟨(T ⟨x, e.symm x (t • y)⟩).proj, e.symm (T ⟨x, e.symm x (t • y)⟩).proj
          (derivativeRescale (fun y ↦ (e (T ⟨x, e.symm x y⟩)).2) D t y)⟩ := by
  have hq0 : (e (T ⟨x, e.symm x 0⟩)).2 = 0 := by
    rw [e.mk_symm_zero ℝ hxe, hT0, e.zeroSection ℝ hxe]
  rw [verticalRescale_of_ne_zero T ht, derivativeRescale_of_ne_zero _ _ ht,
    ← e.symm_apply_smul hxe t y, hq0, sub_zero, e.symm_apply_smul (e.mem_source.1 hq),
    e.symm_apply_apply_mk (e.mem_source.1 hq)]

/-- The vertical rescalings of the vector of coordinate `y` over `x` in a linear trivialization `e`
tend to the vector of coordinate `D y`, if `T` fixes `0_x` and is continuous there and the fibre
coordinate of `T` over `x` has derivative `D` at `0`. -/
private theorem tendsto_verticalRescale_mk_symm (e : Trivialization F (π F V)) [e.IsLinear ℝ]
    {x : B} (hxe : x ∈ e.baseSet) (hT : ContinuousAt T (zeroSection F V x))
    (hT0 : T (zeroSection F V x) = zeroSection F V x) {D : F →L[ℝ] F}
    (hD : HasFDerivAt (fun y ↦ (e (T ⟨x, e.symm x y⟩)).2) D 0) (y : F) :
    Tendsto (fun t ↦ verticalRescale T t ⟨x, e.symm x y⟩) (𝓝[≠] 0)
      (𝓝 ⟨x, e.symm x (D y)⟩) := by
  have hsmul : Tendsto (fun t : ℝ ↦ t • y) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ y)
  -- `T (t • v)` tends to `0_x`, so its base point tends to `x`.
  have hTt : Tendsto (fun t : ℝ ↦ T ⟨x, e.symm x (t • y)⟩) (𝓝 0) (𝓝 (zeroSection F V x)) := by
    have h := (hT.comp_of_eq (e.continuousAt_mk_symm hxe 0) (e.mk_symm_zero ℝ hxe)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hsmul)
    rwa [comp_apply, e.mk_symm_zero ℝ hxe, hT0] at h
  have h₁ := (FiberBundle.continuous_proj F V).continuousAt.tendsto.comp hTt
  rw [zeroSection_proj] at h₁
  -- The rescaled coordinate tends to `D y`.
  have h₂ : Tendsto (fun t : ℝ ↦ derivativeRescale (fun y ↦ (e (T ⟨x, e.symm x y⟩)).2) D t y)
      (𝓝 0) (𝓝 (D y)) := by
    have hd := (hD.continuousAt_derivativeRescale_zero y).tendsto
    rw [derivativeRescale_zero] at hd
    exact hd.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hlim := (((e.continuousAt_mk_symm hxe (D y)).tendsto.comp (h₁.prodMk_nhds h₂))).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hTt.eventually (e.open_source.mem_nhds (e.mem_source.2 hxe)))]
    with t ht hq
  exact (verticalRescale_mk_symm e hxe hT0 D ht hq).symm

/-- A map `T` of the total space which fixes `0_b` and is differentiable there has a fibre
coordinate over `b`, in the trivialization at `b`, which is differentiable at `0`. -/
private theorem differentiableAt_snd_trivializationAt {b : B}
    (hT : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) T (zeroSection F V b))
    (hT0 : T (zeroSection F V b) = zeroSection F V b) :
    DifferentiableAt ℝ
      (fun y ↦ (trivializationAt F V b (T ⟨b, (trivializationAt F V b).symm b y⟩)).2) 0 := by
  set e := trivializationAt F V b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F V b
  -- The inclusion of the fibre over `b`, read in `e`, is differentiable.
  have hσ : MDifferentiableAt 𝓘(ℝ, F) (IB.prod 𝓘(ℝ, F))
      (fun y : F ↦ (⟨b, e.symm b y⟩ : TotalSpace F V)) 0 := by
    refine (mdifferentiableAt_totalSpace_iff IB _).2 ⟨mdifferentiableAt_const,
      mdifferentiableAt_id.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)⟩
    dsimp only [id_eq]
    rw [e.apply_mk_symm hb y]
  have h := ((mdifferentiableAt_totalSpace_iff IB _).1 (hT.comp_of_eq 0 hσ (e.mk_symm_zero ℝ hb))).2
  rw [comp_apply, e.mk_symm_zero ℝ hb, hT0, zeroSection_proj] at h
  exact h.differentiableAt

/-- **The vertical rescalings tend to the vertical linearization.** Let `T` be a map of the total
space of a vector bundle, and let `v` be a vector over `b` such that `T` fixes the zero vector `0_b`
and is differentiable there. Then the rescalings `t⁻¹ • T (t • v)` tend to the vertical
linearization `⟨b, verticalLinearization T b v.snd⟩` as `t → 0`. -/
theorem tendsto_verticalRescale (v : TotalSpace F V)
    (hT : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) T (zeroSection F V v.proj))
    (hT0 : T (zeroSection F V v.proj) = zeroSection F V v.proj) :
    Tendsto (fun t ↦ verticalRescale T t v) (𝓝[≠] 0) (𝓝 (verticalRescale T 0 v)) := by
  set e := trivializationAt F V v.proj
  have hb : v.proj ∈ e.baseSet := mem_baseSet_trivializationAt F V v.proj
  have h := tendsto_verticalRescale_mk_symm e hb hT.continuousAt hT0
    (differentiableAt_snd_trivializationAt hT hT0).hasFDerivAt (e v).2
  rw [e.symm_apply_apply_mk hb v.snd] at h
  rw [verticalRescale_zero, verticalLinearization, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, e.symmL_apply hb, e.continuousLinearMapAt_apply_of_mem ℝ hb]
  exact h

/-- **The vertical linearization in any linear trivialization.** Let `T` be a map of the total
space of a vector bundle which fixes the zero vector `0_x` and is differentiable there, and let `e`
be a linear trivialization over `x`. If the fibre coordinate of `T` over `x`, read in `e`, has
derivative `D` at `0`, then the vertical linearization of `T` at `x` is `D` read in `e`: the two are
limits of the same rescalings. -/
theorem verticalLinearization_eq_of_mem_baseSet
    (e : Trivialization F (π F V)) [e.IsLinear ℝ] {x : B} (hx : x ∈ e.baseSet)
    (hT : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) T (zeroSection F V x))
    (hT0 : T (zeroSection F V x) = zeroSection F V x) {D : F →L[ℝ] F}
    (hD : HasFDerivAt (fun y ↦ (e (T ⟨x, e.symm x y⟩)).2) D 0) :
    verticalLinearization T x = (e.symmL ℝ x).comp (D.comp (e.continuousLinearMapAt ℝ x)) := by
  ext u
  have hu : (⟨x, e.symm x (e.continuousLinearMapAt ℝ x u)⟩ : TotalSpace F V) = ⟨x, u⟩ := by
    rw [← e.symmL_apply (R := ℝ) hx, e.symmL_continuousLinearMapAt hx]
  have h := tendsto_verticalRescale_mk_symm e hx hT.continuousAt hT0 hD
    (e.continuousLinearMapAt ℝ x u)
  rw [hu] at h
  have h' := tendsto_verticalRescale ⟨x, u⟩ hT hT0
  rw [verticalRescale_zero] at h'
  -- Compare the two limits through the fibre coordinate of `e`, in the model fibre `F`.
  have hsnd {a : V x} : Tendsto (fun w ↦ (e w).2) (𝓝 ⟨x, a⟩) (𝓝 (e ⟨x, a⟩).2) :=
    (continuous_snd.continuousAt.comp (e.continuousAt (e.mem_source.2 hx))).tendsto
  have heq := tendsto_nhds_unique (hsnd.comp h') (hsnd.comp h)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e.symmL_apply hx,
    ← e.symm_apply_apply_mk hx (verticalLinearization T x u), heq, e.symm_apply_apply_mk hx]

section Chart

variable [IB.Boundaryless]

variable (T) in
/-- The data read off a map `T` of the total space in the trivialization `e` at `b₀`, on a
neighbourhood `N × ball 0 r` of `(b₀, 0)`: there `T` is continuous, stays in the source of `e`,
and its fibre coordinate is differentiable in the fibre variable `y`, with derivative `D x y`
jointly continuous in `(x, y)`. -/
private structure LocalChart (b₀ : B) where
  /-- The neighbourhood of `b₀` in the base. -/
  N : Set B
  /-- The radius in the model fibre. -/
  r : ℝ
  /-- The derivative of the fibre coordinate in the fibre variable. -/
  D : B → F → F →L[ℝ] F
  isOpen : IsOpen N
  mem : b₀ ∈ N
  subset_baseSet : N ⊆ (trivializationAt F V b₀).baseSet
  pos : 0 < r
  mem_source : ∀ x ∈ N, ∀ y ∈ ball (0 : F) r,
    T ⟨x, (trivializationAt F V b₀).symm x y⟩ ∈ (trivializationAt F V b₀).source
  hasFDerivAt : ∀ x ∈ N, ∀ y ∈ ball (0 : F) r, HasFDerivAt
    (fun y ↦ (trivializationAt F V b₀ (T ⟨x, (trivializationAt F V b₀).symm x y⟩)).2) (D x y) y
  continuousOn_D : ContinuousOn (uncurry D) (N ×ˢ ball 0 r)
  continuousOn : ContinuousOn (fun z : B × F ↦ T ⟨z.1, (trivializationAt F V b₀).symm z.1 z.2⟩)
    (N ×ˢ ball 0 r)

omit [NormedSpace ℝ F] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)] [FiberBundle F V]
  [VectorBundle ℝ F V] [IB.Boundaryless] in
/-- A vector read in a trivialization over the base point of `q` only depends on that base point. -/
private theorem mk_symm_proj_of_eq (e : Trivialization F (π F V)) {q : TotalSpace F V} {x : B}
    (h : q.proj = x) (w : F) :
    (⟨q.proj, e.symm q.proj w⟩ : TotalSpace F V) = ⟨x, e.symm x w⟩ := by
  subst h
  rfl

/-- A map `T` of the total space which fixes `0_{b₀}` and is `C¹` there is `C¹` on a ball about
`(φ b₀, 0)` when read in the chart of the total space at `0_{b₀}`, where `φ` is the extended chart
of the base at `b₀`. -/
private theorem exists_contDiffOn_ball {b₀ : B}
    (hT : ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) 1 T (zeroSection F V b₀))
    (hT0 : T (zeroSection F V b₀) = zeroSection F V b₀) :
    ∃ ρ > 0, ContDiffOn ℝ 1 (extChartAt (IB.prod 𝓘(ℝ, F)) (zeroSection F V b₀) ∘ T ∘
      (extChartAt (IB.prod 𝓘(ℝ, F)) (zeroSection F V b₀)).symm)
        (ball (extChartAt IB b₀ b₀, 0) ρ) := by
  have hψ1 := (contMDiffAt_iff.1 hT).2
  rw [hT0, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ,
    Bundle.extChartAt_zeroSection_self] at hψ1
  obtain ⟨u, hu, hψu⟩ := hψ1.contDiffOn le_rfl (by simp)
  obtain ⟨ρ, hρ, hρu⟩ := Metric.mem_nhds_iff.1 hu
  exact ⟨ρ, hρ, hψu.mono hρu⟩

omit [IB.Boundaryless] in
/-- A map `T` of the total space which fixes `0_{b₀}` and is continuous there maps the vectors of
coordinates `(x, y)` near `(b₀, 0)` in the trivialization `e` at `b₀` into the chart of the total
space at `0_{b₀}`, and then `(φ x, y)` lies in the ball of radius `ρ` about `(φ b₀, 0)`, where `φ`
is the extended chart of the base at `b₀`. -/
private theorem exists_nhds_mem_extChartAt_source {b₀ : B}
    (hT : ContinuousAt T (zeroSection F V b₀)) (hT0 : T (zeroSection F V b₀) = zeroSection F V b₀)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : Set B, ∃ r > 0, IsOpen N ∧ b₀ ∈ N ∧ ∀ x ∈ N, ∀ y ∈ ball (0 : F) r,
      T ⟨x, (trivializationAt F V b₀).symm x y⟩ ∈
        (extChartAt (IB.prod 𝓘(ℝ, F)) (zeroSection F V b₀)).source ∧
      x ∈ (extChartAt IB b₀).source ∩ (trivializationAt F V b₀).baseSet ∧
      (extChartAt IB b₀ x, y) ∈ ball (extChartAt IB b₀ b₀, 0) ρ := by
  set e := trivializationAt F V b₀
  set φ := extChartAt IB b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V b₀
  have hA : {z : B × F | T ⟨z.1, e.symm z.1 z.2⟩ ∈
      (extChartAt (IB.prod 𝓘(ℝ, F)) (zeroSection F V b₀)).source} ∈ 𝓝 (b₀, 0) := by
    refine (hT.comp_of_eq (e.continuousAt_mk_symm hb₀ 0)
      (e.mk_symm_zero ℝ hb₀)).preimage_mem_nhds ?_
    rw [comp_apply, e.mk_symm_zero ℝ hb₀, hT0]
    exact (isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)
  have hG : φ.source ∩ e.baseSet ∩ φ ⁻¹' ball (φ b₀) (ρ / 2) ∈ 𝓝 b₀ :=
    inter_mem (inter_mem (extChartAt_source_mem_nhds b₀) (e.open_baseSet.mem_nhds hb₀))
      ((continuousAt_extChartAt b₀).preimage_mem_nhds (ball_mem_nhds _ (half_pos hρ)))
  obtain ⟨N, W, hNo, hb₀N, hWo, h0W, hNW⟩ := mem_nhds_prod_iff'.1
    (inter_mem hA (prod_mem_nhds hG (ball_mem_nhds (0 : F) (half_pos hρ))))
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hWo 0 h0W
  refine ⟨N, r, hr, hNo, hb₀N, fun x hx y hy ↦ ?_⟩
  obtain ⟨hxy, ⟨hxG, hφx⟩, hy'⟩ := hNW (mk_mem_prod hx (hrW hy))
  refine ⟨hxy, hxG, ?_⟩
  rw [← ball_prod_same]
  exact ⟨ball_subset_ball (half_le_self hρ.le) hφx, ball_subset_ball (half_le_self hρ.le) hy'⟩

/-- A map `T` of the total space which fixes `0_{b₀}` and is `C¹` there has a local chart at `b₀`:
its expression `ψ` in the chart of the total space at `0_{b₀}` is `C¹` on a ball, and its fibre
coordinate is read off `ψ`. -/
private theorem nonempty_localChart {b₀ : B}
    (hT : ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) 1 T (zeroSection F V b₀))
    (hT0 : T (zeroSection F V b₀) = zeroSection F V b₀) : Nonempty (LocalChart T b₀) := by
  obtain ⟨ρ, hρ, hψb⟩ := exists_contDiffOn_ball hT hT0
  obtain ⟨N, r, hr, hNo, hb₀N, hNr⟩ :=
    exists_nhds_mem_extChartAt_source (IB := IB) hT.continuousAt hT0 hρ
  set e := trivializationAt F V b₀
  set φ := extChartAt IB b₀
  set χ := extChartAt (IB.prod 𝓘(ℝ, F)) (zeroSection F V b₀) with hχe
  set ψ : EB × F → EB × F := χ ∘ T ∘ χ.symm with hψ
  have hψd (z) (hz : z ∈ ball (φ b₀, (0 : F)) ρ) : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
    (((hψb.differentiableOn one_ne_zero) z hz).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt
  have hχ {x} (hx : x ∈ φ.source ∩ e.baseSet) (y : F) : χ.symm (φ x, y) = ⟨x, e.symm x y⟩ :=
    Bundle.extChartAt_symm_apply_extChartAt_of_mem_baseSet (zeroSection F V b₀) hx.2 hx.1 y
  -- The fibre coordinate of `T ⟨x, e.symm x y⟩` is the second component of `ψ (φ x, y)`, and
  -- `T ⟨x, e.symm x y⟩` itself is read back from `ψ` through the chart.
  have hF {x} (hx : x ∈ N) :
      (fun y ↦ (e (T ⟨x, e.symm x y⟩)).2) = fun y ↦ (ψ (φ x, y)).2 := by
    ext y : 1
    rw [hψ, comp_apply, comp_apply, hχ (hNr x hx 0 (mem_ball_self hr)).2.1 y, hχe,
      FiberBundle.extChartAt, zeroSection_proj]
    simp [e]
  have hψT {z : B × F} (hz : z ∈ N ×ˢ ball (0 : F) r) :
      ψ (φ z.1, z.2) = χ (T ⟨z.1, e.symm z.1 z.2⟩) := by
    rw [hψ, comp_apply, comp_apply, hχ (hNr _ hz.1 _ hz.2).2.1 z.2]
  have hφN : ContinuousOn (fun z : B × F ↦ (φ z.1, z.2)) (N ×ˢ ball 0 r) :=
    ((continuousOn_extChartAt b₀).comp continuousOn_fst
      fun z (hz : z ∈ N ×ˢ ball (0 : F) r) ↦ (hNr _ hz.1 _ hz.2).2.1.1).prodMk continuousOn_snd
  have hφball : MapsTo (fun z : B × F ↦ (φ z.1, z.2)) (N ×ˢ ball 0 r) (ball (φ b₀, 0) ρ) :=
    fun z hz ↦ (hNr _ hz.1 _ hz.2).2.2
  refine ⟨⟨N, r, fun x y ↦ (ContinuousLinearMap.snd ℝ EB F).comp
    ((fderiv ℝ ψ (φ x, y)).comp (ContinuousLinearMap.inr ℝ EB F)), hNo, hb₀N,
    fun x hx ↦ (hNr x hx 0 (mem_ball_self hr)).2.1.2, hr, fun x hx y hy ↦
      e.mem_source.2 ((Bundle.mem_extChartAt_source_iff _ _).1 (hNr x hx y hy).1).1,
    fun x hx y hy ↦ ?_, ?_, ?_⟩⟩
  · rw [hF hx]
    exact hasFDerivAt_snd.comp y ((hψd _ (hNr x hx y hy).2.2).comp y
      (hasFDerivAt_prodMk_right _ y))
  · exact continuousOn_const.clm_comp
      (((hψb.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp hφN hφball).clm_comp
        continuousOn_const)
  · refine ((continuousOn_extChartAt_symm (I := IB.prod 𝓘(ℝ, F)) (zeroSection F V b₀)).comp
      (hψb.continuousOn.comp hφN hφball) fun z hz ↦ ?_).congr fun z hz ↦ ?_
    · rw [comp_apply, hψT hz]
      exact χ.map_source (hNr _ hz.1 _ hz.2).1
    · rw [comp_apply, comp_apply, hψT hz, χ.left_inv (hNr _ hz.1 _ hz.2).1]

namespace LocalChart

/-- The vertical rescaling read in the trivialization at `b₀`: the base point of
`T ⟨x, e.symm x (t • y)⟩`, with the coordinate rescaled by `TauCeti.derivativeRescale`. -/
private def formula {b₀ : B} (c : LocalChart T b₀) (t : ℝ) (z : B × F) : TotalSpace F V :=
  ⟨(T ⟨z.1, (trivializationAt F V b₀).symm z.1 (t • z.2)⟩).proj,
    (trivializationAt F V b₀).symm (T ⟨z.1, (trivializationAt F V b₀).symm z.1 (t • z.2)⟩).proj
      (derivativeRescale (fun y ↦ (trivializationAt F V b₀
        (T ⟨z.1, (trivializationAt F V b₀).symm z.1 y⟩)).2) (c.D z.1 0) t z.2)⟩

/-- At `t = 0` the formula is the derivative `D x 0` read back in the trivialization. -/
private theorem formula_zero {b₀ : B} (c : LocalChart T b₀) {x : B}
    (hT0 : T (zeroSection F V x) = zeroSection F V x)
    (hx : x ∈ c.N) (y : F) :
    c.formula 0 (x, y) = ⟨x, (trivializationAt F V b₀).symm x (c.D x 0 y)⟩ := by
  have h0 : (T ⟨x, (trivializationAt F V b₀).symm x ((0 : ℝ) • y)⟩).proj = x := by
    rw [zero_smul, Trivialization.mk_symm_zero ℝ _ (c.subset_baseSet hx), hT0,
      zeroSection_proj]
  rw [formula, derivativeRescale_zero]
  exact mk_symm_proj_of_eq _ h0 _

omit [IB.Boundaryless] in
/-- Over every point of `N`, the derivative `D x 0` read in the trivialization at `b₀` is the
vertical linearization. -/
private theorem verticalLinearization_eq {b₀ : B} (c : LocalChart T b₀)
    (hT : ∀ b, ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) 1 T (zeroSection F V b))
    (hT0 : ∀ b, T (zeroSection F V b) = zeroSection F V b) {x : B} (hx : x ∈ c.N) :
    verticalLinearization T x = ((trivializationAt F V b₀).symmL ℝ x).comp
      ((c.D x 0).comp ((trivializationAt F V b₀).continuousLinearMapAt ℝ x)) :=
  verticalLinearization_eq_of_mem_baseSet _ (c.subset_baseSet hx)
    ((hT x).mdifferentiableAt one_ne_zero) (hT0 x) (c.hasFDerivAt x hx 0 (mem_ball_self c.pos))

omit [∀ b, Module ℝ (V b)] [VectorBundle ℝ F V] in
/-- The formula is jointly continuous in `t ∈ [0, 1]` and `(x, y) ∈ N × ball 0 r`. -/
private theorem continuousOn_formula {b₀ : B} (c : LocalChart T b₀) :
    ContinuousOn (fun q : ℝ × B × F ↦ c.formula q.1 q.2) (Icc 0 1 ×ˢ (c.N ×ˢ ball 0 c.r)) := by
  set e := trivializationAt F V b₀
  set S := Icc (0 : ℝ) 1 ×ˢ (c.N ×ˢ ball (0 : F) c.r)
  have hball {q : ℝ × B × F} (hq : q ∈ S) : (q.2.1, q.1 • q.2.2) ∈ c.N ×ˢ ball (0 : F) c.r :=
    ⟨hq.2.1, (convex_ball 0 c.r).smul_mem_of_zero_mem (mem_ball_self c.pos) hq.2.2 hq.1⟩
  -- The base point.
  have hT : ContinuousOn (fun q : ℝ × B × F ↦ T ⟨q.2.1, e.symm q.2.1 (q.1 • q.2.2)⟩) S :=
    c.continuousOn.comp (by fun_prop) fun q hq ↦ hball hq
  have h₁ : ContinuousOn (fun q : ℝ × B × F ↦ (T ⟨q.2.1, e.symm q.2.1 (q.1 • q.2.2)⟩).proj) S :=
    (FiberBundle.continuous_proj F V).comp_continuousOn hT
  -- The rescaled coordinate, by the family rescaling over the parameter space `N`.
  have hfam := continuousOn_derivativeRescale_family (P := c.N)
    (f := fun p y ↦ (e (T ⟨p, e.symm p y⟩)).2) (D := fun p ↦ c.D p) (r := c.r)
    (fun p y hy ↦ c.hasFDerivAt p p.property y hy)
    (c.continuousOn_D.comp (continuous_subtypeVal.prodMap continuous_id).continuousOn
      fun z hz ↦ ⟨z.1.property, hz.2⟩)
  have h₂ : ContinuousOn (fun q : ℝ × B × F ↦ derivativeRescale
      (fun y ↦ (e (T ⟨q.2.1, e.symm q.2.1 y⟩)).2) (c.D q.2.1 0) q.1 q.2.2) S := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact hfam.comp_continuous
      (f := fun q : S ↦ ((⟨q.val.2.1, q.property.2.1⟩ : c.N), q.val.1, q.val.2.2))
      (by fun_prop) fun q ↦ ⟨mem_univ _, mem_closedBall_zero_iff.2
        ((Real.norm_of_nonneg q.property.1.1).le.trans q.property.1.2), q.property.2.2⟩
  exact e.continuousOn_symm.comp (h₁.prodMk h₂) fun q hq ↦
    ⟨e.mem_source.1 (c.mem_source _ (hball hq).1 _ (hball hq).2), mem_univ _⟩

omit [IB.Boundaryless] in
/-- On the vectors whose coordinates in the trivialization at `b₀` lie in `N × ball 0 r`, the
vertical rescaling is jointly continuous in `t ∈ [0, 1]` and the vector. -/
private theorem continuousOn_verticalRescale {b₀ : B} (c : LocalChart T b₀)
    (hT : ∀ b, ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) 1 T (zeroSection F V b))
    (hT0 : ∀ b, T (zeroSection F V b) = zeroSection F V b) :
    ContinuousOn (uncurry (verticalRescale T)) (Icc 0 1 ×ˢ ((trivializationAt F V b₀).source ∩
      trivializationAt F V b₀ ⁻¹' (c.N ×ˢ ball 0 c.r))) := by
  set e := trivializationAt F V b₀
  set W := e.source ∩ e ⁻¹' (c.N ×ˢ ball (0 : F) c.r)
  -- On vectors of coordinates `(x, y)` the rescaling is the formula.
  have key (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : B) (hx : x ∈ c.N) (y : F)
      (hy : y ∈ ball (0 : F) c.r) : verticalRescale T t ⟨x, e.symm x y⟩ = c.formula t (x, y) := by
    have hxe : x ∈ e.baseSet := c.subset_baseSet hx
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [verticalRescale_zero, c.formula_zero (hT0 x) hx]
      refine TotalSpace.mk_inj.2 ?_
      dsimp only
      rw [c.verticalLinearization_eq hT hT0 hx, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← e.symmL_apply (R := ℝ) hxe,
        e.continuousLinearMapAt_symmL hxe, e.symmL_apply hxe]
    · exact verticalRescale_mk_symm e hxe (hT0 x) _ ht0 (c.mem_source x hx _
        ((convex_ball 0 c.r).smul_mem_of_zero_mem (mem_ball_self c.pos) hy ht))
  have hmaps : MapsTo (fun q : ℝ × TotalSpace F V ↦ (q.1, e q.2)) (Icc 0 1 ×ˢ W)
      (Icc 0 1 ×ˢ (c.N ×ˢ ball 0 c.r)) := fun q hq ↦ ⟨hq.1, hq.2.2⟩
  have hcont : ContinuousOn (fun q : ℝ × TotalSpace F V ↦ (q.1, e q.2)) (Icc 0 1 ×ˢ W) :=
    continuous_fst.continuousOn.prodMk
      (e.continuousOn.comp continuous_snd.continuousOn fun q hq ↦ hq.2.1)
  refine (c.continuousOn_formula.comp hcont hmaps).congr ?_
  rintro ⟨t, v⟩ ⟨ht, hv, hvN⟩
  have h := key t ht _ hvN.1 _ hvN.2
  rw [e.mk_symm_apply_self hv] at h
  exact h

end LocalChart

omit [IB.Boundaryless] in
/-- By the tube lemma, a neighbourhood `Y` of `0_{b₀}` whose vectors in the local chart at `b₀` have
all their rescalings for `t ∈ [0, 1]` in a given open neighbourhood `O` of `0_{b₀}`. -/
private theorem exists_nhds_mapsTo {b₀ : B} (c : LocalChart T b₀)
    (hT : ∀ b, ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) 1 T (zeroSection F V b))
    (hT0 : ∀ b, T (zeroSection F V b) = zeroSection F V b) {O : Set (TotalSpace F V)}
    (hO : IsOpen O) (hzO : zeroSection F V b₀ ∈ O) :
    ∃ Y : Set (TotalSpace F V), IsOpen Y ∧ zeroSection F V b₀ ∈ Y ∧
      ∀ v ∈ Y ∩ ((trivializationAt F V b₀).source ∩
        trivializationAt F V b₀ ⁻¹' (c.N ×ˢ ball (0 : F) c.r)),
        ∀ t ∈ Icc (0 : ℝ) 1, verticalRescale T t v ∈ O := by
  set e := trivializationAt F V b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V b₀
  set W₀ := e.source ∩ e ⁻¹' (c.N ×ˢ ball (0 : F) c.r)
  obtain ⟨n, hn, hnO⟩ := continuousOn_iff'.1 (c.continuousOn_verticalRescale hT hT0) O hO
  have hz : zeroSection F V b₀ ∈ W₀ := ⟨e.mem_source.2 hb₀, by
    rw [mem_preimage, e.zeroSection ℝ hb₀]
    exact ⟨c.mem, mem_ball_self c.pos⟩⟩
  obtain ⟨u, Y, -, hY, hu, hb₀Y, huY⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton (hn.inter (isOpen_univ.prod
      (e.continuousOn.isOpen_inter_preimage e.open_source (c.isOpen.prod isOpen_ball))))
    (s := Icc (0 : ℝ) 1) (t := {zeroSection F V b₀}) fun q hq ↦ by
      obtain ⟨t, v⟩ := q
      obtain ⟨ht, rfl⟩ := hq
      have hqO : (t, zeroSection F V b₀) ∈ uncurry (verticalRescale T) ⁻¹' O ∩ Icc 0 1 ×ˢ W₀ :=
        ⟨by
          rw [mem_preimage, uncurry_apply_pair, verticalRescale_zeroSection (hT0 b₀)]
          exact hzO, ht, hz⟩
      rw [hnO] at hqO
      exact ⟨hqO.1, trivial, hz⟩
  refine ⟨Y, hY, hb₀Y rfl, fun v hv t ht ↦ ?_⟩
  have hq : (t, v) ∈ n ∩ Icc 0 1 ×ˢ W₀ := ⟨(huY (mk_mem_prod (hu ht) hv.1)).1, ht, hv.2⟩
  rw [← hnO] at hq
  exact hq.1

/-- Near each point `0_{b₀}` of the zero section, a neighbourhood of `0_{b₀}`, star-shaped in each
fibre and contained in `O`, on which the vertical rescalings are jointly continuous for
`t ∈ [0, 1]` and stay in `O`. -/
private theorem exists_nhds_continuousOn_verticalRescale
    (hT : ∀ b, ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) 1 T (zeroSection F V b))
    (hT0 : ∀ b, T (zeroSection F V b) = zeroSection F V b) {O : Set (TotalSpace F V)}
    (hO : IsOpen O) (hzO : ∀ b, zeroSection F V b ∈ O) (b₀ : B) :
    ∃ W : Set (TotalSpace F V), IsOpen W ∧ zeroSection F V b₀ ∈ W ∧ W ⊆ O ∧
      (∀ v ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, (⟨v.proj, t • v.snd⟩ : TotalSpace F V) ∈ W) ∧
      ContinuousOn (uncurry (verticalRescale T)) (Icc 0 1 ×ˢ W) ∧
      MapsTo (uncurry (verticalRescale T)) (Icc 0 1 ×ˢ W) O := by
  obtain ⟨c⟩ := nonempty_localChart (hT b₀) (hT0 b₀)
  obtain ⟨Y, hY, hb₀Y, hYO⟩ := exists_nhds_mapsTo c hT hT0 hO (hzO b₀)
  set e := trivializationAt F V b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V b₀
  -- Shrink `Y ∩ O` to the vectors whose coordinates lie in a product `N × ball 0 r`.
  have hYO' : {z : B × F | (⟨z.1, e.symm z.1 z.2⟩ : TotalSpace F V) ∈ Y ∩ O} ∈ 𝓝 (b₀, 0) :=
    (e.continuousAt_mk_symm hb₀ 0).preimage_mem_nhds (by
      rw [e.mk_symm_zero ℝ hb₀]
      exact (hY.inter hO).mem_nhds ⟨hb₀Y, hzO b₀⟩)
  obtain ⟨N, Z, hNo, hb₀N, hZo, h0Z, hNZ⟩ := mem_nhds_prod_iff'.1 hYO'
  obtain ⟨r, hr, hrZ⟩ := Metric.isOpen_iff.1 hZo 0 h0Z
  set W := e.source ∩ e ⁻¹' ((N ∩ c.N) ×ˢ ball (0 : F) (min r c.r))
  have hWY {v} (hv : v ∈ W) :
      v ∈ Y ∩ O ∧ v ∈ e.source ∩ e ⁻¹' (c.N ×ˢ ball (0 : F) c.r) := by
    have hz := hNZ (mk_mem_prod hv.2.1.1 (hrZ (ball_subset_ball (min_le_left _ _) hv.2.2)))
    rw [mem_ofPred_eq, e.mk_symm_apply_self hv.1] at hz
    exact ⟨hz, hv.1, hv.2.1.2, ball_subset_ball (min_le_right _ _) hv.2.2⟩
  refine ⟨W, e.continuousOn.isOpen_inter_preimage e.open_source
      ((hNo.inter c.isOpen).prod isOpen_ball), ⟨e.mem_source.2 hb₀, ?_⟩,
    fun v hv ↦ (hWY hv).1.2, fun v hv t ht ↦ ?_, (c.continuousOn_verticalRescale hT hT0).mono
      (prod_mono subset_rfl fun v hv ↦ (hWY hv).2),
    fun q hq ↦ hYO q.2 ⟨(hWY hq.2).1.1, (hWY hq.2).2⟩ q.1 hq.1⟩
  · rw [mem_preimage, e.zeroSection ℝ hb₀]
    exact ⟨⟨hb₀N, c.mem⟩, mem_ball_self (lt_min hr c.pos)⟩
  · have hve : v.proj ∈ e.baseSet := e.mem_source.1 hv.1
    refine ⟨e.mem_source.2 hve, ?_⟩
    have hv2 := hv.2
    rw [mem_preimage, mem_prod, e.coe_fst hv.1] at hv2
    rw [mem_preimage, mem_prod, e.coe_fst' (x := ⟨v.proj, t • v.snd⟩) hve, e.snd_apply_mk_smul hve]
    exact ⟨hv2.1, (convex_ball 0 _).smul_mem_of_zero_mem (mem_ball_self (lt_min hr c.pos)) hv2.2 ht⟩

/-- **The vertical rescalings are continuous near the zero section.** Let `T` be a map of the
total space of a vector bundle over a manifold with boundaryless model which fixes the
zero section and is `C¹` at each of its points, and let `O` be an open neighbourhood of the zero
section. Then there is an open neighbourhood `W ⊆ O` of the zero section, star-shaped in each fibre,
on which the vertical rescalings `(t, v) ↦ t⁻¹ • T (t • v)`, extended at `t = 0` by the vertical
linearization, are jointly continuous for `t ∈ [0, 1]` and take values in `O`. So `T` and its
vertical linearization are homotopic through maps `W → O`. -/
theorem exists_isOpen_continuousOn_verticalRescale
    (hT : ∀ b, ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) 1 T (zeroSection F V b))
    (hT0 : ∀ b, T (zeroSection F V b) = zeroSection F V b) {O : Set (TotalSpace F V)}
    (hO : IsOpen O) (hzO : ∀ b, zeroSection F V b ∈ O) :
    ∃ W : Set (TotalSpace F V), IsOpen W ∧ (∀ b, zeroSection F V b ∈ W) ∧ W ⊆ O ∧
      (∀ v ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, (⟨v.proj, t • v.snd⟩ : TotalSpace F V) ∈ W) ∧
      ContinuousOn (uncurry (verticalRescale T)) (Icc 0 1 ×ˢ W) ∧
      MapsTo (uncurry (verticalRescale T)) (Icc 0 1 ×ˢ W) O := by
  choose W hWo hzW hWO hWs hWc hWm using
    exists_nhds_continuousOn_verticalRescale hT hT0 hO hzO
  refine ⟨⋃ b, W b, isOpen_iUnion hWo, fun b ↦ mem_iUnion.2 ⟨b, hzW b⟩,
    iUnion_subset hWO, fun v hv t ht ↦ ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.1 hv
    exact mem_iUnion.2 ⟨b, hWs b v hb t ht⟩
  · rintro ⟨t, v⟩ ⟨ht, hv⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hv
    exact (hWc b (t, v) ⟨ht, hb⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨univ ×ˢ W b, isOpen_univ.prod (hWo b), ⟨trivial, hb⟩, fun p hp ↦ ⟨hp.2.1, hp.1.2⟩⟩)
  · rintro ⟨t, v⟩ ⟨ht, hv⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hv
    exact hWm b ⟨ht, hb⟩

/-- **The vertical linearization is a continuous bundle endomorphism.** Let `T` be a map of the
total space of a vector bundle over a manifold with boundaryless model,
which fixes the zero section and is `C¹` at each of its points. Then
`v ↦ verticalLinearization T v.proj v.snd` is continuous on the whole total space. -/
theorem continuous_verticalLinearization
    (hT : ∀ b, ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) 1 T (zeroSection F V b))
    (hT0 : ∀ b, T (zeroSection F V b) = zeroSection F V b) :
    Continuous fun v : TotalSpace F V ↦
      (⟨v.proj, verticalLinearization T v.proj v.snd⟩ : TotalSpace F V) := by
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  obtain ⟨c⟩ := nonempty_localChart (hT v.proj) (hT0 v.proj)
  set e := trivializationAt F V v.proj
  have hv : v ∈ e.source := e.mem_source.2 (mem_baseSet_trivializationAt F V v.proj)
  -- Over `N`, the vertical linearization is the derivative `D x 0` read in `e`.
  set U := e.source ∩ e ⁻¹' (c.N ×ˢ univ)
  have hU : U ∈ 𝓝 v := (e.continuousOn.isOpen_inter_preimage e.open_source
    (c.isOpen.prod isOpen_univ)).mem_nhds ⟨hv, by
      rw [mem_preimage, mem_prod, e.coe_fst hv]
      exact ⟨c.mem, trivial⟩⟩
  have hfst : ContinuousOn (fun w ↦ (e w).1) U :=
    continuous_fst.comp_continuousOn (e.continuousOn.mono inter_subset_left)
  have hD : ContinuousOn (fun w ↦ c.D (e w).1 0) U :=
    (c.continuousOn_D.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, mem_ball_self c.pos⟩).comp hfst fun w hw ↦ hw.2.1
  have hg : ContinuousOn (fun w ↦ (⟨(e w).1, e.symm (e w).1 (c.D (e w).1 0 (e w).2)⟩ :
      TotalSpace F V)) U :=
    e.continuousOn_symm.comp (hfst.prodMk (hD.clm_apply
      (continuous_snd.comp_continuousOn (e.continuousOn.mono inter_subset_left))))
      fun w hw ↦ ⟨c.subset_baseSet hw.2.1, mem_univ _⟩
  refine (hg.continuousAt hU).congr (eventually_of_mem hU fun w hw ↦ ?_)
  have hwN : w.proj ∈ c.N := by
    rw [← e.coe_fst hw.1]
    exact hw.2.1
  dsimp only
  rw [e.coe_fst hw.1, c.verticalLinearization_eq hT hT0 hwN, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, e.symmL_apply (c.subset_baseSet hwN),
    e.continuousLinearMapAt_apply_of_mem ℝ (c.subset_baseSet hwN)]

/-- **The vertical linearization of a transition is a continuous bundle endomorphism.** Let `Θ₀`
and `Θ₁` be `C^k` partial diffeomorphisms (`k ≥ 1`) from the total space of a vector bundle over a
manifold with boundaryless model to a manifold `M`, both defined on the zero section and agreeing
there. Then the vertical linearization of the transition `Θ₀⁻¹ ∘ Θ₁` is continuous on the whole
total space. -/
theorem continuous_verticalLinearization_symm_comp {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] {k : ℕ∞ω} (hk : 1 ≤ k)
    (Θ₀ Θ₁ : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) IM (TotalSpace F V) M k)
    (hΘ₀ : ∀ b, zeroSection F V b ∈ Θ₀.source) (hΘ₁ : ∀ b, zeroSection F V b ∈ Θ₁.source)
    (hΘ : ∀ b, Θ₁ (zeroSection F V b) = Θ₀ (zeroSection F V b)) :
    Continuous fun v : TotalSpace F V ↦
      (⟨v.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) v.proj v.snd⟩ :
        TotalSpace F V) := by
  refine continuous_verticalLinearization (IB := IB) (fun b ↦ ?_) fun b ↦ ?_
  · have hb : Θ₁ (zeroSection F V b) ∈ Θ₀.target := hΘ b ▸ Θ₀.map_source (hΘ₀ b)
    exact ((Θ₀.symm.contMDiffOn.contMDiffAt (Θ₀.open_target.mem_nhds hb)).comp _
      (Θ₁.contMDiffOn.contMDiffAt (Θ₁.open_source.mem_nhds (hΘ₁ b)))).of_le hk
  · rw [hΘ b]
    exact Θ₀.left_inv (hΘ₀ b)

end Chart

end TauCeti
