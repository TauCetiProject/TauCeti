/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.HalfDisc
public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov
public import TauCeti.Dynamics.Billiard.PolygonalTable.Unfolding
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Developing the Katok–Zemlyakov surface into the plane

Let `P` be a polygonal billiard table with reflection group `G` and Katok–Zemlyakov surface
`S_P = (G × P)/∼`. This file constructs charts of `S_P` around all points that do not lie over a
vertex of `P`.

* On the copy `g` of the interior of the table the chart is `[g, x] ↦ g x`
  (`TauCeti.PolygonalTable.interiorChart`).
* Near a point of the relative interior of a side `S` the chart is `g x` on the copy `g` and
  `g (σ_S x) + g (x₀ - σ_S x₀)` on the copy `g σ_S`, for any `x₀` in `S`
  (`TauCeti.PolygonalTable.sideChart`). The second map is `g ∘ ρ_S`, where `ρ_S` is the reflection
  of the plane in the line through `S`, so the two half-discs form a disc.

On each copy `k` of the table both charts are `x ↦ k x` up to finitely many additive constants. Such
functions are called *developing* here (`TauCeti.PolygonalTable.IsDevelopingOn`). Two developing
functions differ, near a common point, by a constant
(`TauCeti.PolygonalTable.IsDevelopingOn.exists_eventuallyEq_add`), because their difference is
continuous and takes finitely many values. So the transition maps between the charts are locally
translations. The reflection group may be infinite in this file.

## Main definitions

* `TauCeti.PolygonalTable.IsDevelopingOn`: functions that are `x ↦ k x` on the copy `k`, up to
  finitely many additive constants.
* `TauCeti.PolygonalTable.toCarrier`: points of the plane as points of the table, with junk values.
* `TauCeti.PolygonalTable.interiorChart`: the chart on a copy of the interior.
* `TauCeti.PolygonalTable.IsSideNhd`: the open sets of the plane that a side cuts into a part in the
  table and a part whose reflection is in the table.
* `TauCeti.PolygonalTable.sideChart`: the chart around points over the relative interior of a side.

## Main results

* `TauCeti.PolygonalTable.exists_isSideNhd_ball`: small discs about a point of the relative interior
  of a side are such sets.
* `TauCeti.PolygonalTable.sideChart_point`, `TauCeti.PolygonalTable.sideChart_point_mul_reflection`:
  the values of the chart at a side on its two copies.
* `TauCeti.PolygonalTable.sideChart_point_mul_reflection_eq_add_of_mem_side`: on the second copy the
  chart is `g σ_S` up to a translation.
* `TauCeti.PolygonalTable.interiorChart_mul_smul`, `TauCeti.PolygonalTable.sideChart_mul_smul`:
  relabelling the copies by `h` multiplies the charts by `h`.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/

public section

open Set Topology Filter Metric ComplexConjugate

namespace TauCeti.PolygonalTable

variable {T : PolygonalTable}

/-! ### Developing functions -/

/-- A function `f` on the Katok–Zemlyakov surface is *developing* on an open set `V` if it is
continuous there and if, up to finitely many additive constants, it is `x ↦ k x` on the part of
the copy `k` in `V`. -/
structure IsDevelopingOn (f : T.KatokZemlyakovSurface → ℂ) (V : Set T.KatokZemlyakovSurface) :
    Prop where
  /-- The domain of a developing function is open. -/
  isOpen : IsOpen V
  /-- A developing function is continuous. -/
  continuousOn : ContinuousOn f V
  /-- On the copy `k` a developing function is `x ↦ k x + c` with `c` in a finite set. -/
  exists_finite : ∃ C : Set ℂ, C.Finite ∧ ∀ (k : T.reflectionGroup) (x : T.carrier),
    T.mirrorStructure.point k x ∈ V →
      f (T.mirrorStructure.point k x) - (k : ℂ ≃ₗᵢ[ℝ] ℂ) x ∈ C

/-- **Two developing functions differ locally by a constant.** -/
theorem IsDevelopingOn.exists_eventuallyEq_add {f f' : T.KatokZemlyakovSurface → ℂ}
    {V V' : Set T.KatokZemlyakovSurface} (h : IsDevelopingOn f V) (h' : IsDevelopingOn f' V')
    {q : T.KatokZemlyakovSurface} (hq : q ∈ V) (hq' : q ∈ V') :
    ∃ c : ℂ, f =ᶠ[𝓝 q] fun y => c + f' y := by
  obtain ⟨C, hC, hf⟩ := h.exists_finite
  obtain ⟨C', hC', hf'⟩ := h'.exists_finite
  have hV := h.isOpen.mem_nhds hq
  have hV' := h'.isOpen.mem_nhds hq'
  -- The difference takes values in a finite set, and it is continuous at `q`.
  have hfin : (Set.image2 (· - ·) C C').Finite := hC.image2 _ hC'
  have hval : ∀ y ∈ V, y ∈ V' → f y - f' y ∈ Set.image2 (· - ·) C C' := fun y hy hy' => by
    induction y using MirrorStructure.Unfolding.induction_on with
    | point k x => exact ⟨_, hf k x hy, _, hf' k x hy', by ring⟩
  have hcont : ContinuousAt (fun y => f y - f' y) q :=
    (h.continuousOn.continuousAt hV).sub (h'.continuousOn.continuousAt hV')
  have hU : (Set.image2 (· - ·) C C' \ {f q - f' q})ᶜ ∈ 𝓝 (f q - f' q) :=
    (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  refine ⟨f q - f' q, ?_⟩
  filter_upwards [hV, hV', hcont.preimage_mem_nhds hU] with y hy hy' hyU
  have : f y - f' y = f q - f' q := by_contra fun hne => hyU ⟨hval y hy hy', hne⟩
  linear_combination this

/-- A developing function is developing on every smaller open set. -/
theorem IsDevelopingOn.mono {f : T.KatokZemlyakovSurface → ℂ} {V W : Set T.KatokZemlyakovSurface}
    (h : IsDevelopingOn f V) (hW : IsOpen W) (hWV : W ⊆ V) : IsDevelopingOn f W where
  isOpen := hW
  continuousOn := h.continuousOn.mono hWV
  exists_finite := let ⟨C, hC, hf⟩ := h.exists_finite; ⟨C, hC, fun k x hx => hf k x (hWV hx)⟩

/-! ### The chart on a copy of the interior -/

variable (T) in
/-- The point of the table given by a point `w` of the plane, with a junk value if `w` is not in the
table. -/
noncomputable def toCarrier (w : ℂ) : T.carrier :=
  Function.invFun Subtype.val w

/-- For a point `w` of the table, `toCarrier w` is this point. -/
theorem coe_toCarrier {w : ℂ} (hw : w ∈ T.carrier) : (T.toCarrier w : ℂ) = w :=
  Function.invFun_eq ⟨⟨w, hw⟩, rfl⟩

@[simp]
theorem toCarrier_coe (x : T.carrier) : T.toCarrier x = x :=
  Function.leftInverse_invFun Subtype.val_injective x

/-- `toCarrier` is continuous on the table. -/
theorem continuousOn_toCarrier : ContinuousOn T.toCarrier T.carrier :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2 <|
    continuousOn_id.congr fun _ hw => coe_toCarrier hw

/-- **The chart on a copy of the interior**: on the copy `g` of the interior of the table it is
`[g, x] ↦ g x`. -/
noncomputable def interiorChart (g : T.reflectionGroup) :
    OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ where
  toFun p := (g : ℂ ≃ₗᵢ[ℝ] ℂ) (T.mirrorStructure.proj p)
  invFun z := T.mirrorStructure.point g (T.toCarrier ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm z))
  source := T.mirrorStructure.point g '' {x | (x : ℂ) ∈ interior T.carrier}
  target := (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' interior T.carrier
  map_source' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [MirrorStructure.proj_point]⟩
  map_target' := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [mem_ofPred_eq, LinearIsometryEquiv.symm_apply_apply, coe_toCarrier (interior_subset hw)]
    exact hw
  left_inv' := by
    rintro _ ⟨x, -, rfl⟩
    rw [MirrorStructure.proj_point, LinearIsometryEquiv.symm_apply_apply, toCarrier_coe]
  right_inv' := by
    rintro _ ⟨w, hw, rfl⟩
    rw [MirrorStructure.proj_point, LinearIsometryEquiv.symm_apply_apply,
      coe_toCarrier (interior_subset hw)]
  open_source := T.mirrorStructure.isOpen_image_point
    (isOpen_interior.preimage continuous_subtypeVal)
    (fun _ hx => isotropy_mirrorStructure_eq_bot_of_mem_interior hx) g
  open_target := (g : ℂ ≃ₗᵢ[ℝ] ℂ).toHomeomorph.isOpenMap _ isOpen_interior
  continuousOn_toFun := ((g : ℂ ≃ₗᵢ[ℝ] ℂ).continuous.comp
    (continuous_subtypeVal.comp T.mirrorStructure.continuous_proj)).continuousOn
  continuousOn_invFun := by
    refine (T.mirrorStructure.continuous_point g).comp_continuousOn
      (continuousOn_toCarrier.comp (g : ℂ ≃ₗᵢ[ℝ] ℂ).symm.continuous.continuousOn ?_)
    rintro _ ⟨w, hw, rfl⟩
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact interior_subset hw

/-- The domain of the chart on the copy `g` of the interior is this copy. -/
theorem source_interiorChart (g : T.reflectionGroup) : (interiorChart g).source =
    T.mirrorStructure.point g '' {x | (x : ℂ) ∈ interior T.carrier} :=
  (rfl)

/-- The chart on the copy `g` of the interior maps onto the interior of `g P`. -/
theorem target_interiorChart (g : T.reflectionGroup) :
    (interiorChart g).target = (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' interior T.carrier :=
  (rfl)

/-- **On the copy `g` of the interior the chart is `x ↦ g x`.** -/
@[simp]
theorem interiorChart_point (g k : T.reflectionGroup) (x : T.carrier) :
    interiorChart g (T.mirrorStructure.point k x) = (g : ℂ ≃ₗᵢ[ℝ] ℂ) x :=
  congrArg (fun y : T.carrier => (g : ℂ ≃ₗᵢ[ℝ] ℂ) y) (MirrorStructure.proj_point _ k x)

/-- The point `[k, x]` lies in the copy `g` of the interior exactly when `k = g` and `x` is an
interior point of the table. -/
@[simp]
theorem point_mem_source_interiorChart {g k : T.reflectionGroup} {x : T.carrier} :
    T.mirrorStructure.point k x ∈ (interiorChart g).source ↔
      k = g ∧ (x : ℂ) ∈ interior T.carrier := by
  rw [source_interiorChart]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨rfl, rfl⟩ := (point_eq_point_iff_of_mem_interior hy).1 hyx
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, rfl⟩

/-- **Relabelling by `h` multiplies the charts on the copies of the interior by `h`**: it carries
the chart on the copy `g` to the chart on the copy `h g`. -/
theorem interiorChart_mul_smul (h g : T.reflectionGroup) (p : T.KatokZemlyakovSurface) :
    interiorChart (h * g) (h • p) = (h : ℂ ≃ₗᵢ[ℝ] ℂ) (interiorChart g p) := by
  induction p using MirrorStructure.Unfolding.induction_on with
  | point k x =>
    rw [MirrorStructure.smul_point, interiorChart_point, interiorChart_point, Subgroup.coe_mul,
      LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- Relabelling by `h` carries the copy `g` of the interior to the copy `h g`. -/
theorem smul_mem_source_interiorChart {h g : T.reflectionGroup} {p : T.KatokZemlyakovSurface} :
    h • p ∈ (interiorChart (h * g)).source ↔ p ∈ (interiorChart g).source := by
  induction p using MirrorStructure.Unfolding.induction_on with
  | point k x =>
    rw [MirrorStructure.smul_point, point_mem_source_interiorChart,
      point_mem_source_interiorChart, mul_right_inj]

/-- The chart on a copy of the interior is developing. -/
theorem isDevelopingOn_interiorChart (g : T.reflectionGroup) :
    IsDevelopingOn (interiorChart g) (interiorChart g).source where
  isOpen := (interiorChart g).open_source
  continuousOn := (interiorChart g).continuousOn
  exists_finite := by
    refine ⟨{0}, finite_singleton 0, fun k x hx => ?_⟩
    obtain ⟨rfl, -⟩ := point_mem_source_interiorChart.1 hx
    rw [interiorChart_point, sub_self]
    exact mem_singleton 0

/-! ### Neighbourhoods of points of a side -/

/-- An open set `W` of the plane is a *side neighbourhood* for the side `S` of the table if each of
its points lies in the table or has its reflection in `S` in the table, and both hold only for the
points of `W` in the relative interior of `S`. Small discs about the points of the relative interior
of `S` have this property (`TauCeti.PolygonalTable.exists_isSideNhd_ball`). -/
structure IsSideNhd (s : T.Side) (W : Set ℂ) : Prop where
  /-- A side neighbourhood is open. -/
  isOpen : IsOpen W
  /-- A point of a side neighbourhood lies in the table or its reflection does. -/
  mem_or_mem : ∀ w ∈ W, w ∈ T.carrier ∨ sideLineReflection s w ∈ T.carrier
  /-- A point of a side neighbourhood that lies in the table with its reflection lies in the
  relative interior of the side. -/
  mem_sideInterior : ∀ w ∈ W, w ∈ T.carrier → sideLineReflection s w ∈ T.carrier →
    w ∈ T.sideInterior s

/-- **Near a point of the relative interior of a side, the table and its reflection in the side form
a disc**, and they meet in the side. -/
theorem exists_isSideNhd_ball {s : T.Side} {p : ℂ} (hp : p ∈ T.sideInterior s) :
    ∃ r > 0, IsSideNhd s (ball p r) := by
  have hps := T.sideInterior_subset_side s hp
  obtain ⟨r₁, hr₁, hf⟩ := T.exists_ball_inter_frontier_subset_side hp
  obtain ⟨r₂, hr₂, ε, -, hh⟩ := exists_halfDisc hp
  have hv : T.vertexSetᶜ ∈ 𝓝 p := T.finite_vertexSet.isClosed.isOpen_compl.mem_nhds
    fun h => Set.disjoint_left.1 (T.disjoint_sideInterior_vertexSet s) hp h
  obtain ⟨r₃, hr₃, hv⟩ := Metric.mem_nhds_iff.1 hv
  have hsub {r} (hr : min (min r₁ r₂) r₃ ≤ r) : ball p (min (min r₁ r₂) r₃) ⊆ ball p r :=
    ball_subset_ball hr
  have hρ {w} (hw : w ∈ ball p (min (min r₁ r₂) r₃)) :
      sideLineReflection s w ∈ ball p (min (min r₁ r₂) r₃) := by
    rw [mem_ball] at hw ⊢
    rwa [← sideLineReflection_eq_self hps, AffineIsometryEquiv.dist_map]
  have h₁ : min (min r₁ r₂) r₃ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : min (min r₁ r₂) r₃ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨min (min r₁ r₂) r₃, lt_min (lt_min hr₁ hr₂) hr₃, isOpen_ball, fun w hw => ?_,
    fun w hw hwT hwT' => ?_⟩
  · rw [(hh w (hsub h₂ hw)).2, (hh _ (hsub h₂ (hρ hw))).2, sideHeight_sideLineReflection hps,
      mul_neg, neg_nonneg]
    exact le_total _ _
  · have h := (hh _ (hsub h₂ (hρ hw))).2.1 hwT'
    rw [sideHeight_sideLineReflection hps, mul_neg, neg_nonneg] at h
    have hwf : w ∈ frontier T.carrier :=
      (mem_frontier_iff_notMem_interior hwT).2 fun hi => ((hh w (hsub h₂ hw)).1.1 hi).not_ge h
    rw [sideInterior_eq_side_sdiff_vertexSet]
    exact ⟨hf ⟨hsub h₁ hw, hwf⟩, hv (hsub (min_le_right _ _) hw)⟩

namespace IsSideNhd

variable {s : T.Side} {W : Set ℂ}

/-- The points of the table in a side neighbourhood are interior points or points of the relative
interior of the side. -/
theorem mem_interior_or_mem_sideInterior (hW : IsSideNhd s W) {w : ℂ} (hw : w ∈ W)
    (hwT : w ∈ T.carrier) : w ∈ interior T.carrier ∨ w ∈ T.sideInterior s := by
  refine or_iff_not_imp_left.2 fun hwi => hW.mem_sideInterior w hw hwT ?_
  -- There are points `w'` close to `w` outside the table, and their reflections are in the table.
  have hcl : w ∈ closure (W ∩ T.carrierᶜ) := by
    rw [interior_eq_compl_closure_compl, mem_compl_iff, not_not] at hwi
    exact hW.isOpen.inter_closure ⟨hw, hwi⟩
  refine T.isClosed_carrier.closure_subset ((map_mem_closure
    (sideLineReflection s).continuous hcl) fun w' hw' =>
    (hW.mem_or_mem w' hw'.1).resolve_left hw'.2)

/-- A point outside the table in a side neighbourhood is the reflection of an interior point. -/
theorem sideLineReflection_mem_interior (hW : IsSideNhd s W) {w : ℂ} (hw : w ∈ W)
    (hwT : w ∉ T.carrier) : sideLineReflection s w ∈ interior T.carrier := by
  have hopen : IsOpen (sideLineReflection s '' (W ∩ T.carrierᶜ)) :=
    (sideLineReflection s).toHomeomorph.isOpenMap _
      (hW.isOpen.inter T.isClosed_carrier.isOpen_compl)
  refine mem_interior.2 ⟨_, ?_, hopen, mem_image_of_mem _ ⟨hw, hwT⟩⟩
  rintro _ ⟨w', hw', rfl⟩
  exact (hW.mem_or_mem w' hw'.1).resolve_left hw'.2

/-- A point of the table whose reflection lies in a side neighbourhood is an interior point or a
point of the relative interior of the side. -/
theorem mem_interior_or_mem_sideInterior_of_reflection (hW : IsSideNhd s W) {w : ℂ}
    (hw : sideLineReflection s w ∈ W) (hwT : w ∈ T.carrier) :
    w ∈ interior T.carrier ∨ w ∈ T.sideInterior s := by
  by_cases h : sideLineReflection s w ∈ T.carrier
  · have hs := hW.mem_sideInterior _ hw h (by rwa [sideLineReflection_sideLineReflection])
    have := sideLineReflection_eq_self (T.sideInterior_subset_side s hs)
    rw [sideLineReflection_sideLineReflection] at this
    exact .inr (this ▸ hs)
  · have := hW.sideLineReflection_mem_interior hw h
    rw [sideLineReflection_sideLineReflection] at this
    exact .inl this

end IsSideNhd

/-! ### The chart at a side -/

section SideChart

variable {s : T.Side} {W : Set ℂ} {g k : T.reflectionGroup}

/-- The domain of the chart at a side `S`: the points `[g, x]` with `x ∈ W` and the points
`[g σ_S, x]` with `ρ_S x ∈ W`. -/
private def sideSource (g : T.reflectionGroup) (s : T.Side) (W : Set ℂ) :
    Set T.KatokZemlyakovSurface :=
  {p | (∃ x : T.carrier, (x : ℂ) ∈ W ∧ T.mirrorStructure.point g x = p) ∨
    ∃ x : T.carrier, sideLineReflection s x ∈ W ∧
      T.mirrorStructure.point (g * T.mirrorStructure.reflection s) x = p}

private theorem point_mem_sideSource (hW : IsSideNhd s W) {x : T.carrier} :
    T.mirrorStructure.point k x ∈ sideSource g s W ↔ (k = g ∧ (x : ℂ) ∈ W) ∨
      (k = g * T.mirrorStructure.reflection s ∧ sideLineReflection s x ∈ W) := by
  constructor
  · rintro (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
    · rcases hW.mem_interior_or_mem_sideInterior hy y.property with hi | hs
      · obtain ⟨rfl, rfl⟩ := (point_eq_point_iff_of_mem_interior hi).1 hyx
        exact .inl ⟨rfl, hy⟩
      · obtain ⟨rfl, rfl | rfl⟩ := (point_eq_point_iff_of_mem_sideInterior hs).1 hyx
        · exact .inl ⟨rfl, hy⟩
        · exact .inr ⟨rfl, by rwa [sideLineReflection_eq_self (T.sideInterior_subset_side s hs)]⟩
    · rcases hW.mem_interior_or_mem_sideInterior_of_reflection hy y.property with hi | hs
      · obtain ⟨rfl, rfl⟩ := (point_eq_point_iff_of_mem_interior hi).1 hyx
        exact .inr ⟨rfl, hy⟩
      · obtain ⟨rfl, rfl | rfl⟩ := (point_eq_point_iff_of_mem_sideInterior hs).1 hyx
        · exact .inr ⟨rfl, hy⟩
        · rw [sideLineReflection_eq_self (T.sideInterior_subset_side s hs)] at hy
          exact .inl ⟨mul_reflection_mul_reflection g s, hy⟩
  · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩)
    · exact .inl ⟨x, hx, rfl⟩
    · exact .inr ⟨x, hx, rfl⟩

open Classical in
/-- The map of the chart at a side: `g x` on the copy `g` and `g (ρ_S x)` elsewhere. -/
private noncomputable def sideFun (g : T.reflectionGroup) (s : T.Side)
    (p : T.KatokZemlyakovSurface) : ℂ :=
  if p ∈ range (T.mirrorStructure.point g) then
    (g : ℂ ≃ₗᵢ[ℝ] ℂ) (T.mirrorStructure.proj p)
  else (g : ℂ ≃ₗᵢ[ℝ] ℂ) (sideLineReflection s (T.mirrorStructure.proj p))

private theorem sideFun_point (g : T.reflectionGroup) (s : T.Side) (x : T.carrier) :
    sideFun g s (T.mirrorStructure.point g x) = (g : ℂ ≃ₗᵢ[ℝ] ℂ) x := by
  rw [sideFun, ite_eq_left (mem_range_self x), MirrorStructure.proj_point]

private theorem sideFun_point_mul (hW : IsSideNhd s W) {x : T.carrier}
    (hx : sideLineReflection s x ∈ W) :
    sideFun g s (T.mirrorStructure.point (g * T.mirrorStructure.reflection s) x) =
      (g : ℂ ≃ₗᵢ[ℝ] ℂ) (sideLineReflection s x) := by
  rw [sideFun, MirrorStructure.proj_point]
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    rcases hW.mem_interior_or_mem_sideInterior_of_reflection hx x.property with hi | hs
    · exact absurd ((point_eq_point_iff_of_mem_interior hi).1 hy.symm).2.symm
        (mul_reflection_ne g s)
    · rw [sideLineReflection_eq_self (T.sideInterior_subset_side s hs)]
  · rfl

open Classical in
/-- The inverse of the chart at a side. -/
private noncomputable def sideInv (g : T.reflectionGroup) (s : T.Side) (w : ℂ) :
    T.KatokZemlyakovSurface :=
  if w ∈ T.carrier then T.mirrorStructure.point g (T.toCarrier w)
  else T.mirrorStructure.point (g * T.mirrorStructure.reflection s)
    (T.toCarrier (sideLineReflection s w))

private theorem sideInv_of_mem {w : ℂ} (hw : w ∈ T.carrier) :
    sideInv g s w = T.mirrorStructure.point g ⟨w, hw⟩ := by
  rw [sideInv, ite_eq_left hw]
  exact congrArg _ (Subtype.ext (coe_toCarrier hw))

private theorem sideInv_of_reflection_mem (hW : IsSideNhd s W) {w : ℂ} (hw : w ∈ W)
    (hw' : sideLineReflection s w ∈ T.carrier) :
    sideInv g s w = T.mirrorStructure.point (g * T.mirrorStructure.reflection s)
      ⟨sideLineReflection s w, hw'⟩ := by
  by_cases h : w ∈ T.carrier
  · have hs := hW.mem_sideInterior w hw h hw'
    rw [sideInv_of_mem h, point_eq_point_iff_of_mem_sideInterior hs]
    exact ⟨Subtype.ext (sideLineReflection_eq_self (T.sideInterior_subset_side s hs)).symm,
      .inr rfl⟩
  · rw [sideInv, ite_eq_right h]
    exact congrArg _ (Subtype.ext (coe_toCarrier hw'))

private theorem continuousOn_sideInv (hW : IsSideNhd s W) : ContinuousOn (sideInv g s) W := by
  have h₁ : ContinuousOn (sideInv g s) (W ∩ T.carrier) := by
    refine ((T.mirrorStructure.continuous_point g).comp_continuousOn
      (continuousOn_toCarrier.mono inter_subset_right)).congr fun w hw => ?_
    rw [sideInv, ite_eq_left hw.2, Function.comp_apply]
  have h₂ : ContinuousOn (sideInv g s) (W ∩ sideLineReflection s ⁻¹' T.carrier) := by
    refine ((T.mirrorStructure.continuous_point (g * T.mirrorStructure.reflection s))
      |>.comp_continuousOn (continuousOn_toCarrier.comp
        (sideLineReflection s).continuous.continuousOn
        fun _ (hw : _ ∈ W ∩ _) => hw.2)).congr fun w hw => ?_
    rw [sideInv_of_reflection_mem hW hw.1 hw.2]
    exact congrArg _ (Subtype.ext (coe_toCarrier hw.2).symm)
  intro w hw
  have hcover : W ⊆ (W ∩ T.carrier) ∪ (W ∩ sideLineReflection s ⁻¹' T.carrier) := fun w hw =>
    (hW.mem_or_mem w hw).imp (⟨hw, ·⟩) (⟨hw, ·⟩)
  have key {A : Set ℂ} (hA : IsClosed A) (h : ContinuousOn (sideInv g s) (W ∩ A)) :
      ContinuousWithinAt (sideInv g s) (W ∩ A) w := by
    by_cases hwA : w ∈ A
    · exact h w ⟨hw, hwA⟩
    · refine continuousWithinAt_of_notMem_closure fun hcl => hwA ?_
      exact hA.closure_subset (closure_mono inter_subset_right hcl)
  exact ((key T.isClosed_carrier h₁).union (key (T.isClosed_carrier.preimage
    (sideLineReflection s).continuous) h₂)).mono hcover

private theorem isOpen_sideSource (hW : IsSideNhd s W) : IsOpen (sideSource g s W) := by
  refine T.mirrorStructure.isOpen_unfolding_iff.2 fun k => ?_
  have : T.mirrorStructure.point k ⁻¹' sideSource g s W =
      ({_x | k = g} ∩ Subtype.val ⁻¹' W) ∪ ({_x | k = g * T.mirrorStructure.reflection s} ∩
        (fun x : T.carrier => sideLineReflection s x) ⁻¹' W) := by
    ext x
    exact point_mem_sideSource hW
  rw [this]
  exact (isOpen_const.inter (hW.isOpen.preimage continuous_subtypeVal)).union
    (isOpen_const.inter (hW.isOpen.preimage
      ((sideLineReflection s).continuous.comp continuous_subtypeVal)))

private theorem continuousOn_sideFun (hW : IsSideNhd s W) :
    ContinuousOn (sideFun g s) (sideSource g s W) := by
  refine (T.mirrorStructure.continuousOn_unfolding_iff (isOpen_sideSource hW)).2 fun k => ?_
  by_cases hk : k = g
  · subst hk
    simp only [sideFun_point]
    exact ((k : ℂ ≃ₗᵢ[ℝ] ℂ).continuous.comp continuous_subtypeVal).continuousOn
  · refine ((g : ℂ ≃ₗᵢ[ℝ] ℂ).continuous.comp ((sideLineReflection s).continuous.comp
      continuous_subtypeVal)).continuousOn.congr fun x hx => ?_
    obtain ⟨h, -⟩ | ⟨rfl, hx'⟩ := (point_mem_sideSource hW).1 hx
    · exact absurd h hk
    · exact sideFun_point_mul hW hx'

/-- **The chart at a side.** Let `W` be a side neighbourhood for the side `S`, for instance a small
disc about a point of the relative interior of `S`. The chart is `g x` at the points `[g, x]` with
`x ∈ W` and `g (ρ_S x)` at the points `[g σ_S, x]` with `ρ_S x ∈ W`, where `ρ_S` is the reflection
in the line through `S`. It maps onto `g W`. -/
noncomputable def sideChart (g : T.reflectionGroup) (hW : IsSideNhd s W) :
    OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ where
  toFun := sideFun g s
  invFun z := sideInv g s ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm z)
  source := sideSource g s W
  target := (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' W
  map_source' := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, hx, (sideFun_point g s x).symm⟩
    · exact ⟨_, hx, (sideFun_point_mul hW hx).symm⟩
  map_target' := by
    rintro _ ⟨w, hw, rfl⟩
    rw [LinearIsometryEquiv.symm_apply_apply]
    rcases hW.mem_or_mem w hw with h | h
    · exact .inl ⟨⟨w, h⟩, hw, (sideInv_of_mem h).symm⟩
    · refine .inr ⟨⟨_, h⟩, ?_, (sideInv_of_reflection_mem hW hw h).symm⟩
      rwa [sideLineReflection_sideLineReflection]
  left_inv' := by
    rintro _ (⟨x, -, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [sideFun_point, LinearIsometryEquiv.symm_apply_apply, sideInv_of_mem x.property]
    · have hx' : sideLineReflection s (sideLineReflection s x) ∈ T.carrier := by
        rw [sideLineReflection_sideLineReflection]
        exact x.property
      rw [sideFun_point_mul hW hx, LinearIsometryEquiv.symm_apply_apply,
        sideInv_of_reflection_mem hW hx hx']
      exact congrArg _ (Subtype.ext (sideLineReflection_sideLineReflection s x))
  right_inv' := by
    rintro _ ⟨w, hw, rfl⟩
    rw [LinearIsometryEquiv.symm_apply_apply]
    rcases hW.mem_or_mem w hw with h | h
    · rw [sideInv_of_mem h, sideFun_point]
    · rw [sideInv_of_reflection_mem hW hw h, sideFun_point_mul hW
        (by rwa [sideLineReflection_sideLineReflection]), sideLineReflection_sideLineReflection]
  open_source := isOpen_sideSource hW
  open_target := (g : ℂ ≃ₗᵢ[ℝ] ℂ).toHomeomorph.isOpenMap _ hW.isOpen
  continuousOn_toFun := continuousOn_sideFun hW
  continuousOn_invFun := by
    refine (continuousOn_sideInv hW).comp (g : ℂ ≃ₗᵢ[ℝ] ℂ).symm.continuous.continuousOn ?_
    rintro _ ⟨w, hw, rfl⟩
    rwa [LinearIsometryEquiv.symm_apply_apply]

/-- The domain of the chart at a side `S` consists of the points `[g, x]` with `x ∈ W` and the
points `[g σ_S, x]` with `ρ_S x ∈ W`. -/
@[simp]
theorem point_mem_source_sideChart (hW : IsSideNhd s W) {x : T.carrier} :
    T.mirrorStructure.point k x ∈ (sideChart g hW).source ↔ (k = g ∧ (x : ℂ) ∈ W) ∨
      (k = g * T.mirrorStructure.reflection s ∧ sideLineReflection s x ∈ W) :=
  point_mem_sideSource hW

/-- The chart at a side maps onto `g W`. -/
theorem target_sideChart (g : T.reflectionGroup) (hW : IsSideNhd s W) :
    (sideChart g hW).target = (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' W :=
  (rfl)

/-- **On the copy `g` the chart at a side is `x ↦ g x`.** -/
@[simp]
theorem sideChart_point (g : T.reflectionGroup) (hW : IsSideNhd s W) (x : T.carrier) :
    sideChart g hW (T.mirrorStructure.point g x) = (g : ℂ ≃ₗᵢ[ℝ] ℂ) x :=
  sideFun_point g s x

/-- **On the copy `g σ_S` the chart at the side `S` is `x ↦ g (ρ_S x)`**, where `ρ_S` is the
reflection in the line through `S`. -/
@[simp]
theorem sideChart_point_mul_reflection (g : T.reflectionGroup) (hW : IsSideNhd s W) {x : T.carrier}
    (hx : sideLineReflection s x ∈ W) :
    sideChart g hW (T.mirrorStructure.point (g * T.mirrorStructure.reflection s) x) =
      (g : ℂ ≃ₗᵢ[ℝ] ℂ) (sideLineReflection s x) :=
  sideFun_point_mul hW hx

/-- On the copy `g σ_S` the chart at the side `S` is `x ↦ g (σ_S x) + g (x₀ - σ_S x₀)`, for every
point `x₀` of `S`. -/
theorem sideChart_point_mul_reflection_eq_add_of_mem_side (g : T.reflectionGroup)
    (hW : IsSideNhd s W) {x₀ : ℂ} (hx₀ : x₀ ∈ T.side s) {x : T.carrier}
    (hx : sideLineReflection s x ∈ W) :
    sideChart g hW (T.mirrorStructure.point (g * T.mirrorStructure.reflection s) x) =
      ((g * T.mirrorStructure.reflection s : T.reflectionGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) x +
        (g : ℂ ≃ₗᵢ[ℝ] ℂ) (x₀ - Billiard.sideReflection s.direction x₀) := by
  rw [sideChart_point_mul_reflection g hW hx, sideLineReflection_eq_add_of_mem_side hx₀,
    map_add, Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
    coe_reflection_mirrorStructure]

/-- Relabelling by `h` carries the domain of the chart at the side `S` on the copies `g` and `g σ_S`
to that of the chart on the copies `h g` and `h g σ_S`. -/
theorem smul_mem_source_sideChart (hW : IsSideNhd s W) {h : T.reflectionGroup}
    {p : T.KatokZemlyakovSurface} :
    h • p ∈ (sideChart (h * g) hW).source ↔ p ∈ (sideChart g hW).source := by
  induction p using MirrorStructure.Unfolding.induction_on with
  | point k x =>
    rw [MirrorStructure.smul_point, point_mem_source_sideChart, point_mem_source_sideChart,
      mul_right_inj, mul_assoc, mul_right_inj]

/-- **Relabelling by `h` multiplies the charts at the sides by `h`**: it carries the chart at a side
on the copy `g` to the chart at this side on the copy `h g`. -/
theorem sideChart_mul_smul (h g : T.reflectionGroup) (hW : IsSideNhd s W)
    (p : T.KatokZemlyakovSurface) :
    sideChart (h * g) hW (h • p) = (h : ℂ ≃ₗᵢ[ℝ] ℂ) (sideChart g hW p) := by
  have hp : h • p ∈ range (T.mirrorStructure.point (h * g)) ↔
      p ∈ range (T.mirrorStructure.point g) :=
    exists_congr fun x => by rw [← MirrorStructure.smul_point, smul_left_cancel_iff]
  change sideFun (h * g) s (h • p) = (h : ℂ ≃ₗᵢ[ℝ] ℂ) (sideFun g s p)
  rw [sideFun, sideFun, MirrorStructure.proj_smul, Subgroup.coe_mul, LinearIsometryEquiv.coe_mul,
    Function.comp_apply, Function.comp_apply]
  by_cases hpg : p ∈ range (T.mirrorStructure.point g)
  · rw [ite_eq_left hpg, ite_eq_left (hp.2 hpg)]
  · rw [ite_eq_right hpg, ite_eq_right (mt hp.1 hpg)]

/-- The chart at a side is developing. -/
theorem isDevelopingOn_sideChart (g : T.reflectionGroup) (hW : IsSideNhd s W) :
    IsDevelopingOn (sideChart g hW) (sideChart g hW).source where
  isOpen := (sideChart g hW).open_source
  continuousOn := (sideChart g hW).continuousOn
  exists_finite := by
    refine ⟨{0, (g : ℂ ≃ₗᵢ[ℝ] ℂ) (s.start - Billiard.sideReflection s.direction s.start)},
      toFinite _, fun k x hx => ?_⟩
    obtain ⟨rfl, -⟩ | ⟨rfl, hx'⟩ := (point_mem_source_sideChart hW).1 hx
    · exact .inl (by rw [sideChart_point, sub_self])
    · exact .inr (by
        rw [sideChart_point_mul_reflection_eq_add_of_mem_side g hW s.start_mem_side hx',
          add_sub_cancel_left]
        exact mem_singleton _)

end SideChart

end TauCeti.PolygonalTable
