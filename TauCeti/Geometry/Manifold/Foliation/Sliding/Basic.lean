/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.LeafwisePath
public import Mathlib.Topology.UnitInterval
public import TauCeti.Geometry.Manifold.Foliation.Transversal

/-!
# Slidings of leafwise paths between transversals

Let `γ` be a leafwise path of a foliation `F` from a point `ι₀ z₀` of a transversal `ι₀ : N₀ → M`
to a point of a transversal `ι₁ : N₁ → M`. A sliding of `γ` from `ι₀` to `ι₁` is a continuous
family `Γ z` of leafwise paths, for `z` in an open neighbourhood `U` of `z₀`, with `Γ z₀ = γ` on
`[0, 1]` and `Γ z` running from `ι₀ z` to a point `ι₁ (h z)`. The endpoint map `h` slides the
points of `ι₀` near `z₀` along the leaves to points of `ι₁`, and its germ at `z₀` is the holonomy
germ of `γ` (Connes; Kordyukov). In `Holonomy.Basic`,
`TauCeti.Foliation.IsSliding.germ_eq_of_isSliding` proves that two slidings of the same path from
`ι₀` to `ι₁` have equal endpoint germs under its regularity hypotheses, and `Sliding.Existence`
proves, on a manifold modelled on a finite-dimensional space without boundary, that every leafwise
path ending at an interior point of a transversal has a sliding
(`TauCeti.Foliation.exists_isSliding`). `Holonomy.Germ` packages the endpoint germ as the holonomy
germ of a path.
For a good foliation cover, `EndpointMap` proves that the endpoint map between
boundaryless transversals is a local diffeomorphism throughout `U`.

Each sliding joins `ι₀ z` and `ι₁ (h z)` by a leafwise path, so these points lie on one leaf.
When `ι₁` is an inducing map, the endpoint map is continuous; when `ι₁` is injective, it takes
`z₀` to the point of `ι₁` at which `γ` ends. Transversals are both. A sliding restricts to smaller
open neighbourhoods of `z₀`, and the constant path at a point of a continuous `ι` slides from
`ι` to itself with the identity as endpoint map. Slidings of two consecutive leafwise paths
concatenate, when the first endpoint map is continuous, to a sliding of the concatenated path
whose endpoint map is the composite of the two endpoint maps; this is the functoriality of
holonomy, `hol(γ₂ · γ₁) = hol(γ₂) ∘ hol(γ₁)`, at the level of slidings. Reversing the paths of a
sliding, and reparametrizing them by a local inverse of the endpoint map, slides the reversed path
back, which is `hol(γ⁻¹) = hol(γ)⁻¹` at the level of slidings; the concatenations of the paths of a
sliding with their reverses slide the path followed by its reverse with the identity as endpoint
map. Reparametrizing the paths of a sliding by a `C¹` self-map of `[0, 1]` fixing its ends gives
a sliding with the same endpoint map.

For the foliation of a normed space by the translates of a subspace `S`, a straight leafwise
path slides between two parallel affine transversals by translating it, and the endpoint map is a
translation. For the lines of slope `θ` in `ℝ²`, this computes the holonomy of the leaf segment
from the vertical axis to the line `{1} × ℝ` as `v ↦ v + θ`
(`TauCeti.Foliation.isSliding_slope`).

## Main definitions

* `TauCeti.Foliation.IsSliding F ι₀ ι₁ γ z₀ U Γ h`: the family `Γ` of leafwise paths, over the open
  neighbourhood `U` of `z₀`, slides `γ` from `ι₀` to `ι₁` with endpoint map `h`.

## Main results

* `TauCeti.Foliation.IsSliding.sameLeaf`: a sliding moves points along leaves.
* `TauCeti.Foliation.IsSliding.continuousOn`: the endpoint map of a sliding into an inducing map is
  continuous.
* `TauCeti.Foliation.IsSliding.apply_eq_of_injective`: the endpoint map of a sliding into an
  injective map sends `z₀` to the point at which `γ` ends.
* `TauCeti.Foliation.IsSliding.trans`: slidings of two consecutive leafwise paths concatenate to a
  sliding of the concatenated path, whose endpoint map is the composite of the two endpoint maps.
* `TauCeti.Foliation.IsSliding.symm`: reversing the paths of a sliding gives a sliding of the
  reversed path, whose endpoint map is a local inverse of the original one.
* `TauCeti.Foliation.IsSliding.curveConcatIcc_reverse`: the paths of a sliding followed by their
  reverses slide the path followed by its reverse, with the identity as endpoint map.
* `TauCeti.Foliation.IsSliding.comp`: reparametrizing the paths of a sliding gives a sliding of the
  reparametrized path with the same endpoint map.
* `TauCeti.Foliation.IsSliding.eventually_apply_mem`: at a fixed time, the slid path stays in any
  given neighbourhood of the base path's point for parameters near `z₀`.
* `TauCeti.Foliation.IsSliding.eventually_forall_mem`: over a compact set of times, the slid paths
  stay in any open set containing the base path there, for parameters near `z₀`.
* `TauCeti.Foliation.IsSliding.eventually_snd_eq`: near a time when the base path lies in a
  foliation chart, the slid paths have the same transverse coordinate as at the original time
  for parameters sufficiently close to `z₀`.
* `TauCeti.Foliation.IsFoliationChart.exists_isSliding_of_snd_eq`: horizontal segments slide
  between continuous families of points with matching transverse coordinates.
* `TauCeti.Foliation.isSliding_const`: constant paths slide with the identity endpoint map.
* `TauCeti.Foliation.isSliding_ofSubmodule_add_smul`: straight leafwise paths slide between
  parallel affine transversals with a translation as endpoint map.
* `TauCeti.Foliation.isSliding_slope`: the holonomy of the lines of slope `θ` from the vertical
  axis to the line `{1} × ℝ` is `v ↦ v + θ`.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter II, §8.α, p. 123.
* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2.2;
  arXiv:math/0504095v2, p. 8.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  (F : Foliation I n M k)
  {N₀ N₁ : Type*} [TopologicalSpace N₀]

/-- A sliding of the leafwise path `γ` from `ι₀` to `ι₁` over `U`: `U` is an open neighbourhood of
`z₀`, and `Γ` is a family of leafwise paths, jointly continuous on `U × [0, 1]`, with `Γ z` running
from `ι₀ z` to `ι₁ (h z)` and `Γ z₀ = γ` on `[0, 1]`. When `ι₀` and `ι₁` are transversals, the
germ of the endpoint map `h` at `z₀` is the holonomy germ of `γ`. -/
structure IsSliding (ι₀ : N₀ → M) (ι₁ : N₁ → M) (γ : ℝ → M) (z₀ : N₀) (U : Set N₀)
    (Γ : N₀ → ℝ → M) (h : N₀ → N₁) : Prop where
  /-- The parameter set of a sliding is open. -/
  isOpen : IsOpen U
  /-- The parameter set of a sliding contains the base point. -/
  mem : z₀ ∈ U
  /-- The paths of a sliding depend jointly continuously on the parameter and the time. -/
  continuousOn_uncurry : ContinuousOn (Function.uncurry Γ) (U ×ˢ Icc 0 1)
  /-- The paths of a sliding are leafwise. -/
  isLeafwisePath : ∀ z ∈ U, F.IsLeafwisePath (Γ z)
  /-- The path `Γ z` of a sliding starts at `ι₀ z`. -/
  apply_zero : ∀ z ∈ U, Γ z 0 = ι₀ z
  /-- The path `Γ z` of a sliding ends at `ι₁ (h z)`. -/
  apply_one : ∀ z ∈ U, Γ z 1 = ι₁ (h z)
  /-- The path of a sliding at the base point is `γ` on `[0, 1]`. -/
  eqOn : EqOn (Γ z₀) γ (Icc 0 1)

variable {F} {ι₀ : N₀ → M} {ι₁ : N₁ → M} {γ : ℝ → M} {z₀ : N₀} {U : Set N₀}
  {Γ : N₀ → ℝ → M} {h : N₀ → N₁}

namespace IsSliding

/-- Any path of a sliding can serve as its base path, with the same family and endpoint map. -/
theorem recenter (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {z : N₀} (hz : z ∈ U) :
    F.IsSliding ι₀ ι₁ (Γ z) z U Γ h where
  isOpen := hs.isOpen
  mem := hz
  continuousOn_uncurry := hs.continuousOn_uncurry
  isLeafwisePath := hs.isLeafwisePath
  apply_zero := hs.apply_zero
  apply_one := hs.apply_one
  eqOn := eqOn_refl _ _

/-- A path that has a sliding is a leafwise path. -/
theorem isLeafwisePath_path (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) : F.IsLeafwisePath γ :=
  (hs.isLeafwisePath z₀ hs.mem).congr fun _ ht ↦ (hs.eqOn ht).symm

/-- A path that has a sliding from `ι₀` starts at `ι₀ z₀`. -/
theorem path_zero (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) : γ 0 = ι₀ z₀ :=
  (hs.eqOn (left_mem_Icc.2 zero_le_one)).symm.trans (hs.apply_zero z₀ hs.mem)

/-- A path that has a sliding to `ι₁` ends at the image under `ι₁` of the endpoint map at `z₀`. -/
theorem path_one (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) : γ 1 = ι₁ (h z₀) :=
  (hs.eqOn (right_mem_Icc.2 zero_le_one)).symm.trans (hs.apply_one z₀ hs.mem)

/-- When `ι₁` is injective, the endpoint map of a sliding sends `z₀` to the point of `ι₁` at which
the path ends. -/
theorem apply_eq_of_injective (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hι₁ : Function.Injective ι₁) {z₁ : N₁} (h₁ : γ 1 = ι₁ z₁) : h z₀ = z₁ :=
  hι₁ (hs.path_one.symm.trans h₁)

/-- A sliding moves points along the leaves: `ι₀ z` and `ι₁ (h z)` lie on one leaf. -/
theorem sameLeaf (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {z : N₀} (hz : z ∈ U) :
    F.SameLeaf (ι₀ z) (ι₁ (h z)) := by
  rw [← hs.apply_zero z hz, ← hs.apply_one z hz]
  exact (hs.isLeafwisePath z hz).sameLeaf (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)

/-- At a fixed time `t ∈ [0, 1]`, the point `Γ z t` depends continuously on `z`. -/
theorem continuousOn_apply (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun z ↦ Γ z t) U :=
  hs.continuousOn_uncurry.comp (continuousOn_id.prodMk continuousOn_const) fun _ hz ↦ ⟨hz, ht⟩

/-- When `ι₁` is an inducing map, for instance an embedding or a transversal, the endpoint map of a
sliding is continuous on its parameter set. -/
theorem continuousOn [TopologicalSpace N₁] (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hι₁ : IsInducing ι₁) : ContinuousOn h U :=
  hι₁.continuousOn_iff.2 <| (hs.continuousOn_apply (right_mem_Icc.2 zero_le_one)).congr
    fun z hz ↦ (hs.apply_one z hz).symm

/-- A sliding restricts to every smaller open neighbourhood of its base point. -/
theorem mono (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {V : Set N₀} (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (hVU : V ⊆ U) : F.IsSliding ι₀ ι₁ γ z₀ V Γ h where
  isOpen := hV
  mem := hz₀
  continuousOn_uncurry := hs.continuousOn_uncurry.mono (prod_mono hVU subset_rfl)
  isLeafwisePath z hz := hs.isLeafwisePath z (hVU hz)
  apply_zero z hz := hs.apply_zero z (hVU hz)
  apply_one z hz := hs.apply_one z (hVU hz)
  eqOn := hs.eqOn

/-- A sliding only involves its endpoint map on its parameter set, so the endpoint map may be
replaced by any map that agrees with it there. -/
theorem congr (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {h' : N₀ → N₁} (hh : EqOn h h' U) :
    F.IsSliding ι₀ ι₁ γ z₀ U Γ h' where
  isOpen := hs.isOpen
  mem := hs.mem
  continuousOn_uncurry := hs.continuousOn_uncurry
  isLeafwisePath := hs.isLeafwisePath
  apply_zero := hs.apply_zero
  apply_one z hz := (hs.apply_one z hz).trans (congrArg ι₁ (hh hz))
  eqOn := hs.eqOn

/-- A sliding only involves its base path on `[0, 1]`, so the base path may be replaced by any path
that agrees with it there. -/
theorem congr_path (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {γ' : ℝ → M} (hγ : EqOn γ γ' (Icc 0 1)) :
    F.IsSliding ι₀ ι₁ γ' z₀ U Γ h where
  isOpen := hs.isOpen
  mem := hs.mem
  continuousOn_uncurry := hs.continuousOn_uncurry
  isLeafwisePath := hs.isLeafwisePath
  apply_zero := hs.apply_zero
  apply_one := hs.apply_one
  eqOn := hs.eqOn.trans hγ

/-- **Slidings compose.** Let `Γ` slide the leafwise path `γ` from `ι₀` to `ι₁` over `U` with
endpoint map `h`, and let `Γ₂` slide `γ₂` from `ι₁`, starting at the point `h z₀` where `γ` ends, to
`ι₂` with endpoint map `h₂`. If `h` is continuous on `U`, which holds when `ι₁` is an inducing map
such as a transversal (`TauCeti.Foliation.IsSliding.continuousOn`), then the concatenations
`TauCeti.curveConcatIcc (Γ z) (Γ₂ (h z))` slide the concatenation `TauCeti.curveConcatIcc γ γ₂`
from `ι₀` to `ι₂` over `U ∩ h ⁻¹' U₂`, with the composite `h₂ ∘ h` as endpoint map. Once holonomy
germs are known not to depend on the sliding, this is the functoriality of holonomy,
`hol(γ₂ · γ) = hol(γ₂) ∘ hol(γ)`. -/
theorem trans {N₂ : Type*} [TopologicalSpace N₁] {ι₂ : N₂ → M} {γ₂ : ℝ → M} {U₂ : Set N₁}
    {Γ₂ : N₁ → ℝ → M} {h₂ : N₁ → N₂} (hs₁ : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hs₂ : F.IsSliding ι₁ ι₂ γ₂ (h z₀) U₂ Γ₂ h₂) (hh : ContinuousOn h U) :
    F.IsSliding ι₀ ι₂ (curveConcatIcc γ γ₂) z₀ (U ∩ h ⁻¹' U₂)
      (fun z ↦ curveConcatIcc (Γ z) (Γ₂ (h z))) (h₂ ∘ h) := by
  have hjoin (z : N₀) (hz : z ∈ U ∩ h ⁻¹' U₂) : Γ z 1 = Γ₂ (h z) 0 :=
    (hs₁.apply_one z hz.1).trans (hs₂.apply_zero (h z) hz.2).symm
  -- The second family, with parameter `z`, is the composite of `Γ₂` with `(z, t) ↦ (h z, t)`.
  have hΓ₂ : ContinuousOn (Function.uncurry fun z ↦ Γ₂ (h z)) ((U ∩ h ⁻¹' U₂) ×ˢ Icc 0 1) :=
    hs₂.continuousOn_uncurry.comp
      (((hh.mono inter_subset_left).comp continuousOn_fst mapsTo_fst_prod).prodMk
        continuousOn_snd)
      fun _ hp ↦ ⟨hp.1.2, hp.2⟩
  exact
    { isOpen := hh.isOpen_inter_preimage hs₁.isOpen hs₂.isOpen
      mem := ⟨hs₁.mem, hs₂.mem⟩
      continuousOn_uncurry :=
        ((hs₁.continuousOn_uncurry.mono (prod_mono inter_subset_left subset_rfl)).curveConcatIcc
          hΓ₂ hjoin).mono (prod_mono subset_rfl (subset_univ _))
      isLeafwisePath z hz := (hs₁.isLeafwisePath z hz.1).curveConcatIcc
        (hs₂.isLeafwisePath (h z) hz.2) (hjoin z hz)
      apply_zero z hz := by rw [curveConcatIcc_zero, hs₁.apply_zero z hz.1]
      apply_one z hz := by rw [curveConcatIcc_one, hs₂.apply_one (h z) hz.2, Function.comp_apply]
      eqOn := by rw [curveConcatIcc_congr hs₁.eqOn hs₂.eqOn]; exact eqOn_refl _ _ }

/-- **Slidings reverse.** Let `Γ` slide the leafwise path `γ` from `ι₀` to `ι₁` over `U` with
endpoint map `h`, and let `g` be continuous on an open set `V`, map `V` into `U`, be a right inverse
of `h` on `V`, and send a point `w₀ ∈ V` to `z₀`. Then the reversed paths `t ↦ Γ (g w) (1 - t)`
slide the reverse `t ↦ γ (1 - t)` of `γ` from `ι₁` back to `ι₀` over `V`, with endpoint map `g`.
Once holonomy germs are known not to depend on the sliding, this says that
`hol(γ⁻¹) = hol(γ)⁻¹`. -/
theorem symm [TopologicalSpace N₁] (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {V : Set N₁}
    {g : N₁ → N₀} {w₀ : N₁} (hV : IsOpen V) (hw₀ : w₀ ∈ V) (hg : ContinuousOn g V)
    (hgV : MapsTo g V U) (hhg : ∀ w ∈ V, h (g w) = w) (hgw₀ : g w₀ = z₀) :
    F.IsSliding ι₁ ι₀ (fun t ↦ γ (1 - t)) w₀ V (fun w t ↦ Γ (g w) (1 - t)) g where
  isOpen := hV
  mem := hw₀
  continuousOn_uncurry :=
    hs.continuousOn_uncurry.comp ((hg.comp continuousOn_fst mapsTo_fst_prod).prodMk
      (continuousOn_const.sub continuousOn_snd))
      fun _ hp ↦ ⟨hgV hp.1, sub_nonneg.2 hp.2.2, sub_le_self _ hp.2.1⟩
  isLeafwisePath w hw := (hs.isLeafwisePath (g w) (hgV hw)).reverse
  apply_zero w hw := by rw [sub_zero, hs.apply_one _ (hgV hw), hhg w hw]
  apply_one w hw := by rw [sub_self, hs.apply_zero _ (hgV hw)]
  eqOn t ht := by
    rw [hgw₀]
    exact hs.eqOn ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩

/-- **A path followed by its reverse slides with the identity.** Let `Γ` slide the leafwise path
`γ` from `ι₀` to `ι₁` over `U`. Then the concatenations of each `Γ z` with its reverse slide the
concatenation of `γ` with its reverse from `ι₀` back to `ι₀` over `U`, with the identity as
endpoint map. -/
theorem curveConcatIcc_reverse (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) :
    F.IsSliding ι₀ ι₀ (curveConcatIcc γ fun t ↦ γ (1 - t)) z₀ U
      (fun z ↦ curveConcatIcc (Γ z) fun t ↦ Γ z (1 - t)) id where
  isOpen := hs.isOpen
  mem := hs.mem
  continuousOn_uncurry := by
    have hrev : ContinuousOn (Function.uncurry fun z t ↦ Γ z (1 - t)) (U ×ˢ Icc 0 1) :=
      hs.continuousOn_uncurry.comp (continuousOn_fst.prodMk
        (continuousOn_const.sub continuousOn_snd)) fun _ hp ↦ ⟨hp.1, Icc.one_sub_mem hp.2⟩
    exact (hs.continuousOn_uncurry.curveConcatIcc hrev fun _ _ ↦ by rw [sub_zero]).mono
      (prod_mono subset_rfl (subset_univ _))
  isLeafwisePath z hz := (hs.isLeafwisePath z hz).curveConcatIcc (hs.isLeafwisePath z hz).reverse
    (by rw [sub_zero])
  apply_zero z hz := by rw [curveConcatIcc_zero, hs.apply_zero z hz]
  apply_one z hz := by rw [curveConcatIcc_one, sub_self, hs.apply_zero z hz, id]
  eqOn := by
    rw [curveConcatIcc_congr hs.eqOn fun _ ht ↦ hs.eqOn (Icc.one_sub_mem ht)]
    exact eqOn_refl _ _

/-- **Slidings of reparametrized paths.** Let `Γ` slide the leafwise path `γ` from `ι₀` to `ι₁`
over `U` with endpoint map `h`, and let `φ` be `C¹` on `[0, 1]`, map `[0, 1]` into itself and fix
`0` and `1`. Then the reparametrized paths `Γ z ∘ φ` slide `γ ∘ φ` from `ι₀` to `ι₁` over `U`,
with the same endpoint map. -/
theorem comp (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 1))
    (hmaps : MapsTo φ (Icc 0 1) (Icc 0 1)) (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1) :
    F.IsSliding ι₀ ι₁ (γ ∘ φ) z₀ U (fun z ↦ Γ z ∘ φ) h where
  isOpen := hs.isOpen
  mem := hs.mem
  continuousOn_uncurry := hs.continuousOn_uncurry.comp
    (continuousOn_fst.prodMk (hφ.continuousOn.comp continuousOn_snd mapsTo_snd_prod))
    fun _ hp ↦ ⟨hp.1, hmaps hp.2⟩
  isLeafwisePath z hz := (hs.isLeafwisePath z hz).comp hφ hmaps
  apply_zero z hz := by rw [Function.comp_apply, hφ₀, hs.apply_zero z hz]
  apply_one z hz := by rw [Function.comp_apply, hφ₁, hs.apply_one z hz]
  eqOn _ ht := hs.eqOn (hmaps ht)

-- The sliding locality lemmas below adapt the argument in Tau Ceti PR #56723:
-- https://github.com/TauCetiProject/TauCeti/pull/56723
/-- Near any fixed time, a sliding sends nearby parameters and times into a prescribed
neighbourhood of the corresponding point on the base path. -/
theorem exists_pos_eventually_mapsTo_ball
    (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) (t : unitInterval) {W : Set M} (hW : W ∈ 𝓝 (γ t)) :
    ∃ r > 0, ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ MapsTo (Γ z) (Metric.ball (t : ℝ) r ∩ unitInterval) W := by
  have ht : (z₀, (t : ℝ)) ∈ U ×ˢ unitInterval := ⟨hs.mem, t.property⟩
  have he : (Function.uncurry Γ) ⁻¹' W ∈ 𝓝[U ×ˢ unitInterval] (z₀, (t : ℝ)) :=
    (hs.continuousOn_uncurry _ ht) (by simpa only [Function.uncurry_apply_pair, hs.eqOn t.property]
      using hW)
  obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhdsWithin_prod_iff.1 he
  obtain ⟨C, hC, hCB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hB
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hC
  rw [nhdsWithin_eq_nhds.2 (hs.isOpen.mem_nhds hs.mem)] at hA
  refine ⟨r, hr, ?_⟩
  filter_upwards [hA, hs.isOpen.mem_nhds hs.mem] with z hz hzU
  exact ⟨hzU, fun u hu ↦ mem_preimage.1 (hsub (mk_mem_prod hz (hCB ⟨hball hu.1, hu.2⟩)))⟩

/-- At a fixed time, the points of a sliding over nearby parameters lie in any prescribed
neighbourhood of the point on the base path. -/
theorem eventually_apply_mem (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (t : unitInterval) {W : Set M} (hW : W ∈ 𝓝 (γ t)) : ∀ᶠ z in 𝓝 z₀, Γ z t ∈ W := by
  obtain ⟨r, hr, he⟩ := hs.exists_pos_eventually_mapsTo_ball t hW
  exact he.mono fun z hz ↦ hz.2 ⟨Metric.mem_ball_self hr, t.property⟩

/-- On a compact set `K` of times, the slid paths over nearby parameters stay in any open set
that contains the base path on `K`. -/
theorem eventually_forall_mem (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) {K : Set ℝ}
    (hK : IsCompact K) (hK₁ : K ⊆ Icc 0 1) {W : Set M} (hW : IsOpen W) (hγW : MapsTo γ K W) :
    ∀ᶠ z in 𝓝 z₀, ∀ t ∈ K, Γ z t ∈ W := by
  have he := hK.eventually_forall_of_forall_eventually (x₀ := z₀)
    (P := fun z t ↦ z ∈ U → t ∈ Icc (0 : ℝ) 1 → Γ z t ∈ W) fun t ht ↦ by
      have hW' : W ∈ 𝓝 (Function.uncurry Γ (z₀, t)) := by
        rw [Function.uncurry_apply_pair, hs.eqOn (hK₁ ht)]
        exact hW.mem_nhds (hγW ht)
      filter_upwards [mem_nhdsWithin_iff_eventually.1
        (hs.continuousOn_uncurry (z₀, t) ⟨hs.mem, hK₁ ht⟩ hW')] with q hq hqU hqt
      exact hq ⟨hqU, hqt⟩
  filter_upwards [he, hs.isOpen.mem_nhds hs.mem] with z hz hzU t ht
  exact hz t ht hzU (hK₁ ht)

/-- Near a time when the base path of a sliding lies in a foliation chart, the slid paths
over nearby parameters have the same transverse coordinate as at the original time. -/
theorem eventually_snd_eq
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ∞ω} (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hφ : F.IsFoliationChart φ) (hm : m ≠ 0) {t : unitInterval} (ht : γ t ∈ φ.source) :
    ∀ᶠ s : unitInterval in 𝓝 t, ∀ᶠ z in 𝓝 z₀, (φ (Γ z s)).2 = (φ (Γ z t)).2 := by
  obtain ⟨r, hr, he⟩ := hs.exists_pos_eventually_mapsTo_ball t (φ.open_source.mem_nhds ht)
  filter_upwards [continuous_subtypeVal.continuousAt (Metric.ball_mem_nhds (t : ℝ) hr)]
    with s hsball
  have hsball' : (s : ℝ) ∈ Metric.ball (t : ℝ) r := hsball
  have hsub : uIcc (s : ℝ) t ⊆ unitInterval := uIcc_subset_Icc s.property t.property
  have hball : uIcc (s : ℝ) t ⊆ Metric.ball (t : ℝ) r :=
    (convex_ball (t : ℝ) r).ordConnected.uIcc_subset hsball' (Metric.mem_ball_self hr)
  filter_upwards [he] with z hz
  have hsrc := hz.2.mono_left (subset_inter hball hsub)
  obtain hst | hts := le_total (s : ℝ) t
  · rw [uIcc_of_le hst] at hsub hsrc
    exact hφ.snd_eq_of_isLeafwisePath hm (hs.isLeafwisePath z hz.1) hsub hsrc hst
  · rw [uIcc_comm, uIcc_of_le hts] at hsub hsrc
    exact (hφ.snd_eq_of_isLeafwisePath hm (hs.isLeafwisePath z hz.1) hsub hsrc hts).symm

end IsSliding

/-- If two locally continuous families of points lie in the same plaque for each parameter
near `z₀`, horizontal segments in the chart give a sliding with endpoint map `f`. -/
theorem IsFoliationChart.exists_isSliding_of_snd_eq
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ∞ω}
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} {f : N₀ → N₁}
    (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m)
    (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) (h₁ : ∀ᶠ z in 𝓝 z₀, ContinuousAt (ι₁ ∘ f) z)
    (he : ∀ᶠ z in 𝓝 z₀, ι₀ z ∈ φ.source ∧ ι₁ (f z) ∈ φ.source ∧
      (φ (ι₀ z)).2 = (φ (ι₁ (f z))).2) :
    ∃ γ U Γ, F.IsSliding ι₀ ι₁ γ z₀ U Γ f := by
  obtain ⟨U, hU, ho, hz₀⟩ := eventually_nhds_iff.mp (he.and (h₀.and h₁))
  simp only [forall_and] at hU
  obtain ⟨⟨hsrc₀, hsrc₁, hsnd⟩, hc₀, hc₁⟩ := hU
  let a := φ ∘ ι₀
  let b := φ ∘ (ι₁ ∘ f)
  have ha : ContinuousOn a U := φ.contMDiffOn.continuousOn.comp
    (fun z hz ↦ (hc₀ z hz).continuousWithinAt) hsrc₀
  have hb : ContinuousOn b U := φ.contMDiffOn.continuousOn.comp
    (fun z hz ↦ (hc₁ z hz).continuousWithinAt) hsrc₁
  have hseg (z) (hz : z ∈ U) : segment ℝ (a z) (b z) ⊆ φ.target :=
    hφ.segment_subset_target_of_snd_eq (φ.map_source (hsrc₀ z hz)) (φ.map_source (hsrc₁ z hz))
      (hsnd z hz)
  let Δ (z : N₀) := φ.symm ∘ AffineMap.lineMap (a z) (b z) (k := ℝ)
  refine ⟨Δ z₀, U, Δ, ho, hz₀, ?_, fun z hz ↦
    hφ.isLeafwisePath_symm_comp_lineMap hm (hsnd z hz) (hseg z hz),
    ?_, ?_, eqOn_refl _ _⟩
  · have hline : ContinuousOn (fun p : N₀ × ℝ ↦ AffineMap.lineMap (a p.1) (b p.1) p.2)
        (U ×ˢ Icc 0 1) :=
      (ha.comp continuousOn_fst mapsTo_fst_prod).lineMap
        (hb.comp continuousOn_fst mapsTo_fst_prod) continuousOn_snd
    exact φ.symm.contMDiffOn.continuousOn.comp hline
      (fun p hp ↦ hseg p.1 hp.1 (lineMap_mem_segment ℝ _ _ hp.2))
  · intro z hz
    simp [Δ, a, hsrc₀ z hz]
  · intro z hz
    simp [Δ, b, hsrc₁ z hz]

variable (F) in
/-- **Constant paths slide with the identity.** The constant path at a point `ι z₀` of a continuous
map `ι` slides from `ι` to itself through the constant paths at the points of `ι`, with the
identity as endpoint map. -/
theorem isSliding_const {ι : N₀ → M} (hι : Continuous ι) (z₀ : N₀) :
    F.IsSliding ι ι (fun _ ↦ ι z₀) z₀ univ (fun z _ ↦ ι z) id where
  isOpen := isOpen_univ
  mem := mem_univ z₀
  continuousOn_uncurry := (hι.comp continuous_fst).continuousOn
  isLeafwisePath z _ := isLeafwisePath_const F (ι z)
  apply_zero _ _ := rfl
  apply_one _ _ := rfl
  eqOn _ _ := rfl

section ofSubmodule

variable (S : Submodule ℝ E) [FiniteDimensional ℝ S] (hn : 1 ≤ n)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Translation holonomy of a linear foliation.** In the foliation of `E` by the translates of
`S`, let `ι₀ z = c₀ + L z` and `ι₁ z = c₁ + L z` be parallel affine maps, and let `v ∈ S` and `w`
satisfy `c₀ + v = c₁ + L w`. Then the straight leafwise path `t ↦ ι₀ z₀ + t • v` slides from `ι₀`
to `ι₁` through the parallel paths `t ↦ ι₀ z + t • v`, with the translation `z ↦ z + w` as endpoint
map. -/
theorem isSliding_ofSubmodule_add_smul (L : G →L[ℝ] E) {c₀ c₁ v : E} (hv : v ∈ S) {w : G}
    (hw : c₀ + v = c₁ + L w) (z₀ : G) :
    (ofSubmodule S hn).IsSliding (fun z ↦ c₀ + L z) (fun z ↦ c₁ + L z)
      (fun t ↦ c₀ + L z₀ + t • v) z₀ univ (fun z t ↦ c₀ + L z + t • v) (fun z ↦ z + w) where
  isOpen := isOpen_univ
  mem := mem_univ z₀
  continuousOn_uncurry := by
    rw [Function.uncurry_def]
    fun_prop
  isLeafwisePath z _ := (isLeafwisePath_ofSubmodule_add_smul_iff S hn _ v).2 hv
  apply_zero _ _ := by simp
  apply_one z _ := by
    rw [one_smul, map_add, add_right_comm, hw]
    abel
  eqOn _ _ := rfl

end ofSubmodule

section slope

variable (hn : 1 ≤ n)

/-- **Holonomy of the lines of slope `θ`.** On `ℝ²` foliated by the lines of slope `θ`, the leaf
segment `t ↦ (t, v₀ + θ t)` from `(0, v₀)` to `(1, v₀ + θ)` slides from the vertical axis
`{0} × ℝ` to the line `{1} × ℝ` through the parallel segments `t ↦ (t, v + θ t)`, with endpoint
map `v ↦ v + θ`. -/
theorem isSliding_slope (θ v₀ : ℝ) :
    (ofSubmodule (Submodule.span ℝ {((1 : ℝ), θ)}) hn).IsSliding
      (fun v : ℝ ↦ ((0 : ℝ), v)) (fun v : ℝ ↦ ((1 : ℝ), v)) (fun t ↦ (t, v₀ + θ * t)) v₀ univ
      (fun v t ↦ (t, v + θ * t)) (fun v ↦ v + θ) := by
  have hs := isSliding_ofSubmodule_add_smul _ hn (ContinuousLinearMap.inr ℝ ℝ ℝ) (c₀ := 0)
    (c₁ := (1, 0)) (Submodule.mem_span_singleton_self ((1 : ℝ), θ)) (w := θ)
    (by ext <;> simp) v₀
  convert hs using 2 <;> (try funext v) <;> ext <;> simp [mul_comm]

end slope

end Foliation

end TauCeti
