/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.SubspaceChart

/-!
# Restriction of symplectic charts by a subspace

Let `Ω` be a continuous bilinear form on a normed space `X`, `ℋ` a subspace and `S` a subset of `X`.
A symplectic chart `D` of `S` at `0` by `ℋ` (`TauCeti.SymplecticSubspaceChart`) restricts to a
symplectic chart on the points which it sends into an open neighbourhood `U` of `0`. The restriction
is a chart of every subset `S'` with `U ∩ S' = U ∩ S`, so having a symplectic chart at `0` is a
property of the germ of `S` at `0`. In particular there are charts whose range is the part of `S` in
an arbitrarily small open neighbourhood of `0`, and is therefore open in `S`.

## Main definitions

* `TauCeti.SymplecticSubspaceChart.restrict`: the restriction of a symplectic chart to an open
  neighbourhood of `0` in the normed space, as a chart of any subset with the same germ.

## Main results

* `TauCeti.SymplecticSubspaceChart.range_restrict`: the range of the restriction.
* `TauCeti.SymplecticSubspaceChart.exists_range_eq_inter_of_mem_nhds`: charts with small range, open
  in the subset.
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.SymplecticSubspaceChart

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : X →L[ℝ] X →L[ℝ] ℝ}
  {ℋ : Submodule ℝ X} {S S' : Set X} (D : SymplecticSubspaceChart Ω ℋ S)

/-- The part of the domain of a chart which the chart sends into an open set `U`, as an open subset
of the subspace. -/
private def restrictSource {U : Set X} (hU : IsOpen U) : Opens ℋ :=
  ⟨Subtype.val '' (D ⁻¹' U), D.source.isOpen.isOpenMap_subtypeVal _
    (hU.preimage D.isEmbedding_toFun.continuous)⟩

/-- A vector is in the restricted domain if and only if it is in the domain and the chart sends it
into the open set. -/
private theorem mem_restrictSource {U : Set X} {hU : IsOpen U} {y : ℋ} :
    y ∈ D.restrictSource hU ↔ ∃ hy : y ∈ D.source, D ⟨y, hy⟩ ∈ U :=
  ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩, fun ⟨hy, h⟩ ↦ ⟨⟨y, hy⟩, h, rfl⟩⟩

/-- The restricted domain is contained in the domain. -/
private theorem restrictSource_le {U : Set X} (hU : IsOpen U) : D.restrictSource hU ≤ D.source :=
  fun _ hy ↦ (D.mem_restrictSource.1 hy).1

/-- The range of the restricted map is the part of the range in the open set. -/
private theorem range_comp_inclusion {U : Set X} (hU : IsOpen U) :
    range (D ∘ Opens.inclusion (D.restrictSource_le hU)) = U ∩ range D := by
  ext a
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(D.mem_restrictSource.1 y.property).2, _, rfl⟩
  · rintro ⟨ha, y, rfl⟩
    exact ⟨⟨y, D.mem_restrictSource.2 ⟨y.property, ha⟩⟩, rfl⟩

/-- The derivative of the restricted map. -/
private theorem mfderiv_comp_inclusion {U : Set X} (hU : IsOpen U) (y : D.restrictSource hU)
    (v : TangentSpace 𝓘(ℝ, ℋ) y) :
    mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) (D ∘ Opens.inclusion (D.restrictSource_le hU)) y v =
      mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) D (Opens.inclusion (D.restrictSource_le hU) y) v := by
  rw [mfderiv_comp_apply y ((D.contMDiff_toFun _).mdifferentiableAt (by simp))
    ((contMDiff_inclusion (n := ∞) (D.restrictSource_le hU) y).mdifferentiableAt (by simp)),
    Manifold.mfderiv_inclusion_apply]

/-- The values of the restricted symplectic form. -/
private theorem eval₂_mpullback_inclusion {U : Set X} (hU : IsOpen U) (y : D.restrictSource hU)
    (v w : TangentSpace 𝓘(ℝ, ℋ) y) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback _ (contMDiff_inclusion (D.restrictSource_le hU))
      D.form) y v w =
        SmoothBundleForm.eval₂ D.form (Opens.inclusion (D.restrictSource_le hU) y) v w :=
  (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans <| congrArg₂
    (fun a b ↦ SmoothBundleForm.eval₂ D.form (Opens.inclusion (D.restrictSource_le hU) y) a b)
      (Manifold.mfderiv_inclusion_apply _ y v) (Manifold.mfderiv_inclusion_apply _ y w)

/-- The velocity at `0` of a curve in `S'` through a point of the restricted chart is tangent to the
chart, as the curve is in `S` while it is in `U`. -/
private theorem exists_mfderiv_eq_of_inter_eq {U : Set X} (hU : IsOpen U) (hS : U ∩ S = U ∩ S')
    (y : D.restrictSource hU) {c : ℝ → X} {v : X} (hc : HasDerivAt c v 0)
    (hc0 : c 0 = D (Opens.inclusion (D.restrictSource_le hU) y)) (hcS : ∀ t, c t ∈ S') :
    ∃ w : TangentSpace 𝓘(ℝ, ℋ) (Opens.inclusion (D.restrictSource_le hU) y),
      mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) D (Opens.inclusion (D.restrictSource_le hU) y) w = v := by
  classical
  have hc0U : c 0 ∈ U := hc0 ▸ (D.mem_restrictSource.1 y.property).2
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U := hc.continuousAt.eventually_mem (hU.mem_nhds hc0U)
  have hS' {a : X} (ha : a ∈ U) (ha' : a ∈ S') : a ∈ S := (hS.ge ⟨ha, ha'⟩).2
  -- Replace the curve by its value at `0` where it has left `U`.
  refine D.exists_mfderiv_eq (Opens.inclusion (D.restrictSource_le hU) y)
    (c := fun t ↦ if c t ∈ U then c t else c 0)
    (hc.congr_of_eventuallyEq (hev.mono fun t ht ↦ ite_eq_left ht)) (by simpa using hc0) fun t ↦ ?_
  split_ifs with h
  · exact hS' h (hcS t)
  · exact hS' hc0U (hcS 0)

/-- **Restriction of a symplectic chart.** The restriction of a symplectic chart of `S` at `0` to
the points which it sends into an open neighbourhood `U` of `0`, as a symplectic chart of a subset
`S'` which agrees with `S` in `U`. -/
def restrict {U : Set X} (hU : IsOpen U) (h0 : 0 ∈ U) (hS : U ∩ S = U ∩ S') :
    SymplecticSubspaceChart Ω ℋ S' :=
  have hle := D.restrictSource_le hU
  have hi : ContMDiff 𝓘(ℝ, ℋ) 𝓘(ℝ, ℋ) ∞ (Opens.inclusion hle) := contMDiff_inclusion hle
  { source := D.restrictSource hU
    zero_mem_source := D.mem_restrictSource.2 ⟨D.zero_mem_source, by rwa [D.map_zero]⟩
    toFun := D ∘ Opens.inclusion hle
    form := SmoothForm.mpullback _ hi D.form
    contMDiff_toFun := D.contMDiff_toFun.comp hi
    isEmbedding_toFun := D.isEmbedding_toFun.comp (.inclusion hle)
    exists_range_eq := by
      obtain ⟨N, hN, hr⟩ := D.exists_range_eq
      refine ⟨N ∩ U, Filter.inter_mem hN (hU.mem_nhds h0), ?_⟩
      rw [inter_assoc, ← hS, inter_left_comm, ← hr]
      exact D.range_comp_inclusion hU
    map_zero' := D.map_zero
    mfderiv_zero_apply v := (D.mfderiv_comp_inclusion hU _ v).trans (D.mfderiv_zero_apply v)
    isSymplectic_form := by
      refine ⟨D.isSymplectic_form.isClosed.mpullback _ hi, ?_⟩
      refine SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun y v hv ↦ ?_
      exact SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 D.isSymplectic_form.isNondegenerate
        (Opens.inclusion hle y) v fun w ↦ (D.eval₂_mpullback_inclusion hU y v w).symm.trans (hv w)
    eval₂_form y v w := (D.eval₂_mpullback_inclusion hU y v w).trans <|
      (D.eval₂_form _ v w).trans <| congrArg₂ (fun a b ↦ Ω a b)
        (D.mfderiv_comp_inclusion hU y v).symm (D.mfderiv_comp_inclusion hU y w).symm
    exists_mfderiv_eq y c v hc hc0 hcS :=
      (D.exists_mfderiv_eq_of_inter_eq hU hS y hc hc0 hcS).imp fun w hw ↦
        (D.mfderiv_comp_inclusion hU y w).trans hw }

variable {U : Set X} (hU : IsOpen U) (h0 : 0 ∈ U) (hS : U ∩ S = U ∩ S')

/-- A vector is in the domain of the restriction if and only if it is in the domain of the chart and
the chart sends it into `U`. -/
@[simp]
theorem mem_restrict_source {y : ℋ} :
    y ∈ (D.restrict hU h0 hS).source ↔ ∃ hy : y ∈ D.source, D ⟨y, hy⟩ ∈ U :=
  D.mem_restrictSource (hU := hU)

/-- The restriction has the values of the chart. -/
@[simp]
theorem restrict_apply (y : (D.restrict hU h0 hS).source) :
    D.restrict hU h0 hS y = D ⟨y, ((D.mem_restrict_source hU h0 hS).1 y.property).1⟩ :=
  (rfl)

/-- The range of the restriction to `U` is the part of the range in `U`. -/
@[simp]
theorem range_restrict : range (D.restrict hU h0 hS) = U ∩ range D :=
  -- The restriction is the chart composed with the inclusion of its domain.
  D.range_comp_inclusion hU

include D in
/-- **Small symplectic charts.** If `S` has a symplectic chart at `0`, then every neighbourhood `N`
of `0` contains an open neighbourhood `V` of `0` such that `V ∩ S` is the range of a symplectic
chart. -/
theorem exists_range_eq_inter_of_mem_nhds {N : Set X} (hN : N ∈ 𝓝 0) :
    ∃ V ⊆ N, IsOpen V ∧ 0 ∈ V ∧ ∃ D' : SymplecticSubspaceChart Ω ℋ S, range D' = V ∩ S := by
  obtain ⟨N', hN', hr⟩ := D.exists_range_eq
  have hV : N ∩ N' ∈ 𝓝 (0 : X) := Filter.inter_mem hN hN'
  refine ⟨interior (N ∩ N'), interior_subset.trans inter_subset_left, isOpen_interior,
    mem_interior_iff_mem_nhds.2 hV,
    D.restrict isOpen_interior (mem_interior_iff_mem_nhds.2 hV) rfl, ?_⟩
  rw [range_restrict, hr, ← inter_assoc,
    inter_eq_left.2 (interior_subset.trans inter_subset_right)]

end TauCeti.SymplecticSubspaceChart
