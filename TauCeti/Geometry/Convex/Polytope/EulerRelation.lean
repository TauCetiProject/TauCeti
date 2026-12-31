/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Tessellation.Basic
public import TauCeti.Geometry.Convex.Polytope.Basic

import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.Analysis.Convex.Separation
import TauCeti.Topology.Order.OpenInterval
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The Euler relation for convex polytopes

The alternating sum over dimensions of the number of faces of a nonempty convex polytope is
1: for a nonempty compact convex polytope K in a real normed space,
the sum over k ≤ dim K of (-1) ^ k * (faces k K).ncard equals 1.

The proof follows Hadwiger's induction by slices. A cell is a pair of an affine subspace A
and a nonempty bounded convex set C ⊆ A that is relatively open in A. The main lemma says
that if an integer combination of the indicators of finitely many cells is the indicator of a
compact convex set K, then the same combination of the signs (-1) ^ dim is 1 if K is
nonempty and 0 otherwise. The argument is an induction on the dimension of the ambient space:
slicing by the level sets of a nonzero linear functional turns the cells into cells of one
dimension less, and a one-variable counting argument along the line of levels recovers the
alternating sum. The Euler relation follows because the relative interiors of the nonempty
exposed faces of a polytope partition it, and each of them is a cell whose dimension is that of
the face. The ambient space need not be finite-dimensional: a polytope lies in the
finite-dimensional span of its extreme points, a complemented subspace onto which the polytope
and its faces are projected.

## Main results

* `IsConvexPolytope.sum_neg_one_pow_mul_ncard_faces`: the Euler relation for the faces of
  a nonempty compact convex polytope.

## References

* R. Schneider, W. Weil, Stochastic and Integral Geometry, Springer 2008, (14.63), p. 626.
* H. Hadwiger, Eulers Charakteristik und kombinatorische Geometrie, J. reine angew. Math. 194
  (1955), 101-110.
-/

public section

open Set Filter Module Bornology Metric
open scoped Topology

namespace TauCeti

/-- A *cell* (C, A): C is a nonempty bounded convex subset of the affine subspace A which
is a neighbourhood within A of each of its points. -/
private structure IsCell {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Set V) (A : AffineSubspace ℝ V) : Prop where
  subset : C ⊆ A
  nonempty : C.Nonempty
  convex : Convex ℝ C
  bounded : IsBounded C
  mem_nhdsWithin : ∀ x ∈ C, C ∈ 𝓝[(A : Set V)] x

section Slices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The affine slice map y ↦ y + t • e from the kernel of f. -/
private noncomputable def sliceMap (f : V →L[ℝ] ℝ) (e : V) (t : ℝ) :
    LinearMap.ker (f : V →ₗ[ℝ] ℝ) →ᵃ[ℝ] V :=
  ((AffineEquiv.constVAdd ℝ V (t • e)).toAffineMap).comp
    (LinearMap.ker (f : V →ₗ[ℝ] ℝ)).subtype.toAffineMap

private theorem sliceMap_apply (f : V →L[ℝ] ℝ) (e : V) (t : ℝ)
    (y : LinearMap.ker (f : V →ₗ[ℝ] ℝ)) : sliceMap f e t y = (y : V) + t • e := by
  simp [sliceMap, add_comm]

private theorem continuous_sliceMap (f : V →L[ℝ] ℝ) (e : V) (t : ℝ) :
    Continuous (sliceMap f e t) :=
  by
    have : Continuous fun y : LinearMap.ker (f : V →ₗ[ℝ] ℝ) => (y : V) + t • e :=
      continuous_subtypeVal.add continuous_const
    exact this.congr fun y => (sliceMap_apply f e t y).symm

private theorem injective_sliceMap (f : V →L[ℝ] ℝ) (e : V) (t : ℝ) :
    Function.Injective (sliceMap f e t) := by
  intro x y h
  simp only [sliceMap_apply, add_left_inj] at h
  exact Subtype.ext h

private theorem range_sliceMap (f : V →L[ℝ] ℝ) {e : V} (he : f e = 1) (t : ℝ) :
    range (sliceMap f e t) = {x | f x = t} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp [sliceMap_apply, he]
  · intro hx
    refine ⟨⟨x - t • e, ?_⟩, ?_⟩
    · have hx' : f x = t := hx
      simp [map_sub, hx', he]
    · simp [sliceMap_apply]

/-- The slice of a set at level t, pulled back to the kernel. -/
private noncomputable def slice (f : V →L[ℝ] ℝ) (e : V) (t : ℝ) (C : Set V) :
    Set (LinearMap.ker (f : V →ₗ[ℝ] ℝ)) :=
  sliceMap f e t ⁻¹' C

private theorem slice_nonempty_iff (f : V →L[ℝ] ℝ) {e : V} (he : f e = 1) (t : ℝ)
    (C : Set V) : (slice f e t C).Nonempty ↔ t ∈ f '' C := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨sliceMap f e t y, hy, ?_⟩
    rw [sliceMap_apply]
    simp [he]
  · rintro ⟨x, hx, hxt⟩
    have hx' : x ∈ range (sliceMap f e t) := by rw [range_sliceMap f he t]; exact hxt
    obtain ⟨y, hy⟩ := hx'
    exact ⟨y, by simpa [slice, hy] using hx⟩

/-- A continuous linear functional is constant on an affine subspace iff it vanishes on
its direction. -/
private theorem const_on_affine_iff (f : V →L[ℝ] ℝ) (A : AffineSubspace ℝ V) {p : V}
    (hp : p ∈ A) :
    (∀ x ∈ A, f x = f p) ↔ ∀ v ∈ A.direction, f v = 0 := by
  constructor
  · intro h v hv
    have hv' : p + v ∈ A := by
      simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction hv hp
    have := h _ hv'
    simpa using this
  · intro h x hx
    have hxp : x - p ∈ A.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hp
    have := h _ hxp
    simpa [sub_eq_zero] using this

/-- The direction of a nonempty pull-back of an affine subspace along a slice map,
mapped into V, is the part of the direction lying in the kernel. -/
private theorem map_direction_slice
    (f : V →L[ℝ] ℝ) (e : V) (t : ℝ)
    (A : AffineSubspace ℝ V)
    (B : AffineSubspace ℝ (LinearMap.ker (f : V →ₗ[ℝ] ℝ)))
    (hB : (B : Set _) = sliceMap f e t ⁻¹' (A : Set V))
    (hne : (B : Set (LinearMap.ker (f : V →ₗ[ℝ] ℝ))).Nonempty) :
    B.direction.map (LinearMap.ker (f : V →ₗ[ℝ] ℝ)).subtype =
      A.direction ⊓ LinearMap.ker (f : V →ₗ[ℝ] ℝ) := by
  have hmemB : ∀ w, w ∈ B ↔ sliceMap f e t w ∈ A := fun w => by
    -- membership in an affine subspace is membership in its carrier
    change w ∈ (B : Set _) ↔ _
    rw [hB]
    exact mem_preimage
  obtain ⟨p, hp⟩ := hne
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨?_, w.property⟩
    have hw' : (p + w) ∈ B := by
      simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction hw hp
    have h1 := (hmemB _).1 hw'
    have h2 := (hmemB _).1 hp
    have := AffineSubspace.vsub_mem_direction h1 h2
    simpa [sliceMap_apply, vsub_eq_sub, add_sub_cancel_left] using this
  · rintro ⟨hvA, hvk⟩
    let w : LinearMap.ker (f : V →ₗ[ℝ] ℝ) := ⟨v, hvk⟩
    have hpA : sliceMap f e t p ∈ A := (hmemB _).1 hp
    have hpw : sliceMap f e t p + v ∈ A := by
      simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction hvA hpA
    have hq : sliceMap f e t (p + w) ∈ A := by
      simpa [sliceMap_apply, w, add_assoc, add_comm, add_left_comm] using hpw
    have hqB : p + w ∈ B := (hmemB _).2 hq
    have hdir : w ∈ B.direction := by
      simpa using AffineSubspace.vsub_mem_direction hqB hp
    exact ⟨w, hdir, rfl⟩

/-- If f does not vanish on the direction, intersecting with the kernel drops the dimension
by one. -/
private theorem finrank_inf_ker_of_not_le [FiniteDimensional ℝ V]
    (f : V →L[ℝ] ℝ) (D : Submodule ℝ V) (hD : ¬ D ≤ LinearMap.ker (f : V →ₗ[ℝ] ℝ)) :
    finrank ℝ ↥(D ⊓ LinearMap.ker (f : V →ₗ[ℝ] ℝ)) + 1 = finrank ℝ D := by
  let g : D →ₗ[ℝ] ℝ := (f : V →ₗ[ℝ] ℝ).domRestrict D
  have hg : g ≠ 0 := by
    intro h
    apply hD
    intro v hv
    have : g ⟨v, hv⟩ = 0 := by rw [h, LinearMap.zero_apply]
    simpa [g] using this
  have hr1 : finrank ℝ (LinearMap.range g) = 1 := by
    have hle : finrank ℝ (LinearMap.range g) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range g)
    have hne : LinearMap.range g ≠ ⊥ := fun h => hg (LinearMap.range_eq_bot.1 h)
    have h0 : finrank ℝ (LinearMap.range g) ≠ 0 := fun h =>
      hne (Submodule.finrank_eq_zero.1 h)
    omega
  have hker : finrank ℝ (LinearMap.ker g) = finrank ℝ ↥(D ⊓ LinearMap.ker (f : V →ₗ[ℝ] ℝ)) := by
    let e : LinearMap.ker g ≃ₗ[ℝ] ↥(D ⊓ LinearMap.ker (f : V →ₗ[ℝ] ℝ)) :=
      { toFun := fun x => ⟨(x.val : V), x.val.property, (LinearMap.mem_ker.1 x.property)⟩
        invFun := fun x => ⟨⟨(x.val : V), x.property.1⟩, LinearMap.mem_ker.2 x.property.2⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
    exact e.finrank_eq
  have := LinearMap.finrank_range_add_finrank_ker g
  rw [hr1, hker] at this
  omega

end Slices


section Image

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The image of a cell under a continuous linear functional that is not constant on the
ambient affine subspace is a bounded open interval. -/
private theorem IsCell.image_eq_Ioo {C : Set V} {A : AffineSubspace ℝ V} (hC : IsCell C A)
    (f : V →L[ℝ] ℝ) (hnc : ¬ ∀ v ∈ A.direction, f v = 0) :
    f '' C = Ioo (sInf (f '' C)) (sSup (f '' C)) ∧ sInf (f '' C) < sSup (f '' C) := by
  have hconv : Convex ℝ (f '' C) := hC.convex.linear_image f.toLinearMap
  have hbdd : IsBounded (f '' C) := (f.lipschitzWith.isBounded_image hC.bounded)
  have hne : (f '' C).Nonempty := hC.nonempty.image _
  have hopen : IsOpen (f '' C) := by
    rw [Metric.isOpen_iff]
    rintro _ ⟨x, hx, rfl⟩
    -- a direction along which f is nonzero
    push Not at hnc
    obtain ⟨v, hv, hfv⟩ := hnc
    have hnhds := hC.mem_nhdsWithin _ hx
    obtain ⟨U, hU, hUC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnhds
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hv0 : v ≠ 0 := by
      intro h; apply hfv; simp [h]
    let δ := ε / (2 * ‖v‖)
    have _hδ : 0 < δ := by positivity
    refine ⟨δ * |f v|, by positivity, ?_⟩
    intro y hy
    -- move by s • v
    have hy' : |y - f x| < δ * |f v| := by simpa [Real.dist_eq] using hy
    let s := (y - f x) / f v
    have hs : |s| < δ := by
      rw [abs_div]
      rw [div_lt_iff₀ (abs_pos.2 hfv)]
      exact hy'
    have hmem : x + s • v ∈ C := by
      apply hUC
      constructor
      · apply hball
        simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        have : ‖s‖ = |s| := rfl
        rw [this]
        calc |s| * ‖v‖ < δ * ‖v‖ := by gcongr
          _ = ε / 2 := by
            dsimp [δ]
            field_simp
          _ < ε := by linarith
      · have hxA : x ∈ A := hC.subset hx
        simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ s hv) hxA
    refine ⟨x + s • v, hmem, ?_⟩
    simp [s, hfv]
  have heq := hconv.isPreconnected.eq_Ioo_csInf_csSup_of_isOpen hopen hne hbdd.bddBelow
    hbdd.bddAbove
  refine ⟨heq, ?_⟩
  obtain ⟨y, hy⟩ := hne
  have := heq ▸ hy
  exact this.1.trans this.2

/-- If the functional is constant on the ambient affine subspace, the image of the cell is
a singleton. -/
private theorem IsCell.image_eq_singleton {C : Set V} {A : AffineSubspace ℝ V}
    (hC : IsCell C A) (f : V →L[ℝ] ℝ) {p : V} (hp : p ∈ A)
    (hc : ∀ v ∈ A.direction, f v = 0) : f '' C = {f p} := by
  have hconst := (const_on_affine_iff f A hp).2 hc
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [hconst x (hC.subset hx)]
  · intro hy
    obtain ⟨x, hx⟩ := hC.nonempty
    refine ⟨x, hx, ?_⟩
    simp only [mem_singleton_iff] at hy
    rw [hconst x (hC.subset hx), hy]

end Image


section OneVariable

/-- The integer indicator of a set. -/
private noncomputable def indV {X : Type*} (s : Set X) (x : X) : ℤ :=
  @ite _ (x ∈ s) (Classical.propDecidable _) 1 0

private theorem indV_of_mem {X : Type*} {s : Set X} {x : X} (h : x ∈ s) : indV s x = 1 :=
  ite_eq_left h

private theorem indV_of_notMem {X : Type*} {s : Set X} {x : X} (h : x ∉ s) : indV s x = 0 :=
  ite_eq_right h


/-- The jump functional along a finite set of levels. -/
private def jump (T : Finset ℝ) (ε : ℝ) (g : ℝ → ℤ) : ℤ := ∑ t ∈ T, (g t - g (t + ε))

private theorem jump_add (T : Finset ℝ) (ε : ℝ) (g h : ℝ → ℤ) :
    jump T ε (fun t => g t + h t) = jump T ε g + jump T ε h := by
  simp only [jump, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

private theorem jump_mul (T : Finset ℝ) (ε : ℝ) (c : ℤ) (g : ℝ → ℤ) :
    jump T ε (fun t => c * g t) = c * jump T ε g := by
  simp only [jump, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

private theorem jump_sum {ι : Type*} (s : Finset ι) (T : Finset ℝ) (ε : ℝ)
    (g : ι → ℝ → ℤ) :
    jump T ε (fun t => ∑ i ∈ s, g i t) = ∑ i ∈ s, jump T ε (g i) := by
  simp only [jump]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_sub_distrib]

private theorem jump_zero (T : Finset ℝ) (ε : ℝ) : jump T ε (fun _ => 0) = 0 := by
  simp [jump]

/-- A positive step smaller than every positive difference of elements of T. -/
private theorem exists_step (T : Finset ℝ) :
    ∃ ε > 0, ∀ a ∈ T, ∀ b ∈ T, a < b → a + ε < b := by
  let D := ((T ×ˢ T).image fun p : ℝ × ℝ => p.2 - p.1).filter (0 < ·)
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD / 2, half_pos (Finset.min'_mem D hD |> fun h => (Finset.mem_filter.1 h).2),
      ?_⟩
    intro a ha b hb hab
    have hmem : b - a ∈ D := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩,
        sub_pos.2 hab⟩
    have := D.min'_le _ hmem
    have _hpos : 0 < D.min' hD := (Finset.mem_filter.1 (D.min'_mem hD)).2
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro a ha b hb hab
    exfalso
    apply hD
    refine ⟨b - a, Finset.mem_filter.2 ⟨Finset.mem_image.2
      ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩, sub_pos.2 hab⟩⟩

variable {T : Finset ℝ} {ε : ℝ}

private theorem step_lt (hε : ∀ a ∈ T, ∀ b ∈ T, a < b → a + ε < b) (_hε0 : 0 < ε)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b) : a + ε < b :=
  hε a ha b hb hab

/-- The jump of the indicator of a point of T is 1. -/
private theorem jump_ind_singleton (hε0 : 0 < ε)
    (hε : ∀ a ∈ T, ∀ b ∈ T, a < b → a + ε < b) {c : ℝ} (hc : c ∈ T) :
    jump T ε (indV {c}) = 1 := by
  have key : ∀ t ∈ T, indV {c} t - indV {c} (t + ε) = if t = c then 1 else 0 := by
    intro t ht
    unfold indV
    by_cases htc : t = c
    · subst htc
      have hnot : t + ε ∉ ({t} : Set ℝ) := by simp; linarith
      rw [ite_eq_left (mem_singleton t), ite_eq_right hnot, ite_eq_left rfl]
      simp
    · rw [ite_eq_right htc]
      have h1 : t ∉ ({c} : Set ℝ) := by simpa using htc
      have h2 : t + ε ∉ ({c} : Set ℝ) := by
        simp only [mem_singleton_iff]
        intro hte
        have hlt : t < c := by linarith
        have := hε t ht c hc hlt
        linarith
      rw [ite_eq_right h1, ite_eq_right h2]
      simp
  rw [jump, Finset.sum_congr rfl key, Finset.sum_ite_eq', ite_eq_left hc]

/-- The jump of the indicator of an open interval with endpoints in T is -1. -/
private theorem jump_ind_Ioo (hε0 : 0 < ε)
    (hε : ∀ a ∈ T, ∀ b ∈ T, a < b → a + ε < b) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a < b) : jump T ε (indV (Ioo a b)) = -1 := by
  have key : ∀ t ∈ T, indV (Ioo a b) t - indV (Ioo a b) (t + ε) =
      if t = a then -1 else 0 := by
    intro t ht
    unfold indV
    by_cases hta : t = a
    · subst hta
      have hnot : t ∉ Ioo t b := by simp [mem_Ioo]
      have hmem : t + ε ∈ Ioo t b := ⟨by linarith, hε t ht b hb hab⟩
      rw [ite_eq_right hnot, ite_eq_left hmem, ite_eq_left rfl]
      simp
    · rw [ite_eq_right hta]
      by_cases h1 : t ∈ Ioo a b
      · have hltb : t < b := h1.2
        have h2 : t + ε ∈ Ioo a b := ⟨by linarith [h1.1], hε t ht b hb hltb⟩
        rw [ite_eq_left h1, ite_eq_left h2]
        simp
      · have h2 : t + ε ∉ Ioo a b := by
          intro h2
          by_cases hlt : t < a
          · have := hε t ht a ha hlt
            linarith [h2.1]
          · have hgt : a < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hta)
            have hbt : b ≤ t := by
              by_contra hnb
              push Not at hnb
              exact h1 ⟨hgt, hnb⟩
            linarith [h2.2]
        rw [ite_eq_right h1, ite_eq_right h2]
        simp
  rw [jump, Finset.sum_congr rfl key, Finset.sum_ite_eq', ite_eq_left ha]

/-- The jump of the indicator of a closed interval with endpoints in T is 1. -/
private theorem jump_ind_Icc (hε0 : 0 < ε)
    (hε : ∀ a ∈ T, ∀ b ∈ T, a < b → a + ε < b) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) : jump T ε (indV (Icc a b)) = 1 := by
  have key : ∀ t ∈ T, indV (Icc a b) t - indV (Icc a b) (t + ε) =
      if t = b then 1 else 0 := by
    intro t ht
    unfold indV
    by_cases htb : t = b
    · subst htb
      have hmem : t ∈ Icc a t := ⟨hab, le_rfl⟩
      have hnot : t + ε ∉ Icc a t := fun h => by linarith [h.2]
      rw [ite_eq_left hmem, ite_eq_right hnot]
      simp
    · rw [ite_eq_right htb]
      by_cases h1 : t ∈ Icc a b
      · have hlt : t < b := lt_of_le_of_ne h1.2 htb
        have h2 : t + ε ∈ Icc a b := ⟨by linarith [h1.1], (hε t ht b hb hlt).le⟩
        rw [ite_eq_left h1, ite_eq_left h2]
        simp
      · have h2 : t + ε ∉ Icc a b := by
          intro h2
          have h2' := mem_Icc.1 h2
          by_cases hlt : t < a
          · have := hε t ht a ha hlt
            linarith [h2'.1]
          · have hbt : b < t := by
              by_contra hle
              push Not at hle
              exact h1 (mem_Icc.2 ⟨le_of_not_gt hlt, hle⟩)
            linarith [h2'.1]
        rw [ite_eq_right h1, ite_eq_right h2]
        simp
  rw [jump, Finset.sum_congr rfl key, Finset.sum_ite_eq', ite_eq_left hb]

end OneVariable


section Main


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The preimage of a compact set under a slice map is compact. -/
private theorem isCompact_slice [FiniteDimensional ℝ V]
    (f : V →L[ℝ] ℝ) (e : V) (t : ℝ) {K : Set V} (hK : IsCompact K) :
    IsCompact (slice f e t K) := by
  have hclosed : IsClosed (slice f e t K) := hK.isClosed.preimage (continuous_sliceMap f e t)
  have hbdd : IsBounded (slice f e t K) := by
    obtain ⟨K0, hK0⟩ :=
      AffineMap.antilipschitzWith_of_finiteDimensional (injective_sliceMap f e t)
    exact hK0.isBounded_preimage hK.isBounded
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

end Main


section PreimageCell

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pull-back of a cell along an injective continuous affine map from a
finite-dimensional space is a cell, whenever the pull-back is nonempty. -/
private theorem IsCell.preimage_of_nonempty [FiniteDimensional ℝ W]
    (φ : W →ᵃ[ℝ] V) (hφ : Function.Injective φ) (hcont : Continuous φ)
    {C : Set V} {A : AffineSubspace ℝ V} (hC : IsCell C A)
    (B : AffineSubspace ℝ W) (hB : (B : Set W) = φ ⁻¹' (A : Set V))
    (hne : (φ ⁻¹' C).Nonempty) :
    IsCell (φ ⁻¹' C) B := by
  refine ⟨?_, hne, hC.convex.affine_preimage φ, ?_, ?_⟩
  · intro w hw
    have : φ w ∈ A := hC.subset hw
    -- membership in an affine subspace is membership in its carrier
    change w ∈ (B : Set W)
    rw [hB]
    exact this
  · obtain ⟨K, hK⟩ := AffineMap.antilipschitzWith_of_finiteDimensional hφ
    exact hK.isBounded_preimage hC.bounded
  · intro w hw
    obtain ⟨U, hU, hUC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hC.mem_nhdsWithin _ hw)
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2
      ⟨φ ⁻¹' U, hcont.continuousAt.preimage_mem_nhds hU, ?_⟩
    rintro z ⟨hzU, hzB⟩
    have hzA : φ z ∈ A := by
      have : z ∈ (B : Set W) := hzB
      rw [hB] at this
      exact this
    exact hUC ⟨hzU, hzA⟩

end PreimageCell


section MainProof

/-- A cell whose image under a linear functional is a nondegenerate open interval is not a
point. -/
private theorem IsCell.finrank_direction_ne_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {C : Set V} {A : AffineSubspace ℝ V}
    (hC : IsCell C A) (f : V →L[ℝ] ℝ) {a b : ℝ} (himg : f '' C = Ioo a b) (hab : a < b) :
    finrank ℝ A.direction ≠ 0 := by
  intro h0
  have hbot : A.direction = ⊥ := Submodule.finrank_eq_zero.1 h0
  have hCs : C.Subsingleton := by
    intro x hx y hy
    have hxy := AffineSubspace.vsub_mem_direction (hC.subset hx) (hC.subset hy)
    rw [hbot, Submodule.mem_bot] at hxy
    exact vsub_eq_zero_iff_eq.1 hxy
  have h1 : (a + b) / 2 ∈ f '' C := by
    rw [himg, Set.mem_Ioo]; constructor <;> linarith
  have h2 : (3 * a + b) / 4 ∈ f '' C := by
    rw [himg, Set.mem_Ioo]; constructor <;> linarith
  have := hCs.image f h1 h2
  linarith

/-- If a signed combination of indicators of points and open intervals is the indicator of the
image of a compact convex set `K` under `f`, the combination of the signs `(-1) ^ dim` is `1`
when `K` is nonempty and `0` otherwise. -/
private theorem sum_mul_neg_one_pow_finrank_direction_eq_ite {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] (A : ι → AffineSubspace ℝ V) (n : ι → ℤ)
    (cst : ι → Prop) [DecidablePred cst] (a b c : ι → ℝ) (f : V →L[ℝ] ℝ) (K : Set V)
    (hKc : Convex ℝ K) (hKk : IsCompact K)
    (T : Finset ℝ) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ∀ a ∈ T, ∀ b ∈ T, a < b → a + ε < b)
    (hw : ι → ℝ → ℤ)
    (hhw : ∀ i t, hw i t =
      if cst i then (-1 : ℤ) ^ finrank ℝ (A i).direction * indV {c i} t
      else (-1 : ℤ) ^ (finrank ℝ (A i).direction - 1) * indV (Ioo (a i) (b i)) t)
    (hcT : ∀ i, cst i → c i ∈ T) (haT : ∀ i, ¬ cst i → a i ∈ T)
    (hbT : ∀ i, ¬ cst i → b i ∈ T) (himg : ∀ i, ¬ cst i → a i < b i)
    (hdim0 : ∀ i, ¬ cst i → finrank ℝ (A i).direction ≠ 0)
    (hTK : K.Nonempty → sInf (f '' K) ∈ T ∧ sSup (f '' K) ∈ T)
    (hslice : ∀ t, ∑ i, n i * hw i t = indV (f '' K) t) :
    ∑ i, n i * (-1 : ℤ) ^ finrank ℝ (A i).direction =
      @ite _ K.Nonempty (Classical.propDecidable _) 1 0 := by
  classical
  have hJ : jump T ε (fun t => ∑ i, n i * hw i t) =
      ∑ i, n i * jump T ε (hw i) := by
    rw [jump_sum]
    exact Finset.sum_congr rfl fun i _ => jump_mul T ε (n i) (hw i)
  have hJi : ∀ i, jump T ε (hw i) = (-1 : ℤ) ^ finrank ℝ (A i).direction := by
    intro i
    by_cases hi : cst i
    · have : hw i = fun t => (-1 : ℤ) ^ finrank ℝ (A i).direction * indV {c i} t := by
        funext t; rw [hhw, ite_eq_left hi]
      rw [this, jump_mul, jump_ind_singleton hε0 hε (hcT i hi), mul_one]
    · have : hw i = fun t =>
          (-1 : ℤ) ^ (finrank ℝ (A i).direction - 1) * indV (Ioo (a i) (b i)) t := by
        funext t; rw [hhw, ite_eq_right hi]
      rw [this, jump_mul, jump_ind_Ioo hε0 hε (haT i hi) (hbT i hi) (himg i hi)]
      have hd : 1 ≤ finrank ℝ (A i).direction := Nat.one_le_iff_ne_zero.2 (hdim0 i hi)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : finrank ℝ (A i).direction ≠ 0)
      rw [hk]
      simp [pow_succ]
  have hJK : jump T ε (indV (f '' K)) = if K.Nonempty then 1 else 0 := by
    by_cases hK : K.Nonempty
    · rw [ite_eq_left hK]
      have himgK : f '' K = Icc (sInf (f '' K)) (sSup (f '' K)) :=
        eq_Icc_of_connected_compact ⟨hK.image _, (hKc.linear_image _).isPreconnected⟩
          (hKk.image f.continuous)
      obtain ⟨ha, hb⟩ := hTK hK
      have hle : sInf (f '' K) ≤ sSup (f '' K) :=
        csInf_le_csSup (hK.image _) (hKk.image f.continuous).bddBelow
          (hKk.image f.continuous).bddAbove
      rw [himgK]
      exact jump_ind_Icc hε0 hε ha hb hle
    · rw [ite_eq_right hK, not_nonempty_iff_eq_empty.1 hK]
      simp [indV, jump]
  have hfun : (fun t => ∑ i, n i * hw i t) = indV (f '' K) := funext hslice
  calc ∑ i, n i * (-1 : ℤ) ^ finrank ℝ (A i).direction
      = ∑ i, n i * jump T ε (hw i) := by simp only [hJi]
    _ = jump T ε (fun t => ∑ i, n i * hw i t) := hJ.symm
    _ = jump T ε (indV (f '' K)) := by rw [hfun]
    _ = if K.Nonempty then 1 else 0 := hJK


/-- If an integer combination of the indicators of finitely many cells is the indicator of a
compact convex set `K`, the same combination of the signs `(-1) ^ dim` is `1` when `K` is
nonempty and `0` otherwise. -/
private theorem euler_cells_aux : ∀ m : ℕ,
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    finrank ℝ V = m →
    ∀ {ι : Type*} [Fintype ι] (C : ι → Set V) (A : ι → AffineSubspace ℝ V) (n : ι → ℤ),
    (∀ i, IsCell (C i) (A i)) →
    ∀ K : Set V, Convex ℝ K → IsCompact K →
    (∀ x, ∑ i, n i * indV (C i) x = indV K x) →
    ∑ i, n i * (-1 : ℤ) ^ finrank ℝ (A i).direction = @ite _ K.Nonempty
        (Classical.propDecidable _) 1 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  intro V _ _ _ hm ι _ C A n hcell K hKc hKk hsum
  classical
  rcases m with _ | m
  · have hsub : Subsingleton V := Module.finrank_eq_zero_iff_of_free ℝ V |>.1 hm
    have huniv : ∀ i, C i = univ := fun i => by
      obtain ⟨x, hx⟩ := (hcell i).nonempty
      exact eq_univ_of_forall fun y => (Subsingleton.elim y x) ▸ hx
    have hdir : ∀ i, finrank ℝ (A i).direction = 0 := fun i => finrank_zero_of_subsingleton
    have heval := hsum 0
    simp only [huniv, mem_univ, indV_of_mem, mul_one] at heval
    simp only [hdir, pow_zero, mul_one]
    rw [heval]
    by_cases hK : K.Nonempty
    · obtain ⟨x, hx⟩ := hK
      rw [ite_eq_left ⟨x, hx⟩]
      exact indV_of_mem (s := K) (Subsingleton.elim 0 x ▸ hx)
    · rw [ite_eq_right hK]
      exact indV_of_notMem fun h => hK ⟨0, h⟩
  · have hpos : 0 < finrank ℝ V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨f, -, hfv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
    have hf : (f : V →ₗ[ℝ] ℝ) ≠ 0 := by
      intro h
      -- `f v` is the value of the underlying linear map of `f`
      have : f v = 0 := by rw [show f v = (f : V →ₗ[ℝ] ℝ) v from rfl, h, LinearMap.zero_apply]
      rw [this] at hfv
      have : ‖v‖ = 0 := by
        have := congrArg (‖·‖) hfv
        simpa using this.symm
      exact hv (norm_eq_zero.1 this)
    obtain ⟨x0, hx0⟩ : ∃ x, f x ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (LinearMap.ext h)
    let e : V := (f x0)⁻¹ • x0
    have he : f e = 1 := by simp [e, hx0]
    let W := LinearMap.ker (f : V →ₗ[ℝ] ℝ)
    have hW : finrank ℝ W = m := by
      have hsum' := LinearMap.finrank_range_add_finrank_ker (f : V →ₗ[ℝ] ℝ)
      have hr1 : finrank ℝ (LinearMap.range (f : V →ₗ[ℝ] ℝ)) = 1 := by
        have hle : finrank ℝ (LinearMap.range (f : V →ₗ[ℝ] ℝ)) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range (f : V →ₗ[ℝ] ℝ))
        have hne : LinearMap.range (f : V →ₗ[ℝ] ℝ) ≠ ⊥ := fun h => hf (LinearMap.range_eq_bot.1 h)
        have h0 : finrank ℝ (LinearMap.range (f : V →ₗ[ℝ] ℝ)) ≠ 0 := fun h =>
          hne ((Submodule.finrank_eq_zero).1 h)
        omega
      rw [hr1, hm] at hsum'
      dsimp [W] at hsum' ⊢
      omega
    let p : ι → V := fun i => (hcell i).nonempty.choose
    have hp : ∀ i, p i ∈ C i := fun i => (hcell i).nonempty.choose_spec
    let cst : ι → Prop := fun i => ∀ v ∈ (A i).direction, f v = 0
    let a : ι → ℝ := fun i => sInf (f '' C i)
    let b : ι → ℝ := fun i => sSup (f '' C i)
    let c : ι → ℝ := fun i => f (p i)
    let TK : Finset ℝ := if K.Nonempty then {sInf (f '' K), sSup (f '' K)} else ∅
    let T : Finset ℝ :=
      Finset.univ.biUnion (fun i => if cst i then {c i} else {a i, b i}) ∪ TK
    obtain ⟨ε, hε0, hε⟩ := exists_step T
    let hw : ι → ℝ → ℤ := fun i t =>
      if cst i then (-1 : ℤ) ^ finrank ℝ (A i).direction * indV {c i} t
      else (-1 : ℤ) ^ (finrank ℝ (A i).direction - 1) * indV (Ioo (a i) (b i)) t
    have hcT : ∀ i, cst i → c i ∈ T := by
      intro i hi
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
      simp [hi]
    have haT : ∀ i, ¬ cst i → a i ∈ T := by
      intro i hi
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
      simp [hi]
    have hbT : ∀ i, ¬ cst i → b i ∈ T := by
      intro i hi
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩)
      simp [hi]
    have hpA : ∀ i, p i ∈ A i := fun i => (hcell i).subset (hp i)
    have hconst : ∀ i, cst i → ∀ x ∈ A i, f x = c i := fun i hi =>
      (const_on_affine_iff f (A i) (hpA i)).2 hi
    -- image description
    have himg : ∀ i, ¬ cst i →
        f '' C i = Ioo (a i) (b i) ∧ a i < b i := fun i hi =>
      (hcell i).image_eq_Ioo f hi
    -- dimension of nonempty slices
    have hdim : ∀ t, ∀ i, (slice f e t (C i)).Nonempty →
        finrank ℝ (AffineSubspace.comap (sliceMap f e t) (A i)).direction =
          if cst i then finrank ℝ (A i).direction
          else finrank ℝ (A i).direction - 1 := by
      intro t i hne
      let B := AffineSubspace.comap (sliceMap f e t) (A i)
      have hB : (B : Set W) = sliceMap f e t ⁻¹' (A i : Set V) := rfl
      have hBne : (B : Set W).Nonempty := hne.mono fun w hw => (hcell i).subset hw
      have hmap := map_direction_slice f e t (A i) B hB hBne
      have hfr : finrank ℝ B.direction =
          finrank ℝ ↥((A i).direction ⊓ LinearMap.ker (f : V →ₗ[ℝ] ℝ)) := by
        rw [← hmap, Submodule.finrank_map_subtype_eq]
      by_cases hi : cst i
      · rw [ite_eq_left hi]
        have hle : (A i).direction ≤ LinearMap.ker (f : V →ₗ[ℝ] ℝ) := fun v hv => hi v hv
        rw [hfr, inf_eq_left.2 hle]
      · rw [ite_eq_right hi, hfr]
        have hnl : ¬ (A i).direction ≤ LinearMap.ker (f : V →ₗ[ℝ] ℝ) := hi
        have := finrank_inf_ker_of_not_le f (A i).direction hnl
        omega
    -- the slice identity
    have hslice : ∀ t, ∑ i, n i * hw i t = indV (f '' K) t := by
      intro t
      let ι' := {i : ι // (slice f e t (C i)).Nonempty}
      have hIH := ih m (Nat.lt_succ_self m) hW
        (fun i : ι' => slice f e t (C i))
        (fun i : ι' => AffineSubspace.comap (sliceMap f e t) (A i))
        (fun i : ι' => n i)
        (fun i => IsCell.preimage_of_nonempty (sliceMap f e t) (injective_sliceMap f e t)
          (continuous_sliceMap f e t) (hcell i) _ rfl i.property)
        (slice f e t K)
        (hKc.affine_preimage _)
        (isCompact_slice f e t hKk)
        (fun y => by
          have h0 := hsum (sliceMap f e t y)
          have hfilter : ∑ i ∈ Finset.univ.filter (fun i => (slice f e t (C i)).Nonempty),
              n i * indV (C i) (sliceMap f e t y) =
              ∑ i, n i * indV (C i) (sliceMap f e t y) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) ?_
            intro i _ hi
            have hempty : ¬ (slice f e t (C i)).Nonempty := by
              simpa using hi
            have : sliceMap f e t y ∉ C i := fun h => hempty ⟨y, h⟩
            simp [indV, this]
          have hleft : ∑ i : ι', n i * indV (slice f e t (C i)) y =
              ∑ i ∈ Finset.univ.filter (fun i => (slice f e t (C i)).Nonempty),
                n i * indV (C i) (sliceMap f e t y) := by
            refine (Finset.sum_subtype
              (p := fun i => (slice f e t (C i)).Nonempty)
              (Finset.univ.filter fun i => (slice f e t (C i)).Nonempty)
              (by intro i; simp [Finset.mem_filter])
              (fun i => n i * indV (C i) (sliceMap f e t y))).symm.trans ?_
            rfl
          exact hleft.trans (hfilter.trans h0))
      -- rewrite the subtype sum as a sum over all indices of n i * hw i t
      have hsub : ∑ i : ι', n i *
          (-1 : ℤ) ^ finrank ℝ (AffineSubspace.comap (sliceMap f e t) (A i)).direction =
          ∑ i, n i * hw i t := by
        rw [← Finset.sum_subtype (Finset.univ.filter
          fun i => (slice f e t (C i)).Nonempty) (by simp)
          (fun i => n i * (-1 : ℤ) ^
            finrank ℝ (AffineSubspace.comap (sliceMap f e t) (A i)).direction)]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hne : (slice f e t (C i)).Nonempty
        · rw [ite_eq_left hne, hdim t i hne]
          by_cases hi : cst i
          · rw [ite_eq_left hi]
            have ht : t = c i := by
              obtain ⟨w, hw'⟩ := hne
              have : f (sliceMap f e t w) = t := by simp [sliceMap_apply, he]
              rw [← this, hconst i hi _ ((hcell i).subset hw')]
            simp [hw, hi, ht, indV_of_mem]
          · rw [ite_eq_right hi]
            have ht : t ∈ Ioo (a i) (b i) := by
              rw [← (himg i hi).1]
              exact (slice_nonempty_iff f he t (C i)).1 hne
            simp [hw, hi, ht, indV_of_mem]
        · rw [ite_eq_right hne]
          have hzero : hw i t = 0 := by
            by_cases hi : cst i
            · have ht : t ≠ c i := by
                intro ht
                apply hne
                rw [slice_nonempty_iff f he]
                exact ⟨p i, hp i, by rw [ht]⟩
              simp [hw, hi, ht, indV_of_notMem]
            · have ht : t ∉ Ioo (a i) (b i) := by
                intro ht
                apply hne
                rw [slice_nonempty_iff f he, (himg i hi).1]
                exact ht
              simp [hw, hi, ht, indV_of_notMem]
          rw [hzero, mul_zero]
      rw [← hsub, hIH]
      by_cases hne : (slice f e t K).Nonempty
      · rw [ite_eq_left hne, indV_of_mem ((slice_nonempty_iff f he t K).1 hne)]
      · rw [ite_eq_right hne, indV_of_notMem (fun h => hne ((slice_nonempty_iff f he t K).2 h))]
    exact sum_mul_neg_one_pow_finrank_direction_eq_ite A n cst a b c f K hKc hKk T ε hε0 hε hw
      (fun i t => rfl) hcT haT hbT (fun i hi => (himg i hi).2)
      (fun i hi => IsCell.finrank_direction_ne_zero ((by assumption : ∀ j, IsCell (C j) (A j)) i)
        f (himg i hi).1 (himg i hi).2)
      (fun hK => ⟨by
        refine Finset.mem_union_right _ ?_
        simp [TK, hK], by
        refine Finset.mem_union_right _ ?_
        simp [TK, hK]⟩) hslice

end MainProof



section Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The relative interior of a nonempty convex polytope is a cell in its affine span. -/
private theorem isCell_intrinsicInterior {F : Set E} (hFp : IsConvexPolytope F)
    (hne : F.Nonempty) : IsCell (intrinsicInterior ℝ F) (affineSpan ℝ F) := by
  have : FiniteDimensional ℝ (vectorSpan ℝ F) := hFp.finiteDimensional_vectorSpan
  refine ⟨intrinsicInterior_subset_affineSpan, ?_, hFp.convex.intrinsicInterior,
    hFp.isCompact.isBounded.subset intrinsicInterior_subset, ?_⟩
  · exact (hFp.convex.intrinsicInterior_nonempty).2 hne
  · intro x hx
    exact intrinsicInterior_mem_nhdsWithin_affineSpan hx

/-- The nonempty exposed subsets of a convex polytope. -/
private def exposedFaces (K : Set E) : Set (Set E) := {F | IsExposed ℝ K F ∧ F.Nonempty}

private theorem finite_exposedFaces {K : Set E} (hK : IsConvexPolytope K) :
    (exposedFaces K).Finite :=
  hK.finite_setOf_isExposed.subset fun _ h => h.1

/-- The intersection of all exposed subsets containing a point is exposed. -/
private theorem isExposed_sInter_exposed_mem {K : Set E} (hK : IsConvexPolytope K)
    {x : E} (hx : x ∈ K) :
    IsExposed ℝ K (⋂ F ∈ {F | IsExposed ℝ K F ∧ x ∈ F}, F) := by
  have hSfin : {F | IsExposed ℝ K F ∧ x ∈ F}.Finite :=
    hK.finite_setOf_isExposed.subset fun _ h => h.1
  rw [← hSfin.coe_toFinset, ← Set.sInter_eq_biInter]
  exact IsExposed.sInter ⟨K, hSfin.mem_toFinset.2 ⟨IsExposed.refl _, hx⟩⟩
    fun F hF => (hSfin.mem_toFinset.1 hF).1

end Faces

section FacesFD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exposed faces of a polytope are closed under taking exposed subfaces. -/
private theorem isExposed_trans_polytope {K F G : Set E}
    (hK : IsConvexPolytope K) (hF : IsExposed ℝ K F) (hG : IsExposed ℝ F G) :
    IsExposed ℝ K G :=
  hF.trans_of_isConvexPolyhedron hG hK.isConvexPolyhedron

/-- The smallest exposed subset of a polytope containing a point contains that point in its
relative interior. -/
private theorem mem_intrinsicInterior_sInter_exposed {K : Set E}
    (hK : IsConvexPolytope K) {x : E} (hx : x ∈ K) :
    x ∈ intrinsicInterior ℝ (⋂ G ∈ {G | IsExposed ℝ K G ∧ x ∈ G}, G) := by
  let F := ⋂ G ∈ {G | IsExposed ℝ K G ∧ x ∈ G}, G
  have hF : IsExposed ℝ K F := isExposed_sInter_exposed_mem hK hx
  have hxF : x ∈ F := by
    simp only [F, mem_iInter]
    intro G hG
    exact hG.2
  by_contra hxi
  obtain ⟨l, hle, c, hc, hlt⟩ :=
    (hF.convex hK.convex).exists_strongDual_forall_le_and_exists_lt_of_notMem_intrinsicInterior
      ⟨x, hxF⟩ hxi
  let G : Set E := {y ∈ F | ∀ z ∈ F, l z ≤ l y}
  have hG : IsExposed ℝ F G := by
    intro _
    exact ⟨l, rfl⟩
  have hxG : x ∈ G := ⟨hxF, fun z hz => hle z hz⟩
  have hGK : IsExposed ℝ K G := isExposed_trans_polytope hK hF hG
  have hFG : F ⊆ G := by
    intro y hy
    have : y ∈ ⋂ G ∈ {G | IsExposed ℝ K G ∧ x ∈ G}, G := hy
    simp only [mem_iInter] at this
    exact this G ⟨hGK, hxG⟩
  have hcG : c ∉ G := by
    intro h
    have := h.2 x hxF
    linarith
  exact hcG (hFG hc)

/-- Every point of a polytope lies in the relative interior of exactly one exposed face. -/
private theorem existsUnique_mem_intrinsicInterior_isExposed {K : Set E}
    (hK : IsConvexPolytope K) {x : E} (hx : x ∈ K) :
    ∃! F, IsExposed ℝ K F ∧ x ∈ intrinsicInterior ℝ F := by
  let F := ⋂ G ∈ {G | IsExposed ℝ K G ∧ x ∈ G}, G
  have hF : IsExposed ℝ K F := isExposed_sInter_exposed_mem hK hx
  have hri : x ∈ intrinsicInterior ℝ F := mem_intrinsicInterior_sInter_exposed hK hx
  refine ⟨F, ⟨hF, hri⟩, ?_⟩
  rintro G ⟨hG, hxG⟩
  have hxGF : x ∈ G := intrinsicInterior_subset hxG
  have hFG : F ⊆ G := by
    intro y hy
    simp only [F, mem_iInter] at hy
    exact hy G ⟨hG, hxGF⟩
  have hGFK : IsExposed ℝ K (G ∩ F) := by
    have h := IsExposed.inter_inter hG hF
    simpa using h
  have hinter : IsExposed ℝ G (G ∩ F) := by
    have h := hGFK.inter_of_subset (hG.subset)
    simpa using h
  have hxF' : x ∈ F := intrinsicInterior_subset hri
  have heq : G ∩ F = G := hinter.eq_of_mem_intrinsicInterior ⟨hxGF, hxF'⟩ hxG
  have hGF : G ⊆ F := heq ▸ inter_subset_right
  exact Set.Subset.antisymm hGF hFG

end FacesFD

section EulerFD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Euler relation for a polytope in a finite-dimensional space, as a sum over its
nonempty exposed faces. -/
private theorem sum_exposed_eq_one_of_finiteDimensional {K : Set E} (hK : IsConvexPolytope K)
    (hne : K.Nonempty) :
    ∑ F ∈ (finite_exposedFaces hK).toFinset,
      (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ F) = 1 := by
  classical
  let SF := (finite_exposedFaces hK).toFinset
  have hmem : ∀ F, F ∈ SF ↔ IsExposed ℝ K F ∧ F.Nonempty := by
    intro F
    simp [SF, Set.Finite.mem_toFinset, exposedFaces]
  let C : SF → Set E := fun F => intrinsicInterior ℝ (F : Set E)
  let A : SF → AffineSubspace ℝ E := fun F => affineSpan ℝ (F : Set E)
  have hcell : ∀ F : SF, IsCell (C F) (A F) := by
    intro F
    have hF := (hmem F).1 F.property
    exact isCell_intrinsicInterior (hK.of_isExposed hF.1) hF.2
  have hsum : ∀ x, ∑ F : SF, (1 : ℤ) * indV (C F) x = indV K x := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨F0, hF0, huniq⟩ := existsUnique_mem_intrinsicInterior_isExposed hK hx
      have hF0ne : F0.Nonempty := ⟨x, intrinsicInterior_subset hF0.2⟩
      have hF0SF : F0 ∈ SF := (hmem F0).2 ⟨hF0.1, hF0ne⟩
      rw [indV_of_mem hx]
      have : ∑ F : SF, (1 : ℤ) * indV (C F) x =
          ∑ F : SF, if (F : Set E) = F0 then 1 else 0 := by
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [one_mul]
        by_cases h : (F : Set E) = F0
        · rw [ite_eq_left h]
          simp only [C]
          rw [h]
          exact indV_of_mem hF0.2
        · rw [ite_eq_right h]
          refine indV_of_notMem ?_
          intro hxF
          exact h (huniq F ⟨((hmem F).1 F.property).1, hxF⟩)
      rw [this]
      have hcard : (Finset.univ.filter fun F : SF => (F : Set E) = F0) = {⟨F0, hF0SF⟩} := by
        ext F
        simp [Subtype.ext_iff]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard]
      simp
    · rw [indV_of_notMem hx]
      refine Finset.sum_eq_zero fun F _ => ?_
      have hFK : (F : Set E) ⊆ K := ((hmem F).1 F.property).1.subset
      have : x ∉ C F := fun h => hx (hFK (intrinsicInterior_subset h))
      simp [indV, this]
  have hmain := euler_cells_aux (finrank ℝ E) (V := E) rfl C A (fun _ => 1) hcell K
    hK.convex hK.isCompact hsum
  rw [ite_eq_left hne] at hmain
  have hdim : ∀ F : SF, finrank ℝ (A F).direction = finrank ℝ (vectorSpan ℝ (F : Set E)) := by
    intro F
    simp only [A]
    rw [direction_affineSpan]
  simp only [one_mul, hdim] at hmain
  exact (Finset.sum_coe_sort SF
    (fun F => (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ F))).symm.trans hmain

end EulerFD

section Euler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Euler relation for a polytope, as a sum over its nonempty exposed faces. -/
private theorem sum_exposed_eq_one {K : Set E} (hK : IsConvexPolytope K) (hne : K.Nonempty) :
    ∑ F ∈ (finite_exposedFaces hK).toFinset,
      (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ F) = 1 := by
  classical
  -- `K` lies in the finite-dimensional span `S` of its extreme points; `P` projects onto `S`.
  let S : Submodule ℝ E := Submodule.span ℝ (K.extremePoints ℝ)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ hK.finite_extremePoints
  have hKS : K ⊆ S := by
    intro x hx
    rw [← hK.convexHull_extremePoints] at hx
    exact convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex hx
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  have hcoe : ∀ x ∈ K, ((P x : S) : E) = x := fun x hx =>
    congrArg Subtype.val (hP ⟨x, hKS hx⟩)
  have hmemP : ∀ A ⊆ K, ∀ y : S, y ∈ P '' A ↔ (y : E) ∈ A := by
    intro A hA y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hcoe x (hA hx)]
      exact hx
    · intro h
      exact ⟨y, h, hP y⟩
  have hleft : ∀ F ⊆ K, ((↑) '' (P '' F) : Set E) = F := by
    intro F hF
    rw [Set.image_image]
    exact (Set.image_congr fun x hx => hcoe x (hF hx)).trans (Set.image_id' F)
  have hK' : IsConvexPolytope (P '' K) := by
    exact hK.image (P : E →ₗ[ℝ] S).toAffineMap
  have hdim : ∀ G : Set S, finrank ℝ (vectorSpan ℝ ((↑) '' G : Set E)) =
      finrank ℝ (vectorSpan ℝ G) := by
    intro G
    have h1 : ((↑) '' G : Set E) = S.subtype.toAffineMap '' G := rfl
    have h2 : vectorSpan ℝ ((↑) '' G : Set E) = (vectorSpan ℝ G).map S.subtype := by
      rw [h1]
      exact (AffineMap.map_vectorSpan ..).symm
    rw [h2]
    exact (Submodule.equivMapOfInjective _ S.injective_subtype _).finrank_eq.symm
  refine Eq.trans ?_ (sum_exposed_eq_one_of_finiteDimensional hK' (hne.image P))
  -- `F ↦ P '' F` is a bijection from the faces of `K` onto those of `P '' K`, with inverse
  -- `G ↦ (↑) '' G`, and it keeps the dimension.
  refine Finset.sum_nbij' (fun F => P '' F) (fun G => (↑) '' G) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    simp only [Set.Finite.mem_toFinset, exposedFaces, Set.mem_ofPred_eq] at hF ⊢
    obtain ⟨hFe, hFne⟩ := hF
    refine ⟨?_, hFne.image _⟩
    intro _
    obtain ⟨l, hl⟩ := hFe hFne
    refine ⟨l.comp S.subtypeL, ?_⟩
    ext y
    rw [hmemP F hFe.subset y, hl]
    simp only [Set.mem_ofPred_eq, Set.forall_mem_image, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
    rw [hmemP K subset_rfl y]
    constructor
    · rintro ⟨hyK, hmax⟩
      refine ⟨hyK, fun z hz => ?_⟩
      rw [hcoe z hz]
      exact hmax z hz
    · rintro ⟨hyK, hmax⟩
      refine ⟨hyK, fun z hz => ?_⟩
      have h := hmax hz
      rwa [hcoe z hz] at h
  · intro G hG
    simp only [Set.Finite.mem_toFinset, exposedFaces, Set.mem_ofPred_eq] at hG ⊢
    obtain ⟨hGe, hGne⟩ := hG
    refine ⟨?_, hGne.image _⟩
    intro _
    obtain ⟨l, hl⟩ := hGe hGne
    refine ⟨l.comp P, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, ContinuousLinearMap.comp_apply]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [hl, Set.mem_ofPred_eq] at hg
      obtain ⟨hgK, hmax⟩ := hg
      refine ⟨(hmemP K subset_rfl g).1 hgK, fun y hy => ?_⟩
      rw [hP g]
      exact hmax (P y) ⟨y, hy, rfl⟩
    · rintro ⟨hx, hmax⟩
      refine ⟨P x, ?_, hcoe x hx⟩
      rw [hl, Set.mem_ofPred_eq]
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hmax y hy
  · intro F hF
    simp only [Set.Finite.mem_toFinset, exposedFaces, Set.mem_ofPred_eq] at hF
    exact hleft F hF.1.subset
  · intro G _
    rw [Set.image_image]
    simp [hP]
  · intro F hF
    simp only [Set.Finite.mem_toFinset, exposedFaces, Set.mem_ofPred_eq] at hF
    rw [← hdim (P '' F), hleft F hF.1.subset]

/-- The **Euler relation** for a convex polytope `K`: the alternating sum over `k` of the
numbers of its `k`-dimensional faces is `1`. -/
theorem IsConvexPolytope.sum_neg_one_pow_mul_ncard_faces {K : TopologicalSpace.NonemptyCompacts E}
    (hK : IsConvexPolytope (K : Set E)) :
    ∑ k ∈ Finset.range (finrank ℝ (vectorSpan ℝ (K : Set E)) + 1),
      (-1 : ℤ) ^ k * (faces k K).ncard = 1 := by
  classical
  let SF := (finite_exposedFaces hK).toFinset
  have hmem : ∀ F, F ∈ SF ↔ IsExposed ℝ (K : Set E) F ∧ F.Nonempty := fun F => by
    simp [SF, Set.Finite.mem_toFinset, exposedFaces]
  have hcard : ∀ k, (faces k K).ncard =
      (SF.filter fun F => finrank ℝ (vectorSpan ℝ F) = k).card := by
    intro k
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ SetLike.coe_injective]
    congr 1
    ext F
    simp only [Set.mem_image, mem_faces, Finset.coe_filter, Set.mem_ofPred_eq, hmem]
    constructor
    · rintro ⟨G, ⟨hG, hd⟩, rfl⟩
      exact ⟨⟨hG, G.nonempty⟩, hd⟩
    · rintro ⟨⟨hF, hne⟩, hd⟩
      exact ⟨⟨⟨F, hF.isCompact K.isCompact⟩, hne⟩, ⟨hF, hd⟩, rfl⟩
  have hle : ∀ F ∈ SF, finrank ℝ (vectorSpan ℝ F) ∈
      Finset.range (finrank ℝ (vectorSpan ℝ (K : Set E)) + 1) := by
    intro F hF
    have := hK.finiteDimensional_vectorSpan
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have h := vectorSpan_mono ℝ ((hmem F).1 hF).1.subset
    exact Submodule.finrank_mono h
  calc ∑ k ∈ Finset.range (finrank ℝ (vectorSpan ℝ (K : Set E)) + 1),
        (-1 : ℤ) ^ k * (faces k K).ncard
      = ∑ k ∈ Finset.range (finrank ℝ (vectorSpan ℝ (K : Set E)) + 1),
          ∑ F ∈ SF with finrank ℝ (vectorSpan ℝ F) = k,
            (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ F) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : ∀ F ∈ SF.filter (fun F => finrank ℝ (vectorSpan ℝ F) = k),
            (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ F) = (-1) ^ k := fun F hF => by
          rw [(Finset.mem_filter.1 hF).2]
        rw [Finset.sum_congr rfl hk, Finset.sum_const, nsmul_eq_mul, hcard k, mul_comm]
    _ = ∑ F ∈ SF, (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ F) :=
        Finset.sum_fiberwise_of_maps_to hle _
    _ = 1 := sum_exposed_eq_one hK K.nonempty

end Euler

end TauCeti
