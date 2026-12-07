/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Olivine.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Microbial

/-!
# The fibres of the olivine projection

Let `h : Spo(A, A⁺) → Spa(A, A⁺)` be the first projection of Gleason's olivine spectrum,
`TauCeti.OlivineSpectrum.toSpa`. A point of a fibre `h⁻¹(z)` is either discrete or d-analytic, and
there is at most one of each kind (`TauCeti.OlivineSpectrum.eq_of_point_eq`). A discrete point lies
over `z` exactly when `z` is not analytic (`TauCeti.OlivineSpectrum.exists_isDiscrete_iff`). This
file shows that, over a Huber ring, a d-analytic point lies over `z` exactly when `z` is microbial
in Wedhorn's sense: some convex subgroup of its value group has a nontrivial archimedean quotient.
Indeed the rank-at-most-one component of a d-analytic point is a nontrivial vertical generization
of `z` of rank at most one, and these exist exactly over microbial points
(`TauCeti.ValuationSpectrum.isMicrobial_iff_exists_specializes`).

Hence every fibre of `h` has one or two points, and it has two exactly over the points of
`Spa(A, A⁺)` that are not analytic but are microbial. Over such a point the d-analytic point is
*meromorphic*: d-analytic, but over a point that is not analytic. For example, for `𝔽_p[[u]]` with
the discrete topology the `u`-adic point is such a point, and its fibre consists of a discrete
point and a meromorphic one (Gleason, Example 2.8). Every point of the adic spectrum of a Tate
ring is analytic, so there all fibres are singletons and no point is meromorphic.

## Main definitions

* `TauCeti.OlivineSpectrum.IsMeromorphic`: a d-analytic point over a point that is not analytic.

## Main results

* `TauCeti.OlivineSpectrum.isMicrobial_of_not_isDiscrete`: a d-analytic point lies over a
  microbial point.
* `TauCeti.OlivineSpectrum.exists_not_isDiscrete_iff`: over a Huber ring, a d-analytic point lies
  over `z` exactly when `z` is microbial.
* `TauCeti.OlivineSpectrum.encard_preimage_toSpa_le_two`: a fibre of the projection has at most
  two points.
* `TauCeti.OlivineSpectrum.encard_preimage_toSpa_eq_two_iff`: over a Huber ring, a fibre has two
  points exactly over a point that is not analytic but is microbial.
* `TauCeti.OlivineSpectrum.encard_preimage_toSpa_eq_one_iff`: over a Huber ring, every other fibre
  has exactly one point.
* `TauCeti.OlivineSpectrum.exists_isMeromorphic_iff`: over a Huber ring, a meromorphic point lies
  over `z` exactly when `z` is not analytic but is microbial.

## References

* I. Gleason, *Specialization maps for Scholze's category of diamonds*, arXiv:2012.05483,
  §2.1–2.2, Definitions 2.1, 2.2 and 2.4, Remark 2.3 and Example 2.8.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Definition 5.46(v).
-/

public section

namespace TauCeti.OlivineSpectrum

open ValuationSpectrum Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}

/-- **A d-analytic point lies over a microbial point.** Its rank-at-most-one component is a
nontrivial vertical generization of rank at most one. -/
theorem isMicrobial_of_not_isDiscrete {x : OlivineSpectrum Aplus} (hx : ¬ x.IsDiscrete) :
    x.point.valuation.IsMicrobial :=
  isMicrobial_iff_exists_specializes.mpr ⟨x.generization, x.generization_specializes,
    x.supp_generization, x.isRankLeOne_generization, (isDiscrete_iff x).not.mp hx⟩

/-- **The points of a fibre are determined by discreteness.** -/
theorem injOn_isDiscrete_preimage_toSpa (z : spa Aplus) :
    Set.InjOn IsDiscrete (toSpa ⁻¹' {z} : Set (OlivineSpectrum Aplus)) := fun x hx y hy hxy ↦
  eq_of_point_eq (by
    rw [← coe_toSpa, ← coe_toSpa, Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx),
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp hy)])
    (Iff.of_eq hxy)

/-- **A fibre of the projection has at most two points**: at most one discrete and at most one
d-analytic point. -/
theorem encard_preimage_toSpa_le_two (z : spa Aplus) :
    (toSpa ⁻¹' {z} : Set (OlivineSpectrum Aplus)).encard ≤ 2 := by
  rw [← (injOn_isDiscrete_preimage_toSpa z).encard_image]
  exact (Set.encard_le_encard (Set.subset_univ _)).trans
    (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prop]; rfl)

section Huber

variable [IsTopologicalRing A] [IsHuberRing A]

/-- **D-analytic points lie exactly over the microbial points** of the adic spectrum of a Huber
ring. -/
theorem exists_not_isDiscrete_iff (z : spa Aplus) :
    (∃ x : OlivineSpectrum Aplus, x.toSpa = z ∧ ¬ x.IsDiscrete) ↔ z.val.valuation.IsMicrobial := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    rw [coe_toSpa]
    exact isMicrobial_of_not_isDiscrete hx
  · intro hz
    obtain ⟨a, h, hsupp, hrank, htriv⟩ := isMicrobial_iff_exists_specializes.mp hz
    exact ⟨⟨z.val, a, z.property, mem_spa_of_specializes_of_supp_eq z.property h hsupp htriv,
      hrank, h, hsupp⟩, Subtype.ext (coe_toSpa _), (isDiscrete_iff _).not.mpr htriv⟩

/-- **A fibre has two points exactly over the discrete microbial points.** Over a Huber ring, the
fibre of the projection over `z` has two points exactly when `z` is not analytic but is microbial:
then it consists of the discrete point and a d-analytic point. -/
theorem encard_preimage_toSpa_eq_two_iff (z : spa Aplus) :
    (toSpa ⁻¹' {z} : Set (OlivineSpectrum Aplus)).encard = 2 ↔
      ¬ IsAnalyticPoint z.val ∧ z.val.valuation.IsMicrobial := by
  constructor
  · intro h2
    obtain ⟨x, y, hxy, hfib⟩ := Set.encard_eq_two.mp h2
    have hx : x.toSpa = z :=
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hfib ▸ Set.mem_insert x {y}))
    have hy : y.toSpa = z :=
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hfib ▸ Set.mem_insert_of_mem x rfl))
    -- one of the two points is discrete and the other is d-analytic
    have hd : ¬ (x.IsDiscrete ↔ y.IsDiscrete) := fun hd ↦
      hxy (eq_of_point_eq (by rw [← coe_toSpa, ← coe_toSpa, hx, hy]) hd)
    by_cases hxd : x.IsDiscrete
    · exact ⟨(exists_isDiscrete_iff z).mp ⟨x, hx, hxd⟩,
        (exists_not_isDiscrete_iff z).mp ⟨y, hy, fun hyd ↦ hd (iff_of_true hxd hyd)⟩⟩
    · exact ⟨(exists_isDiscrete_iff z).mp ⟨y, hy, not_not.mp fun hyd ↦ hd (iff_of_false hxd hyd)⟩,
        (exists_not_isDiscrete_iff z).mp ⟨x, hx, hxd⟩⟩
  · rintro ⟨hana, hmic⟩
    obtain ⟨x, hx, hxd⟩ := (exists_isDiscrete_iff z).mpr hana
    obtain ⟨y, hy, hyd⟩ := (exists_not_isDiscrete_iff z).mpr hmic
    refine Set.encard_eq_two.mpr ⟨x, y, fun h ↦ hyd (h ▸ hxd), ?_⟩
    ext w
    refine ⟨fun hw ↦ ?_, ?_⟩
    · have hw : w.toSpa = z := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hw)
      by_cases hwd : w.IsDiscrete
      · exact Or.inl (eq_of_point_eq (by rw [← coe_toSpa, ← coe_toSpa, hw, hx])
          (iff_of_true hwd hxd))
      · exact Or.inr (eq_of_point_eq (by rw [← coe_toSpa, ← coe_toSpa, hw, hy])
          (iff_of_false hwd hyd))
    · rintro (rfl | rfl)
      exacts [Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hx),
        Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hy)]

/-- **Every other fibre is a single point.** Over a Huber ring, the fibre of the projection over
`z` has exactly one point when `z` is analytic or not microbial. -/
theorem encard_preimage_toSpa_eq_one_iff (z : spa Aplus) :
    (toSpa ⁻¹' {z} : Set (OlivineSpectrum Aplus)).encard = 1 ↔
      IsAnalyticPoint z.val ∨ ¬ z.val.valuation.IsMicrobial := by
  have hle := encard_preimage_toSpa_le_two z
  have hpos : 1 ≤ (toSpa ⁻¹' {z} : Set (OlivineSpectrum Aplus)).encard :=
    Set.one_le_encard_iff_nonempty.mpr (toSpa_surjective z)
  -- the fibre has one or two points, so it has one exactly when it does not have two
  have hone : (toSpa ⁻¹' {z} : Set (OlivineSpectrum Aplus)).encard = 1 ↔
      (toSpa ⁻¹' {z} : Set (OlivineSpectrum Aplus)).encard ≠ 2 := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hle)
    rw [← hn] at hle hpos ⊢
    norm_cast at hle hpos ⊢
    omega
  rw [hone, Ne, encard_preimage_toSpa_eq_two_iff]
  tauto

end Huber

/-! ### Meromorphic points -/

/-- A point of the olivine spectrum is *meromorphic* when it is d-analytic but its image in
`Spa(A, A⁺)` is not analytic. -/
def IsMeromorphic (x : OlivineSpectrum Aplus) : Prop :=
  ¬ x.IsDiscrete ∧ ¬ IsAnalyticPoint x.point

theorem isMeromorphic_iff (x : OlivineSpectrum Aplus) :
    x.IsMeromorphic ↔ ¬ x.IsDiscrete ∧ ¬ IsAnalyticPoint x.point :=
  Iff.rfl

/-- A meromorphic point lies over a point that is not analytic but is microbial. -/
theorem IsMeromorphic.isMicrobial {x : OlivineSpectrum Aplus} (hx : x.IsMeromorphic) :
    x.point.valuation.IsMicrobial :=
  isMicrobial_of_not_isDiscrete hx.1

/-- **Meromorphic points lie exactly over the discrete microbial points** of the adic spectrum of
a Huber ring, which are the points with a two-point fibre. -/
theorem exists_isMeromorphic_iff [IsTopologicalRing A] [IsHuberRing A] (z : spa Aplus) :
    (∃ x : OlivineSpectrum Aplus, x.toSpa = z ∧ x.IsMeromorphic) ↔
      ¬ IsAnalyticPoint z.val ∧ z.val.valuation.IsMicrobial := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    rw [coe_toSpa]
    exact ⟨hx.2, hx.isMicrobial⟩
  · rintro ⟨hana, hmic⟩
    obtain ⟨x, rfl, hx⟩ := (exists_not_isDiscrete_iff z).mpr hmic
    rw [coe_toSpa] at hana
    exact ⟨x, rfl, hx, hana⟩

/-- Over a Tate ring no point of the olivine spectrum is meromorphic. -/
theorem not_isMeromorphic [IsTopologicalRing A] [IsTateRing A] (x : OlivineSpectrum Aplus) :
    ¬ x.IsMeromorphic :=
  fun hx ↦ hx.2 (isAnalyticPoint_of_isTateRing _)

end TauCeti.OlivineSpectrum
