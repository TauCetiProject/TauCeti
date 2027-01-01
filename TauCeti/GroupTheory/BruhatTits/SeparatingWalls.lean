/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.BaseAlcove
public import Mathlib.Data.Set.Card

/-!
# Separating walls in a Bruhat–Tits apartment

The geometric length of an alcove displacement counts the distinct walls crossed between
the two alcoves. We count walls as subsets of the apartment, so that different affine roots
with the same zero set contribute only once. The sign test makes this independent of both
chosen points. The symmetric difference formula tracks cancellations when composing
displacements and gives the change of length across a single wall.

See Bruhat–Tits, *Groupes réductifs sur un corps local I*, §1.3, and Richarz,
*On the Iwahori–Weyl group*, §1.3.
-/

public section

open AffineMap Set
open scoped symmDiff

namespace TauCeti.BruhatTits.BaseAlcove

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} {G : Type*} [Group G] {D : RootDatum P G} {φ : Valuation D}
  (A B C : BaseAlcove φ)

/-- Geometric walls meeting the segment between the chosen points of two alcoves. -/
def separatingWalls : Set (Set (Apartment φ)) :=
  AffineRoot.wall '' {α : AffineRoot φ |
    ∃ t ∈ Icc (0 : ℝ) 1, lineMap A.point B.point t ∈ α.wall}

/-- Membership amounts to being an affine-root wall crossed by the segment. -/
theorem mem_separatingWalls_iff {H : Set (Apartment φ)} :
    H ∈ A.separatingWalls B ↔ H ∈ range (AffineRoot.wall (φ := φ)) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, lineMap A.point B.point t ∈ H := by
  constructor
  · rintro ⟨α, h, rfl⟩
    exact ⟨mem_range_self α, h⟩
  · rintro ⟨⟨α, rfl⟩, h⟩
    exact ⟨α, h, rfl⟩

/-- Either orientation of a wall detects separation by comparing signs. -/
@[simp]
theorem wall_mem_separatingWalls_iff (α : AffineRoot φ) :
    α.wall ∈ A.separatingWalls B ↔ A.point.facet.sign α ≠ B.point.facet.sign α := by
  rw [mem_separatingWalls_iff, and_iff_right (mem_range_self α), Facet.sign_facet,
    Facet.sign_facet]
  constructor
  · rintro ⟨t, ht, hw⟩ he
    have h := Facet.isAlcove_iff_sign_ne_zero.mp B.isAlcove α
    rw [Facet.sign_facet] at h
    apply h
    rw [AffineRoot.mem_wall_iff, ← sign_eq_zero_iff] at hw
    rcases ht.1.eq_or_lt with rfl | ht'
    · simpa only [lineMap_apply_zero, he] using hw
    · rwa [AffineRoot.sign_eval_lineMap (.inr he) ⟨ht', ht.2⟩] at hw
  · contrapose!
    intro h
    simpa using AffineRoot.sign_eval_lineMap_eq_of_forall_ne_zero
      (α := α) (x := A.point) (y := B.point) zero_le_one
      (fun t ht ↦ mt AffineRoot.mem_wall_iff.mpr (h t ht))

/-- The set of separating walls depends only on the two facets. -/
theorem separatingWalls_congr {A' B' : BaseAlcove φ}
    (ha : A.point.facet = A'.point.facet) (hb : B.point.facet = B'.point.facet) :
    A.separatingWalls B = A'.separatingWalls B' := by
  ext H
  by_cases h : H ∈ range (AffineRoot.wall (φ := φ))
  · obtain ⟨α, rfl⟩ := h
    simp [ha, hb]
  · simp [mem_separatingWalls_iff, h]

/-- Separation is symmetric. -/
theorem separatingWalls_comm : A.separatingWalls B = B.separatingWalls A := by
  ext H
  by_cases h : H ∈ range (AffineRoot.wall (φ := φ))
  · obtain ⟨α, rfl⟩ := h
    simp [ne_comm]
  · simp [mem_separatingWalls_iff, h]

/-- No wall separates the two points exactly when they determine the same alcove. -/
@[simp]
theorem separatingWalls_eq_empty_iff :
    A.separatingWalls B = ∅ ↔ A.point.facet = B.point.facet := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h
    exact Facet.ext_sign fun α ↦ by simpa using h α.wall
  · rintro he H h
    obtain ⟨α, rfl⟩ := ((A.mem_separatingWalls_iff B).mp h).1
    exact (A.wall_mem_separatingWalls_iff B α).mp h (by rw [he])

/-- The constant displacement crosses no walls. -/
@[simp]
theorem separatingWalls_self : A.separatingWalls A = ∅ :=
  (A.separatingWalls_eq_empty_iff A).mpr rfl

/-- Every common face is contained in every separating wall. -/
theorem mem_of_mem_separatingWalls {H : Set (Apartment φ)} (h : H ∈ A.separatingWalls B)
    {x : Apartment φ} (ha : x ∈ A.closure) (hb : x ∈ B.closure) : x ∈ H := by
  obtain ⟨α, rfl⟩ := ((A.mem_separatingWalls_iff B).mp h).1
  rw [AffineRoot.mem_wall_iff, ← sign_eq_zero_iff, ← Facet.sign_facet]
  by_contra hx
  have ea := (Facet.le_def.mp (mem_closure_iff.mp ha) α).resolve_left hx
  have eb := (Facet.le_def.mp (mem_closure_iff.mp hb) α).resolve_left hx
  exact (A.wall_mem_separatingWalls_iff B α).mp h (ea.symm.trans eb)

/-- If a point on the segment lies on all separating walls, it belongs to the
closed alcove at the right endpoint. -/
private theorem lineMap_mem_closure_of_forall_mem_separatingWalls {t : ℝ} (ht : t ∈ Icc 0 1)
    (h : ∀ H ∈ A.separatingWalls B, lineMap A.point B.point t ∈ H) :
    lineMap A.point B.point t ∈ B.closure := by
  rw [mem_closure_iff, Facet.le_def]
  intro α
  by_cases he : A.point.facet.sign α = B.point.facet.sign α
  · right
    rw [Facet.sign_facet, Facet.sign_facet] at he ⊢
    rcases ht.1.eq_or_lt with rfl | ht'
    · simpa using he
    · exact AffineRoot.sign_eval_lineMap (.inr he) ⟨ht', ht.2⟩
  · left
    rw [Facet.sign_facet, sign_eq_zero_iff]
    exact AffineRoot.mem_wall_iff.mp (h _ ((A.wall_mem_separatingWalls_iff B α).mpr he))

/-- A point on the segment is in both closed alcoves exactly when it lies on
every separating wall. -/
theorem lineMap_mem_closure_inter_iff {t : ℝ} (ht : t ∈ Icc 0 1) :
    lineMap A.point B.point t ∈ A.closure ∩ B.closure ↔
      ∀ H ∈ A.separatingWalls B, lineMap A.point B.point t ∈ H := by
  constructor
  · exact fun hx _ h ↦ A.mem_of_mem_separatingWalls B h hx.1 hx.2
  · intro h
    refine ⟨?_, A.lineMap_mem_closure_of_forall_mem_separatingWalls B ht h⟩
    rw [← lineMap_apply_one_sub]
    apply B.lineMap_mem_closure_of_forall_mem_separatingWalls A
      (show 1 - t ∈ Icc (0 : ℝ) 1 from ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)
    rw [B.separatingWalls_comm, lineMap_apply_one_sub]
    exact h

/-- Two distinct alcoves are separated by just one wall precisely when their closures
meet at a point lying on that wall alone. -/
theorem separatingWalls_eq_singleton_iff {H : Set (Apartment φ)} :
    A.separatingWalls B = {H} ↔ A.point.facet ≠ B.point.facet ∧
      ∃ x ∈ A.closure ∩ B.closure, ∀ α : AffineRoot φ, x ∈ α.wall → α.wall = H := by
  constructor
  · intro he
    have hm : H ∈ A.separatingWalls B := he.symm ▸ mem_singleton H
    obtain ⟨_, t, ht, hw⟩ := (A.mem_separatingWalls_iff B).mp hm
    have hall : ∀ K ∈ A.separatingWalls B, lineMap A.point B.point t ∈ K := by
      simpa only [he, forall_mem_singleton] using hw
    refine ⟨fun e ↦ by simp [(A.separatingWalls_eq_empty_iff B).mpr e] at hm,
      lineMap A.point B.point t,
      (A.lineMap_mem_closure_inter_iff B ht).mpr hall,
      fun α hα ↦ ?_⟩
    · have hmem := (A.mem_separatingWalls_iff B).mpr ⟨mem_range_self α, t, ht, hα⟩
      simpa only [he, mem_singleton_iff] using hmem
  · rintro ⟨hne, x, ⟨ha, hb⟩, hx⟩
    have hn := mt (A.separatingWalls_eq_empty_iff B).mp hne
    refine eq_singleton_iff_nonempty_unique_mem.mpr ⟨ne_empty_iff_nonempty.mp hn, ?_⟩
    intro K hk
    obtain ⟨α, rfl⟩ := ((A.mem_separatingWalls_iff B).mp hk).1
    exact hx α (A.mem_of_mem_separatingWalls B hk ha hb)

/-- The separating walls of a composite displacement are those crossed exactly once. -/
theorem separatingWalls_eq_symmDiff :
    A.separatingWalls C = A.separatingWalls B ∆ B.separatingWalls C := by
  ext H
  by_cases h : H ∈ range (AffineRoot.wall (φ := φ))
  · obtain ⟨α, rfl⟩ := h
    have hn (X : BaseAlcove φ) := Facet.isAlcove_iff_sign_ne_zero.mp X.isAlcove α
    simp only [Set.mem_symmDiff, wall_mem_separatingWalls_iff]
    have ha := hn A
    have hb := hn B
    have hc := hn C
    generalize A.point.facet.sign α = a, B.point.facet.sign α = b, C.point.facet.sign α = c
      at ha hb hc ⊢
    cases a <;> cases b <;> cases c <;> simp_all
  · simp [Set.mem_symmDiff, mem_separatingWalls_iff, h]

/-- Local finiteness makes the geometric wall count finite. -/
theorem finite_separatingWalls [Finite ι] (hφ : φ.IsDiscrete) :
    (A.separatingWalls B).Finite :=
  (AffineRoot.finite_setOf_exists_lineMap_mem_wall hφ A.point B.point).image _

/-- An affine equivalence carrying the wall arrangement onto itself transports all
separating walls. The chosen points need only map into the target alcoves. -/
theorem image_separatingWalls (f : Apartment φ ≃ᵃ[ℝ] Apartment φ)
    (hf : Set.image f '' range (AffineRoot.wall (φ := φ)) =
      range (AffineRoot.wall (φ := φ)))
    {A' B' : BaseAlcove φ} (ha : f A.point ∈ A'.point.facet.carrier)
    (hb : f B.point ∈ B'.point.facet.carrier) :
    Set.image f '' A.separatingWalls B = A'.separatingWalls B' := by
  have ea := Facet.mem_carrier.mp ha
  have eb := Facet.mem_carrier.mp hb
  let X : BaseAlcove φ := ⟨f A.point, ea.symm ▸ A'.isAlcove⟩
  let Y : BaseAlcove φ := ⟨f B.point, eb.symm ▸ B'.isAlcove⟩
  rw [← X.separatingWalls_congr Y ea eb]
  ext H
  constructor
  · rintro ⟨K, hK, rfl⟩
    obtain ⟨hk, t, ht, h⟩ := (A.mem_separatingWalls_iff B).mp hK
    refine (X.mem_separatingWalls_iff Y).mpr ⟨hf ▸ mem_image_of_mem _ hk, t, ht, _, h, ?_⟩
    exact f.apply_lineMap _ _ _
  · intro h
    obtain ⟨hh, t, ht, hm⟩ := (X.mem_separatingWalls_iff Y).mp h
    rw [← hf] at hh
    obtain ⟨K, hk, rfl⟩ := hh
    refine ⟨K, (A.mem_separatingWalls_iff B).mpr ⟨hk, t, ht, ?_⟩, rfl⟩
    apply (f.injective.mem_set_image).mp
    rw [f.apply_lineMap]
    exact hm

/-- The defect of additivity is twice the number of walls crossed twice. -/
theorem ncard_separatingWalls_add_two_mul_ncard_inter
    (hab : (A.separatingWalls B).Finite) (hbc : (B.separatingWalls C).Finite) :
    (A.separatingWalls C).ncard + 2 * (A.separatingWalls B ∩ B.separatingWalls C).ncard =
      (A.separatingWalls B).ncard + (B.separatingWalls C).ncard := by
  rw [A.separatingWalls_eq_symmDiff B C, symmDiff_eq_sup_sdiff_inf,
    two_mul, ← add_assoc, ncard_sdiff_add_ncard_of_subset
      (inter_subset_left.trans subset_union_left) (hab.union hbc),
    ncard_union_add_ncard_inter _ _ hab hbc]

/-- Length adds exactly when the two legs have no common crossing. -/
theorem ncard_separatingWalls_eq_add_iff
    (hab : (A.separatingWalls B).Finite) (hbc : (B.separatingWalls C).Finite) :
    (A.separatingWalls C).ncard =
      (A.separatingWalls B).ncard + (B.separatingWalls C).ncard ↔
      Disjoint (A.separatingWalls B) (B.separatingWalls C) := by
  rw [← A.ncard_separatingWalls_add_two_mul_ncard_inter B C hab hbc,
    disjoint_iff_inter_eq_empty, ← ncard_eq_zero (hab.inter_of_left _)]
  omega

/-- Crossing one wall decreases the count by one if it was already crossed,
and increases it by one otherwise. -/
theorem ncard_separatingWalls_of_singleton {H : Set (Apartment φ)}
    (hab : (A.separatingWalls B).Finite) (hbc : B.separatingWalls C = {H}) :
    ((A.separatingWalls C).ncard + 1 = (A.separatingWalls B).ncard ↔
      H ∈ A.separatingWalls B) ∧
    ((A.separatingWalls C).ncard = (A.separatingWalls B).ncard + 1 ↔
      H ∉ A.separatingWalls B) := by
  have h := A.ncard_separatingWalls_add_two_mul_ncard_inter B C hab
    (hbc.symm ▸ finite_singleton H)
  rw [hbc, ncard_singleton] at h
  by_cases hm : H ∈ A.separatingWalls B
  · simp only [hm, not_true_eq_false, iff_true, iff_false]
    rw [inter_singleton_of_mem hm, ncard_singleton] at h
    omega
  · simp only [hm, not_false_eq_true, iff_true, iff_false]
    rw [inter_singleton_eq_empty.mpr hm, ncard_empty] at h
    omega

end TauCeti.BruhatTits.BaseAlcove
