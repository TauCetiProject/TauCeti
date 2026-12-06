/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Inv

/-!
# Reversal of Hecke edges on double coset classes

For a free action of `Γ` on the left cosets `G / K`, a class representative and a left coset in
`K t K` specify an edge. The same edge, read from its other end, is specified by the new class
and a left coset in `K t⁻¹ K`. This retains multiplicities when distinct edges have the same two
endpoints; the bijection is on labelled edges, not on pairs of vertices.

The bijection isolates the change of edge indexing in
`New.Columns.HeckeEdges.eq_of_origin_eq_of_mem_parahoric` of [lsernau/grh-lean][short-proof].
The two coset systems can be chosen independently and need not be finite. Class representatives
can be chosen to meet additional local requirements, such as integrality at the Hecke place.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/HeckeEdges.lean
-/

public section

namespace Subgroup.IsCosetSystem

open DoubleCoset

variable {G : Type*} [Group G] {Γ K : Subgroup G} {t : G}
variable {ι κ : Type*} {a : ι → G} {b : κ → G}
variable {rep : DoubleCoset.Quotient (Γ : Set G) K → G}

/-- The two labelled edges represent opposite orientations of one edge if a single element of
`Γ` translates the endpoints of the second edge to those of the first, in reverse order. -/
def IsReverseEdge (rep : DoubleCoset.Quotient (Γ : Set G) K → G) (a : ι → G) (b : κ → G)
    (x : DoubleCoset.Quotient (Γ : Set G) K × ι)
    (y : DoubleCoset.Quotient (Γ : Set G) K × κ) : Prop :=
  ∃ γ ∈ Γ, (QuotientGroup.mk (γ * rep y.1) : G ⧸ K) = QuotientGroup.mk (rep x.1 * a x.2) ∧
    (QuotientGroup.mk (γ * (rep y.1 * b y.2)) : G ⧸ K) = QuotientGroup.mk (rep x.1)

/-- Read the reversal test as a pair of coset equalities with the same translating element. -/
theorem isReverseEdge_iff (x : DoubleCoset.Quotient (Γ : Set G) K × ι)
    (y : DoubleCoset.Quotient (Γ : Set G) K × κ) :
    IsReverseEdge rep a b x y ↔
      ∃ γ ∈ Γ, (QuotientGroup.mk (γ * rep y.1) : G ⧸ K) = QuotientGroup.mk (rep x.1 * a x.2) ∧
        (QuotientGroup.mk (γ * (rep y.1 * b y.2)) : G ⧸ K) = QuotientGroup.mk (rep x.1) := Iff.rfl

/-- Reversal is symmetric: the inverse rational translation witnesses the opposite relation. -/
theorem IsReverseEdge.symm {x : DoubleCoset.Quotient (Γ : Set G) K × ι}
    {y : DoubleCoset.Quotient (Γ : Set G) K × κ}
    (h : IsReverseEdge rep a b x y) : IsReverseEdge rep b a y x := by
  obtain ⟨γ, hγ, h₁, h₂⟩ := h
  refine ⟨γ⁻¹, Γ.inv_mem hγ, ?_, ?_⟩
  · apply QuotientGroup.eq.mpr
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using QuotientGroup.eq.mp h₂.symm
  · apply QuotientGroup.eq.mpr
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using QuotientGroup.eq.mp h₁.symm

/-- The underlying class of the end of a labelled edge is the double coset of the translated
representative. -/
theorem IsReverseEdge.fst_eq_mk_mul {x : DoubleCoset.Quotient (Γ : Set G) K × ι}
    {y : DoubleCoset.Quotient (Γ : Set G) K × κ} (h : IsReverseEdge rep a b x y)
    (hy : DoubleCoset.mk Γ K (rep y.1) = y.1) :
    y.1 = DoubleCoset.mk Γ K (rep x.1 * a x.2) := by
  obtain ⟨γ, hγ, h₁, _⟩ := h
  have hk := QuotientGroup.eq.mp h₁
  exact hy.symm.trans <| DoubleCoset.eq.mpr
    ⟨γ, hγ, (γ * rep y.1)⁻¹ * (rep x.1 * a x.2), hk, by group⟩

/-- Given a factorization of the forward endpoint as `γ * rep y.1 * k`, the reverse label is the
left coset of `k * (a x.2)⁻¹`. This formula allows the label to be read from local coordinates. -/
theorem IsReverseEdge.of_mul_eq {x : DoubleCoset.Quotient (Γ : Set G) K × ι}
    {y : DoubleCoset.Quotient (Γ : Set G) K × κ} {γ k : G} (hγ : γ ∈ Γ) (hk : k ∈ K)
    (hxy : rep x.1 * a x.2 = γ * rep y.1 * k)
    (hreverse : (QuotientGroup.mk (k * (a x.2)⁻¹) : G ⧸ K) = QuotientGroup.mk (b y.2)) :
    IsReverseEdge rep a b x y := by
  refine ⟨γ, hγ, ?_, ?_⟩
  · rw [hxy, QuotientGroup.mk_mul_of_mem _ hk]
  · apply QuotientGroup.eq.mpr
    have hu : γ * rep y.1 = rep x.1 * a x.2 * k⁻¹ := by rw [hxy, mul_inv_cancel_right]
    rw [← mul_assoc, hu]
    have he : ((rep x.1 * a x.2 * k⁻¹) * b y.2)⁻¹ * rep x.1 =
        (b y.2)⁻¹ * (k * (a x.2)⁻¹) := by group
    rw [he]
    exact QuotientGroup.eq.mp hreverse.symm

/-- The inverse step exists without any freeness assumption. -/
theorem exists_isReverseEdge (hb : IsCosetSystem K K t⁻¹ b)
    (hrep : ∀ q, DoubleCoset.mk Γ K (rep q) = q) (x : DoubleCoset.Quotient (Γ : Set G) K × ι)
    (ha : a x.2 ∈ doubleCoset t K K) : ∃ y, IsReverseEdge rep a b x y := by
  let y := DoubleCoset.mk Γ K (rep x.1 * a x.2)
  obtain ⟨γ, hγ, k, hk, hxy⟩ := DoubleCoset.eq.mp (hrep y)
  have hmem : k * (a x.2)⁻¹ ∈ doubleCoset t⁻¹ K K := by
    simpa only [_root_.mul_inv_rev, inv_inv] using inv_mem_doubleCoset_inv_iff.mpr
      (mul_mem_doubleCoset_of_mem_right ha (K.inv_mem hk))
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hb.doubleCoset_subset_iUnion hmem)
  exact ⟨(y, j), IsReverseEdge.of_mul_eq hγ hk hxy
    (QuotientGroup.eq.mpr ((mem_leftCoset_iff _).mp hj)).symm⟩

/-- If the left `Γ`-action on `G / K` is free, the reverse label is unique. The same conclusion
only requires freeness at the representative of the reverse edge's origin. -/
theorem IsReverseEdge.eq_of_free {x : DoubleCoset.Quotient (Γ : Set G) K × ι}
    {y z : DoubleCoset.Quotient (Γ : Set G) K × κ}
    (hy : IsReverseEdge rep a b x y) (hz : IsReverseEdge rep a b x z)
    (hrep : ∀ q, DoubleCoset.mk Γ K (rep q) = q)
    (hb : Function.Injective fun j ↦ (QuotientGroup.mk (b j) : G ⧸ K))
    (hfree : ∀ γ ∈ Γ, (rep y.1)⁻¹ * γ * rep y.1 ∈ K → γ = 1) : y = z := by
  have hc : y.1 = z.1 := (hy.fst_eq_mk_mul (hrep _)).trans (hz.fst_eq_mk_mul (hrep _)).symm
  obtain ⟨γ, hγ, hy₁, hy₂⟩ := hy
  obtain ⟨δ, hδ, hz₁, hz₂⟩ := hz
  rw [← hc] at hz₁ hz₂
  have hγδ : γ = δ := by
    have h := QuotientGroup.eq.mp (hy₁.trans hz₁.symm)
    have he := hfree (γ⁻¹ * δ) (Γ.mul_mem (Γ.inv_mem hγ) hδ) (by
      simpa only [_root_.mul_inv_rev, mul_assoc] using h)
    exact inv_mul_eq_one.mp he
  rw [← hγδ] at hz₂
  refine Prod.ext hc (hb (QuotientGroup.eq.mpr ?_))
  simpa only [← mul_assoc, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] using
    QuotientGroup.eq.mp (hy₂.trans hz₂.symm)

/-- Reversal gives a bijection from edges labelled by a coset system of `K t K` to edges labelled
by a coset system of `K t⁻¹ K`. No finiteness of the class space or coset systems is required. -/
noncomputable def reverseEdgeEquiv (ha : IsCosetSystem K K t a) (hb : IsCosetSystem K K t⁻¹ b)
    (hrep : ∀ q, DoubleCoset.mk Γ K (rep q) = q)
    (hfree : ∀ g γ : G, γ ∈ Γ → g⁻¹ * γ * g ∈ K → γ = 1) :
    (DoubleCoset.Quotient (Γ : Set G) K × ι) ≃ (DoubleCoset.Quotient (Γ : Set G) K × κ) := by
  have ha' : IsCosetSystem K K (t⁻¹)⁻¹ a := by simpa only [inv_inv] using ha
  let hf (x : DoubleCoset.Quotient (Γ : Set G) K × ι) :=
    hb.exists_isReverseEdge hrep x (ha.mem_doubleCoset x.2)
  let hg (y : DoubleCoset.Quotient (Γ : Set G) K × κ) :=
    ha'.exists_isReverseEdge hrep y (hb.mem_doubleCoset y.2)
  exact
    { toFun := fun x ↦ (hf x).choose
      invFun := fun y ↦ (hg y).choose
      left_inv := fun x ↦ ((hg (hf x).choose).choose_spec).eq_of_free (hf x).choose_spec.symm
        hrep ha'.injective (hfree _)
      right_inv := fun y ↦ ((hf (hg y).choose).choose_spec).eq_of_free (hg y).choose_spec.symm
        hrep hb.injective (hfree _) }

/-- The equivalence is characterized by swapping the two coset endpoints. -/
theorem reverseEdgeEquiv_apply_eq_iff (ha : IsCosetSystem K K t a)
    (hb : IsCosetSystem K K t⁻¹ b) (hrep : ∀ q, DoubleCoset.mk Γ K (rep q) = q)
    (hfree : ∀ g γ : G, γ ∈ Γ → g⁻¹ * γ * g ∈ K → γ = 1)
    (x : DoubleCoset.Quotient (Γ : Set G) K × ι)
    (y : DoubleCoset.Quotient (Γ : Set G) K × κ) :
    ha.reverseEdgeEquiv hb hrep hfree x = y ↔ IsReverseEdge rep a b x y := by
  have h : IsReverseEdge rep a b x (ha.reverseEdgeEquiv hb hrep hfree x) := by
    simpa only [reverseEdgeEquiv, Equiv.coe_fn_mk] using
      (hb.exists_isReverseEdge hrep x (ha.mem_doubleCoset x.2)).choose_spec
  exact ⟨fun he ↦ he ▸ h, fun hy ↦ h.eq_of_free hy hrep hb.injective (hfree _)⟩

/-- The first coordinate of the reversed edge is the class reached by the original step. -/
@[simp] theorem reverseEdgeEquiv_apply_fst (ha : IsCosetSystem K K t a)
    (hb : IsCosetSystem K K t⁻¹ b) (hrep : ∀ q, DoubleCoset.mk Γ K (rep q) = q)
    (hfree : ∀ g γ : G, γ ∈ Γ → g⁻¹ * γ * g ∈ K → γ = 1)
    (x : DoubleCoset.Quotient (Γ : Set G) K × ι) :
    (ha.reverseEdgeEquiv hb hrep hfree x).1 = DoubleCoset.mk Γ K (rep x.1 * a x.2) :=
  ((ha.reverseEdgeEquiv_apply_eq_iff hb hrep hfree x _).mp rfl).fst_eq_mk_mul (hrep _)

end Subgroup.IsCosetSystem
