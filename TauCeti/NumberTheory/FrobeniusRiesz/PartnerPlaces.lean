/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
import TauCeti.Data.ZMod.Two

/-!
# Partner places in Frobenius Riesz sums

In an abelian CM host, a quadratic character distinguishes the elements fixing the
imaginary quadratic subfield (the places) from the nontrivial coset. Given a top `t`,
the partner of an element `g` in that coset is `c * g * t`, where `c` is complex
conjugation. The inverse image of the thick places under this bijection is the translate
used in the thick part of the Frobenius average. A second quadratic character separates
those places from the tops and gives the factor of two in the averaging denominator.

The place convention is that of Levent Alpöge's `Formalism.HC.Frame.placeOf`; the thick
translate occurs in `Deduction.CharacterBalanceMoves.core` in `ChCore.lean` in the
[published formalization](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005).
-/

public section

open Multiplicative

variable {G : Type*} [Group G]

namespace Subgroup

/-- The Frobenius partner bijection from the nontrivial coset to the place subgroup `K`,
at a top `t`. Left translation by `c` exchanges the two cosets. -/
def frobeniusPartnerEquiv (K : Subgroup G) (hK : K.index = 2) {c : G} (hc : c ∉ K)
    (t : K) : {g : G // g ∉ K} ≃ K :=
  ((Equiv.mulLeft c).trans (Equiv.mulRight (t : G))).subtypeEquiv fun g ↦ by
    simp [K.mul_mem_cancel_right t.property, K.mul_mem_iff_of_index_two hK, hc]

/-- The partner at `t` of `g` is `c * g * t`. -/
@[simp] theorem coe_frobeniusPartnerEquiv (K : Subgroup G) (hK : K.index = 2) {c : G}
    (hc : c ∉ K) (t : K) (g : {g : G // g ∉ K}) :
    (K.frobeniusPartnerEquiv hK hc t g : G) = c * g * t := (rfl)

/-- Recover the Frobenius element by undoing the two translations. -/
@[simp] theorem coe_frobeniusPartnerEquiv_symm (K : Subgroup G) (hK : K.index = 2) {c : G}
    (hc : c ∉ K) (t v : K) :
    ((K.frobeniusPartnerEquiv hK hc t).symm v : G) = c⁻¹ * (v * (t : G)⁻¹) := (rfl)

/-- Right translation of the top induces right translation of its partner. -/
@[simp] theorem frobeniusPartnerEquiv_mul (K : Subgroup G) (hK : K.index = 2) {c : G}
    (hc : c ∉ K) (t v : K) (g : {g : G // g ∉ K}) :
    K.frobeniusPartnerEquiv hK hc (t * v) g = K.frobeniusPartnerEquiv hK hc t g * v := by
  apply Subtype.ext
  simp [mul_assoc]

end Subgroup

namespace TauCeti.FrobeniusRiesz

/-- The thick places of `u` are the left translate `c * σ * u * S` of the thick set `S`.
Here `σ` is the ramified involution and `c` is complex conjugation in the host application. -/
def thickPlaces (c σ u : G) (S : Finset G) : Finset G :=
  S.map (Equiv.mulLeft (c * σ * u)).toEmbedding

/-- A thick place is a translate of an element of the thick set. -/
theorem mem_thickPlaces_iff {c σ u v : G} {S : Finset G} :
    v ∈ thickPlaces c σ u S ↔ ∃ s ∈ S, c * σ * u * s = v := by
  exact Finset.mem_map

/-- Translation preserves the number of thick places. -/
@[simp] theorem card_thickPlaces (c σ u : G) (S : Finset G) :
    (thickPlaces c σ u S).card = S.card := Finset.card_map _

/-- A Frobenius element has a thick partner at `t` exactly when it lies in the translate
`σ * u * S * t⁻¹` used in the Frobenius average. -/
theorem frobeniusPartnerEquiv_mem_thickPlaces_iff {K : Subgroup G} (hK : K.index = 2) {c : G}
    (hc : c ∉ K) (t : K) (g : {g : G // g ∉ K}) (σ u : G) (S : Finset G) :
    (K.frobeniusPartnerEquiv hK hc t g : G) ∈ thickPlaces c σ u S ↔
      ∃ s ∈ S, σ * u * s * (t : G)⁻¹ = (g : G) := by
  simp only [mem_thickPlaces_iff, Subgroup.coe_frobeniusPartnerEquiv, mul_inv_eq_iff_eq_mul]
  simp only [mul_assoc, mul_right_inj]

/-- When `u` and its thick set lie in `K`, a thick place lies in `K` exactly when `c * σ` does.
For the kernel of the second auxiliary character, `c * σ` lies in the kernel; for the kernel
of the first it does not. This gives both the place condition and disjointness from tops. -/
theorem mem_subgroup_iff_of_mem_thickPlaces {K : Subgroup G} {c σ u v : G}
    {S : Finset G} (hu : u ∈ K) (hS : ∀ s ∈ S, s ∈ K) (hv : v ∈ thickPlaces c σ u S) :
    v ∈ K ↔ c * σ ∈ K := by
  obtain ⟨s, hs, rfl⟩ := mem_thickPlaces_iff.mp hv
  rw [K.mul_mem_cancel_right (hS s hs), K.mul_mem_cancel_right hu]

/-- Every Frobenius element in the thick translate lies outside the place subgroup:
`σ` lies outside it, whereas the top `t`, the translate `u`, and the thick-set element `s`
lie in it. -/
theorem notMem_subgroup_thickTranslate {K : Subgroup G} {σ u s t : G}
    (hσ : σ ∉ K) (hu : u ∈ K) (hs : s ∈ K) (ht : t ∈ K) :
    σ * u * s * t⁻¹ ∉ K := by
  rwa [K.mul_mem_cancel_right (K.inv_mem ht), K.mul_mem_cancel_right hs, K.mul_mem_cancel_right hu]

/-- There are twice as many places as elements fixing both auxiliary quadratic fields
if the first quadratic character is nontrivial on the kernel of the second. -/
theorem card_ker_eq_two_mul_card_inf_ker (χq χd : G →* Multiplicative (ZMod 2))
    {a : G} (ha : a ∈ χd.ker) (hq : χq a = ofAdd 1) :
    Nat.card χd.ker = 2 * Nat.card ↥(χq.ker ⊓ χd.ker) := by
  have hmap : χd.ker.map χq = ⊤ := by
    refine eq_top_iff.mpr fun b _ ↦ ?_
    rcases b.eq_one_or_eq_ofAdd_one with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_map.mpr ⟨a, ha, hq⟩
  rw [← Subgroup.relIndex_mul_card (H := χq.ker) (K := χd.ker), Subgroup.relIndex_ker, hmap,
    Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

end TauCeti.FrobeniusRiesz
