/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Refinement

/-!
# Class-set fibres at normal sublevels

For a surjective reduction map `f : U →* D` with kernel `U'`, the classes at level `U'`
above `Γ x U` are indexed by right cosets of the image of the stabilizer `U ∩ x⁻¹ Γ x`
in `D`. In particular one can use the projection to `U ⧸ U'` or a concrete reduction
character without changing coordinates by an abstract isomorphism. The stabilizer itself
need not be finite, and its image need not be normal.
-/

public section

open TauCeti QuotientGroup

namespace DoubleCoset

variable {G D : Type*} [Group G] [Group D]

section Reduction

variable (H : Subgroup G) {K : Subgroup G} {f : G →* D}

/-- Equality of double cosets modulo a kernel is detected by the image of the left subgroup. -/
theorem mk_eq_mk_iff_mul_inv_mem_map (hk : f.ker = K) {a b : G} :
    mk H K a = mk H K b ↔ f b * (f a)⁻¹ ∈ H.map f := by
  rw [eq, Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, k, hk', rfl⟩
    rw [← hk, MonoidHom.mem_ker] at hk'
    exact ⟨h, hh, by simp [hk']⟩
  · rintro ⟨h, hh, he⟩
    have hb : f b = f (h * a) := by rw [map_mul, eq_mul_inv_iff_mul_eq.mp he]
    exact ⟨h, hh, (h * a)⁻¹ * b, hk ▸ (f.eq_iff.mp hb), (mul_inv_cancel_left _ _).symm⟩

variable (hf : Function.Surjective f) (hk : f.ker = K)

/-- Reduction identifies `H \ G / ker f` with the right cosets of `f(H)` in the target. -/
noncomputable def quotientEquivRightRelOfKer (hf : Function.Surjective f) (hk : f.ker = K) :
    Quotient (H : Set G) K ≃ _root_.Quotient (rightRel (H.map f)) :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ Quotient.mk (rightRel (H.map f)) (f g)) fun _ _ hab ↦
      Quotient.sound (rightRel_apply.mpr
        ((mk_eq_mk_iff_mul_inv_mem_map H hk).mp (Quotient.sound hab))))
    ⟨fun p q ↦ p.inductionOn₂ q fun _ _ he ↦
      (mk_eq_mk_iff_mul_inv_mem_map H hk).mpr (rightRel_apply.mp (Quotient.exact he)),
    fun q ↦ Quotient.inductionOn q fun d ↦ by
      obtain ⟨g, rfl⟩ := hf d
      exact ⟨mk H K g, rfl⟩⟩

@[simp↓]
theorem quotientEquivRightRelOfKer_apply_mk (g : G) :
    quotientEquivRightRelOfKer H hf hk (mk H K g) = Quotient.mk'' (f g) :=
  (rfl)

@[simp↓]
theorem quotientEquivRightRelOfKer_symm_apply_mk (g : G) :
    (quotientEquivRightRelOfKer H hf hk).symm (Quotient.mk'' (f g)) = mk H K g := by
  rw [Equiv.symm_apply_eq, quotientEquivRightRelOfKer_apply_mk]

/-- The inverse reduction map on the usual quotient group coercion. -/
@[simp↓]
theorem quotientEquivRightRelOfKer_symm_apply_coe [K.Normal] (g : G) :
    (quotientEquivRightRelOfKer H (mk'_surjective K) (ker_mk' K)).symm
      (Quotient.mk'' (g : G ⧸ K)) = mk H K g :=
  quotientEquivRightRelOfKer_symm_apply_mk H (mk'_surjective K) (ker_mk' K) g

end Reduction

variable (Γ : Subgroup G) {U' U : Subgroup G} (h : U' ≤ U)
  {f : U →* D} (hf : Function.Surjective f) (hk : f.ker = U'.subgroupOf U)

/-- The fibre above `Γ x U` at a normal sublevel, in reduction coordinates.
The coset of `f u` corresponds to `Γ x u U'`. -/
noncomputable def rightRelEquivFiberOfKer (hf : Function.Surjective f)
    (hk : f.ker = U'.subgroupOf U) (x : G) :
    _root_.Quotient (rightRel (((mackeySubgroup x⁻¹ Γ U).subgroupOf U).map f)) ≃
      {q : Quotient (Γ : Set G) U' // quotientMapOfLERight Γ h q = mk Γ U x} :=
  (quotientEquivRightRelOfKer _ hf hk).symm.trans (quotientEquivFiberQuotientMapOfLERight Γ h x)

@[simp↓]
theorem rightRelEquivFiberOfKer_apply_mk (x : G) (u : U) :
    (rightRelEquivFiberOfKer Γ h hf hk x (Quotient.mk'' (f u)) : Quotient (Γ : Set G) U') =
      mk Γ U' (x * u) := by
  simp [rightRelEquivFiberOfKer]

@[simp↓]
theorem rightRelEquivFiberOfKer_symm_apply_mk (x : G) (u : U)
    (hq : quotientMapOfLERight Γ h (mk Γ U' (x * u)) = mk Γ U x) :
    (rightRelEquivFiberOfKer Γ h hf hk x).symm ⟨mk Γ U' (x * u), hq⟩ =
      Quotient.mk'' (f u) := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (rightRelEquivFiberOfKer_apply_mk Γ h hf hk x u).symm

/-- For the canonical projection, a lift of a quotient element gives the class above `x`. -/
@[simp↓]
theorem rightRelEquivFiberOfKer_apply_coe [(U'.subgroupOf U).Normal] (x : G) (u : U) :
    (rightRelEquivFiberOfKer Γ h (mk'_surjective _) (ker_mk' _) x
      (Quotient.mk'' (u : U ⧸ U'.subgroupOf U)) : Quotient (Γ : Set G) U') =
        mk Γ U' (x * u) :=
  rightRelEquivFiberOfKer_apply_mk Γ h (mk'_surjective _) (ker_mk' _) x u

include hf hk in
/-- The fibre size is the index of the reduced stabilizer. -/
theorem natCard_fiber_quotientMapOfLERight_eq_index_map (x : G) :
    Nat.card {q : Quotient (Γ : Set G) U' // quotientMapOfLERight Γ h q = mk Γ U x} =
      (((mackeySubgroup x⁻¹ Γ U).subgroupOf U).map f).index := by
  rw [← Nat.card_congr (rightRelEquivFiberOfKer Γ h hf hk x),
    Nat.card_congr (quotientRightRelEquivQuotientLeftRel _), Subgroup.index_eq_card]

include h hf hk in
/-- If `m` times each reduced stabilizer order is at most `#D`, then refining the level
multiplies the class number by at least `m`. The bound uses the image order, so it
also applies when the stabilizer has an infinite kernel under reduction. -/
theorem mul_natCard_quotient_le_of_mul_card_map_le [Finite D] {m : ℕ}
    (hm : ∀ x : G, m * Nat.card (((mackeySubgroup x⁻¹ Γ U).subgroupOf U).map f) ≤ Nat.card D) :
    m * Nat.card (Quotient (Γ : Set G) U) ≤ Nat.card (Quotient (Γ : Set G) U') := by
  cases finite_or_infinite (Quotient (Γ : Set G) U) with
  | inr hInf => simp [Nat.card_eq_zero_of_infinite]
  | inl hFin =>
    let := Fintype.ofFinite (Quotient (Γ : Set G) U)
    have : U'.IsFiniteRelIndex U := by
      rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, ← hk]
      infer_instance
    rw [natCard_quotient_eq_finsum Γ h (fun q ↦ q.out) out_eq', finsum_eq_sum_of_fintype]
    calc
      _ = ∑ _q : Quotient (Γ : Set G) U, m := by simp [Nat.card_eq_fintype_card, mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [Nat.card_congr (quotientEquivFiberQuotientMapOfLERight Γ h q.out),
          natCard_fiber_quotientMapOfLERight_eq_index_map Γ h hf hk]
        let S := ((mackeySubgroup q.out⁻¹ Γ U).subgroupOf U).map f
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := S))
        rw [Subgroup.index_mul_card]
        exact hm q.out

end DoubleCoset
