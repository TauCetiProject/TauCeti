/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Supply the torsion-free instance to callers over fields.
public import Mathlib.Algebra.Module.Torsion.Field
public import TauCeti.Algebra.Jordan.Spectral.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Algebra.Regular.NatCast
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.GroupTheory.Perm.Fin

/-!
# Refinement to a Jordan frame

A Jordan frame (`IsJordanFrame`) is a complete system of primitive idempotents.
Each member admits no decomposition into two nonzero orthogonal idempotents
(`TauCeti.IsPrimitiveIdempotent`). Over a commutative ring, even without
associativity, this is equivalent to each member fixing only itself among
nonzero idempotents under multiplication (`isJordanFrame_iff`). The unit alone is a
Jordan frame exactly when it is primitive
(`isPrimitiveIdempotent_one_iff_exists_isJordanFrame_fin_one`).

Let a Jordan algebra be finitely generated and torsion-free as a module over an
integral domain of characteristic different from two. Then
`IsCompleteSystem.exists_frame_refinement` expresses each member of a complete
system as the sum over one fibre of a single Jordan frame. In a spectral resolution,
all terms in a fibre can therefore keep the same coefficient.

When such an algebra has a unit, it has a Jordan frame (`exists_isJordanFrame`), and every
idempotent is the sum of the first members of one
(`exists_isJordanFrame_sum_of_isIdempotentElem`).

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Proposition IV.1.1.
-/

public section

namespace TauCeti.Jordan

/-- A Jordan frame is a complete system whose members are primitive. -/
structure IsJordanFrame {ι J : Type*} [Fintype ι] [NonAssocSemiring J] (p : ι → J) : Prop
    extends IsCompleteSystem p where
  /-- Every member of a Jordan frame is primitive. -/
  isPrimitive : ∀ i, IsPrimitiveIdempotent (p i)

/-- In a nonassociative commutative ring, a complete system is a Jordan frame exactly
when each member fixes only itself among nonzero idempotents under multiplication. -/
theorem isJordanFrame_iff {ι J : Type*} [Fintype ι] [NonAssocCommRing J] {p : ι → J} :
    IsJordanFrame p ↔ IsCompleteSystem p ∧
      ∀ i d, IsIdempotentElem d → p i * d = d → d ≠ 0 → d = p i := by
  constructor
  · exact fun hp ↦ ⟨hp.toIsCompleteSystem, fun i _ hd h hd₀ ↦
      ((hp.isPrimitive i).eq_zero_or_eq hd h ((mul_comm _ _).trans h)).resolve_left hd₀⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun i ↦ isPrimitiveIdempotent_of_eq_zero_or_eq (hp.isIdempotentElem i)
      (hp.nonzero i) fun d hd he _ ↦ or_iff_not_imp_left.mpr (h i d hd he)⟩

/-- In a unital, possibly nonassociative semiring with a `Fin 1` Jordan frame, the identity element
`1` is primitive. -/
theorem isPrimitiveIdempotent_one_of_isJordanFrame_fin_one {J : Type*} [NonAssocSemiring J]
    {c : Fin 1 → J} (hc : IsJordanFrame c) : IsPrimitiveIdempotent (1 : J) :=
  (Fin.sum_univ_one c).symm.trans hc.sum_eq_one ▸ hc.isPrimitive 0

/-- In a unital, possibly nonassociative semiring, `1` is primitive exactly when there is a
Jordan frame with one member. -/
theorem isPrimitiveIdempotent_one_iff_exists_isJordanFrame_fin_one {J : Type*}
    [NonAssocSemiring J] : IsPrimitiveIdempotent (1 : J) ↔ ∃ c : Fin 1 → J, IsJordanFrame c :=
  ⟨fun h ↦ ⟨fun _ ↦ 1, ⟨fun _ ↦ h.ne_zero, Subsingleton.pairwise, by simp⟩, fun _ ↦ h⟩,
    fun ⟨_, hc⟩ ↦ isPrimitiveIdempotent_one_of_isJordanFrame_fin_one hc⟩

namespace IsCompleteSystem

variable {ι J : Type*} [DecidableEq ι]

-- Split the member at k into d and q k - d, keeping both in the same fibre.
private theorem exists_refinement_succ [NonAssocCommRing J] [IsCommJordan J]
    {m : ℕ} {q : Fin m → J} (hq : IsCompleteSystem q)
    (h2 : IsSMulRegular J (2 : ℕ)) (f : Fin m → ι) (k : Fin m) {d : J}
    (hd : IsIdempotentElem d) (hkd : q k * d = d) (hd0 : d ≠ 0) (hdq : d ≠ q k) :
    ∃ (r : Fin (m + 1) → J) (g : Fin (m + 1) → ι), IsCompleteSystem r ∧
      ∀ i, (∑ j with f j = i, q j) = ∑ j with g j = i, r j := by
  let u := Function.update q k (q k - d)
  let r : Fin (m + 1) → J := Fin.cons d u
  let g : Fin (m + 1) → ι := Fin.cons (f k) f
  have hsum (s : Finset (Fin m)) (hk : k ∈ s) : d + ∑ j ∈ s, u j = ∑ j ∈ s, q j := by
    apply eq_sub_iff_add_eq'.mp
    simpa only [u, sub_eq_add_neg] using Finset.sum_update_add_of_mem hk q (-d)
  refine ⟨r, g, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [r, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    refine ⟨hd0, (Function.forall_update_iff q (fun _ x ↦ x ≠ 0)).mpr ?_⟩
    exact ⟨sub_ne_zero.mpr hdq.symm, fun j _ ↦ hq.nonzero j⟩
  · have horth (j : Fin m) (hj : k ≠ j) : d * q j = 0 :=
      mul_eq_zero_of_mul_eq_self_of_mul_eq_zero h2 (hq.isIdempotentElem k).eq hkd
        (hq.orthogonal hj)
    have hdu : ∀ j, d * u j = 0 :=
      (Function.forall_update_iff q (fun _ x ↦ d * x = 0)).mpr
        ⟨hd.mul_sub_eq_zero_of_mul_eq_self ((mul_comm d (q k)).trans hkd),
          fun j hj ↦ horth j hj.symm⟩
    have hku (j : Fin m) (hj : k ≠ j) : u k * u j = 0 := by
      simp [u, hj.symm, sub_mul, hq.orthogonal hj, horth j hj]
    simp only [pairwise_fin_succ_iff, r, Fin.cons_zero, Fin.cons_succ]
    refine ⟨fun i ↦ (mul_comm _ d).trans (hdu i), hdu, fun i j hij ↦ ?_⟩
    by_cases hi : i = k
    · subst i
      exact hku j hij
    by_cases hj : j = k
    · subst j
      exact (mul_comm _ _).trans (hku i hij.symm)
    simp [u, hi, hj, hq.orthogonal hij]
  · exact (Fin.sum_cons d u).trans ((hsum _ (Finset.mem_univ k)).trans hq.sum_eq_one)
  · intro i
    simp only [Fin.sum_filter_univ_succ, g, r, Fin.cons_zero, Fin.cons_succ]
    split_ifs with hi
    · exact (hsum _ (by simp [hi])).symm
    · rw [zero_add]
      exact (Finset.sum_update_of_notMem (by simp [hi]) q (q k - d)).symm

variable [NonAssocCommSemiring J] [IsCommJordan J]

/-- Every complete system in a Jordan algebra that is finitely generated and torsion-free
as a module over an integral domain of characteristic different from two refines to a
Jordan frame. The map `f` records the original member to which each frame element contributes. -/
theorem exists_frame_refinement [Fintype ι] {p : ι → J} (hp : IsCompleteSystem p)
    (K : Type*) [CommRing K] [IsDomain K] [NeZero (2 : K)] [Module K J] [SMulCommClass K J J]
    [Module.IsTorsionFree K J] [Module.Finite K J] :
    ∃ (m : ℕ) (q : Fin m → J) (f : Fin m → ι), IsJordanFrame q ∧
      ∀ i, p i = ∑ j with f j = i, q j := by
  let S := {m : ℕ | ∃ (q : Fin m → J) (f : Fin m → ι), IsCompleteSystem q ∧
    ∀ i, p i = ∑ j with f j = i, q j}
  have hS : S.Nonempty := by
    let e := (Fintype.equivFin ι).symm
    refine ⟨_, p ∘ e, e, (comp_equiv_iff e).mpr hp, fun i ↦ ?_⟩
    rw [e.sum_fiber_eq, Function.comp_apply, e.apply_symm_apply]
  have hb : BddAbove S := by
    refine ⟨Module.finrank K J, ?_⟩
    rintro m ⟨_, _, hq, _⟩
    simpa only [Fintype.card_fin] using (hq.linearIndependent (R := K)).fintype_card_le_finrank
  -- A proper split would give a longer refinement with the same fibre sums.
  obtain ⟨q, f, hq, hf⟩ := Nat.sSup_mem hS hb
  -- The scalar ring supplies additive inverses for splitting.
  let : NonAssocCommRing J :=
    { ‹NonAssocCommSemiring J›, Module.addCommMonoidToAddCommGroup K (M := J) with }
  refine ⟨_, q, f, isJordanFrame_iff.mpr ⟨hq, ?_⟩, hf⟩
  intro k d hd hkd hd0
  by_contra hdq
  have h2 : IsSMulRegular J (2 : ℕ) := by
    rw [← isSMulRegular_natCast_iff (R := K), Nat.cast_ofNat]
    exact IsSMulRegular.of_ne_zero (NeZero.ne (2 : K))
  obtain ⟨r, g, hr, hg⟩ := hq.exists_refinement_succ h2 f k hd hkd hd0 hdq
  have hsucc : sSup S + 1 ∈ S := ⟨r, g, hr, fun i ↦ (hf i).trans (hg i)⟩
  exact (Nat.not_succ_le_self _) (le_csSup hb hsucc)

end IsCompleteSystem

/-- Reindexing along an equivalence preserves and reflects Jordan frames. -/
@[simp]
theorem _root_.Equiv.isJordanFrame_comp_iff {ι κ J : Type*} [Fintype ι] [Fintype κ]
    [NonAssocSemiring J] {p : ι → J} (e : κ ≃ ι) :
    IsJordanFrame (p ∘ e) ↔ IsJordanFrame p :=
  have h := e.forall_congr_right (q := fun i ↦ IsPrimitiveIdempotent (p i))
  ⟨fun hp ↦ ⟨(IsCompleteSystem.comp_equiv_iff e).mp hp.toIsCompleteSystem, h.mp hp.isPrimitive⟩,
    fun hp ↦ ⟨(IsCompleteSystem.comp_equiv_iff e).mpr hp.toIsCompleteSystem, h.mpr hp.isPrimitive⟩⟩

section Existence

variable (K : Type*) [CommRing K] [IsDomain K] [NeZero (2 : K)] {J : Type*}
  [NonAssocCommSemiring J] [IsCommJordan J] [Module K J] [SMulCommClass K J J]
  [Module.IsTorsionFree K J] [Module.Finite K J]

include K in
/-- Let `J` be a commutative Jordan algebra, finitely generated and torsion-free as a module over
an integral domain with `2 ≠ 0`. Every such algebra with a unit admits a Jordan frame, empty in
the zero algebra. -/
theorem exists_isJordanFrame : ∃ (n : ℕ) (p : Fin n → J), IsJordanFrame p := by
  by_cases h1 : (1 : J) = 0
  · exact ⟨0, Fin.elim0, ⟨⟨fun i ↦ i.elim0, Subsingleton.pairwise, by simp [h1]⟩, fun i ↦ i.elim0⟩⟩
  · have hp : IsCompleteSystem (fun _ : Fin 1 ↦ (1 : J)) :=
      ⟨fun _ ↦ h1, Subsingleton.pairwise, by simp⟩
    obtain ⟨n, p, -, hp', -⟩ := hp.exists_frame_refinement K
    exact ⟨n, p, hp'⟩

include K in
/-- Let `J` be a commutative Jordan algebra, finitely generated and torsion-free as a module over
an integral domain with `2 ≠ 0`. In the unital case every idempotent is an initial sum of a
Jordan frame. -/
theorem exists_isJordanFrame_sum_of_isIdempotentElem {c : J} (hc : IsIdempotentElem c) :
    ∃ (n₁ n₀ : ℕ) (p : Fin (n₁ + n₀) → J),
      IsJordanFrame p ∧ ∑ i : Fin n₁, p (Fin.castAdd n₀ i) = c := by
  by_cases hc0 : c = 0
  · obtain ⟨n₀, q, hq⟩ := exists_isJordanFrame K (J := J)
    exact ⟨0, n₀, q ∘ finCongr (Nat.zero_add n₀), (Equiv.isJordanFrame_comp_iff _).mpr hq,
      by simp [hc0]⟩
  by_cases hc1 : c = 1
  · obtain ⟨n₁, q, hq⟩ := exists_isJordanFrame K (J := J)
    exact ⟨n₁, 0, q, hq, by simp only [Fin.castAdd_zero, Fin.cast_eq_self, hq.sum_eq_one, hc1]⟩
  -- The scalar ring supplies additive inverses for the complementary idempotent.
  let : NonAssocCommRing J :=
    { ‹NonAssocCommSemiring J›, Module.addCommMonoidToAddCommGroup K (M := J) with }
  have hp : IsCompleteSystem (fun b : Bool ↦ cond b c (1 - c)) := by
    refine ⟨Bool.forall_bool.mpr ⟨sub_ne_zero.mpr (Ne.symm hc1), hc0⟩, fun a b hab ↦ ?_, by simp⟩
    cases a <;> cases b
    · exact absurd rfl hab
    · exact hc.one_sub_mul_self
    · exact hc.mul_one_sub_self
    · exact absurd rfl hab
  obtain ⟨m, q, f, hq, hf⟩ := hp.exists_frame_refinement K
  let S := Finset.univ.filter fun j ↦ f j = true
  obtain ⟨σ, hσ⟩ := Fin.exists_equiv_comp_castAdd_eq (S.orderEmbOfFin rfl).toEmbedding
  refine ⟨_, _, q ∘ σ, σ.isJordanFrame_comp_iff.mpr hq, ?_⟩
  calc ∑ i, (q ∘ σ) (Fin.castAdd _ i) = ∑ i, q ((S.orderEmbOfFin rfl).toEmbedding i) :=
        Finset.sum_congr rfl fun i _ ↦ congrArg q (congrFun hσ i)
    _ = ∑ j ∈ S, q j := by rw [← Finset.sum_map, Finset.map_orderEmbOfFin_univ]
    _ = c := (hf true).symm

end Existence

end TauCeti.Jordan
