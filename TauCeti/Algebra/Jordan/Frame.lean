/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Supply the torsion-free instance to callers over fields.
public import Mathlib.Algebra.Module.Torsion.Field
public import TauCeti.Algebra.Jordan.Spectral
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Algebra.Regular.NatCast
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# Refinement to a Jordan frame

A Jordan frame (`IsJordanFrame`) is a complete system of primitive idempotents.
Equivalently, each member of the system fixes only itself among nonzero
idempotents under multiplication (`isJordanFrame_iff`).
In a commutative ring, a nonzero idempotent is primitive exactly when it cannot
be written as a sum of two nonzero orthogonal idempotents (`isPrimitive_iff`).
This criterion requires subtraction but no unit, associativity or Jordan identity.

Let a Jordan algebra be finitely generated and torsion-free as a module over an
integral domain of characteristic different from two. Then
`IsCompleteSystem.exists_frame_refinement` expresses each member of a complete
system as the sum over one fibre of a single Jordan frame. In a spectral resolution,
all terms in a fibre can therefore keep the same coefficient.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Proposition IV.1.1.
-/

public section

namespace TauCeti.Jordan

/-- A nonzero idempotent `p` is primitive if every idempotent `q` satisfying
`p * q = q` equals `0` or `p`. -/
structure IsPrimitive {J : Type*} [CommMagma J] [Zero J] (p : J) : Prop where
  /-- A primitive idempotent is nonzero. -/
  ne_zero : p ≠ 0
  /-- A primitive idempotent is idempotent. -/
  isIdempotentElem : IsIdempotentElem p
  /-- An idempotent fixed by multiplication by `p` is either `0` or `p`. -/
  eq_zero_or_eq ⦃q : J⦄ : IsIdempotentElem q → p * q = q → q = 0 ∨ q = p

/-- A nonzero idempotent is primitive if and only if every decomposition into two
orthogonal idempotents has a zero summand. -/
theorem isPrimitive_iff {J : Type*} [NonUnitalNonAssocCommRing J] {p : J} :
    IsPrimitive p ↔ p ≠ 0 ∧ IsIdempotentElem p ∧
      ∀ a b, IsIdempotentElem a → IsIdempotentElem b → a * b = 0 → p = a + b →
        a = 0 ∨ b = 0 := by
  constructor
  · intro hp
    refine ⟨hp.ne_zero, hp.isIdempotentElem, fun a b ha _ hab hsum ↦ ?_⟩
    have hpa : p * a = a := by rw [mul_comm, hsum, mul_add, ha.eq, hab, add_zero]
    exact (hp.eq_zero_or_eq ha hpa).imp_right fun h ↦ add_eq_left.mp (h.trans hsum).symm
  · rintro ⟨hp₀, hp, h⟩
    refine ⟨hp₀, hp, fun q hq hpq ↦ ?_⟩
    have hqp := (mul_comm q p).trans hpq
    have hsub := hq.sub hp hqp hpq
    exact (h q (p - q) hq hsub (hq.mul_sub_eq_zero_of_mul_eq_self hqp)
      (add_sub_cancel q p).symm).imp_right
      fun he ↦ (sub_eq_zero.mp he).symm

/-- A Jordan frame is a complete system whose members are primitive. -/
structure IsJordanFrame {ι J : Type*} [Fintype ι] [NonAssocCommSemiring J] (p : ι → J) : Prop
    extends IsCompleteSystem p where
  /-- Every member of a Jordan frame is primitive. -/
  isPrimitive : ∀ i, IsPrimitive (p i)

/-- A family is a Jordan frame exactly when it is complete and each member is the
only nonzero idempotent fixed by multiplication by that member. -/
theorem isJordanFrame_iff {ι J : Type*} [Fintype ι] [NonAssocCommSemiring J] {p : ι → J} :
    IsJordanFrame p ↔ IsCompleteSystem p ∧
      ∀ i d, IsIdempotentElem d → p i * d = d → d ≠ 0 → d = p i := by
  constructor
  · exact fun hp ↦ ⟨hp.toIsCompleteSystem, fun i _ hd h hd₀ ↦
      ((hp.isPrimitive i).eq_zero_or_eq hd h).resolve_left hd₀⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun i ↦ ⟨hp.nonzero i, hp.isIdempotentElem i,
      fun d hd he ↦ or_iff_not_imp_left.mpr (h i d hd he)⟩⟩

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
  refine ⟨_, q, f, isJordanFrame_iff.mpr ⟨hq, ?_⟩, hf⟩
  intro k d hd hkd hd0
  by_contra hdq
  have h2 : IsSMulRegular J (2 : ℕ) := by
    rw [← isSMulRegular_natCast_iff (R := K), Nat.cast_ofNat]
    exact IsSMulRegular.of_ne_zero (NeZero.ne (2 : K))
  -- The scalar ring supplies additive inverses for splitting.
  let : NonAssocCommRing J :=
    { ‹NonAssocCommSemiring J›, Module.addCommMonoidToAddCommGroup K (M := J) with }
  obtain ⟨r, g, hr, hg⟩ := hq.exists_refinement_succ h2 f k hd hkd hd0 hdq
  have hsucc : sSup S + 1 ∈ S := ⟨r, g, hr, fun i ↦ (hf i).trans (hg i)⟩
  exact (Nat.not_succ_le_self _) (le_csSup hb hsucc)

end IsCompleteSystem

end TauCeti.Jordan
