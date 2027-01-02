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

namespace IsJordanFrame

variable {ι κ J J' : Type*} [Fintype ι] [Fintype κ] [NonAssocSemiring J] [NonAssocSemiring J']
  {p : ι → J} {q : κ → J'}

/-- The image of a Jordan frame under an isomorphism is a Jordan frame. -/
protected theorem map {F : Type*} [EquivLike F J J'] [RingEquivClass F J J'] (hp : IsJordanFrame p)
    (φ : F) : IsJordanFrame fun i ↦ φ (p i) := by
  classical
  have h (i : ι) : φ (p i) ≠ 0 := (map_ne_zero_iff φ (EquivLike.injective φ)).mpr (hp.nonzero i)
  refine ⟨?_, fun i ↦ (hp.isPrimitive i).map (RingEquiv.ofClass φ)⟩
  -- No image vanishes, so `IsCompleteSystem.map` discards nothing.
  rw [← IsCompleteSystem.comp_equiv_iff (Equiv.subtypeUnivEquiv h)]
  simpa only [Function.comp_def, Equiv.subtypeUnivEquiv_apply] using
    hp.toIsCompleteSystem.map φ (map_one φ)

/-- The product of two Jordan frames: the pairs `(p i, 0)` and `(0, q j)` form a Jordan frame of
the product algebra. -/
protected theorem prod (hp : IsJordanFrame p) (hq : IsJordanFrame q) :
    IsJordanFrame (Sum.elim (fun i ↦ (p i, (0 : J'))) fun j ↦ ((0 : J), q j)) where
  toIsCompleteSystem := hp.toIsCompleteSystem.prod hq.toIsCompleteSystem
  isPrimitive := Sum.forall.mpr
    ⟨fun i ↦ (hp.isPrimitive i).prodMk_zero, fun j ↦ (hq.isPrimitive j).zero_prodMk⟩

end IsJordanFrame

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

end TauCeti.Jordan
