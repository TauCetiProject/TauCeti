/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic
import Mathlib.Data.Int.Interval
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.Inversions.DominantChamber
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# The fundamental alcove without irreducibility

Let `P` be a finite, reduced, crystallographic root pairing over a linearly ordered field, with a
base `b`. Call the set of points `x` of the coweight space with `0 < α(x) < 1` for every positive
root `α` the open alcove. This file proves, without assuming that `P` is irreducible or that its
roots span:

* a point at which every root is bounded below by an integer is carried by the affine Weyl group to
  a point with `0 ≤ α ≤ 1` for every positive root `α`
  (`RootPairing.Base.exists_mem_affineWeylGroup_forall_isPos_root'_mem_Icc`), and to a point of the
  open alcove if it lies on no affine root hyperplane
  (`RootPairing.Base.exists_mem_affineWeylGroup_forall_isPos_root'_mem_Ioo`);
* only the identity carries a point of the open alcove into the open alcove
  (`RootPairing.Base.eq_one_of_mem_affineWeylGroup_of_forall_isPos`);
* the open alcove has a point (`RootPairing.Base.exists_forall_isPos_root'_mem_Ioo`).

So the open alcove is a fundamental domain for the affine Weyl group on the points which lie on no
affine root hyperplane and at which every root is bounded below by an integer. Over an archimedean
field the bound holds at every point. Over a non-archimedean field it cannot be dropped: the affine
Weyl group changes the value of a root to that of another root plus an integer, so a point at which
every root is infinitely large in absolute value is not carried into the closed alcove.

For an irreducible root pairing these points are the fundamental alcove
`RootPairing.fundamentalAlcove`, and the statements are those of
`TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove`. The definition of `fundamentalAlcove`
bounds a single highest root, so it does not describe this set in general.

For the first statement, fix a point `p` with `0 < α(p) < 1` for every positive root `α`, and
consider `∑_β (β(y) - β(p))²`, the sum over all roots `β`, for `y` in the orbit. This is the
canonical form evaluated at `y - p`. The reflection in a hyperplane separating `y` from `p` makes it
smaller, and only finitely many of its values lie below a given one, so it has a minimum on the
orbit, at a point which no hyperplane separates from `p`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Chapter VI, §2.
-/

public section

open Set TauCeti

namespace RootPairing.Base

section Free

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- A root is less than `1` in absolute value where the positive roots lie between `0` and `1`. -/
private theorem abs_root'_lt_one {b : P.Base} {y : N}
    (hy : ∀ j, b.IsPos j → P.root' j y ∈ Ioo 0 1) (j : ι) : |P.root' j y| < 1 := by
  let := P.indexNeg
  by_cases hj : b.IsPos j
  · exact abs_lt.mpr ⟨by linarith [(hy j hj).1], (hy j hj).2⟩
  · have := hy (-j) ((Base.IsPos.neg_iff_not b j).mpr hj)
    simp only [root', root_neg_index, map_neg, LinearMap.neg_apply, mem_Ioo] at this
    exact abs_lt.mpr ⟨by linarith [this.2], by linarith [this.1]⟩

/-- **The affine Weyl group acts freely on the translates of the fundamental alcove**, without
irreducibility: an element carrying a point at which every positive root lies strictly between `0`
and `1` to such a point is the identity. -/
theorem eq_one_of_mem_affineWeylGroup_of_forall_isPos [Finite ι] [P.IsCrystallographic]
    [P.IsReduced] (b : P.Base) {f : N ≃ᵃ[R] N} (hf : f ∈ P.affineWeylGroup) {x : N}
    (hx : ∀ j, b.IsPos j → P.root' j x ∈ Ioo 0 1)
    (hfx : ∀ j, b.IsPos j → P.root' j (f x) ∈ Ioo 0 1) : f = 1 := by
  obtain ⟨hl, h0⟩ := P.mem_affineWeylGroup_iff.mp hf
  -- The translation part `f 0` is a minuscule element of the coroot lattice.
  have hf0 : f 0 = 0 := by
    refine P.eq_zero_of_mem_corootSpan_of_forall_abs_root'_lt_two h0 fun j ↦ ?_
    obtain ⟨j', hj'⟩ := P.exists_root'_apply_eq_of_mem_closure_range_coreflection hl j
    have h1 : P.root' j (f 0) = P.root' j (f x) - P.root' j' x := by
      rw [AffineEquiv.apply_eq_linear_add f x, map_add, hj', add_sub_cancel_left]
    rw [h1]
    linarith [abs_sub (P.root' j (f x)) (P.root' j' x), abs_root'_lt_one hfx j,
      abs_root'_lt_one hx j']
  -- The linear part is an element of the Weyl group of `P.flip` keeping `x` dominant.
  obtain ⟨w, hw⟩ : f.linear ∈
      MonoidHom.range ((Equiv.weightHom P.flip).domRestrict P.flip.weylGroup) := by
    rw [range_weylGroup_weightHom]
    -- `P.flip.reflection` is `P.coreflection` by definition.
    exact hl
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  have : P.flip.IsReduced := P.instFlipIsReduced
  -- `P.flip.flip` is `P` by definition.
  have : P.flip.flip.IsReduced := ‹P.IsReduced›
  have hdom {y : N} (hy : ∀ j, b.IsPos j → P.root' j y ∈ Ioo 0 1) :
      y ∈ openDominantChamber P.flip b.flip :=
    (mem_openDominantChamber _ _ _).mpr fun i hi ↦ (hy i (b.isPos_of_mem_support hi)).1
  have hwx : w • x = f x := by
    rw [AffineEquiv.apply_eq_linear_add f x, hf0, add_zero, ← hw]
    -- The Weyl group of `P.flip` acts on `N` through `Equiv.weightHom` by definition.
    rfl
  have hw1 : w = 1 := eq_one_of_smul_mem_dominantChamber P.flip b.flip w (hdom hx)
    (hwx ▸ openDominantChamber_subset_dominantChamber _ _ (hdom hfx))
  have hlin : f.linear = 1 := by rw [← hw, hw1, map_one]
  ext y
  simp [AffineEquiv.apply_eq_linear_add f y, hf0, hlin]

end Free

variable {ι K M N : Type*} [Finite ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N}
  [P.IsCrystallographic]

section Form

omit [P.IsCrystallographic] [Finite ι]
variable [Fintype ι]

/-- The canonical form decreases under a reflection which moves `y` to the side of `p`. -/
private theorem corootForm_affineCoreflection_sub_lt {i : ι} {c : K} {y p : N}
    (h : (P.root' i y - c) * (P.root' i p - c) < 0) :
    P.CorootForm (P.affineCoreflection i c y - p) (P.affineCoreflection i c y - p) <
      P.CorootForm (y - p) (y - p) := by
  set a := P.root' i y - c with ha
  set B := P.CorootForm (P.coroot i) (P.coroot i) with hB
  have hpos : 0 < B := by
    rw [hB, corootForm_apply_apply]
    refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
    rw [root'_coroot_eq_pairing, pairing_same]
    norm_num
  have h1 := P.two_mul_corootForm_coroot_apply i (y - p)
  have h2 : P.CorootForm (y - p) (P.coroot i) = P.CorootForm (P.coroot i) (y - p) := by
    simp only [corootForm_apply_apply, mul_comm]
  have h3 : P.root' i (y - p) = a - (P.root' i p - c) := by rw [map_sub, ha]; ring
  have key : P.CorootForm (P.affineCoreflection i c y - p) (P.affineCoreflection i c y - p) =
      P.CorootForm (y - p) (y - p) + B * (a * (P.root' i p - c)) := by
    rw [affineCoreflection_apply_eq_sub, ← ha, sub_right_comm]
    generalize y - p = u at h1 h2 h3 ⊢
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h2, ← hB]
    linear_combination -a * h1 - a * B * h3
  rw [key]
  linarith [mul_neg_of_pos_of_neg hpos h]

end Form

/-- There is a point at which every positive root lies strictly between `0` and `1`. -/
theorem exists_forall_isPos_root'_mem_Ioo [P.IsReduced] (b : P.Base) :
    ∃ p : N, ∀ j, b.IsPos j → P.root' j p ∈ Ioo 0 1 := by
  have := Fintype.ofFinite ι
  have : P.flip.IsReduced := P.instFlipIsReduced
  have : P.flip.flip.IsReduced := ‹P.IsReduced›
  obtain ⟨q, hq⟩ := openDominantChamber_nonempty P.flip b.flip
  have hq' : ∀ i ∈ b.support, 0 < P.root' i q := (mem_openDominantChamber _ _ _).mp hq
  have hS : 0 < 1 + ∑ j, |P.root' j q| :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨(1 + ∑ j, |P.root' j q|)⁻¹ • q, fun j hj ↦ ?_⟩
  rw [map_smul, smul_eq_mul]
  refine ⟨mul_pos (inv_pos.mpr hS) (root'_pos_of_isPos hq' hj), ?_⟩
  rw [inv_mul_lt_iff₀ hS, mul_one]
  have := Finset.single_le_sum (f := fun j ↦ |P.root' j q|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)
  linarith [le_abs_self (P.root' j q)]

omit [P.IsCrystallographic] in
/-- If every root is bounded below by an integer at `x`, then one natural number bounds the absolute
values of all roots at `x`. -/
private theorem exists_forall_abs_root'_le {x : N} (hx : ∀ j, ∃ n : ℤ, (n : K) < P.root' j x) :
    ∃ D : ℕ, ∀ j, |P.root' j x| ≤ D := by
  have := Fintype.ofFinite ι
  let := P.indexNeg
  choose n hn using hx
  have hle (j : ι) : -(n j : K) ≤ (∑ i, (n i).natAbs : ℕ) := by
    have h1 := Finset.single_le_sum (f := fun i ↦ (n i).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
    have h2 : -n j ≤ ((∑ i, (n i).natAbs : ℕ) : ℤ) := by omega
    have h3 := Int.cast_le (R := K).mpr h2
    rwa [Int.cast_neg, Int.cast_natCast] at h3
  refine ⟨∑ i, (n i).natAbs, fun j ↦ abs_le.mpr ⟨by linarith [hn j, hle j], ?_⟩⟩
  have h := hn (-j)
  simp only [root', root_neg_index, map_neg, LinearMap.neg_apply] at h
  linarith [hle (-j)]

omit [Finite ι] [P.IsCrystallographic] in
/-- If `y` is at least as near to `p` as `x` for the canonical form, then every root takes nearly
the same value at `y` as at `p`: the difference is at most `|Φ| (D + 1)`, where `D` bounds the roots
at `x` and `1` bounds them at `p`. -/
private theorem abs_root'_sub_le_of_corootForm_sub_le [Fintype ι] {p x y : N} {D : ℕ}
    (hp : ∀ j, |P.root' j p| ≤ 1) (hD : ∀ j, |P.root' j x| ≤ D)
    (h : P.CorootForm (y - p) (y - p) ≤ P.CorootForm (x - p) (x - p)) (j : ι) :
    |P.root' j y - P.root' j p| ≤ (Fintype.card ι * (D + 1) : ℕ) := by
  rw [corootForm_apply_apply, corootForm_apply_apply] at h
  simp only [map_sub] at h
  -- Each of the `|Φ|` squares in the form at `x - p` is at most `(D + 1)²`.
  have hx : ∑ i, (P.root' i x - P.root' i p) * (P.root' i x - P.root' i p) ≤
      Fintype.card ι * ((D : K) + 1) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (((D : K) + 1) ^ 2) fun i _ ↦ ?_).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ])
    rw [← pow_two]
    refine sq_le_sq' ?_ ?_ <;> linarith [abs_le.mp (hD i), abs_le.mp (hp i)]
  have hcard : (1 : K) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  refine abs_le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  -- One square is at most the form at `y - p`, hence at most the form at `x - p`.
  calc (P.root' j y - P.root' j p) ^ 2
      ≤ ∑ i, (P.root' i y - P.root' i p) * (P.root' i y - P.root' i p) := by
        rw [pow_two]
        exact Finset.single_le_sum
          (f := fun i ↦ (P.root' i y - P.root' i p) * (P.root' i y - P.root' i p))
          (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
    _ ≤ Fintype.card ι * ((D : K) + 1) ^ 2 := h.trans hx
    _ ≤ Fintype.card ι * (Fintype.card ι * ((D : K) + 1) ^ 2) :=
        le_mul_of_one_le_left (by positivity) hcard
    _ = ((Fintype.card ι * (D + 1) : ℕ) : K) ^ 2 := by push_cast; ring

omit [Finite ι] in
/-- Among the points of an orbit of the affine Weyl group on which every root is bounded below by an
integer, one is nearest to `p` for the canonical form. -/
private theorem exists_forall_corootForm_sub_le [Fintype ι] {p : N} (hp : ∀ j, |P.root' j p| ≤ 1)
    {x : N} (hx : ∀ j, ∃ n : ℤ, (n : K) < P.root' j x) :
    ∃ f ∈ P.affineWeylGroup, ∀ g ∈ P.affineWeylGroup,
      P.CorootForm (f x - p) (f x - p) ≤ P.CorootForm (g x - p) (g x - p) := by
  obtain ⟨D, hD⟩ := exists_forall_abs_root'_le hx
  set E : (ι → K) → K := fun v ↦ ∑ j, (v j - P.root' j p) * (v j - P.root' j p) with hE
  have hform (y : N) : P.CorootForm (y - p) (y - p) = E fun j ↦ P.root' j y := by
    rw [corootForm_apply_apply]
    simp only [hE, map_sub]
  -- The root values of the points of the orbit which are at least as near to `p` as `x`.
  set S : Set (ι → K) := {v | ∃ f ∈ P.affineWeylGroup, v = (fun j ↦ P.root' j (f x)) ∧
    E v ≤ E fun j ↦ P.root' j x}
  -- A root at such a point `f x` is another root at `x` plus an integer `m`, and both roots are
  -- bounded, so only finitely many `m` occur.
  have hfin : S.Finite := by
    set R : ℕ := Fintype.card ι * (D + 1)
    refine (Set.Finite.pi' fun _ : ι ↦ Set.finite_iUnion fun j' ↦
      (Set.finite_Icc (-(R + 1 + D : ℤ)) (R + 1 + D)).image
        fun m : ℤ ↦ P.root' j' x + m).subset ?_
    rintro _ ⟨f, hf, rfl, hle⟩ j
    rw [← hform, ← hform] at hle
    obtain ⟨j', m, hm⟩ := P.exists_root'_apply_eq_add_intCast_of_mem_affineWeylGroup hf j
    refine Set.mem_iUnion.mpr ⟨j', m, ?_, (hm x).symm⟩
    have h2 : |P.root' j (f x) - P.root' j p| ≤ (R : K) :=
      abs_root'_sub_le_of_corootForm_sub_le hp hD hle j
    have h3 := abs_le.mp (hD j')
    have h4 := abs_le.mp (hp j)
    rw [hm x, abs_le] at h2
    have h5 : ((-(R + 1 + D) : ℤ) : K) ≤ m := by push_cast; linarith [h2.1]
    have h6 : (m : K) ≤ ((R + 1 + D : ℤ) : K) := by push_cast; linarith [h2.2]
    exact ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
  obtain ⟨_, ⟨f, hf, rfl, hfle⟩, hmin⟩ := Set.exists_min_image S E hfin
    ⟨_, 1, one_mem _, rfl, le_rfl⟩
  refine ⟨f, hf, fun g hg ↦ ?_⟩
  rw [hform, hform]
  rcases le_total (E fun j ↦ P.root' j (g x)) (E fun j ↦ P.root' j x) with h | h
  · exact hmin _ ⟨g, hg, rfl, h⟩
  · exact hfle.trans h

/-- **A point at which every root is bounded below by an integer is carried into the closed alcove
`0 ≤ α ≤ 1`**, without irreducibility: some element of the affine Weyl group carries it to a point
at which every positive root takes a value in `[0, 1]`. Over an archimedean field the hypothesis
holds at every point. -/
theorem exists_mem_affineWeylGroup_forall_isPos_root'_mem_Icc [P.IsReduced] (b : P.Base) {x : N}
    (hx : ∀ j, ∃ n : ℤ, (n : K) < P.root' j x) :
    ∃ f ∈ P.affineWeylGroup, ∀ j, b.IsPos j → P.root' j (f x) ∈ Icc 0 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨p, hp⟩ := b.exists_forall_isPos_root'_mem_Ioo
  obtain ⟨f, hf, hmin⟩ := exists_forall_corootForm_sub_le (fun j ↦ (abs_root'_lt_one hp j).le) hx
  refine ⟨f, hf, fun j hj ↦ ?_⟩
  have hc (c : ℤ) : 0 ≤ (P.root' j (f x) - c) * (P.root' j p - c) := by
    by_contra! h
    exact (corootForm_affineCoreflection_sub_lt h).not_ge
      (hmin _ (mul_mem (P.affineCoreflection_mem_affineWeylGroup j c) hf))
  obtain ⟨h0, h1⟩ := hp j hj
  constructor
  · have := hc 0
    rw [Int.cast_zero, sub_zero, sub_zero] at this
    exact nonneg_of_mul_nonneg_left this h0
  · have := hc 1
    rw [Int.cast_one] at this
    nlinarith

/-- **A point lying on no affine root hyperplane, at which every root is bounded below by an
integer, is carried into the open alcove `0 < α < 1`**, without irreducibility. Over an archimedean
field the bound holds at every point. -/
theorem exists_mem_affineWeylGroup_forall_isPos_root'_mem_Ioo [P.IsReduced] (b : P.Base) {x : N}
    (hx : ∀ j, ∃ n : ℤ, (n : K) < P.root' j x) (hreg : ∀ j (k : ℤ), P.root' j x ≠ k) :
    ∃ f ∈ P.affineWeylGroup, ∀ j, b.IsPos j → P.root' j (f x) ∈ Ioo 0 1 := by
  obtain ⟨f, hf, h⟩ := b.exists_mem_affineWeylGroup_forall_isPos_root'_mem_Icc hx
  have hne := P.root'_apply_ne_intCast_of_mem_affineWeylGroup hf hreg
  exact ⟨f, hf, fun j hj ↦ ⟨(h j hj).1.lt_of_ne' (by simpa using hne j 0),
    (h j hj).2.lt_of_ne (by simpa using hne j 1)⟩⟩

end RootPairing.Base
