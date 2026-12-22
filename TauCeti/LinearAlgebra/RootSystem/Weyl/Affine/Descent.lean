/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Alcove
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic
import Mathlib.Data.Int.Interval

/-!
# Descent along affine reflections

Reflecting a point `y` in an affine root hyperplane that separates it from a point `x` lowers the
number of affine roots separating `x` from `y`. For the walls of the alcove of `x` the number drops
by exactly one; here the hyperplane is arbitrary.

This gives a descent for functions on the points: if a function `φ` changes sign under one
reflection of this kind at every point outside a set `C`, then every value of `φ` is, up to the sign
`(-1) ^ n`, its value at a point of `C` which is reached by `n` reflections. Which reflection is
used may depend on the point.

## Main results

* `RootPairing.finite_separatingAffineRoots`
* `RootPairing.ncard_separatingAffineRoots_affineCoreflection_lt`
* `RootPairing.exists_list_prod_affineCoreflection_apply_mem`
-/

public section

open Set

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- Finitely many affine roots separate `x` from `y`, for a finite root pairing over a linearly
ordered commutative ring, when every root is bounded above by an integer at `x` and below by an
integer at `y`. -/
theorem finite_separatingAffineRoots [Finite ι] {x y : N} (hx : ∀ j, ∃ n : ℤ, P.root' j x < n)
    (hy : ∀ j, ∃ n : ℤ, (n : R) < P.root' j y) : (P.separatingAffineRoots x y).Finite := by
  choose m hm using hx
  choose n hn using hy
  refine (Set.finite_iUnion fun j ↦
    (Set.finite_singleton j).prod (Set.finite_Icc (n j) (m j))).subset ?_
  rintro ⟨j, k⟩ h
  obtain ⟨hk, hk'⟩ := P.mem_separatingAffineRoots.mp h
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_prod.mpr ⟨rfl, (Int.cast_lt.mp ((hn j).trans hk')).le,
    (Int.cast_lt.mp (hk.trans (hm j))).le⟩⟩

variable [P.IsCrystallographic]

/-- The affine root `p ∘ s`, for the reflection `s` in the hyperplane `αⱼ = k`. -/
private noncomputable def compReflection (P : RootPairing ι R M N) [P.IsCrystallographic]
    (j : ι) (k : ℤ) (p : ι × ℤ) : ι × ℤ :=
  (P.reflectionPerm j p.1, p.2 - P.pairingIn ℤ p.1 j * k)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma root'_compReflection_sub [CharZero R] (j : ι) (k : ℤ) (p : ι × ℤ) (z : N) :
    P.root' (compReflection P j k p).1 z - (compReflection P j k p).2 =
      P.root' p.1 (P.affineCoreflection j k z) - p.2 := by
  simp only [compReflection, root'_affineCoreflection_intCast]
  push_cast
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma compReflection_injective [CharZero R] (j : ι) (k : ℤ) :
    Function.Injective (compReflection P j k) := fun p q hpq ↦ by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hpq
  have h1' : p.1 = q.1 := (P.reflectionPerm j).injective h1
  exact Prod.ext h1' (by simpa [compReflection, h1'] using h2)

/-- Let `s` be the reflection in a hyperplane separating `x` from `y`. An affine root `p` that
separates `x` from `s y` and not from `y` gives the affine root `p ∘ s`, which separates `x` from
`y`. -/
private lemma compReflection_mem {x y : N} {j : ι} {k : ℤ}
    (h : (j, k) ∈ P.separatingAffineRoots x y) {p : ι × ℤ}
    (hp : p ∈ P.separatingAffineRoots x (P.affineCoreflection j k y))
    (hpy : p ∉ P.separatingAffineRoots x y) :
    compReflection P j k p ∈ P.separatingAffineRoots x y := by
  rw [mem_separatingAffineRoots] at h hp hpy ⊢
  obtain ⟨hpx, hpt⟩ := hp
  have hpy' : (p.2 : R) ≤ P.root' p.1 y := not_lt.mp fun h ↦ hpy ⟨hpx, h⟩
  have hform (z : N) : P.root' p.1 (P.affineCoreflection j k z) =
      P.root' p.1 z - (P.root' j z - k) * P.pairing p.1 j := by
    rw [affineCoreflection_apply_eq_sub, map_sub, map_smul, root'_coroot_eq_pairing, smul_eq_mul]
  have hc : P.pairing p.1 j < 0 := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr h.2).le (not_lt.mp hc)
    rw [hform] at hpt
    linarith
  have hxt : (p.2 : R) < P.root' p.1 (P.affineCoreflection j k x) := by
    have := mul_neg_of_pos_of_neg (sub_pos.mpr h.1) hc
    rw [hform]
    linarith
  exact ⟨sub_pos.mp (by rw [root'_compReflection_sub]; exact sub_pos.mpr hxt),
    sub_neg.mp (by rw [root'_compReflection_sub]; exact sub_neg.mpr hpt)⟩

/-- An affine root `p ∘ s` cannot separate `x` from `s y` when `p` separates `x` from `s y` and
not from `y`. -/
private lemma compReflection_notMem {x y : N} {j : ι} {k : ℤ} {p : ι × ℤ}
    (hp : p ∈ P.separatingAffineRoots x (P.affineCoreflection j k y))
    (hpy : p ∉ P.separatingAffineRoots x y) :
    compReflection P j k p ∉ P.separatingAffineRoots x (P.affineCoreflection j k y) := fun h ↦ by
  rw [mem_separatingAffineRoots] at hp hpy h
  have h1 := root'_compReflection_sub (P := P) j k p (P.affineCoreflection j k y)
  rw [affineCoreflection_affineCoreflection] at h1
  have h2 := h.2
  have h3 : (p.2 : R) ≤ P.root' p.1 y := not_lt.mp fun h ↦ hpy ⟨hp.1, h⟩
  linarith

/-- **Reflecting in a separating hyperplane lowers the number of separating affine roots.** Let `P`
be a crystallographic root pairing over a linearly ordered commutative ring, and suppose that
finitely many affine roots separate `x` from `y`, among them `αⱼ - k`. Then fewer affine roots
separate `x` from the reflection of `y` in the hyperplane `αⱼ = k`. -/
theorem ncard_separatingAffineRoots_affineCoreflection_lt {x y : N} {j : ι} {k : ℤ}
    (h : (j, k) ∈ P.separatingAffineRoots x y) (hfin : (P.separatingAffineRoots x y).Finite) :
    (P.separatingAffineRoots x (P.affineCoreflection j k y)).ncard <
      (P.separatingAffineRoots x y).ncard := by
  classical
  have hself (z : N) : P.root' j (P.affineCoreflection j k z) = 2 * k - P.root' j z :=
    root'_affineCoreflection_self P j k z
  obtain ⟨hx, hy⟩ := P.mem_separatingAffineRoots.mp h
  -- keep the affine roots separating `x` from `y`, and compose the others with the reflection
  let f (p : ι × ℤ) : ι × ℤ :=
    if p ∈ P.separatingAffineRoots x y then p else compReflection P j k p
  have hle : (P.separatingAffineRoots x (P.affineCoreflection j k y)).ncard ≤
      (P.separatingAffineRoots x y \ {(j, k)}).ncard := by
    refine ncard_le_ncard_of_injOn f (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_) hfin.sdiff
    · by_cases hpy : p ∈ P.separatingAffineRoots x y
      · simp only [f, ite_eq_left hpy]
        refine ⟨hpy, ?_⟩
        rintro rfl
        have := (P.mem_separatingAffineRoots.mp hp).2
        simp only [hself] at this hx hy
        linarith
      · simp only [f, ite_eq_right hpy]
        refine ⟨compReflection_mem h hp hpy, fun h ↦ ?_⟩
        have h1 := root'_compReflection_sub (P := P) j k p (P.affineCoreflection j k x)
        rw [h, affineCoreflection_affineCoreflection, hself] at h1
        have := (P.mem_separatingAffineRoots.mp hp).1
        simp only at h1 hx
        linarith
    · by_cases hpy : p ∈ P.separatingAffineRoots x y <;>
        by_cases hqy : q ∈ P.separatingAffineRoots x y <;>
        simp only [f, hpy, hqy, ite_true, ite_false] at hpq
      · exact hpq
      · exact (compReflection_notMem hq hqy (hpq ▸ hp)).elim
      · exact (compReflection_notMem hp hpy (hpq ▸ hq)).elim
      · exact compReflection_injective j k hpq
  have := ncard_sdiff_singleton_add_one h hfin
  omega

/-- **Descent along affine reflections.** Let `P` be a crystallographic root pairing over a linearly
ordered commutative ring, `x` a point of the coweight space, `X` and `C` sets of points, and `φ` a
function on the points with values in an additive group. Suppose that finitely many affine roots
separate `x` from each point of `X`, and that for every `y ∈ X` outside `C` there is a hyperplane
`αⱼ = k` separating `x` from `y` such that the reflection of `y` in it lies in `X` and `φ` takes the
value `-φ y` there. Then for every `y ∈ X` there is a product `f` of `n` affine reflections with
`f y ∈ X ∩ C` and `φ y = (-1) ^ n • φ (f y)`. -/
theorem exists_list_prod_affineCoreflection_apply_mem {V : Type*} [AddGroup V]
    {φ : N → V} {x : N} {X C : Set N} (hfin : ∀ y ∈ X, (P.separatingAffineRoots x y).Finite)
    (h : ∀ y ∈ X, y ∉ C → ∃ (j : ι) (k : ℤ), (j, k) ∈ P.separatingAffineRoots x y ∧
      P.affineCoreflection j k y ∈ X ∧ φ (P.affineCoreflection j k y) = -φ y)
    {y : N} (hy : y ∈ X) :
    ∃ l : List (ι × ℤ), (l.map fun p ↦ P.affineCoreflection p.1 p.2).prod y ∈ X ∩ C ∧
      φ y = (-1 : ℤ) ^ l.length • φ ((l.map fun p ↦ P.affineCoreflection p.1 p.2).prod y) := by
  induction hn : (P.separatingAffineRoots x y).ncard using Nat.strong_induction_on
    generalizing y with
  | _ n ih =>
  by_cases hyC : y ∈ C
  · exact ⟨[], by simpa using ⟨hy, hyC⟩, by simp⟩
  obtain ⟨j, k, hjk, htX, htφ⟩ := h y hy hyC
  obtain ⟨l, hl, hlφ⟩ := ih _
    (hn ▸ ncard_separatingAffineRoots_affineCoreflection_lt hjk (hfin y hy)) htX rfl
  have hprod : ((l ++ [(j, k)]).map fun p ↦ P.affineCoreflection p.1 p.2).prod y =
      (l.map fun p ↦ P.affineCoreflection p.1 p.2).prod (P.affineCoreflection j k y) := by
    simp
  refine ⟨l ++ [(j, k)], by rwa [hprod], ?_⟩
  rw [hprod, List.length_append, List.length_singleton, pow_succ, mul_neg_one, neg_zsmul, ← hlφ,
    htφ, neg_neg]

end RootPairing
