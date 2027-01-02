/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Alcove
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic

/-!
# Descent along affine reflections

Let `P` be a crystallographic root pairing over a linearly ordered commutative ring. If finitely
many affine roots separate a point `x` from a point `y`, then reflecting `y` in an affine root
hyperplane that separates it from `x` lowers their number. For a reduced pairing and a wall of the
alcove of `x` the number drops by exactly one; here the hyperplane is arbitrary.

This gives a descent for functions on a set `X` of points, each separated from `x` by finitely many
affine roots: if at every point of `X` outside a set `C` a function `φ` changes sign under one
reflection of this kind whose image is again in `X`, then every value of `φ` on `X` is, up to the
sign `(-1) ^ n`, its value at a point of `X ∩ C` which is reached by `n` reflections. Which
reflection is used may depend on the point. The finiteness is needed for the descent to end. For a
finite root pairing it holds when every root is bounded above by an integer at `x` and below by an
integer at `y` (`RootPairing.finite_separatingAffineRoots`).

## Main results

* `RootPairing.ncard_separatingAffineRoots_affineCoreflection_lt`
* `RootPairing.exists_list_prod_affineCoreflection_apply_mem`
* `RootPairing.exists_mem_forall_affineCoreflection_notMem`: if finitely many affine roots separate
  `x` from `y`, the orbit of `y` under a group `G` of affine automorphisms contains a point such
  that no reflection in an affine root hyperplane separating `x` from it belongs to `G`.
* `RootPairing.exists_mem_affineWeylGroup_separatingAffineRoots_eq_empty`: for a finite root pairing
  over an Archimedean ring, every point `y` has an image under the affine Weyl group which no affine
  root separates from `x`.

## References

The classical case is the descent through the walls of an alcove.

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. V, §3.2 and Ch. VI, §2.1.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29, §4.3 and §4.5.
-/

public section

open Set

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

variable [P.IsCrystallographic]

/-- Let `s` be the reflection in a hyperplane separating `x` from `y`. An affine root `p` that
separates `x` from `s y` and not from `y` gives the affine root `p ∘ s`, which separates `x` from
`y`. -/
private lemma affineRootPerm_mem {x y : N} {j : ι} {k : ℤ}
    (h : (j, k) ∈ P.separatingAffineRoots x y) {p : ι × ℤ}
    (hp : p ∈ P.separatingAffineRoots x (P.affineCoreflection j k y))
    (hpy : p ∉ P.separatingAffineRoots x y) :
    P.affineRootPerm j k p ∈ P.separatingAffineRoots x y := by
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
  exact ⟨sub_pos.mp (by rw [root'_affineRootPerm_sub]; exact sub_pos.mpr hxt),
    sub_neg.mp (by rw [root'_affineRootPerm_sub]; exact sub_neg.mpr hpt)⟩

/-- An affine root `p ∘ s` cannot separate `x` from `s y` when `p` separates `x` from `s y` and
not from `y`. -/
private lemma affineRootPerm_notMem {x y : N} {j : ι} {k : ℤ} {p : ι × ℤ}
    (hp : p ∈ P.separatingAffineRoots x (P.affineCoreflection j k y))
    (hpy : p ∉ P.separatingAffineRoots x y) :
    P.affineRootPerm j k p ∉ P.separatingAffineRoots x (P.affineCoreflection j k y) := fun h ↦ by
  rw [mem_separatingAffineRoots] at hp hpy h
  have h1 := P.root'_affineRootPerm_sub j k p (P.affineCoreflection j k y)
  rw [affineCoreflection_affineCoreflection] at h1
  have h2 : (p.2 : R) ≤ P.root' p.1 y := not_lt.mp fun h ↦ hpy ⟨hp.1, h⟩
  linarith [h.2]

/-- If `αⱼ - k` separates `x` from `y`, the affine roots separating `x` from the reflection of `y`
in the hyperplane `αⱼ = k` inject into the other affine roots separating `x` from `y`. -/
private lemma exists_mapsTo_injOn_separatingAffineRoots {x y : N} {j : ι} {k : ℤ}
    (h : (j, k) ∈ P.separatingAffineRoots x y) :
    ∃ f : ι × ℤ → ι × ℤ,
      MapsTo f (P.separatingAffineRoots x (P.affineCoreflection j k y))
        (P.separatingAffineRoots x y \ {(j, k)}) ∧
      InjOn f (P.separatingAffineRoots x (P.affineCoreflection j k y)) := by
  classical
  have hself (z : N) : P.root' j (P.affineCoreflection j k z) = 2 * k - P.root' j z :=
    root'_affineCoreflection_self P j k z
  obtain ⟨hx, hy⟩ := P.mem_separatingAffineRoots.mp h
  -- keep the affine roots separating `x` from `y`, and compose the others with the reflection
  let f (p : ι × ℤ) : ι × ℤ :=
    if p ∈ P.separatingAffineRoots x y then p else P.affineRootPerm j k p
  refine ⟨f, fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
  · by_cases hpy : p ∈ P.separatingAffineRoots x y
    · simp only [f, ite_eq_left hpy]
      refine ⟨hpy, ?_⟩
      rintro rfl
      have := (P.mem_separatingAffineRoots.mp hp).2
      simp only [hself] at this hx hy
      linarith
    · simp only [f, ite_eq_right hpy]
      refine ⟨affineRootPerm_mem h hp hpy, fun h ↦ ?_⟩
      have h1 := P.root'_affineRootPerm_sub j k p (P.affineCoreflection j k x)
      rw [h, affineCoreflection_affineCoreflection, hself] at h1
      have := (P.mem_separatingAffineRoots.mp hp).1
      simp only at h1 hx
      linarith
  · by_cases hpy : p ∈ P.separatingAffineRoots x y <;>
      by_cases hqy : q ∈ P.separatingAffineRoots x y <;>
      simp only [f, hpy, hqy, ite_true, ite_false] at hpq
    · exact hpq
    · exact (affineRootPerm_notMem hq hqy (hpq ▸ hp)).elim
    · exact (affineRootPerm_notMem hp hpy (hpq ▸ hq)).elim
    · exact (P.affineRootPerm j k).injective hpq

/-- Reflecting in a separating hyperplane keeps the set of separating affine roots finite. -/
theorem finite_separatingAffineRoots_affineCoreflection {x y : N} {j : ι} {k : ℤ}
    (h : (j, k) ∈ P.separatingAffineRoots x y) (hfin : (P.separatingAffineRoots x y).Finite) :
    (P.separatingAffineRoots x (P.affineCoreflection j k y)).Finite :=
  let ⟨_, hf, hinj⟩ := exists_mapsTo_injOn_separatingAffineRoots h
  .of_injOn hf hinj hfin.sdiff

/-- **Reflecting in a separating hyperplane lowers the number of separating affine roots.** Let `P`
be a crystallographic root pairing over a linearly ordered commutative ring, and suppose that
finitely many affine roots separate `x` from `y`, among them `αⱼ - k`. Then fewer affine roots
separate `x` from the reflection of `y` in the hyperplane `αⱼ = k`. -/
theorem ncard_separatingAffineRoots_affineCoreflection_lt {x y : N} {j : ι} {k : ℤ}
    (h : (j, k) ∈ P.separatingAffineRoots x y) (hfin : (P.separatingAffineRoots x y).Finite) :
    (P.separatingAffineRoots x (P.affineCoreflection j k y)).ncard <
      (P.separatingAffineRoots x y).ncard := by
  obtain ⟨f, hf, hinj⟩ := exists_mapsTo_injOn_separatingAffineRoots h
  have hle := ncard_le_ncard_of_injOn f hf hinj hfin.sdiff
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

variable (P) in
/-- **Descent in the orbit of a subgroup.** Let `G` be a group of affine automorphisms of the
coweight space, and suppose that finitely many affine roots separate `x` from `y`. Then the orbit
`G y` contains a point `f y` such that no reflection in an affine root hyperplane separating `x`
from `f y` belongs to `G`. -/
theorem exists_mem_forall_affineCoreflection_notMem (G : Subgroup (N ≃ᵃ[R] N)) {x y : N}
    (hfin : (P.separatingAffineRoots x y).Finite) :
    ∃ f ∈ G, ∀ j (k : ℤ), (j, k) ∈ P.separatingAffineRoots x (f y) →
      P.affineCoreflection j k ∉ G := by
  let S := {f : G | (P.separatingAffineRoots x (f.val y)).Finite}
  have : Nonempty S := ⟨1, by simpa [S] using hfin⟩
  let f := Function.argmin fun f : S ↦ (P.separatingAffineRoots x (f.val.val y)).ncard
  refine ⟨f.val, f.val.property, fun j k h hG ↦ ?_⟩
  have hmul : (P.affineCoreflection j k * f.val.val) y =
      P.affineCoreflection j k (f.val.val y) := by
    rw [AffineEquiv.coe_mul, Function.comp_apply]
  have hle := Function.argmin_le (fun f : S ↦ (P.separatingAffineRoots x (f.val.val y)).ncard)
    ⟨⟨P.affineCoreflection j k * f.val.val, mul_mem hG f.val.property⟩, by
      rw [Set.mem_ofPred_eq, hmul]
      exact finite_separatingAffineRoots_affineCoreflection h f.property⟩
  simp only [hmul] at hle
  exact (ncard_separatingAffineRoots_affineCoreflection_lt h f.property).not_ge hle

variable (P) in
/-- **Descent in the orbit of the affine Weyl group.** Let the root pairing be finite and the
coefficient ring Archimedean. Then for all points `x` and `y` there is an image of `y` under the
affine Weyl group which no affine root separates from `x`. If `x` lies in an alcove, this image lies
in the closure of the alcove. The pairing may be reducible. -/
theorem exists_mem_affineWeylGroup_separatingAffineRoots_eq_empty [Finite ι] [Archimedean R]
    (x y : N) :
    ∃ f ∈ P.affineWeylGroup, P.separatingAffineRoots x (f y) = ∅ := by
  obtain ⟨f, hf, h⟩ := P.exists_mem_forall_affineCoreflection_notMem P.affineWeylGroup
    (finite_separatingAffineRoots (x := x) (y := y) (fun _ ↦ exists_int_gt _)
      fun _ ↦ exists_int_lt _)
  exact ⟨f, hf, eq_empty_of_forall_notMem fun p hp ↦
    h p.1 p.2 hp (P.affineCoreflection_mem_affineWeylGroup p.1 p.2)⟩

end RootPairing
