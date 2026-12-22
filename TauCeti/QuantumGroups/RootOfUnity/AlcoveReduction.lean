/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.DotOrbit
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Descent

/-!
# Reduction of Weyl characters to the level-`ℓ` alcove

Let `W_ℓ` be the level-`ℓ` affine Weyl group of a root pairing with Weyl vector `ρ`. In the
representation theory of a quantum group at a root of unity, the characters of the negligible
tilting modules span an ideal `I` of the character ring, and the Weyl characters `χ(x)` satisfy:

* `χ(x) + χ(s ⬝ x) = 0` for the simple reflections `s`;
* `χ(x) ∈ I` if `x + ρ` lies on a wall of `W_ℓ`;
* `χ(x) + χ(s ⬝ x) ∈ I` for the reflection `s` of `W_ℓ` in some hyperplane below `x + ρ`, if `x` is
  dominant and `x + ρ` is on no wall and outside the fundamental alcove.

This file proves, for any function `χ` on the integral weights with the first and third properties,
that modulo `I` every `χ(x)`, for `x + ρ` on no wall, is `ε(w) χ(y)`, for a weight `y = f ⬝ x` of
the fundamental alcove and the sign `ε(w)` of the linear part `w` of `f ∈ W_ℓ`. If `x + ρ` is on a
wall this is `0` by the second property. So the classes of the `χ(y)`, for `y` in the alcove, span
the classes of all `χ(x)`. The function takes its values in any commutative group, and `I` is any
subgroup, so that the three properties are the only input from representation theory. In the third
one the hyperplane may depend on `x`. The usual proof of that property translates off a wall below
`x + ρ` which contains `z + ρ` for a dominant integral `z`. For `E₈` at `ℓ = 30` and the highest
root `x = θ` there is no such wall, so that argument does not apply.

## Main results

* `RootPairing.Base.exists_dotAction_sub_weylSign_smul_mem`
* `RootPairing.Base.mem_closure_image_alcove_sup`

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), Theorem 2.
-/

public section

open Set TauCeti

namespace RootPairing.Base

variable {ι K M N V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Finite ι] [Nonempty ι]
  [AddCommGroup V] {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced]
  [P.IsIrreducible] [Invertible (2 : K)] {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ]
  {b : P.Base}

omit [LinearOrder K] [IsStrictOrderedRing K] [Nonempty ι] [P.IsIrreducible] in
/-- Subtracting `ρ` preserves integrality on every coroot. -/
private theorem exists_intCast_coroot'_sub_weylVector [CharZero K] {y : M}
    (hy : ∀ j, ∃ n : ℤ, P.coroot' j y = n) (j : ι) :
    ∃ n : ℤ, P.coroot' j (y - weylVector P b) = n := by
  obtain ⟨m, hm⟩ := hy j
  exact ⟨m - b.flip.height j, by
    rw [map_sub, hm, coroot'_weylVector_eq_height_flip, Int.cast_sub]⟩

omit [Nonempty ι] [P.IsIrreducible] in
/-- If `y` is integral and strictly dominant, then `y - ρ` is dominant integral. -/
private theorem exists_natCast_coroot'_sub_weylVector {y : M}
    (hy : ∀ j, ∃ n : ℤ, P.coroot' j y = n) (hpos : ∀ i ∈ b.support, 0 < P.coroot' i y) :
    ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (y - weylVector P b) = n := fun i hi ↦ by
  obtain ⟨m, hm⟩ := hy i
  have h := hpos i hi
  rw [hm, Int.cast_pos] at h
  exact exists_natCast_eq_coroot'_sub_weylVector P b hi hm h

omit [Nonempty ι] [P.IsIrreducible] [Invertible (2 : K)] in
private theorem root'_levelPairing_eq_div (j : ι) (v : M) :
    (P.levelPairing hd ℓ).root' j v = P.coroot' j v / rootLevel d ℓ j := by
  rw [root'_levelPairing, inv_mul_eq_div]

omit [Invertible (2 : K)] in
/-- Finitely many affine roots of `P_ℓ` separate an integral weight from the alcove. -/
private theorem finite_separatingAffineRoots_levelPairing {v y : M}
    (hv : v ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ))
    (hy : ∀ j, ∃ n : ℤ, P.coroot' j y = n) :
    ((P.levelPairing hd ℓ).separatingAffineRoots v y).Finite := by
  refine finite_separatingAffineRoots
    (fun j ↦ ⟨1, by simpa using root'_lt_one_of_mem_fundamentalAlcove hv j⟩) fun j ↦ ?_
  obtain ⟨m, hm⟩ := hy j
  refine ⟨-(|m| + 1), ?_⟩
  have hl : (0 : K) < rootLevel d ℓ j := by exact_mod_cast rootLevel_pos j
  rw [root'_levelPairing_eq_div, hm, lt_div_iff₀ hl]
  have h1 : (1 : K) ≤ rootLevel d ℓ j := by exact_mod_cast rootLevel_pos j
  have h2 : (0 : K) ≤ |(m : K)| := abs_nonneg _
  have h3 := neg_abs_le (m : K)
  push_cast
  nlinarith

/-- One step of the descent, at a weight `y` on no wall: a hyperplane separating `y` from the
alcove such that `χ(y - ρ)` changes sign modulo `I` under the reflection in it. -/
private theorem exists_separatingAffineRoot {χ : M → V} {I : AddSubgroup V}
    (hsimple : ∀ x : M, (∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) → ∀ i ∈ b.support,
      χ x + χ (x - (P.coroot' i x + 1) • P.root i) ∈ I)
    (hlower : ∀ x : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) →
      (∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) →
      x + weylVector P b ∉ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) →
      ∃ (j : ι) (n : ℤ), b.IsPos j ∧ 1 ≤ n ∧
        n * rootLevel d ℓ j < P.coroot' j (x + weylVector P b) ∧
        χ x + χ (x - (P.coroot' j (x + weylVector P b) - n * rootLevel d ℓ j) • P.root j) ∈ I)
    {v y : M} (hv : v ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ))
    (hy : ∀ j, ∃ n : ℤ, P.coroot' j y = n)
    (hreg : ∀ j (n : ℤ), P.coroot' j y ≠ n * rootLevel d ℓ j)
    (hyA : y ∉ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ)) :
    ∃ (j : ι) (k : ℤ), (j, k) ∈ (P.levelPairing hd ℓ).separatingAffineRoots v y ∧
      χ (y - weylVector P b) +
        χ ((P.levelPairing hd ℓ).affineCoreflection j k y - weylVector P b) ∈ I := by
  have hl (j : ι) : (0 : K) < rootLevel d ℓ j := by exact_mod_cast rootLevel_pos j
  by_cases hdom : ∀ i ∈ b.support, 0 < P.coroot' i y
  · obtain ⟨j, n, -, hn, hlt, hI⟩ := hlower (y - weylVector P b)
      (exists_natCast_coroot'_sub_weylVector hy hdom) (by simpa only [sub_add_cancel] using hreg)
      (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at hlt hI
    -- the affine root `-βⱼ + n` is positive at `v` and negative at `y`
    refine ⟨P.reflectionPerm j j, -n,
      ((P.levelPairing hd ℓ).mem_separatingAffineRoots).mpr ⟨?_, ?_⟩, ?_⟩
    · have h1 := root'_lt_one_of_mem_fundamentalAlcove hv j
      have h2 : (1 : K) ≤ n := by exact_mod_cast hn
      rw [← levelPairing_reflectionPerm P hd ℓ, root'_reflectionPerm_self, LinearMap.neg_apply,
        Int.cast_neg]
      linarith
    · rw [← levelPairing_reflectionPerm P hd ℓ, root'_reflectionPerm_self, LinearMap.neg_apply,
        Int.cast_neg, neg_lt_neg_iff, root'_levelPairing_eq_div, lt_div_iff₀ (hl j)]
      exact hlt
    · convert hI using 3
      rw [affineCoreflection_levelPairing, hd.rootLevel_reflectionPerm]
      simp only [coroot'_reflectionPerm_self, root_reflectionPerm_self, LinearMap.neg_apply,
        Int.cast_neg]
      module
  · push Not at hdom
    obtain ⟨i, hi, hle⟩ := hdom
    have hlt : P.coroot' i y < 0 := hle.lt_of_ne (by simpa using hreg i 0)
    refine ⟨i, 0, ((P.levelPairing hd ℓ).mem_separatingAffineRoots).mpr ⟨?_, ?_⟩, ?_⟩
    · simpa using ((mem_fundamentalAlcove _ _).mp hv).1 i (by simpa using hi)
    · rw [root'_levelPairing_eq_div, Int.cast_zero]
      exact div_neg_of_neg_of_pos hlt (hl i)
    · convert hsimple (y - weylVector P b)
        (fun i _ ↦ exists_intCast_coroot'_sub_weylVector hy i) i hi using 3
      rw [affineCoreflection_levelPairing, map_sub, coroot'_weylVector P b hi]
      push_cast
      module

omit [Nonempty ι] [P.IsIrreducible] [Invertible (2 : K)] in
/-- A product of `n` affine reflections of `P_ℓ` lies in the level-`ℓ` affine Weyl group, and its
linear part is a Weyl group element of sign `(-1) ^ n`. -/
private theorem exists_weylSign_eq_neg_one_pow_length (l : List (ι × ℤ)) :
    (l.map fun p ↦ (P.levelPairing hd ℓ).affineCoreflection p.1 p.2).prod ∈
        (P.levelPairing hd ℓ).affineWeylGroup ∧
      ∃ w : P.weylGroup, (∀ z,
        (l.map fun p ↦ (P.levelPairing hd ℓ).affineCoreflection p.1 p.2).prod.linear z = w • z) ∧
        weylSign P b w = (-1) ^ l.length := by
  induction l with
  | nil => exact ⟨one_mem _, 1, fun z ↦ (one_smul _ z).symm, by simp⟩
  | cons p l ih =>
    obtain ⟨hf, w, hw, hsign⟩ := ih
    rw [List.map_cons, List.prod_cons]
    refine ⟨mul_mem ((P.levelPairing hd ℓ).affineCoreflection_mem_affineWeylGroup _ _) hf,
      weylGroup.ofIdx P p.1 * w, fun z ↦ ?_, ?_⟩
    · -- the linear part of a product is the composite of the linear parts, by definition
      change ((P.levelPairing hd ℓ).affineCoreflection p.1 p.2).linear (AffineEquiv.linear _ z) = _
      rw [hw, linear_affineCoreflection, coreflection_levelPairing, mul_smul,
        weylGroup.ofIdx_smul, Equiv.reflection_smul]
    · rw [map_mul, weylSign_ofIdx, hsign, List.length_cons, pow_succ']

/-- **Reduction to the level-`ℓ` alcove.** Let `P` be a finite, reduced, irreducible,
crystallographic root pairing over a linearly ordered field, `ℓ > 0`, `χ` a function on the weights
with values in a commutative group, and `I` a subgroup. Suppose that:
* `χ(x) + χ(s ⬝ x) ∈ I` for every integral `x` and every simple reflection `s`;
* for every dominant integral `x` with `x + ρ` on no wall of the level-`ℓ` affine Weyl group and
  outside the fundamental alcove, there is a wall `⟨·, βⱼ^∨⟩ = n ℓ_j`, with `βⱼ` positive, `n ≥ 1`
  and `n ℓ_j < ⟨x + ρ, βⱼ^∨⟩`, such that `χ(x) + χ(s ⬝ x) ∈ I` for the reflection `s` in it.

Then for every integral `x` with `x + ρ` on no wall, some `y = f ⬝ x`, with `f` in the level-`ℓ`
affine Weyl group, is dominant integral with `y + ρ` in the fundamental alcove, and
`χ(x) - ε(w) χ(y)` lies in `I`, for the linear part `w` of `f` and its sign `ε(w)`. -/
theorem exists_dotAction_sub_weylSign_smul_mem {χ : M → V} {I : AddSubgroup V}
    (hsimple : ∀ x : M, (∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) → ∀ i ∈ b.support,
      χ x + χ (x - (P.coroot' i x + 1) • P.root i) ∈ I)
    (hlower : ∀ x : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) →
      (∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) →
      x + weylVector P b ∉ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) →
      ∃ (j : ι) (n : ℤ), b.IsPos j ∧ 1 ≤ n ∧
        n * rootLevel d ℓ j < P.coroot' j (x + weylVector P b) ∧
        χ x + χ (x - (P.coroot' j (x + weylVector P b) - n * rootLevel d ℓ j) • P.root j) ∈ I)
    {x : M} (hx : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n)
    (hreg : ∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) :
    ∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup, ∃ (w : P.weylGroup) (y : M),
      (∀ z, f.linear z = w • z) ∧ y = AffineEquiv.dotAction (weylVector P b) f x ∧
      (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i y = n) ∧
      y + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) ∧
      χ x - (weylSign P b w : ℤ) • χ y ∈ I := by
  -- the alcove is not empty, since it meets the orbit of `x`
  obtain ⟨v, ⟨⟨-, hvA⟩, -⟩, -⟩ :=
    b.existsUnique_dotAction_add_weylVector_mem_fundamentalAlcove_levelPairing hd hx hreg
  have hwall (y : M) (j : ι) (n : ℤ) :
      (P.levelPairing hd ℓ).root' j y = n ↔ P.coroot' j y = n * rootLevel d ℓ j := by
    rw [root'_levelPairing_eq_div, div_eq_iff (by exact_mod_cast (rootLevel_pos j).ne')]
  -- apply the descent to the class of `χ(y - ρ)`, on the integral weights which lie on no wall
  let φ (y : M) : V ⧸ I := (χ (y - weylVector P b) : V ⧸ I)
  have hxX (j : ι) : ∃ n : ℤ, P.coroot' j (x + weylVector P b) = n := by
    obtain ⟨m, hm⟩ := P.exists_intCast_eq_coroot'_of_forall_mem_support b hx j
    exact ⟨m + b.flip.height j, by
      rw [map_add, hm, coroot'_weylVector_eq_height_flip, Int.cast_add]⟩
  obtain ⟨l, ⟨⟨hfX, -⟩, hfA⟩, hfφ⟩ := exists_list_prod_affineCoreflection_apply_mem (φ := φ)
    (X := {y | (∀ j, ∃ n : ℤ, P.coroot' j y = n) ∧
      ∀ j (n : ℤ), (P.levelPairing hd ℓ).root' j y ≠ n})
    (C := fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ))
    (fun y hy ↦ finite_separatingAffineRoots_levelPairing hd hvA hy.1) (fun y hy hyA ↦ by
      obtain ⟨j, k, hjk, hI⟩ := exists_separatingAffineRoot hd hsimple hlower hvA hy.1
        (fun j n ↦ (hwall y j n).not.mp (hy.2 j n)) hyA
      have hs := (P.levelPairing hd ℓ).affineCoreflection_mem_affineWeylGroup j k
      refine ⟨j, k, hjk, ⟨fun i ↦
        P.exists_intCast_eq_coroot'_apply_of_mem_affineWeylGroup_levelPairing hd ℓ hs hy.1 i,
        (P.levelPairing hd ℓ).root'_apply_ne_intCast_of_mem_affineWeylGroup hs hy.2⟩, ?_⟩
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hI)
    (y := x + weylVector P b) ⟨hxX, fun j n ↦ (hwall _ j n).not.mpr (hreg j n)⟩
  obtain ⟨hf, w, hw, hsign⟩ := exists_weylSign_eq_neg_one_pow_length hd (ℓ := ℓ) (b := b) l
  set f := (l.map fun p ↦ (P.levelPairing hd ℓ).affineCoreflection p.1 p.2).prod
  refine ⟨f, hf, w, f (x + weylVector P b) - weylVector P b, hw,
    by rw [AffineEquiv.dotAction_apply],
    exists_natCast_coroot'_sub_weylVector hfX fun i hi ↦ ?_, by rwa [sub_add_cancel], ?_⟩
  · have hpos := ((mem_fundamentalAlcove _ _).mp hfA).1 i (by simpa using hi)
    rwa [root'_levelPairing_eq_div,
      div_pos_iff_of_pos_right (by exact_mod_cast rootLevel_pos i)] at hpos
  · rw [hsign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    simp only [φ, add_sub_cancel_right] at hfφ
    exact QuotientAddGroup.eq_iff_sub_mem.mp hfφ

/-- **The weights of the level-`ℓ` alcove span.** Let `P` be a finite, reduced, irreducible,
crystallographic root pairing over a linearly ordered field, `ℓ > 0`, `χ` a function on the weights
with values in a commutative group, and `I` a subgroup, with three properties: `χ(x) + χ(s ⬝ x) ∈ I`
for integral `x` and simple reflections `s`; `χ(x) ∈ I` for integral `x` with `x + ρ` on a wall;
and, for dominant integral `x` with `x + ρ` on no wall and outside the fundamental alcove, `χ(x) +
χ(s ⬝ x) ∈ I` for the reflection `s` in some wall below `x + ρ`. Then for every integral `x`, `χ(x)`
lies in the subgroup generated by `I` and the `χ(y)`, for `y` dominant integral with `y + ρ` in the
fundamental alcove. -/
theorem mem_closure_image_alcove_sup {χ : M → V} {I : AddSubgroup V}
    (hsimple : ∀ x : M, (∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) → ∀ i ∈ b.support,
      χ x + χ (x - (P.coroot' i x + 1) • P.root i) ∈ I)
    (hwall : ∀ x : M, (∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) →
      (∃ (j : ι) (n : ℤ), P.coroot' j (x + weylVector P b) = n * rootLevel d ℓ j) → χ x ∈ I)
    (hlower : ∀ x : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) →
      (∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) →
      x + weylVector P b ∉ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) →
      ∃ (j : ι) (n : ℤ), b.IsPos j ∧ 1 ≤ n ∧
        n * rootLevel d ℓ j < P.coroot' j (x + weylVector P b) ∧
        χ x + χ (x - (P.coroot' j (x + weylVector P b) - n * rootLevel d ℓ j) • P.root j) ∈ I)
    {x : M} (hx : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) :
    χ x ∈ AddSubgroup.closure (χ '' {y | (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i y = n) ∧
      y + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ)}) ⊔ I := by
  by_cases hsing : ∃ (j : ι) (n : ℤ), P.coroot' j (x + weylVector P b) = n * rootLevel d ℓ j
  · exact AddSubgroup.mem_sup_right (hwall x hx hsing)
  push Not at hsing
  obtain ⟨f, -, w, y, -, -, hy, hyA, h⟩ :=
    exists_dotAction_sub_weylSign_smul_mem hd hsimple hlower hx hsing
  rw [← sub_add_cancel (χ x) ((weylSign P b w : ℤ) • χ y)]
  refine add_mem (AddSubgroup.mem_sup_right h) (AddSubgroup.mem_sup_left
    (zsmul_mem (AddSubgroup.subset_closure ?_) _))
  exact ⟨y, ⟨hy, hyA⟩, rfl⟩

end RootPairing.Base
