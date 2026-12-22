/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Descent

/-!
# Reduction of Weyl characters to the level-`ℓ` alcove

Let `W_ℓ` be the level-`ℓ` affine Weyl group of a root pairing with Weyl vector `ρ`, and `Λ` a
lattice of integral weights that contains the roots. This file is about a function `χ` on `Λ` and a
subgroup `I` of its values with these properties:

* `χ(x) + χ(s ⬝ x) = 0` for the simple reflections `s`;
* `χ(x) + χ(s ⬝ x) ∈ I` for the reflection `s` of `W_ℓ` in some hyperplane below `x + ρ`, if `x` is
  dominant, `x + ρ` is on no wall, and `⟨x + ρ, β^∨⟩ > ℓ_β` for some positive root `β`.

It proves that modulo `I` every `χ(x)`, for `x + ρ` on no wall, is `ε(w) χ(y)`, for a dominant
weight `y = f ⬝ x` with `⟨y + ρ, β^∨⟩ < ℓ_β` for all positive `β`, and the sign `ε(w)` of the linear
part `w` of `f ∈ W_ℓ`.

In the application to quantum groups at a root of unity, `χ(x)` is the Weyl character and `I` the
span of the characters of the negligible tilting modules, under the assumption `⟨ρ, β^∨⟩ < ℓ_β` for
all positive `β`. In the second property the hyperplane may depend on `x`. The usual proof of that
property translates off a wall below `x + ρ` which contains `z + ρ` for a dominant integral `z`. For
`E₈` at `ℓ = 30` and the highest root `x = θ` there is no such wall, so that argument does not
apply.

The root pairing need not be irreducible, and its roots need not span.

## Main results

* `RootPairing.Base.exists_dotAction_sub_weylSign_smul_mem`

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), Theorem 2.
-/

public section

open Set TauCeti

namespace RootPairing.Base

variable {ι K M N V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Finite ι]
  [AddCommGroup V] {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced]
  [Invertible (2 : K)] {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ]
  {b : P.Base}

omit [Invertible (2 : K)] in
private theorem root'_levelPairing_eq_div (j : ι) (v : M) :
    (P.levelPairing hd ℓ).root' j v = P.coroot' j v / rootLevel d ℓ j := by
  rw [root'_levelPairing, inv_mul_eq_div]

/-- If `y - ρ` lies in a lattice of integral weights, every coroot is an integer at `y`. -/
private theorem exists_intCast_coroot' {Λ : AddSubgroup M}
    (hΛ : ∀ x ∈ Λ, ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) {y : M}
    (hy : y - weylVector P b ∈ Λ) (j : ι) : ∃ n : ℤ, P.coroot' j y = n := by
  obtain ⟨m, hm⟩ := P.exists_intCast_eq_coroot'_of_forall_mem_support b (hΛ _ hy) j
  rw [map_sub, coroot'_weylVector_eq_height_flip, sub_eq_iff_eq_add] at hm
  exact ⟨m + b.flip.height j, by rw [hm, Int.cast_add]⟩

/-- The affine reflections of `P_ℓ` preserve the translate by `ρ` of a lattice of integral weights
that contains the roots. -/
private theorem affineCoreflection_sub_weylVector_mem {Λ : AddSubgroup M}
    (hΛ : ∀ x ∈ Λ, ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) (hroot : ∀ i, P.root i ∈ Λ) {y : M}
    (hy : y - weylVector P b ∈ Λ) (j : ι) (k : ℤ) :
    (P.levelPairing hd ℓ).affineCoreflection j k y - weylVector P b ∈ Λ := by
  obtain ⟨m, hm⟩ := exists_intCast_coroot' hΛ hy j
  have h : (P.levelPairing hd ℓ).affineCoreflection j k y - weylVector P b =
      (y - weylVector P b) - (m - k * rootLevel d ℓ j : ℤ) • P.root j := by
    rw [affineCoreflection_levelPairing, hm, ← Int.cast_smul_eq_zsmul K]
    push_cast
    abel
  rw [h]
  exact sub_mem hy (zsmul_mem (hroot j) _)

/-- A point of the open alcove `0 < ⟨v, β^∨⟩ < ℓ_β`: a small multiple of `ρ`. -/
private theorem exists_forall_root'_levelPairing_lt_one :
    ∃ v : M, (∀ i ∈ b.support, 0 < (P.levelPairing hd ℓ).root' i v) ∧
      ∀ j, (P.levelPairing hd ℓ).root' j v < 1 := by
  obtain ⟨H, hH⟩ := (Set.finite_range b.flip.height).bddAbove
  have hH' (j : ι) : (b.flip.height j : K) < |(H : K)| + 1 := by
    have h : (b.flip.height j : K) ≤ H := by exact_mod_cast hH (Set.mem_range_self j)
    linarith [le_abs_self (H : K)]
  have h0 : (0 : K) < |(H : K)| + 1 := by positivity
  refine ⟨(|(H : K)| + 1)⁻¹ • weylVector P b, fun i hi ↦ ?_, fun j ↦ ?_⟩
  · have hl : (0 : K) < rootLevel d ℓ i := by exact_mod_cast rootLevel_pos i
    rw [root'_levelPairing_eq_div, map_smul, coroot'_weylVector P b hi, smul_eq_mul, mul_one]
    positivity
  · have hl : (1 : K) ≤ rootLevel d ℓ j := by exact_mod_cast rootLevel_pos j
    rw [root'_levelPairing_eq_div, map_smul, coroot'_weylVector_eq_height_flip, smul_eq_mul,
      div_lt_one (by linarith)]
    refine lt_of_lt_of_le ?_ hl
    rw [inv_mul_lt_iff₀ h0, mul_one]
    exact hH' j

omit [Invertible (2 : K)] in
/-- Finitely many affine roots of `P_ℓ` separate an integral weight from the alcove. -/
private theorem finite_separatingAffineRoots_levelPairing {v y : M}
    (hv : ∀ j, (P.levelPairing hd ℓ).root' j v < 1) (hy : ∀ j, ∃ n : ℤ, P.coroot' j y = n) :
    ((P.levelPairing hd ℓ).separatingAffineRoots v y).Finite := by
  refine finite_separatingAffineRoots (fun j ↦ ⟨1, by simpa using hv j⟩) fun j ↦ ?_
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
private theorem exists_separatingAffineRoot {χ : M → V} {I : AddSubgroup V} {Λ : AddSubgroup M}
    (hΛ : ∀ x ∈ Λ, ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n)
    (hsimple : ∀ x ∈ Λ, ∀ i ∈ b.support, χ x + χ (x - (P.coroot' i x + 1) • P.root i) ∈ I)
    (hlower : ∀ x ∈ Λ, (∀ i ∈ b.support, 0 ≤ P.coroot' i x) →
      (∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) →
      (∃ j, b.IsPos j ∧ rootLevel d ℓ j < P.coroot' j (x + weylVector P b)) →
      ∃ (j : ι) (n : ℤ), b.IsPos j ∧ 1 ≤ n ∧
        n * rootLevel d ℓ j < P.coroot' j (x + weylVector P b) ∧
        χ x + χ (x - (P.coroot' j (x + weylVector P b) - n * rootLevel d ℓ j) • P.root j) ∈ I)
    {v y : M} (hv0 : ∀ i ∈ b.support, 0 < (P.levelPairing hd ℓ).root' i v)
    (hv : ∀ j, (P.levelPairing hd ℓ).root' j v < 1) (hy : y - weylVector P b ∈ Λ)
    (hreg : ∀ j (n : ℤ), P.coroot' j y ≠ n * rootLevel d ℓ j)
    (hyA : ¬ ∀ j, b.IsPos j → 0 < P.coroot' j y ∧ P.coroot' j y < rootLevel d ℓ j) :
    ∃ (j : ι) (k : ℤ), (j, k) ∈ (P.levelPairing hd ℓ).separatingAffineRoots v y ∧
      χ (y - weylVector P b) +
        χ ((P.levelPairing hd ℓ).affineCoreflection j k y - weylVector P b) ∈ I := by
  have hl (j : ι) : (0 : K) < rootLevel d ℓ j := by exact_mod_cast rootLevel_pos j
  by_cases hdom : ∀ i ∈ b.support, 0 < P.coroot' i y
  · -- `y - ρ` is dominant, and some positive coroot exceeds its level at `y`
    have hdom' (i : ι) (hi : i ∈ b.support) : 0 ≤ P.coroot' i (y - weylVector P b) := by
      obtain ⟨n, hn⟩ := hΛ _ hy i hi
      have h := hdom i hi
      rw [map_sub, coroot'_weylVector P b hi, sub_eq_iff_eq_add] at hn
      rw [hn] at h
      rw [map_sub, coroot'_weylVector P b hi, hn, add_sub_cancel_right]
      have h' : 0 < n + 1 := by exact_mod_cast h
      exact_mod_cast Int.lt_add_one_iff.mp h'
    have hout : ∃ j, b.IsPos j ∧ (rootLevel d ℓ j : K) < P.coroot' j y := by
      push Not at hyA
      obtain ⟨j, hj, h⟩ := hyA
      refine ⟨j, hj, (h (coroot'_pos_of_mem_posRoots P b
        ((mem_openDominantChamber P b y).mpr hdom) ((mem_posRoots P b j).mpr hj))).lt_of_ne ?_⟩
      simpa using (hreg j 1).symm
    obtain ⟨j, n, -, hn, hlt, hI⟩ := hlower (y - weylVector P b) hy hdom'
      (by simpa only [sub_add_cancel] using hreg) (by simpa only [sub_add_cancel] using hout)
    rw [sub_add_cancel] at hlt hI
    -- the affine root `-βⱼ + n` is positive at `v` and negative at `y`
    refine ⟨P.reflectionPerm j j, -n,
      ((P.levelPairing hd ℓ).mem_separatingAffineRoots).mpr ⟨?_, ?_⟩, ?_⟩
    · have h1 := hv j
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
    · simpa using hv0 i hi
    · rw [root'_levelPairing_eq_div, Int.cast_zero]
      exact div_neg_of_neg_of_pos hlt (hl i)
    · convert hsimple (y - weylVector P b) hy i hi using 3
      rw [affineCoreflection_levelPairing, map_sub, coroot'_weylVector P b hi]
      push_cast
      module

omit [Invertible (2 : K)] in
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

/-- **Reduction to the level-`ℓ` alcove.** Let `P` be a finite, reduced, crystallographic root
pairing over a linearly ordered field, `ℓ > 0`, `Λ` a group of integral weights that contains the
roots, `χ` a function on the weights with values in a commutative group, and `I` a subgroup. Suppose
that:
* `χ(x) + χ(s ⬝ x) ∈ I` for every `x ∈ Λ` and every simple reflection `s`;
* for every dominant `x ∈ Λ` with `x + ρ` on no wall of the level-`ℓ` affine Weyl group and
  `⟨x + ρ, β^∨⟩ > ℓ_β` for some positive root `β`, there is a wall `⟨·, βⱼ^∨⟩ = n ℓ_j`, with `βⱼ`
  positive, `n ≥ 1` and `n ℓ_j < ⟨x + ρ, βⱼ^∨⟩`, such that `χ(x) + χ(s ⬝ x) ∈ I` for the
  reflection `s` in it.

Then for every `x ∈ Λ` with `x + ρ` on no wall, some `y = f ⬝ x`, with `f` in the level-`ℓ` affine
Weyl group, is a dominant weight in `Λ` with `⟨y + ρ, β^∨⟩ < ℓ_β` for every positive root `β`, and
`χ(x) - ε(w) χ(y)` lies in `I`, for the linear part `w` of `f` and its sign `ε(w)`. -/
theorem exists_dotAction_sub_weylSign_smul_mem {χ : M → V} {I : AddSubgroup V} {Λ : AddSubgroup M}
    (hΛ : ∀ x ∈ Λ, ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) (hroot : ∀ i, P.root i ∈ Λ)
    (hsimple : ∀ x ∈ Λ, ∀ i ∈ b.support, χ x + χ (x - (P.coroot' i x + 1) • P.root i) ∈ I)
    (hlower : ∀ x ∈ Λ, (∀ i ∈ b.support, 0 ≤ P.coroot' i x) →
      (∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) →
      (∃ j, b.IsPos j ∧ rootLevel d ℓ j < P.coroot' j (x + weylVector P b)) →
      ∃ (j : ι) (n : ℤ), b.IsPos j ∧ 1 ≤ n ∧
        n * rootLevel d ℓ j < P.coroot' j (x + weylVector P b) ∧
        χ x + χ (x - (P.coroot' j (x + weylVector P b) - n * rootLevel d ℓ j) • P.root j) ∈ I)
    {x : M} (hx : x ∈ Λ)
    (hreg : ∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) :
    ∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup, ∃ (w : P.weylGroup) (y : M),
      (∀ z, f.linear z = w • z) ∧ y = AffineEquiv.dotAction (weylVector P b) f x ∧ y ∈ Λ ∧
      (∀ i ∈ b.support, 0 ≤ P.coroot' i y) ∧
      (∀ j, b.IsPos j → P.coroot' j (y + weylVector P b) < rootLevel d ℓ j) ∧
      χ x - (weylSign P b w : ℤ) • χ y ∈ I := by
  obtain ⟨v, hv0, hv⟩ := exists_forall_root'_levelPairing_lt_one hd (ℓ := ℓ) (b := b)
  have hwall (y : M) (j : ι) (n : ℤ) :
      (P.levelPairing hd ℓ).root' j y = n ↔ P.coroot' j y = n * rootLevel d ℓ j := by
    rw [root'_levelPairing_eq_div, div_eq_iff (by exact_mod_cast (rootLevel_pos j).ne')]
  -- apply the descent to the class of `χ(y - ρ)`, on the translate `Λ + ρ` without the walls
  let φ (y : M) : V ⧸ I := (χ (y - weylVector P b) : V ⧸ I)
  obtain ⟨l, ⟨⟨hfX, -⟩, hfA⟩, hfφ⟩ := exists_list_prod_affineCoreflection_apply_mem (φ := φ)
    (X := {y | y - weylVector P b ∈ Λ ∧ ∀ j (n : ℤ), (P.levelPairing hd ℓ).root' j y ≠ n})
    (C := {y | ∀ j, b.IsPos j → 0 < P.coroot' j y ∧ P.coroot' j y < rootLevel d ℓ j})
    (fun y hy ↦ finite_separatingAffineRoots_levelPairing hd hv
      (exists_intCast_coroot' hΛ hy.1)) (fun y hy hyA ↦ by
      obtain ⟨j, k, hjk, hI⟩ := exists_separatingAffineRoot hd hΛ hsimple hlower hv0 hv hy.1
        (fun j n ↦ (hwall y j n).not.mp (hy.2 j n)) hyA
      have hs := (P.levelPairing hd ℓ).affineCoreflection_mem_affineWeylGroup j k
      refine ⟨j, k, hjk, ⟨affineCoreflection_sub_weylVector_mem hd hΛ hroot hy.1 j k,
        (P.levelPairing hd ℓ).root'_apply_ne_intCast_of_mem_affineWeylGroup hs hy.2⟩, ?_⟩
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hI)
    (y := x + weylVector P b)
    ⟨by rwa [add_sub_cancel_right], fun j n ↦ (hwall _ j n).not.mpr (hreg j n)⟩
  obtain ⟨hf, w, hw, hsign⟩ := exists_weylSign_eq_neg_one_pow_length hd (ℓ := ℓ) (b := b) l
  set f := (l.map fun p ↦ (P.levelPairing hd ℓ).affineCoreflection p.1 p.2).prod
  refine ⟨f, hf, w, f (x + weylVector P b) - weylVector P b, hw,
    by rw [AffineEquiv.dotAction_apply], hfX, fun i hi ↦ ?_,
    fun j hj ↦ by rw [sub_add_cancel]; exact (hfA j hj).2, ?_⟩
  · -- `⟨f (x + ρ), αᵢ^∨⟩` is a positive integer
    obtain ⟨n, hn⟩ := hΛ _ hfX i hi
    have h := (hfA i (b.isPos_of_mem_support hi)).1
    have hn' := hn
    rw [map_sub, coroot'_weylVector P b hi, sub_eq_iff_eq_add] at hn'
    rw [hn'] at h
    rw [hn]
    have h' : 0 < n + 1 := by exact_mod_cast h
    exact_mod_cast Int.lt_add_one_iff.mp h'
  · rw [hsign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    simp only [φ, add_sub_cancel_right] at hfφ
    exact QuotientAddGroup.eq_iff_sub_mem.mp hfφ

end RootPairing.Base
