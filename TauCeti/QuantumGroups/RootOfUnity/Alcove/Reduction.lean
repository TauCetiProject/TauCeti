/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Basic
import TauCeti.LinearAlgebra.RootSystem.Alcove
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Descent

/-!
# Reduction of Weyl characters to the level-`ℓ` alcove

Let `W_ℓ` be the level-`ℓ` affine Weyl group of a root pairing with Weyl vector `ρ`, and `Λ` a
lattice of integral weights that contains the roots. This file is about a function `χ` on `Λ` and a
subgroup `I` of its values with these properties:

* `χ(x) + χ(s ⬝ x) ∈ I` for the simple reflections `s`;
* `χ(x) + χ(s ⬝ x) ∈ I` for the reflection `s` of `W_ℓ` in some hyperplane below `x + ρ`, if `x` is
  dominant, `x + ρ` is on no wall, and `⟨x + ρ, β^∨⟩ > ℓ_β` for some positive root `β`.

It proves that modulo `I` every `χ(x)`, for `x + ρ` on no wall, is `ε(w) χ(y)`, for a dominant
weight `y = f ⬝ x` with `⟨y + ρ, β^∨⟩ < ℓ_β` for all positive `β`, and the sign `ε(w)` of the linear
part `w` of `f ∈ W_ℓ`.

In the application to quantum groups at a root of unity, `χ(x)` is the Weyl character and `I` the
span of the characters of the negligible tilting modules, under the assumption `⟨ρ, β^∨⟩ < ℓ_β` for
all positive `β`. The first property holds because Weyl characters change sign under the dot action
of a simple reflection. For the second, suppose that `z` is a dominant weight such that `z + ρ` is
in the closure of the alcove of `x + ρ` and on exactly one wall, below `x + ρ`. Then `χ(z) ∈ I`.
Multiply `χ(z)` by the sum of the exponentials over the Weyl group orbit of `x - z`: the part of the
product in the linkage class of `x` is `χ(x) + χ(s ⬝ x)`, and it is in `I`, since `I` is an ideal
and contains the linkage components of its elements. For `E₈` at `ℓ = 30` and the highest root
`x = θ` there is no such `z`, and the negligibility of the tilting module of highest weight `θ`
needs a separate argument; so the second property only asks for some hyperplane, which may depend
on `x`.

The conclusion says that modulo `I` every `χ(x)` with `x + ρ` on no wall is, up to sign, one of the
`χ(y)` for the weights `y` of the alcove. If `x + ρ` is on a wall, then `χ(x) ∈ I`: this is not
proved here, and follows from linkage and the negligibility of the blocks of the weights on the
walls. The two statements together say that the classes of the `χ(y)` span the characters modulo
`I`. The characters of the non-negligible indecomposable tilting modules are a
basis of this quotient. The tilting modules with highest weight in the alcove are Weyl modules with
nonzero quantum dimension, so their characters are in this basis, and as they span they are all of
it: the other indecomposable tilting modules are negligible.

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
/-- A point of the open alcove `0 < ⟨v, β^∨⟩ < ℓ_β`. -/
private theorem exists_forall_root'_levelPairing_lt_one :
    ∃ v : M, (∀ i ∈ b.support, 0 < (P.levelPairing hd ℓ).root' i v) ∧
      ∀ j, (P.levelPairing hd ℓ).root' j v < 1 := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim, isEmptyElim⟩
  obtain ⟨v, hv, hvj⟩ := exists_mem_fundamentalAlcove_root'_eq_height_div (b.levelPairing hd ℓ)
  refine ⟨v, fun i hi ↦ ((mem_fundamentalAlcove _ _).mp hv).1 i (by simpa using hi), fun j ↦ ?_⟩
  have h0 : (0 : K) < (b.levelPairing hd ℓ).height (b.levelPairing hd ℓ).highestRoot := by
    exact_mod_cast (b.levelPairing hd ℓ).isPos_highestRoot
  have hle : ((b.levelPairing hd ℓ).height j : K) ≤
      (b.levelPairing hd ℓ).height (b.levelPairing hd ℓ).highestRoot := by
    exact_mod_cast (b.levelPairing hd ℓ).height_le_height_highestRoot j
  rw [hvj, div_lt_one (by linarith)]
  linarith

omit [Invertible (2 : K)] in
/-- Finitely many affine roots of `P_ℓ` separate an integral weight from the alcove. -/
private theorem finite_separatingAffineRoots_levelPairing {v y : M}
    (hv : ∀ j, (P.levelPairing hd ℓ).root' j v < 1) (hy : ∀ j, ∃ n : ℤ, P.coroot' j y = n) :
    ((P.levelPairing hd ℓ).separatingAffineRoots v y).Finite :=
  finite_separatingAffineRoots (fun j ↦ ⟨1, by simpa using hv j⟩)
    fun j ↦ exists_intCast_lt_root'_levelPairing ℓ hd (hy j)

/-- One step of the descent, at a weight `y` on no wall: a hyperplane separating `y` from the
alcove such that `χ(y - ρ)` changes sign modulo `I` under the reflection in it. -/
private theorem exists_separatingAffineRoot {χ : M → V} {I : AddSubgroup V} {Λ : AddSubgroup M}
    (hΛ : ∀ x ∈ Λ, ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n)
    (hsimple : ∀ x ∈ Λ, ∀ i ∈ b.support, χ x + χ (x - (P.coroot' i x + 1) • P.root i) ∈ I)
    (hlower : ∀ x ∈ Λ, (∀ i ∈ b.support, 0 ≤ P.coroot' i x) →
      (∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) →
      (∃ j, b.IsPos j ∧ rootLevel d ℓ j < P.coroot' j (x + weylVector P b)) →
      ∃ (j : ι) (n : ℤ), 1 ≤ n ∧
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
    have hout : ∃ j, b.IsPos j ∧ (rootLevel d ℓ j : K) < P.coroot' j y := by
      push Not at hyA
      obtain ⟨j, hj, h⟩ := hyA
      refine ⟨j, hj, (h (coroot'_pos_of_mem_posRoots P b
        ((mem_openDominantChamber P b y).mpr hdom) ((mem_posRoots P b j).mpr hj))).lt_of_ne ?_⟩
      simpa using (hreg j 1).symm
    obtain ⟨j, n, hn, hlt, hI⟩ := hlower (y - weylVector P b) hy
      (fun i hi ↦ P.coroot'_sub_weylVector_nonneg b hi (hΛ _ hy i hi) (hdom i hi))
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

/-- **Reduction to the level-`ℓ` alcove.** Let `P` be a finite, reduced, crystallographic root
pairing over a linearly ordered field, `ℓ > 0`, `Λ` a group of integral weights that contains the
roots, `χ` a function on the weights with values in a commutative group, and `I` a subgroup. Suppose
that:
* `χ(x) + χ(s ⬝ x) ∈ I` for every `x ∈ Λ` and every simple reflection `s`;
* for every dominant `x ∈ Λ` with `x + ρ` on no wall of the level-`ℓ` affine Weyl group and
  `⟨x + ρ, β^∨⟩ > ℓ_β` for some positive root `β`, there is a wall `⟨·, βⱼ^∨⟩ = n ℓ_j`, with
  `n ≥ 1` and `n ℓ_j < ⟨x + ρ, βⱼ^∨⟩`, such that `χ(x) + χ(s ⬝ x) ∈ I` for the reflection `s` in it.

Then for every `x ∈ Λ` with `x + ρ` on no wall, some `y = f ⬝ x`, with `f` in the level-`ℓ` affine
Weyl group, is a dominant weight in `Λ` with `⟨y + ρ, β^∨⟩ < ℓ_β` for every positive root `β`, and
`χ(x) - ε(w) χ(y)` lies in `I`, for the linear part `w` of `f` and its sign `ε(w)`. -/
theorem exists_dotAction_sub_weylSign_smul_mem {χ : M → V} {I : AddSubgroup V} {Λ : AddSubgroup M}
    (hΛ : ∀ x ∈ Λ, ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) (hroot : ∀ i, P.root i ∈ Λ)
    (hsimple : ∀ x ∈ Λ, ∀ i ∈ b.support, χ x + χ (x - (P.coroot' i x + 1) • P.root i) ∈ I)
    (hlower : ∀ x ∈ Λ, (∀ i ∈ b.support, 0 ≤ P.coroot' i x) →
      (∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) →
      (∃ j, b.IsPos j ∧ rootLevel d ℓ j < P.coroot' j (x + weylVector P b)) →
      ∃ (j : ι) (n : ℤ), 1 ≤ n ∧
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
  -- apply the descent to the class of `χ(y - ρ)`, on the translate `Λ + ρ` without the walls
  let φ (y : M) : V ⧸ I := (χ (y - weylVector P b) : V ⧸ I)
  obtain ⟨l, ⟨⟨hfX, -⟩, hfA⟩, hfφ⟩ := exists_list_prod_affineCoreflection_apply_mem (φ := φ)
    (X := {y | y - weylVector P b ∈ Λ ∧ ∀ j (n : ℤ), (P.levelPairing hd ℓ).root' j y ≠ n})
    (C := {y | ∀ j, b.IsPos j → 0 < P.coroot' j y ∧ P.coroot' j y < rootLevel d ℓ j})
    (fun y hy ↦ finite_separatingAffineRoots_levelPairing hd hv
      (P.exists_intCast_eq_coroot'_of_sub_weylVector b (hΛ _ hy.1))) (fun y hy hyA ↦ by
      obtain ⟨j, k, hjk, hI⟩ := exists_separatingAffineRoot hd hΛ hsimple hlower hv0 hv hy.1
        (fun j n ↦ (P.root'_levelPairing_eq_intCast_iff hd ℓ).not.mp (hy.2 j n)) hyA
      have hs := (P.levelPairing hd ℓ).affineCoreflection_mem_affineWeylGroup j k
      refine ⟨j, k, hjk, ⟨by
        simpa using P.dotAction_mem_of_mem_affineWeylGroup_levelPairing hd ℓ hroot hs
          (ρ := weylVector P b) (x := y - weylVector P b)
          (by simpa using P.exists_intCast_eq_coroot'_of_sub_weylVector b (hΛ _ hy.1)) hy.1,
        (P.levelPairing hd ℓ).root'_apply_ne_intCast_of_mem_affineWeylGroup hs hy.2⟩, ?_⟩
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hI)
    (y := x + weylVector P b)
    ⟨by rwa [add_sub_cancel_right], fun j n ↦
      (P.root'_levelPairing_eq_intCast_iff hd ℓ).not.mpr (hreg j n)⟩
  obtain ⟨w, hw, hsign⟩ := b.exists_weylSign_eq_neg_one_pow_length hd ℓ l
  have hf : (l.map fun p ↦ (P.levelPairing hd ℓ).affineCoreflection p.1 p.2).prod ∈
      (P.levelPairing hd ℓ).affineWeylGroup := list_prod_mem fun g hg ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
    exact (P.levelPairing hd ℓ).affineCoreflection_mem_affineWeylGroup _ _
  set f := (l.map fun p ↦ (P.levelPairing hd ℓ).affineCoreflection p.1 p.2).prod
  refine ⟨f, hf, w, f (x + weylVector P b) - weylVector P b, hw,
    by rw [AffineEquiv.dotAction_apply], hfX,
    fun i hi ↦ P.coroot'_sub_weylVector_nonneg b hi (hΛ _ hfX i hi)
      (hfA i (b.isPos_of_mem_support hi)).1,
    fun j hj ↦ by rw [sub_add_cancel]; exact (hfA j hj).2, ?_⟩
  rw [hsign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  simp only [φ, add_sub_cancel_right] at hfφ
  exact QuotientAddGroup.eq_iff_sub_mem.mp hfφ

end RootPairing.Base
