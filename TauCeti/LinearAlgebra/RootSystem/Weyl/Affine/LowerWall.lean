/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Dominance

/-!
# Lower walls of alcoves

Let `P` be a finite, reduced, irreducible, crystallographic root pairing with a base `b`, over a
linearly ordered commutative ring, and let `C` be its fundamental alcove. The walls of `C` are the
zero sets of the affine simple roots `aₖ` (`RootPairing.Base.affineSimpleRoot`), and the points of
the open facet of the `k`-th wall are the points `z` with `aₖ(z) = 0` and `0 < aₗ(z)` for `l ≠ k`.

* `RootPairing.Base.root'_sub_eq_affineSimpleRoot_or_eq_neg`: such a point lies on only one affine
  root hyperplane, the `k`-th wall.
* `RootPairing.Base.exists_affineSimpleRoot_eq_root'_apply_sub`: an alcove `f(C)` in the dominant
  chamber, for `f ≠ 1` in the affine Weyl group, has a wall `αⱼ = n`, with `αⱼ` a positive root and
  `n ≥ 1`, which has `f(C)` on its upper side `n < αⱼ`.
* `RootPairing.Base.root'_apply_pos_of_affineSimpleRoot_eq`: the open facet of `f(C)` in such a wall
  lies in the open dominant chamber.
* `RootPairing.Base.exists_apply_mem_lowerWall`: the two statements together, for a chosen point in
  the open facet of each wall of `C`.
* `RootPairing.Base.root'_affineCoreflection_highestRoot_le_one`: the affine wall `θ = 1` is the
  only hyperplane between `C` and its reflection in that wall.

For the second statement, `f⁻¹(C) ≠ C`, so a point of `f⁻¹(C)` is on the negative side of some wall
of `C`, and `f` carries that wall to a wall of `f(C)` which separates it from `C`.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29, Chapter 4, §§4.3–4.5.
-/

public section

open Set TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base) [Finite ι]
  [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

omit [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsIrreducible] in
/-- In a reduced pairing, a positive root other than the simple root `αᵢ` is positive wherever `αᵢ`
is nonnegative and the other simple roots are positive: some other simple root occurs in it. -/
theorem root'_pos_of_isPos_of_ne {i : ι} (hi : i ∈ b.support) {z : N} (hz0 : 0 ≤ P.root' i z)
    (hz : ∀ l ∈ b.support, l ≠ i → 0 < P.root' l z) {j : ι} (hj : b.IsPos j) (hji : j ≠ i) :
    0 < P.root' j z := by
  let := P.indexNeg
  obtain ⟨n, hn⟩ := (P.rootLE_iff_exists_nat b).mp ((P.rootLE_zero_left_iff b _).mpr
    (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b j).mpr hj)))
  rw [sub_zero] at hn
  have hneg : P.root j ≠ -P.root i := fun h ↦ by
    have : j = -i := P.root.injective (by rw [h, root_neg_index])
    exact (Base.IsPos.neg_iff_not b i).mp (this ▸ hj) (b.isPos_of_mem_support hi)
  obtain ⟨l, hl, hli, hnl⟩ : ∃ l ∈ b.support, l ≠ i ∧ n l ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_single_of_mem i hi fun l hl hli ↦ by rw [h l hl hli, zero_smul]] at hn
    have := LinearIndependent.pair_iff.mp (IsReduced.linearIndependent P hji hneg) 1 (-(n i : R))
      (by rw [hn, one_smul, neg_smul, Nat.cast_smul_eq_nsmul, add_neg_cancel])
    exact one_ne_zero this.1
  have hsum : P.root' j z = ∑ l ∈ b.support, n l • P.root' l z := by
    simp only [root', hn, map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hsum]
  refine Finset.sum_pos' (fun m hm ↦ ?_) ⟨l, hl, nsmul_pos (hz l hl hli) hnl⟩
  rcases eq_or_ne m i with rfl | h
  · exact nsmul_nonneg hz0 _
  · exact nsmul_nonneg (hz m hm h).le _

/-- The value of a positive root at a point of the open facet of a wall of the fundamental alcove is
an integer only if the hyperplane is that wall. -/
private theorem root'_sub_eq_of_isPos {k : Option b.support} {z : N}
    (hz0 : b.affineSimpleRoot k z = 0) (hz : ∀ l ≠ k, 0 < b.affineSimpleRoot l z) {j : ι}
    (hj : b.IsPos j) {m : ℤ} (h : P.root' j z = m) :
    (∀ x, P.root' j x - m = b.affineSimpleRoot k x) ∨
      ∀ x, P.root' j x - m = -b.affineSimpleRoot k x := by
  rcases k with _ | ⟨i, hi⟩
  · -- the wall `θ = 1`: every simple root is positive at `z`
    have hpos : ∀ i ∈ b.support, 0 < P.root' i z := fun i hi ↦ by
      simpa using hz (some ⟨i, hi⟩) (by simp)
    have hθ : P.root' b.highestRoot z = 1 := by
      rw [affineSimpleRoot_none] at hz0; linarith
    have h0 : 0 < m := by exact_mod_cast h ▸ root'_pos_of_isPos hpos hj
    have h1 : m ≤ 1 := by
      exact_mod_cast h ▸ hθ ▸ root'_le_root'_highestRoot (fun i hi ↦ (hpos i hi).le) j
    obtain rfl : m = 1 := by omega
    obtain rfl : j = b.highestRoot := by
      by_contra hne
      have := P.toLinearMap_apply_lt_of_rootLE_of_ne b
        ((P.rootLE_iff_sub_mem_posRootCone b).mpr (b.root_highestRoot_sub_mem_posRootCone j))
        (P.root.injective.ne hne) hpos
      simp only [root'] at h hθ
      rw [h, hθ, Int.cast_one] at this
      exact lt_irrefl _ this
    exact .inr fun x ↦ by simp
  · -- the wall `αᵢ = 0`
    have hzi : P.root' i z = 0 := by simpa using hz0
    have hpos : ∀ l ∈ b.support, l ≠ i → 0 < P.root' l z := fun l hl hli ↦ by
      simpa using hz (some ⟨l, hl⟩) (by simpa using hli)
    have hnn : ∀ l ∈ b.support, 0 ≤ P.root' l z := fun l hl ↦ by
      rcases eq_or_ne l i with rfl | h
      exacts [hzi.ge, (hpos l hl h).le]
    have hθ : P.root' b.highestRoot z < 1 := by simpa using hz none (by simp)
    have h1 : m < 1 := by exact_mod_cast h ▸ (root'_le_root'_highestRoot hnn j).trans_lt hθ
    obtain rfl : j = i := by
      by_contra hne
      have : 0 < m := by exact_mod_cast h ▸ b.root'_pos_of_isPos_of_ne hi hzi.ge hpos hj hne
      omega
    obtain rfl : m = 0 := by exact_mod_cast h.symm.trans hzi
    exact .inl fun x ↦ by simp

/-- **A point of the open facet of the `k`-th wall of the fundamental alcove lies on no other affine
root hyperplane**, for a finite, reduced, irreducible, crystallographic root pairing: if `αⱼ(z) = m`
for an integer `m`, then `αⱼ - m` is `aₖ` or `-aₖ`. -/
theorem root'_sub_eq_affineSimpleRoot_or_eq_neg {k : Option b.support} {z : N}
    (hz0 : b.affineSimpleRoot k z = 0) (hz : ∀ l ≠ k, 0 < b.affineSimpleRoot l z) {j : ι} {m : ℤ}
    (h : P.root' j z = m) :
    (∀ x, P.root' j x - m = b.affineSimpleRoot k x) ∨
      ∀ x, P.root' j x - m = -b.affineSimpleRoot k x := by
  let := P.indexNeg
  rcases IsPos.or_neg b j with hj | hj
  · exact b.root'_sub_eq_of_isPos hz0 hz hj h
  · have hx (x : N) : P.root' (-j) x = -P.root' j x := by simp [root']
    rcases b.root'_sub_eq_of_isPos hz0 hz hj (m := -m) (by rw [hx, h, Int.cast_neg]) with h' | h'
    · exact .inr fun x ↦ by have := h' x; rw [hx, Int.cast_neg] at this; linarith
    · exact .inl fun x ↦ by have := h' x; rw [hx, Int.cast_neg] at this; linarith

/-- **An alcove in the dominant chamber other than the fundamental one has a lower wall**: in a
finite, reduced, irreducible, crystallographic root pairing, let `f ≠ 1` be an element of the affine
Weyl group which carries a point of the fundamental alcove to a strictly dominant point. Then `f`
carries some wall `aₖ = 0` of the fundamental alcove to a hyperplane `αⱼ = n` with `αⱼ` a positive
root and `n ≥ 1`, and the side of the alcove to the upper side `n < αⱼ`. -/
theorem exists_affineSimpleRoot_eq_root'_apply_sub {f : N ≃ᵃ[R] N} (hf : f ∈ P.affineWeylGroup)
    (hf1 : f ≠ 1) {x₀ : N} (hx₀ : x₀ ∈ fundamentalAlcove P b)
    (hdom : ∀ i ∈ b.support, 0 < P.root' i (f x₀)) :
    ∃ (k : Option b.support) (j : ι) (n : ℤ), b.IsPos j ∧ 1 ≤ n ∧
      ∀ x, b.affineSimpleRoot k x = P.root' j (f x) - n := by
  have hfinv : f⁻¹ ∈ P.affineWeylGroup := inv_mem hf
  -- `f⁻¹ x₀` is outside the alcove, so some affine simple root is not positive there
  obtain ⟨k, hk⟩ : ∃ k, b.affineSimpleRoot k (f⁻¹ x₀) ≤ 0 := by
    by_contra! h
    exact hf1 (inv_eq_one.mp (eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove b hfinv
      hx₀ ((mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos b).mpr h)))
  obtain ⟨c, hc⟩ : ∃ c : ℤ, b.affineSimpleRoot k 0 = c := by
    rcases k with _ | i
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  obtain ⟨j, m, hjm⟩ := P.exists_root'_apply_eq_add_intCast_of_mem_affineWeylGroup hfinv
    (b.affineSimpleRootIndex k)
  have key (y : N) : b.affineSimpleRoot k (f⁻¹ y) = P.root' j y + (m + c : ℤ) := by
    rw [affineSimpleRoot_eq_root'_add, hjm, hc, Int.cast_add, add_assoc]
  have hkf (x : N) : b.affineSimpleRoot k x = P.root' j (f x) + (m + c : ℤ) := by
    rw [← key, AffineEquiv.inv_def, AffineEquiv.symm_apply_apply]
  have h1 : P.root' j x₀ + (m + c : ℤ) ≤ 0 := key x₀ ▸ hk
  have h2 : 0 < P.root' j (f x₀) + (m + c : ℤ) :=
    hkf x₀ ▸ (mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos b).mp hx₀ k
  by_cases hj : b.IsPos j
  · have h3 := root'_pos_of_isPos ((mem_fundamentalAlcove P b).mp hx₀).1 hj
    have h4 : m + c < 0 := by
      have : ((m + c : ℤ) : R) < 0 := by linarith
      exact_mod_cast this
    exact ⟨k, j, -(m + c), hj, by omega, fun x ↦ by rw [hkf, Int.cast_neg, sub_neg_eq_add]⟩
  · -- a negative root has values in `(-1, 0)` at `x₀` and is negative at `f x₀`
    have h3 := neg_one_lt_root'_of_mem_fundamentalAlcove hx₀ j
    have h4 := root'_neg_of_not_isPos hdom hj
    have h5 : m + c < 1 := by
      have : ((m + c : ℤ) : R) < 1 := by linarith
      exact_mod_cast this
    have h6 : 0 < m + c := by
      have : 0 < ((m + c : ℤ) : R) := by linarith
      exact_mod_cast this
    omega

/-- **The open facet in a lower wall lies in the open dominant chamber.** Let `f` be an element of
the affine Weyl group carrying the wall `aₖ = 0` of the fundamental alcove to `αⱼ = n` with `n ≠ 0`,
and a point of the alcove to a strictly dominant point. Then every positive root is positive at
`f z`, for `z` in the open facet of the `k`-th wall. -/
theorem root'_apply_pos_of_affineSimpleRoot_eq {f : N ≃ᵃ[R] N} (hf : f ∈ P.affineWeylGroup)
    {x₀ : N} (hx₀ : x₀ ∈ fundamentalAlcove P b) (hdom : ∀ i ∈ b.support, 0 < P.root' i (f x₀))
    {k : Option b.support} {j : ι} {n : ℤ} (hn : n ≠ 0)
    (hk : ∀ x, b.affineSimpleRoot k x = P.root' j (f x) - n) {z : N}
    (hz0 : b.affineSimpleRoot k z = 0) (hz : ∀ l ≠ k, 0 < b.affineSimpleRoot l z) {i : ι}
    (hi : b.IsPos i) : 0 < P.root' i (f z) := by
  obtain ⟨i', m, him⟩ := P.exists_root'_apply_eq_add_intCast_of_mem_affineWeylGroup hf i
  have hzC : z ∈ closedFundamentalAlcove P b :=
    (mem_closedFundamentalAlcove_iff_forall_affineSimpleRoot_nonneg b).mpr fun l ↦ by
      rcases eq_or_ne l k with rfl | h
      exacts [hz0.ge, (hz l h).le]
  have hpos := root'_pos_of_isPos hdom hi
  have hnn : 0 ≤ P.root' i (f z) := by
    by_contra! hlt
    have : (i', -m) ∈ P.separatingAffineRoots x₀ z := by
      rw [mem_separatingAffineRoots, Int.cast_neg]
      constructor
      · linarith [him x₀]
      · linarith [him z]
    simp [separatingAffineRoots_eq_empty_of_mem_closedFundamentalAlcove
      (fundamentalAlcove_subset_closedFundamentalAlcove P b hx₀) hzC] at this
  refine hnn.lt_of_ne' fun h0 ↦ hn ?_
  -- otherwise `αᵢ = 0` and `αⱼ = n` are the same hyperplane, and the first contains the origin
  have h0' : P.root' i' z = (-m : ℤ) := by rw [Int.cast_neg]; linarith [him z]
  have hx := him (f⁻¹ 0)
  have hk0 := hk (f⁻¹ 0)
  have hf0 : f (f⁻¹ 0) = 0 := by rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply]
  rw [hf0, LinearMap.map_zero] at hx hk0
  rcases b.root'_sub_eq_affineSimpleRoot_or_eq_neg hz0 hz h0' with h | h <;>
  · have := h (f⁻¹ 0)
    rw [Int.cast_neg] at this
    have hn0 : (n : R) = 0 := by linarith
    exact_mod_cast hn0

/-- **Every alcove in the dominant chamber other than the fundamental one has a lower wall, with a
prescribed point in its open facet.** Let `P` be a finite, reduced, irreducible, crystallographic
root pairing. For each wall `k` of the fundamental alcove let `z k` be a
point of its open facet. Let `x₀` be a point of the fundamental alcove and `f` an element of the
affine Weyl group such that `f x₀` is strictly dominant and outside the fundamental alcove. Then for
some `k` the point `y = f (z k)` is strictly dominant, lies on `αⱼ = n` for a positive root `αⱼ` and
an integer `n ≥ 1` with `n < αⱼ(f x₀)`, lies on no other hyperplane `αᵢ = m`, and lies in the
closure of the alcove of `f x₀`: no hyperplane separates the two points. -/
theorem exists_apply_mem_lowerWall {f : N ≃ᵃ[R] N} (hf : f ∈ P.affineWeylGroup) {x₀ : N}
    (hx₀ : x₀ ∈ fundamentalAlcove P b) (hdom : ∀ i ∈ b.support, 0 < P.root' i (f x₀))
    (hfx₀ : f x₀ ∉ fundamentalAlcove P b) {z : Option b.support → N}
    (hz0 : ∀ k, b.affineSimpleRoot k (z k) = 0)
    (hz : ∀ k, ∀ l ≠ k, 0 < b.affineSimpleRoot l (z k)) :
    ∃ (k : Option b.support) (j : ι) (n : ℤ), b.IsPos j ∧ 1 ≤ n ∧ P.root' j (f (z k)) = n ∧
      n < P.root' j (f x₀) ∧ (∀ i, b.IsPos i → 0 < P.root' i (f (z k))) ∧
      (∀ i (m : ℤ), b.IsPos i → P.root' i (f (z k)) = m → i = j ∧ m = n) ∧
      ∀ i (m : ℤ), (m < P.root' i (f x₀) → m ≤ P.root' i (f (z k))) ∧
        (P.root' i (f x₀) < m → P.root' i (f (z k)) ≤ m) := by
  have hf1 : f ≠ 1 := by rintro rfl; exact hfx₀ hx₀
  obtain ⟨k, j, n, hj, hn, hk⟩ := b.exists_affineSimpleRoot_eq_root'_apply_sub hf hf1 hx₀ hdom
  have hC : z k ∈ closedFundamentalAlcove P b :=
    (mem_closedFundamentalAlcove_iff_forall_affineSimpleRoot_nonneg b).mpr fun l ↦ by
      rcases eq_or_ne l k with rfl | h
      exacts [(hz0 l).ge, (hz k l h).le]
  have hC₀ := fundamentalAlcove_subset_closedFundamentalAlcove P b hx₀
  have hpos := fun i (hi : b.IsPos i) ↦
    b.root'_apply_pos_of_affineSimpleRoot_eq hf hx₀ hdom (by omega) hk (hz0 k) (hz k) hi
  refine ⟨k, j, n, hj, hn, by linarith [hk (z k), hz0 k], ?_, hpos, fun i m hi him ↦ ?_,
    fun i m ↦ ?_⟩
  · linarith [hk x₀, (mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos b).mp hx₀ k]
  · obtain ⟨i', m', h'⟩ := P.exists_root'_apply_eq_add_intCast_of_mem_affineWeylGroup hf i
    have h1 : P.root' i' (z k) = (m - m' : ℤ) := by rw [Int.cast_sub]; linarith [h' (z k)]
    have hinv (y : N) : f (f⁻¹ y) = y := by rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply]
    -- the affine functions `αᵢ - m` and `αⱼ - n` agree up to sign, so `αᵢ = ±αⱼ`
    have h2 : (∀ y, P.root' i y - m = P.root' j y - n) ∨
        ∀ y, P.root' i y - m = -(P.root' j y - n) := by
      refine (b.root'_sub_eq_affineSimpleRoot_or_eq_neg (hz0 k) (hz k) h1).imp ?_ ?_ <;>
      · intro h y
        have h3 := h (f⁻¹ y)
        have h4 := h' (f⁻¹ y)
        have h5 := hk (f⁻¹ y)
        rw [hinv] at h4 h5
        rw [Int.cast_sub] at h3
        linarith
    rcases h2 with h2 | h2
    · have h0 : (m : R) = n := by simpa using h2 0
      refine ⟨P.root.injective (P.toPerfPair.injective (LinearMap.ext fun y ↦ ?_)),
        by exact_mod_cast h0⟩
      have := h2 y
      simp only [root'] at this
      simpa [h0] using this
    · -- `αᵢ = -αⱼ` is impossible for positive roots, seen at the strictly dominant point `f x₀`
      have h0 : (m : R) = -n := by simpa [neg_eq_iff_eq_neg] using h2 0
      have := h2 (f x₀)
      linarith [root'_pos_of_isPos hdom hi, root'_pos_of_isPos hdom hj]
  · obtain ⟨i', m', h'⟩ := P.exists_root'_apply_eq_add_intCast_of_mem_affineWeylGroup hf i
    have hx := h' x₀
    have hy := h' (z k)
    constructor <;> intro h <;> by_contra! hlt
    · have : (i', m - m') ∈ P.separatingAffineRoots x₀ (z k) := by
        rw [mem_separatingAffineRoots, Int.cast_sub]
        constructor <;> linarith
      simp [separatingAffineRoots_eq_empty_of_mem_closedFundamentalAlcove hC₀ hC] at this
    · have : (i', m - m') ∈ P.separatingAffineRoots (z k) x₀ := by
        rw [mem_separatingAffineRoots, Int.cast_sub]
        constructor <;> linarith
      simp [separatingAffineRoots_eq_empty_of_mem_closedFundamentalAlcove hC hC₀] at this

omit [P.IsReduced] [P.IsIrreducible] in
/-- The value of a positive root at the image of a point `x` of the fundamental alcove under the
reflection in the affine wall `θ = 1` is positive. -/
theorem root'_affineCoreflection_highestRoot_pos {x : N} (hx : x ∈ fundamentalAlcove P b) {j : ι}
    (hj : b.IsPos j) : 0 < P.root' j (P.affineCoreflection b.highestRoot 1 x) := by
  have hx' := (mem_fundamentalAlcove P b).mp hx
  have h0 := root'_pos_of_isPos hx'.1 hj
  have hp : (0 : R) ≤ P.pairing j b.highestRoot := by
    rw [← P.algebraMap_pairingIn ℤ]
    rw [algebraMap_int_eq, eq_intCast]
    exact_mod_cast b.pairingIn_highestRoot_right_nonneg hj
  rw [affineCoreflection_apply_eq_sub, map_sub, map_smul, root'_coroot_eq_pairing, smul_eq_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx'.2.le) hp]

/-- A positive root other than the highest root is at most `1` at the image of a point `x` of the
fundamental alcove under the reflection in the affine wall `θ = 1`: that wall is the only hyperplane
between the two alcoves. -/
theorem root'_affineCoreflection_highestRoot_le_one {x : N} (hx : x ∈ fundamentalAlcove P b) {j : ι}
    (hj : b.IsPos j) (hne : j ≠ b.highestRoot) :
    P.root' j (P.affineCoreflection b.highestRoot 1 x) ≤ 1 := by
  have hx' := (mem_fundamentalAlcove P b).mp hx
  have hle := root'_le_root'_highestRoot (fun i hi ↦ (hx'.1 i hi).le) j
  rw [affineCoreflection_apply_eq_sub, map_sub, map_smul, root'_coroot_eq_pairing, smul_eq_mul,
    ← P.algebraMap_pairingIn ℤ]
  rcases b.pairingIn_highestRoot_right_eq_zero_or_eq_one hj hne with h | h
  · rw [h, map_zero, mul_zero, sub_zero]
    exact hle.trans hx'.2.le
  · rw [h, map_one, mul_one]
    linarith

end RootPairing.Base
