/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Alcove
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic
public import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice

/-!
# Points of the closed alcove are minimal in their affine Weyl orbits

Let `P` be a finite crystallographic root pairing over a linearly ordered field, with affine Weyl
group `W_aff` acting on the coweight space `N`, and let `x ∈ N` be a point at which every root takes
a value between `-1` and `1`. For the points of the closed fundamental alcove this holds. This file
proves that `x` is minimal in its orbit in two senses. For the canonical form `( , )` of `P`,
`(x, x) ≤ (f x, f x)` for every `f ∈ W_aff`. If `f x` is dominant for a base `b` and `x - f x` is a
nonnegative combination of the simple coroots, then `f x = x`. The root pairing need
not be irreducible, reduced or semisimple.

For the first statement, write an element `t` of the coroot lattice as a sum of as few coroots as
possible. Two of these coroots never make an obtuse angle, because their sum would be a coroot or
zero. So `(t, t)` is at least the sum of the `(γ, γ)` over the coroots `γ` in the sum, which is at
least `2 |(x, t)|`.

## Main results

* `RootPairing.corootForm_le_corootForm_apply_of_mem_affineWeylGroup`: `(x, x) ≤ (f x, f x)`.
* `RootPairing.Base.eq_of_mem_affineWeylGroup_of_sub_mem_hull`: no other dominant point of
  the orbit of `x` is below `x` in the order by the cone of the simple coroots.
* `RootPairing.eq_of_mem_affineWeylGroup_of_mem_closedFundamentalAlcove`: the case of a point `x` of
  the closed fundamental alcove of an irreducible reduced crystallographic root pairing.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, II.6.
-/

public section

open Set Submodule

namespace RootPairing

variable {ι K M N : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Mathlib's `RootPairing.rootForm_symmetric` for `P.CorootForm = P.flip.RootForm`. -/
private theorem corootForm_comm (x y : N) : P.CorootForm x y = P.CorootForm y x :=
  P.flip.rootForm_symmetric.eq x y

/-- Mathlib's `RootPairing.zero_le_rootForm` for `P.CorootForm = P.flip.RootForm`. -/
private theorem corootForm_self_nonneg (x : N) : 0 ≤ P.CorootForm x x :=
  P.flip.zero_le_rootForm x

/-- If no two members of a multiset make an obtuse angle, the norm of the sum is at least the sum of
the norms. -/
private theorem sum_corootForm_self_le (s : Multiset N)
    (h : ∀ c d, c ::ₘ {d} ≤ s → 0 ≤ P.CorootForm c d) :
    (s.map fun c ↦ P.CorootForm c c).sum ≤ P.CorootForm s.sum s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons c s ih =>
    have h1 := ih fun d e hde ↦ h d e (hde.trans (Multiset.le_cons_self s c))
    have h2 : 0 ≤ P.CorootForm c s.sum := by
      rw [map_multiset_sum]
      refine Multiset.sum_nonneg fun a ha ↦ ?_
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp ha
      exact h c d (Multiset.cons_le_cons c (Multiset.singleton_le.mpr hd))
    simp only [Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply]
    rw [P.corootForm_comm s.sum c]
    linarith

omit [Fintype ι] [LinearOrder K] [IsStrictOrderedRing K] in
/-- An element of the coroot lattice is a sum of coroots. -/
private theorem exists_multiset_sum_eq {t : N} (ht : t ∈ P.corootSpan ℤ) :
    ∃ s : Multiset N, (∀ c ∈ s, c ∈ range P.coroot) ∧ s.sum = t := by
  have hneg {c : N} (hc : c ∈ range P.coroot) : -c ∈ range P.coroot := by
    obtain ⟨i, rfl⟩ := hc
    exact ⟨P.reflectionPerm i i, by rw [coroot_reflectionPerm, coreflection_apply_self]⟩
  induction ht using Submodule.span_induction with
  | mem c hc => exact ⟨{c}, by simpa using hc, by simp⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add t u _ _ iht ihu =>
    obtain ⟨s, hs, rfl⟩ := iht
    obtain ⟨s', hs', rfl⟩ := ihu
    exact ⟨s + s', fun c hc ↦ (Multiset.mem_add.mp hc).elim (hs c) (hs' c), by simp⟩
  | smul n t _ iht =>
    obtain ⟨s, hs, rfl⟩ := iht
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨m • s, fun c hc ↦ hs c (Multiset.mem_of_mem_nsmul hc), by simp [Multiset.sum_nsmul]⟩
    · refine ⟨m • s.map (- ·), fun c hc ↦ ?_, by
        rw [Multiset.sum_nsmul, show (s.map (- ·)).sum = -s.sum by
          rw [Multiset.sum_map_neg, Multiset.map_id']]
        simp⟩
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_nsmul hc)
      exact hneg (hs d hd)

variable [P.IsCrystallographic]

/-- If two coroots make an obtuse angle, their sum is a coroot or zero. -/
private theorem coroot_add_coroot_mem_or_eq_zero {c d : N} (hc : c ∈ range P.coroot)
    (hd : d ∈ range P.coroot) (h : P.CorootForm c d < 0) :
    c + d ∈ range P.coroot ∨ c + d = 0 := by
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, rfl⟩ := hd
  refine or_iff_not_imp_right.mpr fun h0 ↦ ?_
  have h1 := P.two_mul_corootForm_coroot_apply i (P.coroot j)
  rw [root'_coroot_eq_pairing] at h1
  have h2 : P.pairing i j < 0 := by
    by_contra! hij
    linarith [mul_nonneg (P.corootForm_self_nonneg (P.coroot i)) hij]
  have h3 : P.flip.pairingIn ℤ j i < 0 := by
    have : ((P.flip.pairingIn ℤ j i : ℤ) : K) = P.pairing i j := by
      simpa using P.flip.algebraMap_pairingIn ℤ j i
    exact_mod_cast this ▸ h2
  rw [add_comm]
  exact P.flip.root_add_root_mem_of_pairingIn_neg h3 fun h4 ↦ h0 (by
    rw [show P.coroot j = -P.coroot i from h4, add_neg_cancel])

/-- **The key inequality**: `2 |(x, t)| ≤ (t, t)` for `t` in the coroot lattice, if every root is at
most `1` in absolute value at `x`. -/
private theorem abs_two_mul_corootForm_le {x t : N} (hx : ∀ i, |P.root' i x| ≤ 1)
    (ht : t ∈ P.corootSpan ℤ) : |2 * P.CorootForm t x| ≤ P.CorootForm t t := by
  classical
  have hex : ∃ n, ∃ s : Multiset N, s.card = n ∧ (∀ c ∈ s, c ∈ range P.coroot) ∧ s.sum = t :=
    let ⟨s, hs⟩ := P.exists_multiset_sum_eq ht
    ⟨_, s, rfl, hs⟩
  obtain ⟨s, hcard, hs, rfl⟩ := Nat.find_spec hex
  have hmin (s' : Multiset N) (h1 : ∀ c ∈ s', c ∈ range P.coroot) (h2 : s'.sum = s.sum) :
      s.card ≤ s'.card := hcard ▸ Nat.find_min' hex ⟨s', rfl, h1, h2⟩
  refine le_trans ?_ (P.sum_corootForm_self_le s fun c d hcd ↦ ?_)
  · -- Each coroot `γ` contributes `|2 (γ, x)| = (γ, γ) |⟨γ^∨, x⟩| ≤ (γ, γ)`.
    clear hcard hmin ht hex
    induction s using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      obtain ⟨i, rfl⟩ := hs c (Multiset.mem_cons_self c s)
      have h1 := ih fun d hd ↦ hs d (Multiset.mem_cons_of_mem hd)
      have h2 : |2 * P.CorootForm (P.coroot i) x| ≤ P.CorootForm (P.coroot i) (P.coroot i) := by
        rw [P.two_mul_corootForm_coroot_apply, abs_mul, abs_of_nonneg (P.corootForm_self_nonneg _)]
        exact mul_le_of_le_one_right (P.corootForm_self_nonneg _) (hx i)
      rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply,
        mul_add]
      exact (abs_add_le _ _).trans (add_le_add h2 h1)
  · -- Two coroots at an obtuse angle could be replaced by their sum.
    by_contra! hneg
    obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.mp hcd
    have hmem {e : N} (he : e ∈ s') : e ∈ range P.coroot :=
      hs e (Multiset.mem_add.mpr (.inr he))
    rcases P.coroot_add_coroot_mem_or_eq_zero (hs c (by simp)) (hs d (by simp)) hneg with h | h
    · have := hmin ((c + d) ::ₘ s') (fun e he ↦ by
        rcases Multiset.mem_cons.mp he with rfl | he
        exacts [h, hmem he]) (by simp [add_assoc])
      simp at this
    · have := hmin s' (fun e he ↦ hmem he) (by simp [← add_assoc, h])
      simp at this

/-- **A point at which every root is at most `1` in absolute value has minimal norm in its orbit
under the affine Weyl group**, for the canonical form. -/
theorem corootForm_le_corootForm_apply_of_mem_affineWeylGroup {f : N ≃ᵃ[K] N}
    (hf : f ∈ P.affineWeylGroup) {x : N} (hx : ∀ i, |P.root' i x| ≤ 1) :
    P.CorootForm x x ≤ P.CorootForm (f x) (f x) := by
  obtain ⟨hl, h0⟩ := P.mem_affineWeylGroup_iff.mp hf
  have hroot (i : ι) : |P.root' i (f.linear x)| ≤ 1 := by
    obtain ⟨j, hj⟩ := P.exists_root'_apply_eq_of_mem_closure_range_coreflection hl i
    rw [hj]
    exact hx j
  have hinv : P.CorootForm (f.linear x) (f.linear x) = P.CorootForm x x := by
    clear hroot hx
    generalize f.linear = g at hl
    induction hl using Subgroup.closure_induction generalizing x with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      exact P.flip.rootForm_reflection_reflection_apply i x x
    | one => rfl
    | mul g h _ _ hg hh => rw [mul_apply_eq_comp, hg, hh]
    | inv g _ hg =>
      have := hg (x := g⁻¹ x)
      rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at this
      exact this.symm
  have key := (abs_le.mp (P.abs_two_mul_corootForm_le hroot h0)).1
  rw [AffineEquiv.apply_eq_linear_add f x]
  simp only [map_add, LinearMap.add_apply]
  rw [hinv, P.corootForm_comm (f.linear x) (f 0)]
  linarith

omit [Fintype ι] in
/-- **If every root is at most `1` in absolute value at `x`, no other dominant point of the orbit of
`x` under the affine Weyl group is below `x`**: if `f x` is dominant and `x - f x` is a nonnegative
combination of the simple coroots, then `f x = x`. The bound on the roots
cannot be dropped: in rank one the reflection of the point with `⟨α, x⟩ = 3` in the wall
`⟨α, x⟩ = 2` has `⟨α, f x⟩ = 1`. -/
theorem Base.eq_of_mem_affineWeylGroup_of_sub_mem_hull [Finite ι] (b : P.Base)
    {f : N ≃ᵃ[K] N} (hf : f ∈ P.affineWeylGroup) {x : N} (hx : ∀ i, |P.root' i x| ≤ 1)
    (hdom : ∀ i ∈ b.support, 0 ≤ P.root' i (f x))
    (hle : x - f x ∈ PointedCone.hull K (P.coroot '' (b.support : Set ι))) : f x = x := by
  have := Fintype.ofFinite ι
  -- `(u, f x) ≥ 0` for `u = x - f x`, so `(x, x) = (f x, f x) + 2 (u, f x) + (u, u)` and
  -- `(x, x) ≤ (f x, f x)` give `(u, u) = 0`.
  have hpos : ∀ u ∈ PointedCone.hull K (P.coroot '' (b.support : Set ι)),
      0 ≤ P.CorootForm u (f x) := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨i, hi, rfl⟩ := hc
      linarith [P.two_mul_corootForm_coroot_apply i (f x),
        mul_nonneg (P.corootForm_self_nonneg (P.coroot i)) (hdom i hi)]
    | zero => simp
    | add u v _ _ hu hv => simpa using add_nonneg hu hv
    | smul a u _ hu =>
      change 0 ≤ P.CorootForm ((a : K) • u) (f x)
      rw [map_smul, LinearMap.smul_apply]
      exact mul_nonneg a.val_nonneg hu
  have h1 := P.corootForm_le_corootForm_apply_of_mem_affineWeylGroup hf hx
  have h2 := hpos _ hle
  have h3 := P.corootForm_comm x (f x)
  have h4 : P.CorootForm (x - f x) (x - f x) = 0 := by
    refine le_antisymm ?_ (P.corootForm_self_nonneg _)
    simp only [map_sub, LinearMap.sub_apply] at h2 ⊢
    linarith
  have hspan : x - f x ∈ P.corootSpan K :=
    Submodule.span_mono (image_subset_range _ _) (PointedCone.hull_le_span K _ hle)
  exact (sub_eq_zero.mp (P.flip.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero hspan h4)).symm

omit [Fintype ι] in
/-- **A point `x` of the closed fundamental alcove is minimal among the dominant points of its orbit
under the affine Weyl group**, for an irreducible reduced crystallographic root pairing: if `f x` is
dominant and `x - f x` is a nonnegative combination of the simple coroots, then `f x = x`. -/
theorem eq_of_mem_affineWeylGroup_of_mem_closedFundamentalAlcove [Finite ι] [Nonempty ι]
    [P.IsReduced] [P.IsIrreducible] {b : P.Base} {f : N ≃ᵃ[K] N} (hf : f ∈ P.affineWeylGroup)
    {x : N} (hx : x ∈ closedFundamentalAlcove P b) (hdom : ∀ i ∈ b.support, 0 ≤ P.root' i (f x))
    (hle : x - f x ∈ PointedCone.hull K (P.coroot '' (b.support : Set ι))) : f x = x := by
  let := P.indexNeg
  obtain ⟨hx0, hxθ⟩ := (mem_closedFundamentalAlcove ..).mp hx
  have hx1 (i : ι) : P.root' i x ≤ 1 := (root'_le_root'_highestRoot hx0 i).trans hxθ
  refine Base.eq_of_mem_affineWeylGroup_of_sub_mem_hull P b hf (fun i ↦ abs_le.mpr ⟨?_, hx1 i⟩)
    hdom hle
  have h := hx1 (-i)
  simp only [root', root_neg_index, map_neg, LinearMap.neg_apply] at h ⊢
  linarith

end RootPairing
