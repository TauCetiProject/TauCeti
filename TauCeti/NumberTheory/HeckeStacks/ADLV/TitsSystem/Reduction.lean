/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Bruhat.Exchange
public import TauCeti.NumberTheory.HeckeStacks.ADLV.TitsSystem.Basic

/-!
# Deligne–Lusztig reduction on points

Let `(I, N)` be a Tits system in a group `G` with Weyl group `W` and length `ℓ`, and let `σ` be an
automorphism of `G` preserving `I` and `N`. It induces an automorphism of `W`, also written `σ`
here, that permutes the simple reflections. This file compares the affine Deligne–Lusztig point
loci `X_w(b)` when `w` is changed by a simple reflection `s`, for all `b` at once.

Suppose `ℓ(s w) < ℓ(w)`. Then a point `q` of `X_w(b)` has a unique neighbour `p` at Weyl distance
`s` such that the Weyl distance from `p` to `bσ(q)` is `s w`: it is the projection of `bσ(q)` to
the panel of type `s` through `q`. The *reduction map* `q ↦ p` has the following properties.

* If `ℓ(s w σ(s)) = ℓ(w)`, it is a bijection from `X_w(b)` onto `X_{s w σ(s)}(b)`.
* If `ℓ(s w σ(s)) = ℓ(w) - 2`, its image is the disjoint union of `X_{s w σ(s)}(b)` and
  `X_{s w}(b)`. The fibre over a point `p` of the first locus consists of all points at Weyl
  distance `s` from `p`. The fibre over a point of the second locus consists of all of these points
  except one.

In the geometric setting the points at Weyl distance `s` from `p` form an affine line, namely the
panel, a projective line, without `p`. So the two fibres are the points of `𝔸¹` and of `𝔾ₘ`. This
is the set of points underlying the decomposition of `X_w(b)` into a closed and an open piece in the
reduction method of Deligne and Lusztig. It follows that `X_w(b)` is nonempty exactly when one of
`X_{s w}(b)` and `X_{s w σ(s)}(b)` is.

No finiteness, Lang type or topological hypothesis is needed, and `W` may be infinite.

## Main results

* `TauCeti.TitsSystem.mem_affineDeligneLusztigPoints_and_panelProj_eq_iff`: the fibres of the
  reduction map in terms of the Weyl distance.
* `TauCeti.TitsSystem.bijOn_panelProj`: the reduction map is a bijection when the length is
  preserved.
* `TauCeti.TitsSystem.nonempty_equiv_of_wordLength_eq`: `X_w(b)` and `X_{s w σ(s)}(b)` are in
  bijection whenever `s w σ(s)` and `w` have the same length.
* `TauCeti.TitsSystem.image_panelProj`: the image of the reduction map when the length drops by two.
* `TauCeti.TitsSystem.setOf_panelProj_eq_of_mem` and
  `TauCeti.TitsSystem.exists_setOf_panelProj_eq_diff_singleton`: the two kinds of fibres.
* `TauCeti.TitsSystem.affineDeligneLusztigPoints_nonempty_iff_of_wordLength_add_two`: the recursion
  for nonemptiness.

## References

* P. Deligne and G. Lusztig, *Representations of reductive groups over finite fields*, Ann. of
  Math. 103 (1976), 103–161, Theorem 1.6.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, Proposition 2.5.2 and Corollary 2.5.3.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Proposition 3.3.
-/

public section

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G) (σ : G ≃* G)
  (hB : T.subgroupB.map (σ : G →* G) = T.subgroupB)
  (hN : T.subgroupN.map (σ : G →* G) = T.subgroupN) (b : G)

local prefix:100 "ℓ " => T.simpleGenerators.wordLength

local notation "φ" => T.weylEquiv T σ hB hN

local notation "Φ" => T.twistedTranslation σ hB b

local notation "X" => T.affineDeligneLusztigPoints (σ : G →* G) b

/-! ### The reduction map -/

/-- The reduction map commutes with change of framing: left multiplication by `h` carries the
reduction map for `b` to the reduction map for the `σ`-conjugate `h b σ(h)⁻¹`. -/
theorem panelProj_twistedTranslation_twistedConj (s : T.WeylGroup) (h : G) (q : G ⧸ T.subgroupB) :
    T.panelProj s (h • q) (T.twistedTranslation σ hB (h * b * (σ h)⁻¹) (h • q)) =
      h • T.panelProj s q (Φ q) := by
  rw [twistedTranslation_twistedConj_smul, panelProj_smul_smul]

include hB in
/-- **The fibres of the reduction map.** Suppose that `s` shortens `w` on the left. A point `q`
lies in `X_w(b)` and is sent to `p` by the reduction map exactly when `q` is at Weyl distance `s`
from `p` and the Weyl distance from `p` to `bσ(q)` is `s w`. -/
theorem mem_affineDeligneLusztigPoints_and_panelProj_eq_iff {s : T.WeylGroup} (hs : s ∈ T.simple)
    {w : T.WeylGroup} (hw : ℓ (s * w) < ℓ w) {q p : G ⧸ T.subgroupB} :
    q ∈ X w ∧ T.panelProj s q (Φ q) = p ↔
      T.weylDist p q = s ∧ T.weylDist p (Φ q) = s * w := by
  rw [T.mem_affineDeligneLusztigPoints_iff_weylDist σ hB b, T.weylDist_eq_comm_of_mem_simple hs]
  constructor
  · rintro ⟨rfl, hp⟩
    exact (T.panelProj_eq_iff hs hw).mp hp
  · rintro ⟨hpq, hp⟩
    have hq : T.weylDist q (Φ q) = w := by
      rw [T.weylDist_eq_of_wordLength_lt hs hpq (by rwa [hp, T.simple_mul_simple_cancel_left hs]),
        hp, T.simple_mul_simple_cancel_left hs]
    exact ⟨hq, (T.panelProj_eq_iff hs (by rwa [hq])).mpr ⟨hpq, by rw [hp, hq]⟩⟩

include hB hN

/-- If `s` shortens `w` on the left, the reduction map sends the points of `X_w(b)` to points of
`X_{s w σ(s)}(b)` or of `X_{s w}(b)`. -/
theorem mapsTo_panelProj {s : T.WeylGroup} (hs : s ∈ T.simple) {w : T.WeylGroup}
    (hw : ℓ (s * w) < ℓ w) :
    Set.MapsTo (fun q ↦ T.panelProj s q (Φ q)) (X w) (X (s * w * φ s) ∪ X (s * w)) := by
  intro q hq
  obtain ⟨hp, hpq⟩ := (T.mem_affineDeligneLusztigPoints_and_panelProj_eq_iff σ hB b hs hw).mp
    ⟨hq, rfl⟩
  rw [Set.mem_union, T.mem_affineDeligneLusztigPoints_iff_weylDist σ hB b,
    T.mem_affineDeligneLusztigPoints_iff_weylDist σ hB b, ← hpq]
  exact T.weylDist_eq_or_eq_right ((T.weylEquiv_mem_simple_iff T σ hB hN).mpr hs)
    (by rw [T.weylDist_twistedTranslation σ hB hN, hp]) _

/-- If `σ(s)` shortens `v` on the right, then for every point `p` of `X_v(b)` there is exactly one
`q` at Weyl distance `s` from `p` such that the Weyl distance from `p` to `bσ(q)` is `v σ(s)`. -/
theorem existsUnique_weylDist_twistedTranslation_eq {s : T.WeylGroup} (hs : s ∈ T.simple)
    {v : T.WeylGroup} (hv : ℓ (v * φ s) < ℓ v) {p : G ⧸ T.subgroupB} (hp : p ∈ X v) :
    ∃! q, T.weylDist p q = s ∧ T.weylDist p (Φ q) = v * φ s := by
  have ht : φ s ∈ T.simple := (T.weylEquiv_mem_simple_iff T σ hB hN).mpr hs
  rw [T.mem_affineDeligneLusztigPoints_iff_weylDist σ hB b] at hp
  have key := T.existsUnique_weylDist_eq (p := Φ p) (r := p) ht (by
    rwa [← T.inv_weylDist, hp, ← T.wordLength_mul_simple_eq_wordLength_simple_mul_inv _ ht,
      Group.Generators.wordLength_inv])
  refine ((Φ).existsUnique_congr fun q ↦ ?_).mpr key
  rw [T.weylDist_twistedTranslation σ hB hN, (φ).injective.eq_iff,
    ← T.inv_weylDist p (Φ q), ← T.inv_weylDist p (Φ p), hp, inv_eq_iff_eq_inv, mul_inv_rev,
    inv_inv, T.inv_simple ht]

/-! ### The length-preserving case -/

/-- **Deligne–Lusztig reduction, length-preserving case.** If `ℓ(s w) < ℓ(w)` and
`ℓ(s w) < ℓ(s w σ(s))`, so that `s w σ(s)` has the same length as `w`, then the reduction map is a
bijection from `X_w(b)` onto `X_{s w σ(s)}(b)`. -/
theorem bijOn_panelProj {s : T.WeylGroup} (hs : s ∈ T.simple) {w : T.WeylGroup}
    (hw : ℓ (s * w) < ℓ w) (hw' : ℓ (s * w) < ℓ (s * w * φ s)) :
    Set.BijOn (fun q ↦ T.panelProj s q (Φ q)) (X w) (X (s * w * φ s)) := by
  have ht : φ s ∈ T.simple := (T.weylEquiv_mem_simple_iff T σ hB hN).mpr hs
  have hmaps : Set.MapsTo (fun q ↦ T.panelProj s q (Φ q)) (X w) (X (s * w * φ s)) := by
    intro q hq
    obtain ⟨hp, hpq⟩ := (T.mem_affineDeligneLusztigPoints_and_panelProj_eq_iff σ hB b hs hw).mp
      ⟨hq, rfl⟩
    rw [T.mem_affineDeligneLusztigPoints_iff_weylDist σ hB b, ← hpq]
    exact T.weylDist_eq_of_wordLength_lt_right ht
      (by rw [T.weylDist_twistedTranslation σ hB hN, hp]) (by rwa [hpq])
  have key {p : G ⧸ T.subgroupB} (hp : p ∈ X (s * w * φ s)) :
      ∃! q, q ∈ X w ∧ T.panelProj s q (Φ q) = p := by
    simp_rw [T.mem_affineDeligneLusztigPoints_and_panelProj_eq_iff σ hB b hs hw]
    have := T.existsUnique_weylDist_twistedTranslation_eq σ hB hN b hs
      (by rwa [T.simple_mul_simple_cancel_right _ ht]) hp
    rwa [T.simple_mul_simple_cancel_right _ ht] at this
  exact ⟨hmaps, fun q hq q' hq' h ↦ (key (hmaps hq')).unique ⟨hq, h⟩ ⟨hq', rfl⟩,
    fun p hp ↦ (key hp).exists⟩

/-- If a simple `σ`-conjugation `w ↦ s w σ(s)` preserves the length, then the loci `X_w(b)` and
`X_{s w σ(s)}(b)` are in bijection. -/
theorem nonempty_equiv_of_wordLength_eq {s : T.WeylGroup} (hs : s ∈ T.simple) {w : T.WeylGroup}
    (hw : ℓ (s * w * φ s) = ℓ w) : Nonempty (X w ≃ X (s * w * φ s)) := by
  have ht : φ s ∈ T.simple := (T.weylEquiv_mem_simple_iff T σ hB hN).mpr hs
  rcases (T.wordLength_simple_mul_ne hs w).lt_or_gt with h₁ | h₁
  · exact ⟨(T.bijOn_panelProj σ hB hN b hs h₁ (hw ▸ h₁)).equiv⟩
  have hv : s * (s * w * φ s) = w * φ s := by
    rw [mul_assoc, T.simple_mul_simple_cancel_left hs]
  rcases (T.wordLength_mul_simple_ne w ht).lt_or_gt with h₂ | h₂
  · -- Here `φ s` shortens `w` on the right, and the reduction map goes the other way.
    have := T.bijOn_panelProj σ hB hN b hs (w := s * w * φ s) (by rwa [hv, hw])
      (by rwa [hv, T.simple_mul_simple_cancel_right _ ht])
    rw [hv, T.simple_mul_simple_cancel_right _ ht] at this
    exact ⟨this.equiv.symm⟩
  · -- Here `s` and `φ s` both lengthen `w`, which forces `s w = w φ(s)`.
    have hsw : s * w = w * φ s := by
      refine T.simple_mul_eq_mul_simple_of_bruhatCell_mul_ne hs ht
        ((T.bruhatCell_mul_eq_iff_wordLength_lt hs w).mpr h₁) fun h ↦ ?_
      rw [T.bruhatCell_mul_eq_iff_wordLength_lt hs, ← mul_assoc, hw] at h
      exact h.not_gt h₂
    rw [hsw, T.simple_mul_simple_cancel_right _ ht]
    exact ⟨.refl _⟩

/-- A simple `σ`-conjugation `w ↦ s w σ(s)` that preserves the length preserves nonemptiness of
`X_w(b)`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_of_wordLength_eq {s : T.WeylGroup}
    (hs : s ∈ T.simple) {w : T.WeylGroup} (hw : ℓ (s * w * φ s) = ℓ w) :
    (X w).Nonempty ↔ (X (s * w * φ s)).Nonempty := by
  obtain ⟨e⟩ := T.nonempty_equiv_of_wordLength_eq σ hB hN b hs hw
  rw [← Set.nonempty_coe_sort, ← Set.nonempty_coe_sort]
  exact e.nonempty_congr

/-! ### The case where the length drops by two -/

private theorem wordLength_lt_of_add_two {s : T.WeylGroup} (hs : s ∈ T.simple) {w : T.WeylGroup}
    (hw : ℓ (s * w * φ s) + 2 = ℓ w) : ℓ (s * w) < ℓ w ∧ ℓ (s * w * φ s) < ℓ (s * w) := by
  have h₁ := T.wordLength_simple_mul hs w
  have h₂ := T.wordLength_mul_simple (s * w) ((T.weylEquiv_mem_simple_iff T σ hB hN).mpr hs)
  omega

/-- **Deligne–Lusztig reduction, closed piece.** Suppose `ℓ(s w σ(s)) = ℓ(w) - 2`. Over a point `p`
of `X_{s w σ(s)}(b)`, the fibre of the reduction map consists of all points at Weyl distance `s`
from `p`. In the geometric setting these are the points of an affine line. -/
theorem setOf_panelProj_eq_of_mem {s : T.WeylGroup} (hs : s ∈ T.simple) {w : T.WeylGroup}
    (hw : ℓ (s * w * φ s) + 2 = ℓ w) {p : G ⧸ T.subgroupB} (hp : p ∈ X (s * w * φ s)) :
    {q ∈ X w | T.panelProj s q (Φ q) = p} = {q | T.weylDist p q = s} := by
  have ht : φ s ∈ T.simple := (T.weylEquiv_mem_simple_iff T σ hB hN).mpr hs
  obtain ⟨h₁, h₂⟩ := T.wordLength_lt_of_add_two σ hB hN hs hw
  ext q
  refine (T.mem_affineDeligneLusztigPoints_and_panelProj_eq_iff σ hB b hs h₁).trans
    (and_iff_left_of_imp fun hq ↦ ?_)
  rw [T.mem_affineDeligneLusztigPoints_iff_weylDist σ hB b] at hp
  rw [T.weylDist_eq_of_wordLength_lt_right ht (q := Φ p), hp,
    T.simple_mul_simple_cancel_right _ ht]
  · rw [T.weylDist_twistedTranslation σ hB hN, (T.weylDist_eq_comm_of_mem_simple hs).mp hq]
  · rwa [hp, T.simple_mul_simple_cancel_right _ ht]

/-- **Deligne–Lusztig reduction, open piece.** Suppose `ℓ(s w σ(s)) = ℓ(w) - 2`. Over a point `p`
of `X_{s w}(b)`, the fibre of the reduction map consists of all points at Weyl distance `s` from
`p` except one. In the geometric setting these are the points of an affine line without a point. -/
theorem exists_setOf_panelProj_eq_diff_singleton {s : T.WeylGroup} (hs : s ∈ T.simple)
    {w : T.WeylGroup} (hw : ℓ (s * w * φ s) + 2 = ℓ w) {p : G ⧸ T.subgroupB}
    (hp : p ∈ X (s * w)) :
    ∃ q₀, T.weylDist p q₀ = s ∧
      {q ∈ X w | T.panelProj s q (Φ q) = p} = {q | T.weylDist p q = s} \ {q₀} := by
  have ht : φ s ∈ T.simple := (T.weylEquiv_mem_simple_iff T σ hB hN).mpr hs
  obtain ⟨h₁, h₂⟩ := T.wordLength_lt_of_add_two σ hB hN hs hw
  obtain ⟨q₀, ⟨hq₀, hq₀'⟩, huniq⟩ :=
    T.existsUnique_weylDist_twistedTranslation_eq σ hB hN b hs h₂ hp
  refine ⟨q₀, hq₀, Set.ext fun q ↦ ?_⟩
  refine (T.mem_affineDeligneLusztigPoints_and_panelProj_eq_iff σ hB b hs h₁).trans
    (and_congr_right fun hq ↦ ?_)
  rw [T.mem_affineDeligneLusztigPoints_iff_weylDist σ hB b] at hp
  rcases T.weylDist_eq_or_eq_right ht (p := Φ q) (q := Φ p)
    (by rw [T.weylDist_twistedTranslation σ hB hN, (T.weylDist_eq_comm_of_mem_simple hs).mp hq]) p
    with h | h <;> rw [hp] at h
  · refine iff_of_false (fun h' ↦ h₂.ne (congrArg _ (h.symm.trans h'))) fun h' ↦ ?_
    exact h' (huniq q ⟨hq, h⟩)
  · refine iff_of_true h ?_
    rintro rfl
    exact h₂.ne (congrArg _ (hq₀'.symm.trans h))

/-- If `ℓ(s w σ(s)) = ℓ(w) - 2`, the image of `X_w(b)` under the reduction map is the union of
`X_{s w σ(s)}(b)` and `X_{s w}(b)`. The union is disjoint by
`TauCeti.TitsSystem.existsUnique_mem_affineDeligneLusztigPoints`. -/
theorem image_panelProj {s : T.WeylGroup} (hs : s ∈ T.simple) {w : T.WeylGroup}
    (hw : ℓ (s * w * φ s) + 2 = ℓ w) :
    (fun q ↦ T.panelProj s q (Φ q)) '' X w = X (s * w * φ s) ∪ X (s * w) := by
  obtain ⟨h₁, -⟩ := T.wordLength_lt_of_add_two σ hB hN hs hw
  refine (T.mapsTo_panelProj σ hB hN b hs h₁).image_subset.antisymm ?_
  rintro p (hp | hp)
  · obtain ⟨q, hq⟩ := T.weylDist_surjective p s
    exact ⟨q, (T.setOf_panelProj_eq_of_mem σ hB hN b hs hw hp).ge hq⟩
  · obtain ⟨q₀, -, h⟩ := T.exists_setOf_panelProj_eq_diff_singleton σ hB hN b hs hw hp
    obtain ⟨q, hq⟩ := T.exists_weylDist_eq_and_ne hs p q₀
    exact ⟨q, h.ge hq⟩

/-- **The recursion for nonemptiness.** If `ℓ(s w σ(s)) = ℓ(w) - 2`, then `X_w(b)` is nonempty
exactly when `X_{s w}(b)` or `X_{s w σ(s)}(b)` is. -/
theorem affineDeligneLusztigPoints_nonempty_iff_of_wordLength_add_two {s : T.WeylGroup}
    (hs : s ∈ T.simple) {w : T.WeylGroup} (hw : ℓ (s * w * φ s) + 2 = ℓ w) :
    (X w).Nonempty ↔ (X (s * w)).Nonempty ∨ (X (s * w * φ s)).Nonempty := by
  rw [← Set.image_nonempty, T.image_panelProj σ hB hN b hs hw, Set.union_nonempty, or_comm]

end TauCeti.TitsSystem
