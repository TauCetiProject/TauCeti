/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.DoubleCoset.RelPosition
public import TauCeti.GroupTheory.TitsSystem.Isomorphism

import TauCeti.GroupTheory.Coxeter.Length
import TauCeti.GroupTheory.TitsSystem.Coxeter

/-!
# The Weyl distance on the cosets of a Tits system

Let `(B, N)` be a Tits system in a group `G` with Weyl group `W` and simple reflections `S`. By the
Bruhat decomposition, two cosets `gB` and `hB` determine an element of `W`: the index of the
Bruhat cell containing `g⁻¹ h`. This is their **Weyl distance** `δ(gB, hB)`. It is invariant
under `G`, it is `1` exactly on the diagonal, and it makes `G ⧸ B` the set of chambers of a
building. For a loop group and an Iwahori subgroup it is the relative position of two points of
the affine flag variety.

The multiplication rules for Bruhat cells become the axioms of a building. If `δ(p, q) = s` is a
simple reflection, then `δ(p, r)` is `s δ(q, r)` or `δ(q, r)`, and it is `s δ(q, r)` if this is the
longer element. If `s` shortens `δ(p, r)`, then exactly one `q` with `δ(p, q) = s` satisfies
`δ(q, r) = s δ(p, r)`. This `q` is the point nearest to `r` on the panel of type `s` through `p`,
and `TauCeti.TitsSystem.panelProj` is the resulting projection to the panel.

## Main declarations

* `TauCeti.TitsSystem.weylDist`: the Weyl distance on `G ⧸ B`.
* `TauCeti.TitsSystem.weylDist_eq_mk_iff_relPosition`: the Weyl distance is the index of Mathlib's
  relative position `DoubleCoset.relPosition` in the Bruhat decomposition.
* `TauCeti.TitsSystem.weylDist_eq_or_eq` and `TauCeti.TitsSystem.weylDist_eq_of_wordLength_lt`:
  the Weyl distance changes by at most a simple reflection when the first point moves in a panel.
  The versions ending in `_right` are for the second point.
* `TauCeti.TitsSystem.existsUnique_weylDist_eq`: the nearest point of a panel exists and is unique.
* `TauCeti.TitsSystem.existsUnique_weylDist_eq_of_wordLength_mul`: if `δ(p, q) = u v` and the
  lengths of `u` and `v` add, there is a unique `r` with `δ(p, r) = u` and `δ(r, q) = v`.
* `TauCeti.TitsSystem.isExactMul_of_wordLength_mul`: the same statement as exactness of the
  product of two double cosets of `B`.
* `TauCeti.TitsSystem.exists_weylDist_eq_and_ne`: a panel has at least three points.
* `TauCeti.TitsSystem.panelProj`: the projection to a panel.
* `TauCeti.TitsSystem.setOf_weylDist_eq_and_weylDist_eq`: if `s` shortens `δ(p, r)`, the points `q`
  with `δ(p, q) = s` and `δ(q, r) = δ(p, r)` are all points of the panel except `p` and the
  projection of `r`.
* `TauCeti.TitsSystem.setOf_weylDist_mk_eq`: the points at Weyl distance `w` from `gB` are the
  translate by `g` of `B w B / B`.
* `TauCeti.TitsSystem.weylDist_congrOfMapEq`: isomorphisms of groups with Tits systems preserve
  the Weyl distance.

## References

* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications* (2008), Definition 5.1 and
  §6.2 (Weyl distance and Tits systems), and §5.3 (projections).
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter IV, §2.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, §5 (the Weyl
  distance and its behaviour in a panel).
-/

public section

open scoped Pointwise

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G)

local prefix:100 "ℓ " => T.simpleGenerators.wordLength

/-- The **Weyl distance** `δ(gB, hB)` of two cosets of `B`: the element `w` of the Weyl group such
that `g⁻¹ h` lies in the Bruhat cell `B w B`. It is the index of the double coset
`DoubleCoset.relPosition` of `gB` and `hB` in the Bruhat decomposition. -/
noncomputable def weylDist (p q : G ⧸ T.subgroupB) : T.WeylGroup :=
  (T.existsUnique_mem_bruhatCell (DoubleCoset.relPosition p q).out).choose

/-- The Weyl distance of two cosets is the class of `n ∈ N` exactly when their relative position is
the double coset `B n B`. -/
theorem weylDist_eq_mk_iff_relPosition {p q : G ⧸ T.subgroupB} {n : T.subgroupN} :
    T.weylDist p q = QuotientGroup.mk n ↔
      DoubleCoset.relPosition p q = DoubleCoset.mk T.subgroupB T.subgroupB n := by
  have hspec := (T.existsUnique_mem_bruhatCell (DoubleCoset.relPosition p q).out).choose_spec
  have hout : (DoubleCoset.relPosition p q).out ∈ T.bruhatCell (QuotientGroup.mk n) ↔
      DoubleCoset.relPosition p q = DoubleCoset.mk T.subgroupB T.subgroupB n := by
    conv_rhs => rw [← DoubleCoset.out_eq' (DoubleCoset.relPosition p q), eq_comm, DoubleCoset.eq]
    simp only [bruhatCell_mk, DoubleCoset.mem_doubleCoset, SetLike.mem_coe]
  rw [← hout]
  exact ⟨fun h ↦ h ▸ hspec.1, fun h ↦ (hspec.2 _ h).symm⟩

/-- The Weyl distance of `gB` and `hB` is `w` exactly when `g⁻¹ h ∈ B w B`. -/
@[simp]
theorem weylDist_mk_eq_iff {g h : G} {w : T.WeylGroup} :
    T.weylDist g h = w ↔ g⁻¹ * h ∈ T.bruhatCell w := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [weylDist_eq_mk_iff_relPosition, DoubleCoset.relPosition_mk_mk_eq_mk_iff, bruhatCell_mk]

/-- The element `g⁻¹ h` lies in the Bruhat cell of the Weyl distance of `gB` and `hB`. -/
theorem inv_mul_mem_bruhatCell_weylDist (g h : G) : g⁻¹ * h ∈ T.bruhatCell (T.weylDist g h) :=
  T.weylDist_mk_eq_iff.mp rfl

/-- The Weyl distance of two points is `1` exactly when they are equal. -/
@[simp]
theorem weylDist_eq_one_iff {p q : G ⧸ T.subgroupB} : T.weylDist p q = 1 ↔ p = q := by
  induction p using QuotientGroup.induction_on with | _ g
  induction q using QuotientGroup.induction_on with | _ h
  rw [weylDist_mk_eq_iff, bruhatCell_one, SetLike.mem_coe, QuotientGroup.eq]

/-- The Weyl distance of a point to itself is `1`. -/
@[simp]
theorem weylDist_self (p : G ⧸ T.subgroupB) : T.weylDist p p = 1 :=
  T.weylDist_eq_one_iff.mpr rfl

/-- Exchanging the two points inverts the Weyl distance. -/
@[simp]
theorem inv_weylDist (p q : G ⧸ T.subgroupB) : (T.weylDist p q)⁻¹ = T.weylDist q p := by
  induction p using QuotientGroup.induction_on with | _ g
  induction q using QuotientGroup.induction_on with | _ h
  rw [eq_comm, weylDist_mk_eq_iff, ← inv_bruhatCell, Set.mem_inv]
  simpa using T.inv_mul_mem_bruhatCell_weylDist g h

/-- Being at Weyl distance a given simple reflection is a symmetric relation. -/
theorem weylDist_eq_comm_of_mem_simple {s : T.WeylGroup} (hs : s ∈ T.simple)
    {p q : G ⧸ T.subgroupB} : T.weylDist p q = s ↔ T.weylDist q p = s := by
  rw [← T.inv_weylDist q p, inv_eq_iff_eq_inv, T.inv_simple hs]

/-- The Weyl distance is invariant under left multiplication. -/
@[simp]
theorem weylDist_smul_smul (g : G) (p q : G ⧸ T.subgroupB) :
    T.weylDist (g • p) (g • q) = T.weylDist p q := by
  simp only [weylDist, DoubleCoset.relPosition_smul, inv_smul_smul]

/-- Every element of the Weyl group is the Weyl distance from a given point to some point. -/
theorem weylDist_surjective (p : G ⧸ T.subgroupB) : Function.Surjective (T.weylDist p) := by
  intro w
  induction p using QuotientGroup.induction_on with | _ g
  obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell w
  exact ⟨(g * n : G), T.weylDist_mk_eq_iff.mpr (by simpa using hn)⟩

/-- The points at Weyl distance `w` from `gB` are the translate by `g` of `B w B / B`. -/
theorem setOf_weylDist_mk_eq (g : G) (w : T.WeylGroup) :
    {q : G ⧸ T.subgroupB | T.weylDist g q = w} = g • (QuotientGroup.mk '' T.bruhatCell w) := by
  ext q
  induction q using QuotientGroup.induction_on with | _ h
  rw [Set.mem_ofPred_eq, weylDist_mk_eq_iff, Set.mem_smul_set_iff_inv_smul_mem,
    MulAction.Quotient.smul_coe, smul_eq_mul, ← Set.mem_preimage (f := QuotientGroup.mk),
    QuotientGroup.preimage_image_mk_eq_mul, T.bruhatCell_mul_subgroupB]

/-- An isomorphism of groups with Tits systems preserves the Weyl distance, up to the induced
isomorphism of Weyl groups. -/
@[simp]
theorem weylDist_congrOfMapEq {H : Type*} [Group H] (T' : TitsSystem H) (F : G ≃* H)
    (hB : T.subgroupB.map (F : G →* H) = T'.subgroupB)
    (hN : T.subgroupN.map (F : G →* H) = T'.subgroupN) (p q : G ⧸ T.subgroupB) :
    T'.weylDist (QuotientGroup.congrOfMapEq F hB p) (QuotientGroup.congrOfMapEq F hB q) =
      T.weylEquiv T' F hB hN (T.weylDist p q) := by
  induction p using QuotientGroup.induction_on with | _ g
  induction q using QuotientGroup.induction_on with | _ h
  rw [QuotientGroup.congrOfMapEq_mk, QuotientGroup.congrOfMapEq_mk, weylDist_mk_eq_iff,
    ← map_inv, ← map_mul, apply_mem_bruhatCell_weylEquiv_iff]
  exact T.inv_mul_mem_bruhatCell_weylDist g h

/-! ### Moving a point in a panel -/

private theorem exists_mul_mem_bruhatCell_weylDist (p q r : G ⧸ T.subgroupB) :
    ∃ x ∈ T.bruhatCell (T.weylDist p q), ∃ y ∈ T.bruhatCell (T.weylDist q r),
      x * y ∈ T.bruhatCell (T.weylDist p r) := by
  induction p using QuotientGroup.induction_on with | _ x
  induction q using QuotientGroup.induction_on with | _ y
  induction r using QuotientGroup.induction_on with | _ z
  exact ⟨_, T.inv_mul_mem_bruhatCell_weylDist x y, _, T.inv_mul_mem_bruhatCell_weylDist y z, by
    simpa [mul_assoc] using T.inv_mul_mem_bruhatCell_weylDist x z⟩

/-- If `p` and `q` are at Weyl distance a simple reflection `s`, then the distances `δ(p, r)` and
`δ(q, r)` agree up to left multiplication by `s`. -/
theorem weylDist_eq_or_eq {s : T.WeylGroup} (hs : s ∈ T.simple) {p q : G ⧸ T.subgroupB}
    (hpq : T.weylDist p q = s) (r : G ⧸ T.subgroupB) :
    T.weylDist p r = s * T.weylDist q r ∨ T.weylDist p r = T.weylDist q r := by
  obtain ⟨x, hx, y, hy, hxy⟩ := T.exists_mul_mem_bruhatCell_weylDist p q r
  rw [hpq] at hx
  exact (T.bruhatCell_mul_subset_union_of_mem_simple hs _ (Set.mul_mem_mul hx hy)).imp
    (T.eq_of_mem_bruhatCell_of_mem hxy) (T.eq_of_mem_bruhatCell_of_mem hxy)

/-- If `p` and `q` are at Weyl distance a simple reflection `s` that lengthens `δ(q, r)`, then
`δ(p, r) = s δ(q, r)`. -/
theorem weylDist_eq_of_wordLength_lt {s : T.WeylGroup} (hs : s ∈ T.simple)
    {p q r : G ⧸ T.subgroupB} (hpq : T.weylDist p q = s)
    (h : ℓ T.weylDist q r < ℓ (s * T.weylDist q r)) :
    T.weylDist p r = s * T.weylDist q r := by
  obtain ⟨x, hx, y, hy, hxy⟩ := T.exists_mul_mem_bruhatCell_weylDist p q r
  rw [hpq] at hx
  refine T.eq_of_mem_bruhatCell_of_mem hxy ?_
  rw [← T.bruhatCell_mul_eq_of_wordLength_le hs h.le]
  exact Set.mul_mem_mul hx hy

/-- If `p` and `q` are at Weyl distance a simple reflection `s`, then the distances `δ(r, p)` and
`δ(r, q)` agree up to right multiplication by `s`. -/
theorem weylDist_eq_or_eq_right {s : T.WeylGroup} (hs : s ∈ T.simple) {p q : G ⧸ T.subgroupB}
    (hpq : T.weylDist p q = s) (r : G ⧸ T.subgroupB) :
    T.weylDist r p = T.weylDist r q * s ∨ T.weylDist r p = T.weylDist r q := by
  rw [← T.inv_weylDist p r, ← T.inv_weylDist q r]
  exact (T.weylDist_eq_or_eq hs hpq r).imp
    (fun h ↦ by rw [h, mul_inv_rev, T.inv_simple hs]) (congrArg _)

/-- If `p` and `q` are at Weyl distance a simple reflection `s` that lengthens `δ(r, q)` on the
right, then `δ(r, p) = δ(r, q) s`. -/
theorem weylDist_eq_of_wordLength_lt_right {s : T.WeylGroup} (hs : s ∈ T.simple)
    {p q r : G ⧸ T.subgroupB} (hpq : T.weylDist p q = s)
    (h : ℓ T.weylDist r q < ℓ (T.weylDist r q * s)) :
    T.weylDist r p = T.weylDist r q * s := by
  rw [T.wordLength_mul_simple_eq_wordLength_simple_mul_inv _ hs, T.inv_weylDist,
    ← Group.Generators.wordLength_inv, T.inv_weylDist] at h
  rw [← T.inv_weylDist p r, T.weylDist_eq_of_wordLength_lt hs hpq h, mul_inv_rev,
    T.inv_weylDist, T.inv_simple hs]

/-- If the simple reflection `s` shortens `δ(p, r)`, there is exactly one point `q` at Weyl
distance `s` from `p` with `δ(q, r) = s δ(p, r)`. -/
theorem existsUnique_weylDist_eq {s : T.WeylGroup} (hs : s ∈ T.simple) {p r : G ⧸ T.subgroupB}
    (h : ℓ (s * T.weylDist p r) < ℓ T.weylDist p r) :
    ∃! q, T.weylDist p q = s ∧ T.weylDist q r = s * T.weylDist p r := by
  refine existsUnique_of_exists_of_unique ?_ fun q q' ⟨hq, hqr⟩ ⟨hq', hqr'⟩ ↦ ?_
  · induction p using QuotientGroup.induction_on with | _ x
    induction r using QuotientGroup.induction_on with | _ z
    have hmem := T.inv_mul_mem_bruhatCell_weylDist x z
    rw [← T.simple_mul_simple_cancel_left hs (T.weylDist x z)] at hmem
    obtain ⟨a, ha, b, hb, hab⟩ := T.subset_bruhatCell_mul_of_mem_simple hs _ hmem
    refine ⟨(x * a : G), T.weylDist_mk_eq_iff.mpr (by simpa using ha),
      T.weylDist_mk_eq_iff.mpr ?_⟩
    rwa [mul_inv_rev, mul_assoc, ← hab, inv_mul_cancel_left]
  · -- If `q ≠ q'`, then they are at distance `s`, so one of them is farther from `r`.
    rcases T.weylDist_eq_or_eq hs ((T.weylDist_eq_comm_of_mem_simple hs).mp hq) q' with h' | h'
    · rwa [hq', T.simple_mul_simple_self hs, weylDist_eq_one_iff] at h'
    · have := T.weylDist_eq_of_wordLength_lt hs (h'.trans hq') (r := r)
        (by rwa [hqr', T.simple_mul_simple_cancel_left hs])
      rw [hqr, hqr', T.simple_mul_simple_cancel_left hs] at this
      exact absurd (congrArg _ this) h.ne

/-! ### Intermediate points -/

/-- If the lengths of `δ(p, r) = u` and `δ(r, q) = v` add up to that of `u v`, then
`δ(p, q) = u v`. -/
theorem weylDist_eq_mul_of_wordLength_mul {u v : T.WeylGroup} (h : ℓ (u * v) = ℓ u + ℓ v)
    {p q r : G ⧸ T.subgroupB} (hu : T.weylDist p r = u) (hv : T.weylDist r q = v) :
    T.weylDist p q = u * v := by
  subst hu hv
  obtain ⟨x, hx, y, hy, hxy⟩ := T.exists_mul_mem_bruhatCell_weylDist p r q
  refine T.eq_of_mem_bruhatCell_of_mem hxy ?_
  rw [← T.bruhatCell_mul_eq_of_wordLength_mul h]
  exact Set.mul_mem_mul hx hy

/-- **Intermediate points along a reduced factorization exist and are unique.** If the lengths of
`u` and `v` add up to that of `u v` and `δ(p, q) = u v`, there is exactly one point `r` with
`δ(p, r) = u` and `δ(r, q) = v`. -/
theorem existsUnique_weylDist_eq_of_wordLength_mul {u v : T.WeylGroup}
    (h : ℓ (u * v) = ℓ u + ℓ v) {p q : G ⧸ T.subgroupB} (hpq : T.weylDist p q = u * v) :
    ∃! r, T.weylDist p r = u ∧ T.weylDist r q = v := by
  induction u using T.coxeterSystem.induction_on_simple_mul generalizing p with
  | one =>
    refine ⟨p, ⟨T.weylDist_self p, by rwa [one_mul] at hpq⟩, fun r hr ↦ ?_⟩
    exact (T.weylDist_eq_one_iff.mp hr.1).symm
  | simple_mul i u hu ih =>
    obtain ⟨s, hs⟩ := i
    simp only [coxeterSystem_simple, coxeterSystem_length] at hu h hpq ⊢
    have h₁ := T.wordLength_simple_mul_le hs (u * v)
    have h₂ := Group.Generators.wordLength_mul_le T.simpleGenerators u v
    rw [mul_assoc] at h hpq
    have huv : ℓ (u * v) = ℓ u + ℓ v := by omega
    -- The first step is the unique point `p'` nearest to `q` on the panel of type `s`.
    obtain ⟨p', ⟨hp', hp'q⟩, hp'u⟩ := T.existsUnique_weylDist_eq hs (p := p) (r := q)
      (by rw [hpq, T.simple_mul_simple_cancel_left hs]; omega)
    rw [hpq, T.simple_mul_simple_cancel_left hs] at hp'q
    obtain ⟨r, ⟨hr, hrq⟩, hru⟩ := ih huv hp'q
    refine ⟨r, ⟨?_, hrq⟩, fun r' ⟨hr', hr'q⟩ ↦ ?_⟩
    · rw [T.weylDist_eq_of_wordLength_lt hs hp' (by rw [hr]; omega), hr]
    · -- The point nearest to `r'` on that panel is nearest to `q` too, so it is `p'`.
      obtain ⟨p'', ⟨hp'', hp''r⟩, -⟩ := T.existsUnique_weylDist_eq hs (p := p) (r := r')
        (by rw [hr', T.simple_mul_simple_cancel_left hs]; omega)
      rw [hr', T.simple_mul_simple_cancel_left hs] at hp''r
      obtain rfl := hp'u p'' ⟨hp'', by
        rw [T.weylDist_eq_mul_of_wordLength_mul huv hp''r hr'q, hpq,
          T.simple_mul_simple_cancel_left hs]⟩
      exact hru r' ⟨hp''r, hr'q⟩

/-- **Where lengths add, products of double cosets of `B` are exact.** If the lengths of the classes
of `n, m ∈ N` in the Weyl group add up to that of the class of `n m`, then
`(B n B)(B m B) = B n m B`, and the factorizations are unique up to the action of `B`. -/
theorem isExactMul_of_wordLength_mul {n m : T.subgroupN}
    (h : ℓ (QuotientGroup.mk n * QuotientGroup.mk m : T.WeylGroup) =
      ℓ (QuotientGroup.mk n : T.WeylGroup) + ℓ (QuotientGroup.mk m : T.WeylGroup)) :
    DoubleCoset.IsExactMul T.subgroupB (n : G) m where
  mul_subset := by
    have := (T.bruhatCell_mul_eq_of_wordLength_mul h).subset
    rwa [← QuotientGroup.mk_mul, bruhatCell_mk, bruhatCell_mk, bruhatCell_mk,
      Subgroup.coe_mul] at this
  conj_mem x hx hxm := by
    -- Both `nB` and `x⁻¹nB` are intermediate points between `B` and `nmB`.
    have hn : ((1 : G)⁻¹ * n : G) ∈ T.bruhatCell (QuotientGroup.mk n) := by
      rw [bruhatCell_mk, inv_one, one_mul]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    have hm : ((n : G)⁻¹ * (n * m) : G) ∈ T.bruhatCell (QuotientGroup.mk m) := by
      rw [bruhatCell_mk, inv_mul_cancel_left]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    have hxn : ((1 : G)⁻¹ * (x⁻¹ * n) : G) ∈ T.bruhatCell (QuotientGroup.mk n) := by
      rw [bruhatCell_mk, inv_one, one_mul]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨x⁻¹, inv_mem hx, 1, one_mem _, by simp⟩
    have hxm' : ((x⁻¹ * n : G)⁻¹ * (n * m) : G) ∈ T.bruhatCell (QuotientGroup.mk m) := by
      rw [bruhatCell_mk]
      simpa [mul_assoc] using hxm
    rw [← weylDist_mk_eq_iff] at hn hm hxn hxm'
    have := (T.existsUnique_weylDist_eq_of_wordLength_mul h
      (T.weylDist_eq_mul_of_wordLength_mul h hn hm)).unique ⟨hxn, hxm'⟩ ⟨hn, hm⟩
    simpa [mul_assoc] using QuotientGroup.eq.mp this

/-- A panel has at least three points: there is a point at Weyl distance the simple reflection
`s` from `p` and different from a given point `r`. -/
theorem exists_weylDist_eq_and_ne {s : T.WeylGroup} (hs : s ∈ T.simple) (p r : G ⧸ T.subgroupB) :
    ∃ q, T.weylDist p q = s ∧ q ≠ r := by
  -- The square of the cell of `s` contains that cell, which gives two points at distance `s` from
  -- `p` and from each other.
  induction p using QuotientGroup.induction_on with | _ g
  obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell s
  obtain ⟨a, ha, b, hb, hab⟩ : (n : G) ∈ T.bruhatCell s * T.bruhatCell s := by
    rw [T.bruhatCell_mul_self_eq_union_of_mem_simple hs]
    exact .inr hn
  have hne : ((g * a : G) : G ⧸ T.subgroupB) ≠ (g * n : G) := by
    have h : T.weylDist (g * a : G) (g * n : G) = s :=
      T.weylDist_mk_eq_iff.mpr (by simpa [mul_assoc, ← hab] using hb)
    exact fun h' ↦ T.simple_ne_one hs (h ▸ T.weylDist_eq_one_iff.mpr h')
  by_cases hr : ((g * a : G) : G ⧸ T.subgroupB) = r
  · exact ⟨(g * n : G), T.weylDist_mk_eq_iff.mpr (by simpa using hn), hr ▸ hne.symm⟩
  · exact ⟨(g * a : G), T.weylDist_mk_eq_iff.mpr (by simpa using ha), hr⟩

/-! ### The projection to a panel -/

open Classical in
/-- For a simple reflection `s`, the projection of `r` to the panel of type `s` through `p`, that
is, the point nearest to `r` among `p` and the points at Weyl distance `s` from `p`. If `s` is a
simple reflection that shortens `δ(p, r)`, it is the point `q` with `δ(p, q) = s` and
`δ(q, r) = s δ(p, r)`; otherwise (including when `s` is not simple) it is `p`. -/
noncomputable def panelProj (s : T.WeylGroup) (p r : G ⧸ T.subgroupB) : G ⧸ T.subgroupB :=
  if h : s ∈ T.simple ∧ ℓ (s * T.weylDist p r) < ℓ T.weylDist p r then
    (T.existsUnique_weylDist_eq h.1 h.2).choose
  else p

section PanelProj

variable {s : T.WeylGroup} {p q r : G ⧸ T.subgroupB}

/-- If `s` is not a simple reflection that shortens `δ(p, r)`, then
`TauCeti.TitsSystem.panelProj` sends `r` to `p`. This includes the case where `s` is not simple. -/
theorem panelProj_eq_self (h : s ∈ T.simple → ℓ T.weylDist p r ≤ ℓ (s * T.weylDist p r)) :
    T.panelProj s p r = p :=
  dite_eq_right fun h' ↦ h'.2.not_ge (h h'.1)

/-- If the simple reflection `s` shortens `δ(p, r)`, the projection of `r` to the panel of type `s`
through `p` is the unique point `q` with `δ(p, q) = s` and `δ(q, r) = s δ(p, r)`. -/
theorem panelProj_eq_iff (hs : s ∈ T.simple)
    (h : ℓ (s * T.weylDist p r) < ℓ T.weylDist p r) :
    T.panelProj s p r = q ↔ T.weylDist p q = s ∧ T.weylDist q r = s * T.weylDist p r := by
  have hspec := (T.existsUnique_weylDist_eq hs h).choose_spec
  rw [panelProj, dite_eq_left ⟨hs, h⟩]
  exact ⟨fun hq ↦ hq ▸ hspec.1, fun hq ↦ (hspec.2 q hq).symm⟩

/-- If the simple reflection `s` shortens `δ(p, r)`, the projection of `r` to the panel of type `s`
through `p` is at Weyl distance `s` from `p`. -/
theorem weylDist_panelProj_right (hs : s ∈ T.simple)
    (h : ℓ (s * T.weylDist p r) < ℓ T.weylDist p r) :
    T.weylDist p (T.panelProj s p r) = s :=
  ((T.panelProj_eq_iff hs h).mp rfl).1

/-- If the simple reflection `s` shortens `δ(p, r)`, the projection `q` of `r` to the panel of type
`s` through `p` satisfies `δ(q, r) = s δ(p, r)`. -/
theorem weylDist_panelProj_left (hs : s ∈ T.simple)
    (h : ℓ (s * T.weylDist p r) < ℓ T.weylDist p r) :
    T.weylDist (T.panelProj s p r) r = s * T.weylDist p r :=
  ((T.panelProj_eq_iff hs h).mp rfl).2

/-- If the simple reflection `s` shortens `δ(p, r)`, a point `q` with `δ(p, q) = s` is as far from
`r` as `p` is, unless it is the projection of `r` to the panel. -/
theorem weylDist_eq_iff_ne_panelProj (hs : s ∈ T.simple)
    (h : ℓ (s * T.weylDist p r) < ℓ T.weylDist p r) (hq : T.weylDist p q = s) :
    T.weylDist q r = T.weylDist p r ↔ q ≠ T.panelProj s p r := by
  rw [ne_comm, Ne, T.panelProj_eq_iff hs h]
  refine ⟨fun hqr ⟨_, h'⟩ ↦ h.ne (by rw [← h', hqr]), fun hne ↦ ?_⟩
  exact (T.weylDist_eq_or_eq hs ((T.weylDist_eq_comm_of_mem_simple hs).mp hq) r).resolve_left
    fun h' ↦ hne ⟨hq, h'⟩

/-- If the simple reflection `s` shortens `δ(p, r)`, the points `q` with `δ(p, q) = s` and
`δ(q, r) = δ(p, r)` are all points at Weyl distance `s` from `p` except the projection of `r`. -/
theorem setOf_weylDist_eq_and_weylDist_eq (hs : s ∈ T.simple)
    (h : ℓ (s * T.weylDist p r) < ℓ T.weylDist p r) :
    {q | T.weylDist p q = s ∧ T.weylDist q r = T.weylDist p r} =
      {q | T.weylDist p q = s} \ {T.panelProj s p r} :=
  Set.ext fun _ ↦ and_congr_right (T.weylDist_eq_iff_ne_panelProj hs h)

/-- The projection to a panel commutes with left multiplication. -/
@[simp]
theorem panelProj_smul_smul (g : G) :
    T.panelProj s (g • p) (g • r) = g • T.panelProj s p r := by
  by_cases h : s ∈ T.simple → ℓ T.weylDist p r ≤ ℓ (s * T.weylDist p r)
  · rw [T.panelProj_eq_self h, T.panelProj_eq_self (by simpa using h)]
  · push Not at h
    rw [T.panelProj_eq_iff h.1 (by simpa using h.2)]
    simp [T.weylDist_panelProj_right h.1 h.2, T.weylDist_panelProj_left h.1 h.2]

end PanelProj

end TauCeti.TitsSystem
