/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic

/-!
# The strong linkage order

Let `P` be a root pairing with base `b` over an ordered ring, `ρ` a weight and `r` a function
giving each root `β` a natural number `r_β`, the **level** of `β`. The affine reflections
`s_{β,n} ⬝ x = x - (⟨x + ρ, β^∨⟩ - n r_β) β`, for `n ∈ ℤ`, act on weights. A weight `y` is
**strongly linked** to `x`, written `y ↑ x` in the literature, if it is reached from `x` by a chain
of such reflections in positive roots, each of which lowers the weight or fixes it.

This is the order of the strong linkage principle. For `r_β = p` it is Jantzen's order for a
reductive group in characteristic `p`, and for `r_β = ℓ / gcd(ℓ, d_β)` it is the order for the
quantum group at a root of unity.

The main theorem, `RootPairing.Base.StronglyLinked.of_smul_eq`, compares the order with the Weyl
group, for `r` constant on its orbits. Let `x + ρ` be dominant and `w` in the Weyl group, and
reflect `w (x + ρ)` once, in a hyperplane `⟨u, β^∨⟩ = n r_β` with `0 ≤ n` and
`n r_β ≤ ⟨w (x + ρ), β^∨⟩`. If `y + ρ` is a conjugate of the result, for example the dominant one,
then `y` is strongly linked to `x`. This is the combinatorial step in the proof of the strong
linkage principle by induction on the highest weight: the weights which distinguish the cohomology
of `w ⬝ x` from that of `s w ⬝ x` are the `s_{β,n} ⬝ (w ⬝ x)` with `0 < n r_β < ⟨w ⬝ x + ρ, β^∨⟩`,
for the simple root `β` of `s`.

## Main definitions

* `RootPairing.Base.LinkageStep`: one reflection step from `x` down to `y`.
* `RootPairing.Base.StronglyLinked`: the reflexive transitive closure of the steps.

## Main results

* `RootPairing.Base.StronglyLinked.rootConeLE`: if `y ↑ x`, then `x - y` is a nonnegative
  combination of the simple roots.
* `RootPairing.Base.StronglyLinked.rootLE`: if `y ↑ x`, the pairing is crystallographic and `x + ρ`
  is integral on every coroot, then `x - y` is a sum of simple roots.
* `RootPairing.Base.StronglyLinked.antisymm`: strong linkage is a partial order.
* `RootPairing.Base.stronglyLinked_sub_smul_root`: `x - n r_β β ↑ x` for `β > 0` and `n ≥ 0`, over
  an Archimedean ring.
* `RootPairing.Base.StronglyLinked.of_smul_eq`: for `x + ρ` dominant, the conjugates under the Weyl
  group of one reflection of `w (x + ρ)` with `0 ≤ n` and `n r_β ≤ ⟨w (x + ρ), β^∨⟩` are strongly
  linked to `x`. The pairing is finite, reduced and crystallographic over an Archimedean ring, and
  `r` is constant on the orbits of the Weyl group on the roots.

## References

* J. C. Jantzen, *Representations of algebraic groups*, Part II, 6.1–6.9.
* H. H. Andersen, *The strong linkage principle for quantum groups at roots of 1*, J. Algebra 260
  (2003), §3.
-/

public section

open Set TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

section Defs

variable [LE R] [CharZero R] (b : P.Base) (r : ι → ℕ) (ρ : M)

/-- **One step of strong linkage**: `y = s_{β,n} ⬝ x = x - (⟨x + ρ, β^∨⟩ - n r_β) β` for a positive
root `β` and an integer `n` with `n r_β ≤ ⟨x + ρ, β^∨⟩`, so that `y` is `x` lowered by a
nonnegative multiple of `β`. -/
def LinkageStep (x y : M) : Prop :=
  ∃ i, b.IsPos i ∧ ∃ n : ℤ, (n : R) * r i ≤ P.coroot' i (x + ρ) ∧
    y = x - (P.coroot' i (x + ρ) - n * r i) • P.root i

/-- **Strong linkage** `y ↑ x`: a chain of linkage steps leads from `x` down to `y`. -/
def StronglyLinked (y x : M) : Prop := Relation.ReflTransGen (b.LinkageStep r ρ) x y

end Defs

section Basic

variable [LE R] [CharZero R] {b : P.Base} {r : ι → ℕ} {ρ : M}

/-- The defining property of a linkage step. -/
theorem linkageStep_iff {x y : M} :
    b.LinkageStep r ρ x y ↔ ∃ i, b.IsPos i ∧ ∃ n : ℤ, (n : R) * r i ≤ P.coroot' i (x + ρ) ∧
      y = x - (P.coroot' i (x + ρ) - n * r i) • P.root i := Iff.rfl

/-- Strong linkage is the reflexive transitive closure of the linkage steps. -/
theorem stronglyLinked_iff {x y : M} :
    b.StronglyLinked r ρ y x ↔ Relation.ReflTransGen (b.LinkageStep r ρ) x y := Iff.rfl

/-- A weight is strongly linked to itself. -/
@[simp, refl]
theorem StronglyLinked.refl (x : M) : b.StronglyLinked r ρ x x := Relation.ReflTransGen.refl

/-- Strong linkage is transitive. -/
@[trans]
theorem StronglyLinked.trans {x y z : M} (hzy : b.StronglyLinked r ρ z y)
    (hyx : b.StronglyLinked r ρ y x) : b.StronglyLinked r ρ z x :=
  Relation.ReflTransGen.trans hyx hzy

/-- A single step is a strong linkage. -/
theorem LinkageStep.stronglyLinked {x y : M} (h : b.LinkageStep r ρ x y) :
    b.StronglyLinked r ρ y x := Relation.ReflTransGen.single h

/-- **Induction on a strong linkage**, from the larger weight downwards. -/
@[elab_as_elim]
theorem StronglyLinked.induction_on {x y : M} {p : M → Prop} (h : b.StronglyLinked r ρ y x)
    (refl : p x) (step : ∀ y z, b.StronglyLinked r ρ y x → b.LinkageStep r ρ y z → p y → p z) :
    p y := by
  induction h with
  | refl => exact refl
  | tail hy hyz ih => exact step _ _ hy hyz ih

/-- Linkage steps commute with the translations by the weights on which every coroot vanishes. -/
theorem LinkageStep.add_right {x y χ : M} (h : b.LinkageStep r ρ x y)
    (hχ : ∀ i, P.coroot' i χ = 0) : b.LinkageStep r ρ (x + χ) (y + χ) := by
  obtain ⟨i, hi, n, hn, rfl⟩ := h
  have : P.coroot' i (x + χ + ρ) = P.coroot' i (x + ρ) := by
    rw [add_right_comm, map_add, hχ i, add_zero]
  exact ⟨i, hi, n, this ▸ hn, by rw [this]; abel⟩

/-- **Strong linkage commutes with the translations by the weights on which every coroot
vanishes**, the characters of the whole group. -/
theorem StronglyLinked.add_right {x y χ : M} (h : b.StronglyLinked r ρ y x)
    (hχ : ∀ i, P.coroot' i χ = 0) : b.StronglyLinked r ρ (y + χ) (x + χ) :=
  h.induction_on (.refl _) fun _ _ _ hyz ih ↦ (hyz.add_right hχ).stronglyLinked.trans ih

/-- If `y` is strongly linked to `x` and `x + ρ` is integral on every coroot, then so is `y + ρ`.
-/
theorem StronglyLinked.exists_intCast_eq [P.IsCrystallographic] {x y : M}
    (h : b.StronglyLinked r ρ y x) (hx : ∀ i, ∃ m : ℤ, P.coroot' i (x + ρ) = m) (i : ι) :
    ∃ m : ℤ, P.coroot' i (y + ρ) = m := by
  revert i
  refine h.induction_on hx fun y z _ hyz ih j ↦ ?_
  obtain ⟨i, -, n, -, rfl⟩ := hyz
  obtain ⟨a, ha⟩ := ih (P.reflectionPerm i j)
  have h := P.flip.root'_affineCoreflection_intCast i j (n * r i) (y + ρ)
  rw [P.flip.affineCoreflection_apply_eq_sub, flip_root', flip_root', flip_root', flip_coroot] at h
  refine ⟨a + P.flip.pairingIn ℤ j i * (n * r i), ?_⟩
  rw [sub_add_eq_add_sub, Int.cast_add, ← ha]
  exact_mod_cast h

end Basic

section Order

variable [PartialOrder R] [IsOrderedRing R] [CharZero R] {b : P.Base} {r : ι → ℕ} {ρ : M}

/-- **A weight strongly linked to `x` is at most `x`**: the difference is a nonnegative
combination of the simple roots. -/
theorem StronglyLinked.rootConeLE {x y : M} (h : b.StronglyLinked r ρ y x) :
    P.rootConeLE b y x := by
  refine h.induction_on (P.rootConeLE_refl b x) fun y z _ hyz ih ↦ P.rootConeLE_trans b ?_ ih
  obtain ⟨i, hi, n, hn, rfl⟩ := hyz
  rw [rootConeLE_iff_sub_mem_hull, sub_sub_cancel]
  exact PointedCone.smul_mem _ (sub_nonneg.mpr hn)
    (P.root_mem_hull_of_mem_posRoots b ((mem_posRoots P b i).mpr hi))

/-- **Strong linkage is antisymmetric.** -/
theorem StronglyLinked.antisymm {x y : M} (h : b.StronglyLinked r ρ y x)
    (h' : b.StronglyLinked r ρ x y) : y = x :=
  P.rootConeLE_antisymm b h.rootConeLE h'.rootConeLE

/-- **If `y` is strongly linked to `x` and `x + ρ` is integral on every coroot, then `y` is at most
`x` in the integral root order**: the difference is a sum of simple roots. -/
theorem StronglyLinked.rootLE [P.IsCrystallographic] {x y : M} (h : b.StronglyLinked r ρ y x)
    (hx : ∀ i, ∃ m : ℤ, P.coroot' i (x + ρ) = m) : P.rootLE b y x := by
  refine h.induction_on (P.rootLE_refl b x) fun y z hy hyz ih ↦ P.rootLE_trans b ?_ ih
  obtain ⟨i, hi, n, hn, rfl⟩ := hyz
  obtain ⟨a, ha⟩ := hy.exists_intCast_eq hx i
  rw [ha] at hn ⊢
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (a := a - n * r i)
    (sub_nonneg.mpr (by exact_mod_cast hn))
  have hk' : (a : R) - n * r i = (k : R) := by exact_mod_cast hk
  rw [rootLE_iff_sub_mem_posRootCone, sub_sub_cancel, hk', Nat.cast_smul_eq_nsmul]
  exact nsmul_mem (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b i).mpr hi)) _

end Order

/-! ### Dominant conjugates

We work with the shifted weights `u = x + ρ`, on which the Weyl group acts linearly, and with the
steps whose reflecting hyperplane `⟨u, β^∨⟩ = n r_β` has `n ≥ 0`. The weights reached from a
dominant `u` by these steps form a set stable under the Weyl group. -/

section Dominant

variable [LinearOrder R] [IsStrictOrderedRing R] {b : P.Base} {r : ι → ℕ} {ρ : M}

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The affine reflections of `P.flip`, which act on the weights of `P`. -/
private theorem flip_affineCoreflection_apply (i : ι) (c : R) (u : M) :
    P.flip.affineCoreflection i c u = u - (P.coroot' i u - c) • P.root i := by
  rw [P.flip.affineCoreflection_apply_eq_sub, flip_root', flip_coroot]

variable (b r) in
/-- A step in shifted weights: the affine reflection in a hyperplane `⟨u, β^∨⟩ = n r_β` with
`q n`. -/
private def Down (q : ℤ → Prop) (u v : M) : Prop :=
  ∃ i, b.IsPos i ∧ ∃ n : ℤ, q n ∧ (n : R) * r i ≤ P.coroot' i u ∧
    v = P.flip.affineCoreflection i (n * r i) u

private theorem stronglyLinked_of_down {q : ℤ → Prop} {x y : M}
    (h : Relation.ReflTransGen (b.Down r q) (x + ρ) (y + ρ)) : b.StronglyLinked r ρ y x := by
  have key : Relation.ReflTransGen (b.LinkageStep r ρ) (x + ρ - ρ) (y + ρ - ρ) :=
    Relation.ReflTransGen.lift (r := b.Down r q) (p := b.LinkageStep r ρ)
    (fun u ↦ u - ρ) (fun u v h ↦ by
    obtain ⟨i, hi, n, -, hn, rfl⟩ := h
    exact ⟨i, hi, n, by simpa using hn, by
      rw [flip_affineCoreflection_apply, sub_add_cancel, sub_right_comm]⟩) _ _ h
  rwa [add_sub_cancel_right, add_sub_cancel_right] at key

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Two reflections in parallel hyperplanes compose to a translation. -/
private theorem affineCoreflection_affineCoreflection (i : ι) (c d : R) (u : M) :
    P.flip.affineCoreflection i c (P.flip.affineCoreflection i d u) = u - (d - c) • P.root i := by
  have h := DFunLike.congr_fun (P.flip.affineCoreflection_mul_affineCoreflection i c d) u
  rw [AffineEquiv.constVAdd_apply, vadd_eq_add, ← neg_sub d c, neg_smul, neg_add_eq_sub,
    flip_coroot] at h
  exact h

/-- Two steps in the hyperplanes `m` and `m - n` translate by `-n r_β β`. -/
private theorem down_down {q : ℤ → Prop} {i : ι} (hi : b.IsPos i) {u : M} {m n : ℤ} (hm : q m)
    (hnm : q (m - n)) (h₁ : (m : R) * r i ≤ P.coroot' i u)
    (h₂ : P.coroot' i u ≤ (m + n) * r i) :
    Relation.ReflTransGen (b.Down r q) u (u - ((n : R) * r i) • P.root i) := by
  refine .head ⟨i, hi, m, hm, h₁, rfl⟩ (.single ⟨i, hi, m - n, hnm, ?_, ?_⟩)
  · rw [← flip_root', P.flip.root'_affineCoreflection_self, flip_root']
    push_cast
    linarith
  · rw [affineCoreflection_affineCoreflection, ← sub_mul, Int.cast_sub, sub_sub_cancel]

/-- Translation by `-n r_β β` is a chain of steps, in two hyperplanes `⟨u, β^∨⟩ = m r_β` and
`(m - n) r_β`. -/
private theorem down_translate [Archimedean R] {q : ℤ → Prop} {i : ι} (hi : b.IsPos i) {u : M}
    {n : ℤ} (hn : 0 ≤ n)
    (hq : ∀ m : ℤ, P.coroot' i u < (m + 1 : ℤ) * r i → q m ∧ q (m - n)) :
    Relation.ReflTransGen (b.Down r q) u (u - ((n : R) * r i) • P.root i) := by
  rcases hn.eq_or_lt with rfl | hn
  · simpa using Relation.ReflTransGen.refl
  rcases (r i).eq_zero_or_pos with h0 | h0
  · simpa [h0] using Relation.ReflTransGen.refl
  obtain ⟨m, ⟨h₁, h₂⟩, -⟩ := existsUnique_zsmul_near_of_pos
    (show (0 : R) < r i by exact_mod_cast h0) (P.coroot' i u)
  rw [zsmul_eq_mul] at h₁ h₂
  refine down_down hi (hq m h₂).1 (hq m h₂).2 h₁ (h₂.le.trans ?_)
  gcongr
  exact_mod_cast (by lia : m + 1 ≤ m + n)

/-- **The weights `x - n r_β β`, for `β > 0` and `n ≥ 0`, are strongly linked to `x`**, over an
Archimedean ring. Over `ℤ[t]` with `t` infinite this fails: in rank one, with `r = 1` and
`⟨x + ρ, β^∨⟩ = t`, the steps from `x` lead only to the values `2m - t`, `m ∈ ℤ`, and end there. -/
theorem stronglyLinked_sub_smul_root [Archimedean R] {i : ι} (hi : b.IsPos i) (n : ℕ) (x : M) :
    b.StronglyLinked r ρ (x - ((n : R) * r i) • P.root i) x := by
  refine stronglyLinked_of_down (q := fun _ ↦ True) ?_
  rw [sub_add_eq_add_sub]
  exact_mod_cast down_translate hi (n := n) (Int.natCast_nonneg n) fun _ _ ↦ ⟨trivial, trivial⟩

/-- The weights reached from a weight `x` on which the simple coroot `αⱼ^∨` is nonnegative are
stable under the simple reflection `sⱼ`. -/
private theorem reflTransGen_down_reflection [Archimedean R] [Finite ι] [P.IsCrystallographic]
    [P.IsReduced] (hr : ∀ i j, r (P.reflectionPerm i j) = r j) {j : ι} (hj : j ∈ b.support)
    {x u : M} (hx : 0 ≤ P.coroot' j x) (h : Relation.ReflTransGen (b.Down r (0 ≤ ·)) x u) :
    Relation.ReflTransGen (b.Down r (0 ≤ ·)) x (P.reflection j u) := by
  have hjpos := b.isPos_of_mem_support hj
  have h0 (v : M) : P.reflection j v = P.flip.affineCoreflection j ((0 : ℤ) * r j) v := by
    rw [Int.cast_zero, zero_mul, P.flip.affineCoreflection_zero,
      coreflection_eq_flip_reflection, RootPairing.flip_flip, LinearEquiv.coe_toAffineEquiv]
  induction h with
  | refl => exact .single ⟨j, hjpos, 0, le_rfl, by simpa, h0 x⟩
  | @tail u v hu huv ih =>
    obtain ⟨i, hi, n, hn0, hn, rfl⟩ := huv
    rcases eq_or_ne i j with rfl | hij
    · by_cases ha : P.coroot' i u ≤ 2 * (n * r i)
      · -- The new weight is dominant for `αᵢ`, so reflecting it is a further step.
        refine (hu.tail ⟨i, hi, n, hn0, hn, rfl⟩).tail ⟨i, hi, 0, le_rfl, ?_, h0 _⟩
        rwa [Int.cast_zero, zero_mul, ← flip_root', P.flip.root'_affineCoreflection_self,
          flip_root', sub_nonneg]
      · -- Otherwise the reflected weight is `u - n rᵢ αᵢ`, reached from `u` by two steps.
        have hv : P.reflection i (P.flip.affineCoreflection i (n * r i) u) =
            u - ((n : R) * r i) • P.root i := by
          rw [h0, affineCoreflection_affineCoreflection, Int.cast_zero, zero_mul, sub_zero]
        rw [hv]
        refine hu.trans (down_translate hi hn0 fun m hm ↦ ?_)
        have hlt : (2 * n : R) * r i < (m + 1 : ℤ) * r i := by linarith [not_le.mp ha]
        have := lt_of_mul_lt_mul_right hlt (Nat.cast_nonneg _)
        have h2 : 2 * n ≤ m := Int.lt_add_one_iff.mp (by exact_mod_cast this)
        exact ⟨by lia, by lia⟩
    · refine ih.tail ⟨P.reflectionPerm j i, hi.reflectionPerm hj hij, n, hn0, ?_, ?_⟩
      · rwa [hr, P.coroot'_reflection, P.reflectionPerm_self]
      · rw [flip_affineCoreflection_apply, flip_affineCoreflection_apply, map_sub, map_smul, hr,
          P.coroot'_reflection, P.reflectionPerm_self, P.root_reflectionPerm]

/-- **The weights reached from a dominant weight are stable under the Weyl group.** -/
private theorem reflTransGen_down_smul [Archimedean R] [Finite ι] [P.IsCrystallographic]
    [P.IsReduced] (hr : ∀ i j, r (P.reflectionPerm i j) = r j) {x : M}
    (hx : x ∈ dominantChamber P b) (w : P.weylGroup) {u : M}
    (h : Relation.ReflTransGen (b.Down r (0 ≤ ·)) x u) :
    Relation.ReflTransGen (b.Down r (0 ≤ ·)) x (w • u) := by
  obtain ⟨l, rfl⟩ := exists_wordProd_eq P b w
  induction l with
  | nil => simpa using h
  | cons j l ih =>
    rw [wordProd_cons, mul_smul]
    simpa using reflTransGen_down_reflection hr j.property
      ((mem_dominantChamber P b x).mp hx j j.property) ih

/-- **Strong linkage passes to conjugates under the Weyl group.** Let the root pairing be reduced
and crystallographic over an Archimedean ring, and let `r` be constant on the orbits of the Weyl
group on the roots. Let `x + ρ` be dominant, let `w` and `w'` be in the Weyl group, and reflect
`w (x + ρ)` in a hyperplane `⟨u, β^∨⟩ = n r_β` lying between it and its mirror image in the wall of
`β`, that is with `0 ≤ n r_β ≤ ⟨w (x + ρ), β^∨⟩`. If `y + ρ` is the image under `w'` of the result,
then `y` is strongly linked to `x`.

The case of interest is that of the `w'` for which `y + ρ` is dominant. The hypothesis on `n` cannot
be dropped: for the root system of rank one, `r = 5` and `⟨x + ρ, β^∨⟩ = 1`, reflecting `-1` at
`n = -1` gives `-9`, whose dominant conjugate `9` exceeds `1`. -/
theorem StronglyLinked.of_smul_eq [Archimedean R] [Finite ι] [P.IsCrystallographic]
    [P.IsReduced] (hr : ∀ i j, r (P.reflectionPerm i j) = r j) {x y : M}
    (hx : x + ρ ∈ dominantChamber P b) (w w' : P.weylGroup) {i : ι} {n : ℤ} (hn : 0 ≤ n)
    (hle : (n : R) * r i ≤ P.coroot' i (w • (x + ρ)))
    (hy : y + ρ = w' • (w • (x + ρ) -
      (P.coroot' i (w • (x + ρ)) - n * r i) • P.root i)) :
    b.StronglyLinked r ρ y x := by
  refine stronglyLinked_of_down (hy ▸ reflTransGen_down_smul hr hx w' ?_)
  have hw := reflTransGen_down_smul hr hx w .refl
  generalize w • (x + ρ) = u at hle hw ⊢
  let := P.indexNeg
  rcases IsPos.or_neg b i with hi | hi
  · exact hw.tail ⟨i, hi, n, hn, hle, (flip_affineCoreflection_apply i _ u).symm⟩
  · -- For a negative root, reflect `u` in the wall of `β`, step along `-β` and reflect back.
    have hroot : P.root (-i) = -P.root i := by rw [P.indexNeg_neg, P.root_reflectionPerm_self]
    have hval : P.coroot' (-i) (P.reflection i u) = P.coroot' i u := by
      rw [P.indexNeg_neg, P.coroot'_reflection, P.reflectionPerm_self]
    have hs (z : M) : weylGroup.ofIdx P i • z = P.reflection i z := by simp
    have hr' : r (-i) = r i := by rw [P.indexNeg_neg, hr]
    have hstep := (reflTransGen_down_smul hr hx (weylGroup.ofIdx P i) hw).tail
      ⟨-i, hi, n, hn, by rwa [hs, hval, hr'], rfl⟩
    have := reflTransGen_down_smul hr hx (weylGroup.ofIdx P i) hstep
    simpa only [hs, flip_affineCoreflection_apply, hval, hr', hroot, map_sub, map_smul, map_neg,
      P.reflection_apply_self, P.reflection_same, smul_neg, neg_neg] using this

end Dominant

end RootPairing.Base
