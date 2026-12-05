/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InvariantForm.RootPlane.RootPairing
public import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# Each real root of a compact Lie algebra has a single root plane

Let `B` be a positive definite invariant form on a Lie algebra `L`, the Lie algebra of a compact
Lie group for instance, and let `t` be a subspace of `L` containing every element commuting with
it, such as a maximal commutative subspace. A **root pair** of `t` with root `α` is a pair `x, y`
that every `H ∈ t` rotates by the angle `α(H)`: `⁅H, x⁆ = α(H) y` and `⁅H, y⁆ = -α(H) x`. These
are the bases `v, J v` of the real root planes `TauCeti.IsRootPlane B t α E J`. This file proves
that **a real root has multiplicity one**: if `x ≠ 0, y` is a root pair with root `α ≠ 0`, every
root pair `u, w` with the same root which is `B`-orthogonal to `x` and `y` is zero
(`LinearMap.BilinForm.eq_zero_of_lie_eq_smul_smul_of_apply_eq_zero`).

The argument is real and needs no complexification.

* The brackets `A = ⁅x, u⁆ + ⁅y, w⁆` and `C = ⁅x, w⁆ - ⁅y, u⁆` commute with `t`, so they lie in
  `t`. Invariance gives `B(H, A) = α(H) (B(y, u) - B(x, w))` and
  `B(H, C) = α(H) (B(y, w) + B(x, u))` for `H ∈ t`, which vanish by orthogonality; taking `H = A`
  and `H = C` shows `A = C = 0`.
* The bracket `K = ⁅x, y⁆` lies in `t` and `α(K) > 0`
  (`LinearMap.BilinForm.lieInvariant.root_apply_lie_pos_of_lie_eq_smul`). By the Jacobi identity
  and `A = C = 0`, `α(K) w = ⁅K, u⁆ = ⁅x, ⁅x, w⁆⁆ + ⁅y, ⁅y, w⁆⁆`, so by invariance
  `α(K) B(w, w) = -B(⁅x, w⁆, ⁅x, w⁆) - B(⁅y, w⁆, ⁅y, w⁆) ≤ 0`. Hence `w = 0`, and then
  `α(K) u = -⁅K, w⁆ = 0` gives `u = 0`.

In the language of complex root spaces, `u + i w` would be a vector of the root space of `x + i y`
killed by the lowering operator of its `𝔰𝔩₂`-triple, a lowest weight vector of positive weight.

Consequently, two orthogonal root planes with the same root `α ≠ 0` cannot both be nonzero
(`TauCeti.IsRootPlane.eq_bot_of_le_orthogonal`), and in a root-plane decomposition
`L = t + E₁ + ⋯ + E_r` with nonzero planes and nonzero roots, distinct planes have roots that are
not equal up to sign (`TauCeti.IsRootPlaneDecomposition.eq_of_eq_or_eq_neg`). For a base of the
root pairing of the real roots `±α_i` (`TauCeti.IsRootPlaneDecomposition.rootPairing`) the planes
are therefore in bijection with the positive roots, `i ↦` the positive one of `±α_i`. So a count of
planes by a condition on `α_i` invariant under `α_i ↦ -α_i` is the count of positive roots by the
same condition (`TauCeti.IsRootPlaneDecomposition.ncard_setOf_isPos_and`). This is how the counts of
root planes in the indices of height functions on coadjoint orbits become counts of positive roots,
to which the length formulas of Weyl groups apply.

## Main results

* `LinearMap.BilinForm.eq_zero_of_lie_eq_smul_smul_of_apply_eq_zero`: a root pair orthogonal to a
  nonzero root pair with the same nonzero root is zero.
* `TauCeti.IsRootPlane.eq_bot_of_le_orthogonal`: a root plane orthogonal to a nonzero root plane
  with the same nonzero root is zero.
* `TauCeti.IsRootPlaneDecomposition.eq_of_eq_or_eq_neg`: distinct planes of a root-plane
  decomposition have roots that differ up to sign.
* `TauCeti.IsRootPlaneDecomposition.ncard_setOf_isPos_and`: counting positive roots by a condition
  invariant under negation is counting planes by that condition.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, §1 (the root spaces of a compact Lie algebra are
  planes).
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics 9, Springer, 1972, §8.4 (root spaces are one-dimensional).
-/

public section

open Module Set
open scoped Pointwise

namespace LinearMap.BilinForm

variable {R L : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [LieRing L]
  [LieAlgebra R L]

/-- Two root pairs `x, y` and `u, w` of `t` with the same root, `B`-orthogonal for a positive
definite invariant form, satisfy `⁅x, u⁆ = -⁅y, w⁆` and `⁅y, u⁆ = ⁅x, w⁆`: the brackets
`⁅x, u⁆ + ⁅y, w⁆` and `⁅x, w⁆ - ⁅y, u⁆` commute with `t`, so they lie in `t`, and they are
orthogonal to `t`. -/
private theorem lie_eq_neg_lie_and_lie_eq_lie (B : LinearMap.BilinForm R L)
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) {t : Submodule R L}
    (ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t) {α : Dual R t} {x y : L}
    (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y) (hy : ∀ H : t, ⁅(H : L), y⁆ = -(α H • x))
    {u w : L} (hu : ∀ H : t, ⁅(H : L), u⁆ = α H • w) (hw : ∀ H : t, ⁅(H : L), w⁆ = -(α H • u))
    (hxu : B x u = 0) (hxw : B x w = 0) (hyu : B y u = 0) (hyw : B y w = 0) :
    ⁅x, u⁆ = -⁅y, w⁆ ∧ ⁅y, u⁆ = ⁅x, w⁆ := by
  -- An element `Z ∈ t` with `B(H, Z) = 0` for every `H ∈ t` is zero.
  have hzero_t {Z : L} (hZ : Z ∈ t) (h : ∀ H : t, B H Z = 0) : Z = 0 :=
    hBp.anisotropic Z (by simpa using h ⟨Z, hZ⟩)
  -- Invariance moves `H ∈ t` across a bracket: `B(H, ⁅a, b⁆) = B(⁅H, a⁆, b)`.
  have hinv (H : t) (a b : L) : B H ⁅a, b⁆ = B ⁅(H : L), a⁆ b := by
    have h := hB a (H : L) b
    rw [← lie_skew a (H : L), map_neg, LinearMap.neg_apply] at h
    linear_combination h
  have hA : ⁅x, u⁆ + ⁅y, w⁆ = 0 := by
    refine hzero_t (ht _ fun H ↦ ?_) fun H ↦ ?_
    · rw [lie_add, leibniz_lie, leibniz_lie (H : L) y w, hx, hu, hy, hw]
      simp only [smul_lie, lie_smul, neg_lie, lie_neg]
      abel
    · rw [map_add, hinv, hinv, hx, hy]
      simp [hyu, hxw]
  have hC : ⁅x, w⁆ - ⁅y, u⁆ = 0 := by
    refine hzero_t (ht _ fun H ↦ ?_) fun H ↦ ?_
    · rw [lie_sub, leibniz_lie, leibniz_lie (H : L) y u, hx, hw, hy, hu]
      simp only [smul_lie, lie_smul, neg_lie, lie_neg]
      abel
    · rw [map_sub, hinv, hinv, hx, hy]
      simp [hyw, hxu]
  exact ⟨eq_neg_of_add_eq_zero_left hA, (sub_eq_zero.mp hC).symm⟩

/-- **A real root has multiplicity one.** Let `B` be a positive definite invariant form and `t` a
subspace containing every element commuting with it. If `x ≠ 0, y` is a root pair of `t` with root
`α ≠ 0`, `⁅H, x⁆ = α(H) y` and `⁅H, y⁆ = -α(H) x`, then every root pair `u, w` with the same root
which is `B`-orthogonal to `x` and `y` has `u = 0`. -/
theorem eq_zero_of_lie_eq_smul_smul_of_apply_eq_zero (B : LinearMap.BilinForm R L)
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) {t : Submodule R L}
    (ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t) {α : Dual R t} (hα : α ≠ 0) {x y : L}
    (hx0 : x ≠ 0) (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y) (hy : ∀ H : t, ⁅(H : L), y⁆ = -(α H • x))
    {u w : L} (hu : ∀ H : t, ⁅(H : L), u⁆ = α H • w) (hw : ∀ H : t, ⁅(H : L), w⁆ = -(α H • u))
    (hxu : B x u = 0) (hxw : B x w = 0) (hyu : B y u = 0) (hyw : B y w = 0) : u = 0 := by
  have hnn (v : L) : 0 ≤ B v v := by simpa using hBp.nonneg v
  have hzero {v : L} (hv : B v v = 0) : v = 0 := hBp.anisotropic v (by simpa using hv)
  obtain ⟨hxu', hyu'⟩ := lie_eq_neg_lie_and_lie_eq_lie B hBp hB ht hx hy hu hw hxu hxw hyu hyw
  -- The bracket `K = ⁅x, y⁆` lies in `t`, with `α(K) > 0`.
  have hK : ⁅x, y⁆ ∈ t := TauCeti.lie_mem_of_lie_eq_smul ht hx hy
  have hαK : 0 < α ⟨_, hK⟩ := hB.root_apply_lie_pos_of_lie_eq_smul hBp hα hx0 hx hy hK
  -- `α(K) w = ⁅x, ⁅x, w⁆⁆ + ⁅y, ⁅y, w⁆⁆`, by the Jacobi identity.
  have hKw : α ⟨_, hK⟩ • w = ⁅x, ⁅x, w⁆⁆ + ⁅y, ⁅y, w⁆⁆ := by
    rw [← hu ⟨_, hK⟩, lie_lie, hyu', hxu', lie_neg, sub_neg_eq_add]
  -- Pairing with `w`: `α(K) B(w, w) = -B(⁅x, w⁆, ⁅x, w⁆) - B(⁅y, w⁆, ⁅y, w⁆) ≤ 0`.
  have hww : α ⟨_, hK⟩ * B w w = -B ⁅x, w⁆ ⁅x, w⁆ - B ⁅y, w⁆ ⁅y, w⁆ := by
    have h := congrArg (fun v ↦ B v w) hKw
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply,
      hB x ⁅x, w⁆ w, hB y ⁅y, w⁆ w] at h
    linear_combination h
  have hw0 : w = 0 := by
    refine hzero (le_antisymm ?_ (hnn w))
    have h₁ := hnn ⁅x, w⁆
    have h₂ := hnn ⁅y, w⁆
    by_contra! h
    linarith [mul_pos hαK h]
  -- Then `α(K) u = -⁅K, w⁆ = 0`.
  have hKu : α ⟨_, hK⟩ • u = 0 := by
    have h := hw ⟨_, hK⟩
    rwa [hw0, lie_zero, eq_comm, neg_eq_zero] at h
  refine hzero ?_
  have h := congrArg (fun v ↦ B v u) hKu
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left hαK.ne'

end LinearMap.BilinForm

namespace TauCeti.IsRootPlane

variable {R L : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [LieRing L]
  [LieAlgebra R L] {B : LinearMap.BilinForm R L} {t : Submodule R L} {α : Dual R t}
  {E E' : Submodule R L} {J : Module.End R E} {J' : Module.End R E'}

/-- **Two orthogonal root planes with the same root.** For a positive definite invariant form and
a subspace `t` containing every element commuting with it, if `E` is a nonzero root plane with
nonzero root `α`, then every root plane `E'` with the same root which is `B`-orthogonal to `E` is
zero. -/
theorem eq_bot_of_le_orthogonal (h : IsRootPlane B t α E J) (h' : IsRootPlane B t α E' J')
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L)
    (ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t) (hα : α ≠ 0) (hE : E ≠ ⊥)
    (hEE' : E' ≤ B.orthogonal E) : E' = ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  rw [Submodule.eq_bot_iff]
  intro u hu
  have horth {a b : L} (ha : a ∈ E) (hb : b ∈ E') : B a b = 0 := hEE' hb a ha
  refine B.eq_zero_of_lie_eq_smul_smul_of_apply_eq_zero hBp hB ht hα (x := v) (y := J ⟨v, hv⟩)
    (w := J' ⟨u, hu⟩) hv0 (fun H ↦ h.lie_apply H ⟨v, hv⟩) (fun H ↦ ?_)
    (fun H ↦ h'.lie_apply H ⟨u, hu⟩) (fun H ↦ ?_) (horth hv hu) (horth hv (J' _).property)
    (horth (J _).property hu) (horth (J _).property (J' _).property)
  · rw [h.lie_apply, h.apply_apply, Submodule.coe_neg, smul_neg]
  · rw [h'.lie_apply, h'.apply_apply, Submodule.coe_neg, smul_neg]

end TauCeti.IsRootPlane

namespace TauCeti.IsRootPlaneDecomposition

section Field

variable {K L ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {B : LinearMap.BilinForm K L} {t : Submodule K L} {α : ι → Dual K t}
  {E : ι → Submodule K L} {J : ∀ i, Module.End K (E i)} [Finite ι]

/-- **Distinct root planes have distinct roots up to sign.** For a positive definite invariant form
and a root-plane decomposition `L = t + E₁ + ⋯ + E_r` with nonzero planes and nonzero roots, if
`α_i = α_j` or `α_i = -α_j` then `i = j`. -/
theorem eq_of_eq_or_eq_neg (hD : IsRootPlaneDecomposition B t α E J)
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) (hE : ∀ i, E i ≠ ⊥)
    (hα : ∀ i, α i ≠ 0) {i j : ι} (h : α i = α j ∨ α i = -α j) : i = j := by
  by_contra hij
  have ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t :=
    fun _ hz ↦ hD.mem_of_forall_lie_eq_zero hα hz
  rcases h with h | h
  · exact hE j ((hD.isRootPlane i).eq_bot_of_le_orthogonal (h ▸ hD.isRootPlane j) hBp hB ht
      (hα i) (hE i) (hD.le_orthogonal hij))
  · exact hE j ((hD.isRootPlane i).eq_bot_of_le_orthogonal (h ▸ (hD.isRootPlane j).neg) hBp hB ht
      (hα i) (hE i) (hD.le_orthogonal hij))

end Field

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  {B : LinearMap.BilinForm ℝ L} {t : Submodule ℝ L} {α : ι → Dual ℝ t} {E : ι → Submodule ℝ L}
  {J : ∀ i, Module.End ℝ (E i)} [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
  (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) (hE : ∀ i, E i ≠ ⊥)
  (hα : ∀ i, α i ≠ 0)

/-- The negative of a real root, as an index of the root pairing, is the real root `-γ`. -/
private theorem coe_indexNeg (γ : ↥(range α ∪ -range α)) :
    letI := (hD.rootPairing hBs hBp hB hE hα).indexNeg
    ((-γ : ↥(range α ∪ -range α)) : Dual ℝ t) = -(γ : Dual ℝ t) := by
  let := (hD.rootPairing hBs hBp hB hE hα).indexNeg
  rw [← rootPairing_root hD hBs hBp hB hE hα (-γ), RootPairing.indexNeg_neg,
    RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, rootPairing_root]

/-- **Counting positive roots is counting root planes.** For a base of the root pairing of the real
roots `±α_i` and a condition `p` on forms on `t` invariant under negation, the number of positive
roots satisfying `p` is the number of planes `E_i` whose root satisfies `p`. -/
theorem ncard_setOf_isPos_and (b : (hD.rootPairing hBs hBp hB hE hα).Base)
    (p : Dual ℝ t → Prop) (hp : ∀ f, p (-f) ↔ p f) :
    {γ | b.IsPos γ ∧ p γ}.ncard = {i | p (α i)}.ncard := by
  classical
  let := (hD.rootPairing hBs hBp hB hE hα).indexNeg
  have hmem (i : ι) : α i ∈ range α ∪ -range α := Or.inl (mem_range_self i)
  have hmem' (i : ι) : -α i ∈ range α ∪ -range α := Or.inr (by simp)
  -- The positive one of the two real roots `±α_i`.
  let pos (i : ι) : ↥(range α ∪ -range α) :=
    if b.IsPos ⟨α i, hmem i⟩ then ⟨α i, hmem i⟩ else ⟨-α i, hmem' i⟩
  have hneg (i : ι) : (-⟨α i, hmem i⟩ : ↥(range α ∪ -range α)) = ⟨-α i, hmem' i⟩ :=
    Subtype.ext (coe_indexNeg hD hBs hBp hB hE hα _)
  have hpos (i : ι) : b.IsPos (pos i) := by
    by_cases h : b.IsPos ⟨α i, hmem i⟩
    · simp [pos, h]
    · have h' := (RootPairing.Base.IsPos.or_neg b _).resolve_left h
      rw [hneg] at h'
      simpa [pos, h] using h'
  have hcoe (i : ι) : (pos i : Dual ℝ t) = α i ∨ (pos i : Dual ℝ t) = -α i := by
    by_cases h : b.IsPos ⟨α i, hmem i⟩ <;> simp [pos, h]
  symm
  refine ncard_congr (fun i _ ↦ pos i) (fun i hi ↦ ⟨hpos i, ?_⟩) (fun i j _ _ hij ↦ ?_) ?_
  · rcases hcoe i with h | h <;> simpa [h, hp] using hi
  · refine hD.eq_of_eq_or_eq_neg hBp hB hE hα ?_
    rcases hcoe i with hi | hi <;> rcases hcoe j with hj | hj
    · exact Or.inl (hi.symm.trans (congrArg Subtype.val hij ▸ hj))
    · exact Or.inr (hi.symm.trans (congrArg Subtype.val hij ▸ hj))
    · exact Or.inr (by rw [← neg_neg (α i), ← hi, congrArg Subtype.val hij, hj])
    · exact Or.inl (neg_injective (hi.symm.trans (congrArg Subtype.val hij ▸ hj)))
  · rintro γ ⟨hγpos, hγp⟩
    rcases γ.property with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨i, by simpa [hi] using hγp, ?_⟩
      have hγ : (⟨α i, hmem i⟩ : ↥(range α ∪ -range α)) = γ := Subtype.ext hi
      simp [pos, hγ, hγpos]
    · have hi' : -α i = γ := by simpa using congrArg Neg.neg hi
      refine ⟨i, by simpa [← hi', hp] using hγp, ?_⟩
      have hγ : (⟨-α i, hmem' i⟩ : ↥(range α ∪ -range α)) = γ := Subtype.ext hi'
      have hnpos : ¬ b.IsPos ⟨α i, hmem i⟩ := by
        rw [← RootPairing.Base.IsPos.neg_iff_not, hneg, hγ]
        exact hγpos
      simp [pos, hnpos, hγ]

end TauCeti.IsRootPlaneDecomposition
