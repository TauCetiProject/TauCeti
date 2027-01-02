/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.AlcoveShift
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NormalForm

/-!
# Functions satisfying the recurrence of Deligne and Lusztig

Let `b` be a base of a reduced root datum with Iwahori–Weyl group `N ⋊ W` and length `ℓ`, and let
`σ` be a based automorphism. Let `d` be a function on `N ⋊ W` with values in a linear order `T` with
an addition, such as `ℕ ∪ {±∞}`. It satisfies the **recurrence of Deligne and Lusztig** if for all
simple affine reflections `s` and all `w`

* `d(w) = max (d(s w)) (d(s w σ(s))) + 1` if `ℓ(s w σ(s)) < ℓ(w)`,
* `d(w) = d(s w σ(s))` if `ℓ(s w σ(s)) = ℓ(w)`, and
* `d(u w σ(u)⁻¹) = d(w)` for all `u` of length zero.

The dimensions of the affine Deligne–Lusztig varieties `X_w(b)` have this property, for fixed `b`.
This file proves two lower bounds for such a function. They assume that `T` is an additive monoid
with one in which `a ↦ a + c` is monotone for all `c`, as in `ℕ ∪ {±∞}`. In the first bound the
factors of a product of additive length are exchanged: if `ℓ(v σ(u)) = ℓ(v) + ℓ(u)`, then

`d(v σ(u)) ≥ d(u v) + (ℓ(v) + ℓ(u) - ℓ(u v)) / 2`.

In the second bound `u` is replaced by `a u` for an element `a` of the finite Weyl group, and
`u v = c t` for an element `c` of the finite Weyl group and an element `t` of minimal length in
`W t`. If the lengths add up in `v σ(a u)` and in `a u`, then

`d(v σ(a u)) ≥ d((a * c) t) + (ℓ(v) + ℓ(u) - ℓ(c t)) / 2 + (ℓ(a) + ℓ(c) - ℓ(a * c))`

for the Demazure product `a * c`. These are the inequalities for the dimensions that He obtains from
the dimensions of the fibres of convolution maps.

## The proof

Consider the Iwahori–Hecke algebra with `T_s ^ 2 = (q - 1) T_s + q`, and replace the coefficients by
their degrees in `q`. The recurrence says that the function `T_w ↦ d(w)`, extended by
`∑ a_w T_w ↦ max (deg a_w + d(w))`, is a `σ`-twisted trace. For additive lengths we have
`T_v T_σ(u) = T_(v σ(u))`, so `d(v σ(u))` is the value at `T_u T_v`. Lower bounds follow from single
terms in the expansion of `T_u T_v`. The proof uses the operators on functions which are dual to the
multiplications by `T_s`, with `max` and `+` in place of addition and multiplication. The key point
is that the operators for the left and for the right multiplication commute. The operators of
`CoxeterSystem.heckeLeftMul` have the normalization `T_s ^ 2 = c T_s + 1`, in which the function
would have to be shifted by half of the length.

## Main definitions

* `RootPairing.Base.IsDeligneLusztigRecurrence`: the recurrence.

## Main results

* `RootPairing.Base.IsDeligneLusztigRecurrence.exists_mul_add_le`: the first lower bound.
* `RootPairing.Base.IsDeligneLusztigRecurrence.exists_demazureMul_add_le`: the second one.
* `RootPairing.Base.IsDeligneLusztigRecurrence.exists_demazureMul_add_le_of_mem_dominantChamber`:
  the second one for the factorizations of `x t_(m + r) y`, which occur for shrunken elements.

## References

* P. Deligne and G. Lusztig, *Representations of reductive groups over finite fields*, Ann. of
  Math. 103 (1976), 103–161, Theorem 1.6.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, for the relation to the cocenter of the Iwahori–Hecke algebra.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.4.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} {b : P.Base}
  [Finite ι] [Module.Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] [DecidableEq ι]
  [Fintype P.rationalRootSystem.Component] [DecidableEq P.rationalRootSystem.Component]
  {σ : b.basedAut} {T : Type*} [LinearOrder T]

/-- The simple reflection of a node of the affine Dynkin diagram, in the Iwahori–Weyl group. -/
local notation "s_" s:max => Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
  (CoxeterSystem.simple (componentAffineWeylCoxeterSystem b) s)

/-- The product of a word in the simple reflections, in the Iwahori–Weyl group. -/
local notation "π_" l:max => Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
  (CoxeterSystem.wordProd (componentAffineWeylCoxeterSystem b) l)

/-- The action of `σ` on the Iwahori–Weyl group. -/
local notation "σ_" => P.conjExtendedAffineWeylGroup σ

/-- The length on the Iwahori–Weyl group. -/
local notation "ℓ" => b.iwahoriWeylLength

variable (σ) in
/-- **The recurrence of Deligne and Lusztig** for a function `d` on the Iwahori–Weyl group and a
based automorphism `σ`. The dimensions of affine Deligne–Lusztig varieties satisfy it. -/
structure IsDeligneLusztigRecurrence [Add T] [One T] (d : P.extendedAffineWeylGroup → T) :
    Prop where
  /-- The recurrence if conjugation by a simple reflection lowers the length. -/
  eq_max_add_one_of_lt (s : b.AffineDynkinNode) (w : P.extendedAffineWeylGroup) :
    ℓ (s_ s * w * σ_ (s_ s)) < ℓ w → d w = max (d (s_ s * w)) (d (s_ s * w * σ_ (s_ s))) + 1
  /-- The invariance under conjugation by a simple reflection that preserves the length. -/
  eq_of_eq (s : b.AffineDynkinNode) (w : P.extendedAffineWeylGroup) :
    ℓ (s_ s * w * σ_ (s_ s)) = ℓ w → d w = d (s_ s * w * σ_ (s_ s))
  /-- The invariance under conjugation by an element of length zero. -/
  mul_mul_inv_of_length_eq_zero (u w : P.extendedAffineWeylGroup) :
    ℓ u = 0 → d (u * w * (σ_ u)⁻¹) = d w

section Operators

variable [Add T] [One T]

variable (b) in
/-- The operator on functions which is dual to the left multiplication by `T_g`, for a simple
reflection `g`. -/
private noncomputable def leftMul (g : P.extendedAffineWeylGroup)
    (f : P.extendedAffineWeylGroup → T) (w : P.extendedAffineWeylGroup) : T :=
  if ℓ w < ℓ (g * w) then f (g * w) else max (f w) (f (g * w)) + 1

variable (b) in
/-- The operator on functions which is dual to the right multiplication by `T_g`, for a simple
reflection `g`. -/
private noncomputable def rightMul (g : P.extendedAffineWeylGroup)
    (f : P.extendedAffineWeylGroup → T) (w : P.extendedAffineWeylGroup) : T :=
  if ℓ w < ℓ (w * g) then f (w * g) else max (f w) (f (w * g)) + 1

/-- The operators for the left and the right multiplication commute. -/
private theorem leftMul_rightMul [AddRightMono T] (s t : b.AffineDynkinNode)
    (f : P.extendedAffineWeylGroup → T) :
    b.leftMul (s_ s) (b.rightMul (s_ t) f) = b.rightMul (s_ t) (b.leftMul (s_ s) f) := by
  funext w
  have h₁ := b.iwahoriWeylLength_inclusion_simple_mul s w
  have h₂ := b.iwahoriWeylLength_mul_inclusion_simple w t
  have h₃ := b.iwahoriWeylLength_mul_inclusion_simple (s_ s * w) t
  have h₄ := b.iwahoriWeylLength_inclusion_simple_mul s (w * s_ t)
  have h := b.inclusion_simple_mul_eq_mul_inclusion_simple_of_iwahoriWeylLength_eq
    (s := s) (t := t) (f := w)
  rw [← mul_assoc] at h₄
  simp only [leftMul, rightMul, ← mul_assoc]
  split_ifs <;> try omega
  all_goals first
    | rfl
    | rw [h (by omega) (by omega)]
    | (simp only [max_add]; exact max_max_max_comm _ _ _ _)

/-- The operator on functions which is dual to the left multiplication by `T_{s₁} ⋯ T_{sₖ}`. -/
private noncomputable def wordMul (l : List b.AffineDynkinNode)
    (f : P.extendedAffineWeylGroup → T) : P.extendedAffineWeylGroup → T :=
  l.foldl (fun f s ↦ b.leftMul (s_ s) f) f

private theorem wordMul_nil (f : P.extendedAffineWeylGroup → T) : b.wordMul [] f = f := by
  simp [wordMul]

private theorem wordMul_cons (s : b.AffineDynkinNode) (l : List b.AffineDynkinNode)
    (f : P.extendedAffineWeylGroup → T) :
    wordMul (s :: l) f = wordMul l (b.leftMul (s_ s) f) := by
  simp [wordMul]

private theorem wordMul_append_singleton (l : List b.AffineDynkinNode) (s : b.AffineDynkinNode)
    (f : P.extendedAffineWeylGroup → T) :
    wordMul (l ++ [s]) f = b.leftMul (s_ s) (wordMul l f) := by
  simp [wordMul]

private theorem wordMul_rightMul [AddRightMono T] (l : List b.AffineDynkinNode)
    (t : b.AffineDynkinNode) (f : P.extendedAffineWeylGroup → T) :
    wordMul l (b.rightMul (s_ t) f) = b.rightMul (s_ t) (wordMul l f) := by
  induction l using List.reverseRecOn with
  | nil => simp only [wordMul_nil]
  | append_singleton l s ih => rw [wordMul_append_singleton, ih, leftMul_rightMul,
      wordMul_append_singleton]

variable {d : P.extendedAffineWeylGroup → T}

/-- The recurrence says that `d` is a `σ`-twisted trace. -/
private theorem IsDeligneLusztigRecurrence.leftMul_eq (hd : b.IsDeligneLusztigRecurrence σ d)
    (s : b.AffineDynkinNode) : b.leftMul (s_ s) d = b.rightMul (σ_ (s_ s)) d := by
  obtain ⟨t, ht⟩ := exists_conjExtendedAffineWeylGroup_inclusion_simple_eq σ s
  funext w
  have h₁ := b.iwahoriWeylLength_inclusion_simple_mul s w
  have h₂ := b.iwahoriWeylLength_mul_inclusion_simple w t
  have h₃ := b.iwahoriWeylLength_mul_inclusion_simple (s_ s * w) t
  have h₄ := b.iwahoriWeylLength_inclusion_simple_mul s (w * s_ t)
  have hlt := hd.eq_max_add_one_of_lt s
  have heq := hd.eq_of_eq s
  have hl (w) : s_ s * (s_ s * w) = w := by rw [← mul_assoc, inclusion_simple_mul_self, one_mul]
  have hr (w) : w * s_ t * s_ t = w := by rw [mul_assoc, inclusion_simple_mul_self, mul_one]
  rw [← mul_assoc] at h₄
  simp only [ht] at hlt heq ⊢
  simp only [leftMul, rightMul]
  split_ifs with hs ht'
  · simpa only [hl] using heq (s_ s * w) (by rw [hl]; omega)
  · simpa only [hl] using hlt (s_ s * w) (by rw [hl]; omega)
  · rw [heq w (by omega)]
    simpa only [← mul_assoc, hr] using (hlt (w * s_ t) (by rw [← mul_assoc, hr]; omega)).symm
  · rw [heq (s_ s * w) (by rw [hl]; omega), hl]

/-- If the lengths add up, the value at `T_{s₁} ⋯ T_{sₖ} T_w` is `d(w σ(s₁ ⋯ sₖ))`. -/
private theorem IsDeligneLusztigRecurrence.wordMul_apply_of_length_eq [AddRightMono T]
    (hd : b.IsDeligneLusztigRecurrence σ d) (l : List b.AffineDynkinNode)
    (w : P.extendedAffineWeylGroup) (h : ℓ (w * σ_ (π_ l)) = ℓ w + l.length) :
    wordMul l d w = d (w * σ_ (π_ l)) := by
  induction l generalizing w with
  | nil => simp [wordMul_nil]
  | cons s l ih =>
    obtain ⟨t, ht⟩ := exists_conjExtendedAffineWeylGroup_inclusion_simple_eq σ s
    have hw := b.iwahoriWeylLength_mul_inclusion_simple w t
    have hle := b.iwahoriWeylLength_mul_le (w * s_ t) (σ_ (π_ l))
    have hl := b.componentAffineWeylCoxeterSystem.length_wordProd_le l
    rw [b.iwahoriWeylLength_conjExtendedAffineWeylGroup σ.property,
      iwahoriWeylLength_inclusion_affineWeylGroup] at hle
    rw [CoxeterSystem.wordProd_cons, map_mul, map_mul, ← mul_assoc, ht] at h ⊢
    rw [List.length_cons] at h
    calc wordMul (s :: l) d w = wordMul l (b.rightMul (σ_ (s_ s)) d) w := by
          rw [wordMul_cons, hd.leftMul_eq]
      _ = b.rightMul (s_ t) (wordMul l d) w := by rw [ht, wordMul_rightMul]
      _ = wordMul l d (w * s_ t) := by rw [rightMul, ite_eq_left (by omega)]
      _ = _ := ih _ (by omega)

end Operators

section Bounds

variable [AddMonoidWithOne T] [AddRightMono T]

/-- The term of `T_{s₁} ⋯ T_{sₖ} T_w` at `s₁ ⋯ sₖ w`. -/
private theorem exists_add_le_wordMul (f : P.extendedAffineWeylGroup → T)
    (l : List b.AffineDynkinNode) (w : P.extendedAffineWeylGroup) :
    ∃ m : ℕ, l.length + ℓ w = 2 * m + ℓ (π_ l * w) ∧ f (π_ l * w) + m ≤ wordMul l f w := by
  induction l using List.reverseRecOn generalizing w with
  | nil => exact ⟨0, by simp, by simp [wordMul_nil]⟩
  | append_singleton l s ih =>
    obtain ⟨m, hm, h⟩ := ih (s_ s * w)
    have hs := b.iwahoriWeylLength_inclusion_simple_mul s w
    have hw : π_ (l ++ [s]) * w = π_ l * (s_ s * w) := by
      simp [CoxeterSystem.wordProd_append, mul_assoc]
    rw [hw, wordMul_append_singleton, leftMul, List.length_append, List.length_singleton]
    split_ifs with hlt
    · exact ⟨m, by omega, h⟩
    · refine ⟨m + 1, by omega, ?_⟩
      rw [Nat.cast_succ, ← add_assoc]
      exact add_le_add_left (h.trans (le_max_right _ _)) 1

/-- The term of `T_{s₁} ⋯ T_{sₖ} T_{x t}` at the Demazure product, for simple reflections `sᵢ` and
an element `x` of the finite Weyl group and an element `t` of minimal length in its coset. -/
private theorem exists_demazureMul_add_le_wordMul {B W : Type*} [Group W] {A : CoxeterMatrix B}
    (cs : CoxeterSystem A W) (j : W →* P.extendedAffineWeylGroup) {r : B → b.AffineDynkinNode}
    (hr : ∀ i, s_(r i) = j (cs.simple i)) {t : P.extendedAffineWeylGroup}
    (ht : ∀ x, ℓ (j x * t) = cs.length x + ℓ t) (f : P.extendedAffineWeylGroup → T)
    (l : List B) (x : W) :
    ∃ m : ℕ, l.length + cs.length x = m + cs.length (cs.demazureMul (cs.demazureProd l) x) ∧
      f (j (cs.demazureMul (cs.demazureProd l) x) * t) + m ≤ wordMul (l.map r) f (j x * t) := by
  induction l using List.reverseRecOn generalizing x with
  | nil => exact ⟨0, by simp, by simp [wordMul_nil]⟩
  | append_singleton l i ih =>
    have hw : s_(r i) * (j x * t) = j (cs.simple i * x) * t := by
      rw [hr, map_mul, mul_assoc]
    simp only [cs.demazureProd_append, cs.demazureProd_singleton, cs.demazureMul_assoc,
      List.map_append, List.map_singleton, List.length_append, List.length_singleton,
      wordMul_append_singleton, leftMul, hw, ht]
    by_cases hx : cs.IsLeftDescent x i
    · obtain ⟨m, hm, h⟩ := ih x
      rw [cs.simple_demazureMul_of_isLeftDescent hx,
        ite_eq_right (by rw [cs.isLeftDescent_iff] at hx; omega)]
      refine ⟨m + 1, by omega, ?_⟩
      rw [Nat.cast_succ, ← add_assoc]
      exact add_le_add_left (h.trans (le_max_left _ _)) 1
    · obtain ⟨m, hm, h⟩ := ih (cs.simple i * x)
      rw [cs.simple_demazureMul_of_not_isLeftDescent hx,
        ite_eq_left (by rw [cs.not_isLeftDescent_iff] at hx; omega)]
      exact ⟨m, by rw [cs.not_isLeftDescent_iff] at hx; omega, h⟩

variable {d : P.extendedAffineWeylGroup → T}

/-- The exchange of the factors `v` and `u`, with a word in front of `u`. -/
private theorem IsDeligneLusztigRecurrence.exists_wordMul_add_le
    (hd : b.IsDeligneLusztigRecurrence σ d) (l : List b.AffineDynkinNode)
    {u v : P.extendedAffineWeylGroup}
    (h : ℓ (v * σ_ (π_ l * u)) = ℓ v + (l.length + ℓ u)) :
    ∃ m : ℕ, ℓ v + ℓ u = 2 * m + ℓ (u * v) ∧
      wordMul l d (u * v) + m ≤ d (v * σ_ (π_ l * u)) := by
  obtain ⟨⟨x, ω⟩, rfl⟩ := (P.componentAlcoveStabilizerMulEquiv b).surjective u
  obtain ⟨l', hl', rfl⟩ := b.componentAffineWeylCoxeterSystem.exists_isReduced x
  obtain ⟨o, ho⟩ : ∃ o, o = Subgroup.inclusion
    (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω := ⟨_, rfl⟩
  have ho₀ : ℓ o = 0 := by rw [ho, iwahoriWeylLength_inclusion_componentAlcoveStabilizer]
  have hu : P.componentAlcoveStabilizerMulEquiv b ⟨b.componentAffineWeylCoxeterSystem.wordProd l',
      ω⟩ = π_ l' * o := Subtype.ext (by simp [ho])
  rw [iwahoriWeylLength_mulEquiv, hl'.eq] at h ⊢
  rw [hu] at h ⊢
  -- conjugation by `o` moves `o` to the front
  have hv : o * (v * σ_ (π_ l * (π_ l' * o))) * (σ_ o)⁻¹ = o * v * σ_ (π_ (l ++ l')) := by
    simp only [CoxeterSystem.wordProd_append, map_mul]
    group
  have hℓ : ℓ (o * v * σ_ (π_ (l ++ l'))) = ℓ (o * v) + (l ++ l').length := by
    rw [← hv, b.iwahoriWeylLength_mul_of_right_eq_zero _ (by simpa using ho₀),
      b.iwahoriWeylLength_mul_of_left_eq_zero ho₀, h, b.iwahoriWeylLength_mul_of_left_eq_zero ho₀,
      List.length_append]
  obtain ⟨m, hm, hle⟩ := exists_add_le_wordMul (wordMul l d) l' (o * v)
  rw [← mul_assoc, b.iwahoriWeylLength_mul_of_left_eq_zero ho₀] at hm
  rw [← hd.mul_mul_inv_of_length_eq_zero o _ ho₀, hv, ← hd.wordMul_apply_of_length_eq _ _ hℓ]
  refine ⟨m, by omega, ?_⟩
  simpa only [mul_assoc, wordMul, List.foldl_append] using hle

/-- **Exchanging two factors.** Let `d` satisfy the recurrence of Deligne and Lusztig for `σ`. If
`ℓ(v σ(u)) = ℓ(v) + ℓ(u)`, then `d(u v) + m ≤ d(v σ(u))` for the natural number `m` with
`2 m = ℓ(v σ(u)) - ℓ(u v)`. -/
theorem IsDeligneLusztigRecurrence.exists_mul_add_le (hd : b.IsDeligneLusztigRecurrence σ d)
    {u v : P.extendedAffineWeylGroup} (h : ℓ (v * σ_ u) = ℓ v + ℓ u) :
    ∃ m : ℕ, ℓ (v * σ_ u) = 2 * m + ℓ (u * v) ∧ d (u * v) + m ≤ d (v * σ_ u) := by
  simpa [wordMul_nil, h] using hd.exists_wordMul_add_le [] (u := u) (v := v) (by simpa using h)

/-- **Exchanging two factors, with a Demazure product.** Let `d` satisfy the recurrence of Deligne
and Lusztig for `σ`. Let `j` be a homomorphism from the group of a Coxeter system to the
Iwahori–Weyl group which maps simple reflections to simple reflections, for example the inclusion of
the finite Weyl group, and let `t` be an element with `ℓ(j(x) t) = ℓ(x) + ℓ(t)` for all `x`. Suppose
that `u v = j(c) t` and that `ℓ(v σ(j(a) u)) = ℓ(v) + ℓ(a) + ℓ(u)`. Then
`d(j(a * c) t) + m ≤ d(v σ(j(a) u))` for the Demazure product `a * c` and the natural number `m`
with `2 m = ℓ(v σ(j(a) u)) + ℓ(a) + ℓ(c) - ℓ(j(a * c) t) - ℓ(a * c)`. -/
theorem IsDeligneLusztigRecurrence.exists_demazureMul_add_le {B W : Type*} [Group W]
    {A : CoxeterMatrix B} (hd : b.IsDeligneLusztigRecurrence σ d) (cs : CoxeterSystem A W)
    {j : W →* P.extendedAffineWeylGroup} (hj : ∀ i, ∃ s, s_ s = j (cs.simple i))
    {t : P.extendedAffineWeylGroup} (ht : ∀ x, ℓ (j x * t) = cs.length x + ℓ t) (a c : W)
    {u v : P.extendedAffineWeylGroup} (huv : u * v = j c * t)
    (h : ℓ (v * σ_ (j a * u)) = ℓ v + (cs.length a + ℓ u)) :
    ∃ m : ℕ, ℓ (v * σ_ (j a * u)) + cs.length a + cs.length c =
        2 * m + ℓ (j (cs.demazureMul a c) * t) + cs.length (cs.demazureMul a c) ∧
      d (j (cs.demazureMul a c) * t) + m ≤ d (v * σ_ (j a * u)) := by
  choose r hr using hj
  obtain ⟨l, hl, rfl⟩ := cs.exists_isReduced a
  have hjl : j (cs.wordProd l) = π_ (l.map r) := by
    simp [CoxeterSystem.wordProd, map_list_prod, Function.comp_def, hr]
  rw [hl.eq] at h ⊢
  obtain ⟨m, hm, hle⟩ := hd.exists_wordMul_add_le (l.map r) (u := u) (v := v)
    (by rwa [← hjl, List.length_map])
  obtain ⟨m', hm', hle'⟩ := exists_demazureMul_add_le_wordMul cs j hr ht d l c
  rw [cs.demazureProd_eq_wordProd_of_isReduced hl] at hm' hle'
  rw [huv, ht] at hm
  rw [huv, ← hjl] at hle
  refine ⟨m' + m, by rw [ht]; omega, ?_⟩
  rw [Nat.cast_add, ← add_assoc]
  exact (add_le_add_left hle' _).trans hle

/-- The image of an element of the finite Weyl group in the Iwahori–Weyl group. -/
local notation "w_" x:max => P.weylGroupToExtendedAffine x

/-- The translation by a cocharacter, in the Iwahori–Weyl group. -/
local notation "t_" m:max => P.cocharacterTranslation (Multiplicative.ofAdd m)

/-- The length on the finite Weyl group. -/
local notation "ℓ₀" => CoxeterSystem.length (weylCoxeterSystem P b)

/-- **Exchanging the two factors of `x t_(m + r) y`.** Let `d` satisfy the recurrence of Deligne and
Lusztig for `σ`. Let `m` and `γ` be dominant, let `x` make every positive root orthogonal to `m`
negative, and let `t_r y` have minimal length in its coset for the finite Weyl group. For an element
`a` of the finite Weyl group consider `x t_(m + r) y = (x t_m σ(a)⁻¹) (σ(a) t_r y)`, and suppose
that `σ⁻¹(t_r y) x t_m σ(a)⁻¹ = c t_γ` for an element `c` of the finite Weyl group. Then
`d((a * c) t_γ) + k ≤ d(x t_(m + r) y)` for the Demazure product `a * c` and the natural number `k`
with `2 k = ℓ(x t_(m + r) y) + ℓ(a) + ℓ(c) - ℓ((a * c) t_γ) - ℓ(a * c)`. -/
theorem IsDeligneLusztigRecurrence.exists_demazureMul_add_le_of_mem_dominantChamber
    (hd : b.IsDeligneLusztigRecurrence σ d) {m r γ : N} {x y a c : P.weylGroup}
    (hm : m ∈ dominantChamber P.flip b.flip)
    (hx : ∀ i, b.IsPos i → P.root' i m = 0 → ¬ b.IsPos (P.weylGroupToPerm x i))
    (hy : b.IsMinimalInFiniteCoset (t_ r * w_ y)) (hγ : γ ∈ dominantChamber P.flip b.flip)
    (hc : P.conjExtendedAffineWeylGroup (σ : P.Aut)⁻¹ (t_ r * w_ y) *
      (w_ x * t_ m * w_(b.conjWeylGroup σ a⁻¹)) = w_ c * t_ γ) :
    ∃ k : ℕ, ℓ (w_ x * t_ (m + r) * w_ y) + ℓ₀ a + ℓ₀ c =
        2 * k + ℓ (w_((weylCoxeterSystem P b).demazureMul a c) * t_ γ) +
          ℓ₀ ((weylCoxeterSystem P b).demazureMul a c) ∧
      d (w_((weylCoxeterSystem P b).demazureMul a c) * t_ γ) + k ≤
        d (w_ x * t_ (m + r) * w_ y) := by
  have hσ : P.conjExtendedAffineWeylGroup σ (w_ a * P.conjExtendedAffineWeylGroup (σ : P.Aut)⁻¹
      (t_ r * w_ y)) = w_(b.conjWeylGroup σ a⁻¹)⁻¹ * (t_ r * w_ y) := by
    rw [← map_inv (b.conjWeylGroup σ), inv_inv, map_mul, ← weylGroupToExtendedAffine_conjWeylGroup,
      map_inv, MulAut.apply_inv_self]
  have hw : w_ x * t_ m * w_(b.conjWeylGroup σ a⁻¹) *
      (w_(b.conjWeylGroup σ a⁻¹)⁻¹ * (t_ r * w_ y)) = w_ x * t_ (m + r) * w_ y := by
    rw [ofAdd_add, map_mul, map_inv _ (b.conjWeylGroup σ a⁻¹)]
    group
  have key := hd.exists_demazureMul_add_le (weylCoxeterSystem P b)
    (fun i ↦ by simpa using b.exists_inclusion_simple_eq_weylGroupToExtendedAffine_ofIdx i.property)
    (fun x ↦ by
      rw [(b.isMinimalInFiniteCoset_cocharacterTranslation
        hγ).iwahoriWeylLength_weylGroupToExtendedAffine_mul, length_weylCoxeterSystem_eq]) a c hc
  rw [hσ, hw] at key
  refine key ?_
  rw [← hw, hy.iwahoriWeylLength_mul_eq_add_of_mem_dominantChamber hm hx,
    hy.iwahoriWeylLength_weylGroupToExtendedAffine_mul, ← map_inv, inv_inv,
    ncard_inversions_conjWeylGroup, ← length_weylCoxeterSystem_eq,
    b.iwahoriWeylLength_conjExtendedAffineWeylGroup (inv_mem σ.property)]

end Bounds

end RootPairing.Base
