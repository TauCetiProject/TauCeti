/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Primitive

/-!
# The primitive decomposition of a monodromy filtration

Let `F` be a monodromy filtration of an endomorphism `N` of a module over a ring, centred at
`c`. For `r ≥ 0` the power `N ^ r` induces an isomorphism `gr_{c + r} ≅ gr_{c - r}`, and the
preimage under it of the primitive part `P_{c - r} = ker (N : gr_{c - r} → gr_{c - r - 2})`
consists of the classes at the top of the `N`-strings of length `r + 1`. Each such string has
one class in each degree `c + r, c + r - 2, …, c - r`. The **primitive decomposition**
(Deligne, *Weil II*, 1.6.4) says that every graded piece is the direct sum of the pieces of these
strings that it contains:
`gr_i = ⊕_{r - 2 a = i - c} N ^ a (N ^ r)⁻¹ P_{c - r}`.
The summands with `a > r` vanish, so the summands that can be nonzero are those with
`r ≥ |i - c|` and `r ≡ i - c` modulo `2`, and for `c = 0` this is the decomposition
`gr_i = ⊕_{j ≥ |i|, j ≡ i mod 2} N ^ ((j - i) / 2) (N ^ j)⁻¹ P_{-j}`.

The decomposition is the linear algebra that organizes the graded pieces of a monodromy
filtration into `N`-strings; in characteristic zero it is the input for the `𝔰𝔩₂`-action on the
associated graded whose lowering operator is induced by `N`.

## Main definitions and results

* `Module.End.IsMonodromyFiltration.iSup_map_pow_inf_comap_pow_sup`: without quotients, the step
  `F i` is spanned modulo `F (i - 1)` by the images under `N ^ a` of the vectors
  `y ∈ F (c + r)` with `N ^ (r + 1) y ∈ F (c - r - 3)`, for `r - 2 a = i - c`.
* `Module.End.IsMonodromyFiltration.pow_apply_mem_of_sum_mem`: without quotients, these images
  are independent modulo `F (i - 1)`.
* `Module.End.mk_mem_map_comap_primitivePart_iff` and
  `Module.End.map_comap_primitivePart_eq_bot`: the summands of the decomposition, described by
  representatives, and the vanishing of those with `a > r`.
* `Module.End.IsMonodromyFiltration.isInternal_map_comap_primitivePart`: the primitive
  decomposition, as an internal direct sum decomposition of each graded piece.

## Implementation notes

Both the spanning and the independence are proved by descending induction on the degree, from
the recursive decomposition `Module.End.IsMonodromyFiltration.inf_comap_pow_sup_map`,
`Module.End.IsMonodromyFiltration.inf_comap_pow_inf_map_sup` and
`Module.End.IsMonodromyFiltration.map_sup_of_lt`. In degrees `i ≥ c - 1`, `N` is injective on
`gr_{i + 2}` (as `i + 2 > c`), which carries independence from the degree `i + 2` down to `i`;
further below the centre the isomorphism `N ^ r : gr_{c + r} ≅ gr_{c - r}` transports it from
above.
Everything holds for modules over an arbitrary ring.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.6, 1.6.4.
-/

public section

open Submodule TauCeti

namespace Module.End

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {N : Module.End R V}
  {F : ℤ → Submodule R V}

/-- The summand `N ^ a (N ^ r)⁻¹ P_d` of the graded piece `gr_i`, the image under
`N ^ a : gr_b → gr_i` of the preimage of the primitive part `P_d` under `N ^ r : gr_b → gr_d`,
consists of the classes of the vectors `N ^ a y` with `y ∈ F b` and `N ^ (r + 1) y ∈ F (d - 3)`:
the class of `x ∈ F i` lies in it exactly when `x` is such a vector modulo `F (i - 1)`. -/
theorem mk_mem_map_comap_primitivePart_iff (hF : ∀ a, (F a).map N ≤ F (a - 2)) {b d i : ℤ}
    {r a : ℕ} (hd : b - 2 * r = d) (hi : b - 2 * a = i) (x : F i) :
    Submodule.Quotient.mk x ∈ ((N.primitivePart hF d).comap
        (N.gradedPiecePowMap hF r hd)).map (N.gradedPiecePowMap hF a hi) ↔
      (x : V) ∈ (F b ⊓ (F (d - 3)).comap (N ^ (r + 1))).map (N ^ a) ⊔ F (i - 1) := by
  constructor
  · rintro ⟨w, hw, hwx⟩
    induction w using Submodule.Quotient.induction_on with | _ y
    rw [SetLike.mem_coe, mem_comap, gradedPiecePowMap_mk, mk_mem_primitivePart_iff] at hw
    rw [gradedPiecePowMap_mk, Submodule.Subquotient.mk_eq_mk_iff] at hwx
    refine mem_sup.2 ⟨(N ^ a) y, mem_map_of_mem ⟨y.property, ?_⟩, x - (N ^ a) y, ?_,
      add_sub_cancel _ _⟩
    · rwa [SetLike.mem_coe, mem_comap, pow_succ', _root_.mul_apply_eq_comp]
    · simpa using neg_mem hwx
  · intro hx
    obtain ⟨_, ⟨y, ⟨hy, hNy⟩, rfl⟩, w, hw, hxw⟩ := mem_sup.1 hx
    rw [SetLike.mem_coe, mem_comap, pow_succ', _root_.mul_apply_eq_comp] at hNy
    refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, ?_, ?_⟩
    · rwa [SetLike.mem_coe, mem_comap, gradedPiecePowMap_mk, mk_mem_primitivePart_iff]
    · rw [gradedPiecePowMap_mk, Submodule.Subquotient.mk_eq_mk_iff, ← hxw]
      simpa using neg_mem hw

/-- A vector `y` with `N ^ (r + 1) y ∈ F (d - 3)` is sent by `N ^ a`, for `a > r`, into
`F (d + 2 r - 2 a - 1)`: the string through the class of `y` stops after `r` steps. -/
private theorem pow_apply_mem_of_lt (hF : ∀ a, (F a).map N ≤ F (a - 2)) {r a : ℕ} {d : ℤ}
    (hra : r < a) {y : V} (hy : (N ^ (r + 1)) y ∈ F (d - 3)) :
    (N ^ a) y ∈ F (d + 2 * r - 2 * a - 1) := by
  rw [show a = (a - (r + 1)) + (r + 1) by omega, pow_add, _root_.mul_apply_eq_comp]
  convert map_pow_le_of_map_le hF (a - (r + 1)) (d - 3) (mem_map_of_mem hy) using 2
  push_cast [Nat.cast_sub (show r + 1 ≤ a by omega)]
  ring

/-- The summand `N ^ a (N ^ r)⁻¹ P_d` of `gr_i` vanishes when `a > r`: the `N`-strings through
the classes of `(N ^ r)⁻¹ P_d` have length `r + 1`. -/
theorem map_comap_primitivePart_eq_bot (hF : ∀ a, (F a).map N ≤ F (a - 2)) {b d i : ℤ}
    {r a : ℕ} (hd : b - 2 * r = d) (hi : b - 2 * a = i) (hra : r < a) :
    ((N.primitivePart hF d).comap (N.gradedPiecePowMap hF r hd)).map
      (N.gradedPiecePowMap hF a hi) = ⊥ := by
  refine eq_bot_iff.2 fun z hz => ?_
  induction z using Submodule.Quotient.induction_on with | _ x
  obtain ⟨_, ⟨y, hy, rfl⟩, w, hw, hxw⟩ :=
    mem_sup.1 ((mk_mem_map_comap_primitivePart_iff hF hd hi x).1 hz)
  rw [mem_bot, Submodule.Subquotient.mk_eq_zero_iff, ← hxw]
  refine add_mem ?_ hw
  convert pow_apply_mem_of_lt hF hra hy.2 using 2
  omega

namespace IsMonodromyFiltration

variable {c : ℤ}

/-- Descending induction on the degree: a property of the degrees that holds wherever
`F (i - 1)` is everything, and descends from the degree `i + 2` to `i`, holds in every degree. -/
private theorem descending_induction (hF : N.IsMonodromyFiltration c F) {P : ℤ → Prop}
    (top : ∀ i, F (i - 1) = ⊤ → P i) (step : ∀ i, P (i + 2) → P i) (i : ℤ) : P i := by
  obtain ⟨B, hB⟩ := hF.exists_eq_top_and_eq_bot
  suffices H : ∀ m : ℕ, ∀ i : ℤ, c + B + 1 ≤ i + 2 * m → P i from
    H (B + 1 + (c - i).toNat) i (by omega)
  intro m
  induction m with
  | zero => exact fun i hi => top i ((hB _).1 (by omega))
  | succ m ih => exact fun i _ => step i (ih (i + 2) (by omega))

/-- If `N` maps `F (i + 2)` into the span of the summands of the primitive decomposition of
`F (i + 2)`, it maps it into the span of those of `F i`. -/
private theorem map_le_iSup_sup (hF : N.IsMonodromyFiltration c F) {i : ℤ}
    (hi : F (i + 2) ≤ (⨆ p : {p : ℕ × ℕ // (p.1 : ℤ) - 2 * p.2 = i + 2 - c},
      (F (c + p.val.1) ⊓ (F (c - p.val.1 - 3)).comap (N ^ (p.val.1 + 1))).map (N ^ p.val.2)) ⊔
        F (i + 2 - 1)) :
    (F (i + 2)).map N ≤ (⨆ p : {p : ℕ × ℕ // (p.1 : ℤ) - 2 * p.2 = i - c},
      (F (c + p.val.1) ⊓ (F (c - p.val.1 - 3)).comap (N ^ (p.val.1 + 1))).map (N ^ p.val.2)) ⊔
        F (i - 1) := by
  refine (map_mono hi).trans ?_
  rw [Submodule.map_sup, Submodule.map_iSup]
  refine sup_le_sup (iSup_le fun p => ?_) ((hF.map_le _).trans (hF.monotone (by omega)))
  -- `N` moves the summand `(r, a)` of degree `i + 2` to the summand `(r, a + 1)` of degree `i`.
  refine le_iSup_of_le ⟨(p.val.1, p.val.2 + 1), by push_cast; linarith [p.property]⟩ ?_
  rw [← Submodule.map_comp, ← mul_eq_comp, ← pow_succ']

/-- **Primitive decomposition, spanning.** Modulo `F (i - 1)`, the step `F i` of a monodromy
filtration centred at `c` is spanned by the images under `N ^ a` of the vectors
`y ∈ F (c + r)` with `N ^ (r + 1) y ∈ F (c - r - 3)`, for `r - 2 a = i - c`. -/
theorem iSup_map_pow_inf_comap_pow_sup (hF : N.IsMonodromyFiltration c F) (i : ℤ) :
    (⨆ p : {p : ℕ × ℕ // (p.1 : ℤ) - 2 * p.2 = i - c},
      (F (c + p.val.1) ⊓ (F (c - p.val.1 - 3)).comap (N ^ (p.val.1 + 1))).map (N ^ p.val.2)) ⊔
        F (i - 1) = F i := by
  refine le_antisymm (sup_le (iSup_le fun p => map_le_iff_le_comap.2 (inf_le_left.trans
    (hF.le_comap_pow (by linarith [p.property])))) (hF.monotone (by omega))) ?_
  -- Descending induction on `i`, from the steps where `F (i - 1)` is everything.
  induction i using hF.descending_induction with
  | top i hi =>
    rw [hi]
    exact le_sup_of_le_right le_top
  | step i ih =>
    have hN := hF.map_le_iSup_sup ih
    rcases lt_or_ge i c with hic | hic
    · -- Below the centre, `gr_i` is the image of `gr_{i + 2}` under `N`.
      rw [← hF.map_sup_of_lt hic]
      exact sup_le hN le_sup_right
    · -- At or above the centre, `gr_i` is spanned by the top classes of the strings of length
      -- `i - c + 1` and the image of `gr_{i + 2}` under `N`.
      obtain ⟨r, rfl⟩ : ∃ r : ℕ, i = c + r := ⟨(i - c).toNat, by omega⟩
      rw [← hF.inf_comap_pow_sup_map r]
      refine sup_le (le_sup_of_le_left (le_iSup_of_le ⟨(r, 0), by push_cast; ring⟩ ?_)) hN
      simp [Module.End.one_eq_id]

/-- The hypothesis of the independence statements below: `y a` is zero or lies in the summand
`(r, a)` of the degree `i` for the `r` with `r - 2 a = i - c`, that is,
`y a ∈ F (c + r)` with `N ^ (r + 1) (y a) ∈ F (c - r - 3)`. -/
private def IsSummandFamily (N : Module.End R V) (F : ℤ → Submodule R V) (c i : ℤ) (n : ℕ)
    (y : ℕ → V) : Prop :=
  ∀ a < n, y a = 0 ∨
    ∃ r : ℕ, (r : ℤ) - 2 * a = i - c ∧ y a ∈ F (c + r) ⊓ (F (c - r - 3)).comap (N ^ (r + 1))

/-- The conclusion of the independence statements below, for the degree `i`: if the sum of the
images `N ^ a (y a)` of a family of vectors of the summands lies in `F (i - 1)`, so does each
image. -/
private def IndepAt (N : Module.End R V) (F : ℤ → Submodule R V) (c i : ℤ) : Prop :=
  ∀ (n : ℕ) (y : ℕ → V), IsSummandFamily N F c i n y →
    ∑ a ∈ Finset.range n, (N ^ a) (y a) ∈ F (i - 1) → ∀ a < n, (N ^ a) (y a) ∈ F (i - 1)

/-- The image under `N ^ a` of a vector of the summand `(r, a)` lies in the degree
`c + r - 2 a`. -/
private theorem pow_apply_mem_of_isSummandFamily (hF : N.IsMonodromyFiltration c F) {i : ℤ}
    {n : ℕ} {y : ℕ → V} (hy : IsSummandFamily N F c i n y) {a : ℕ} (ha : a < n) :
    (N ^ a) (y a) ∈ F i := by
  obtain h | ⟨r, hr, hy, -⟩ := hy a ha
  · simp [h]
  · exact hF.le_comap_pow (by omega) hy

/-- Shifting a summand family: the vectors `y (k + a)` of a family of degree `i` form a family
of degree `i + 2 k`. -/
private theorem IsSummandFamily.shift {c i j : ℤ} {m : ℕ} {y : ℕ → V}
    (hy : IsSummandFamily N F c i m y) {k n : ℕ} (hkn : k + n ≤ m) (hj : i + 2 * k = j) :
    IsSummandFamily N F c j n fun a => y (k + a) := fun a ha => by
  obtain h | ⟨r, hr, hy⟩ := hy (k + a) (by omega)
  · exact Or.inl h
  · exact Or.inr ⟨r, by push_cast at hr; omega, hy⟩

/-- The sum of the images `N ^ a (y a)` of a summand family of the degree `i` lies in `F i`. -/
private theorem sum_pow_apply_mem_of_isSummandFamily (hF : N.IsMonodromyFiltration c F)
    {i : ℤ} {n : ℕ} {y : ℕ → V} (hy : IsSummandFamily N F c i n y) :
    ∑ a ∈ Finset.range n, (N ^ a) (y a) ∈ F i :=
  sum_mem fun _ ha => hF.pow_apply_mem_of_isSummandFamily hy (Finset.mem_range.1 ha)

/-- The inductive step of the independence: in degrees `i ≥ c - 1` it descends from the degree
`i + 2` to the degree `i`, since `N` is injective on `gr_{i + 2}` (as `i + 2 > c`). -/
private theorem indepAt_of_indepAt_add_two (hF : N.IsMonodromyFiltration c F) {i : ℤ}
    (hi : c - 1 ≤ i) (ih : IndepAt N F c (i + 2)) : IndepAt N F c i := by
  rintro (_ | n) y hy hsum a ha
  · omega
  rw [Nat.add_comm, Finset.sum_range_add, Finset.sum_range_one] at hsum
  -- Split off `y 0` and write the rest of the sum as `N z`.
  set z := ∑ a ∈ Finset.range n, (N ^ a) (y (1 + a)) with hz
  have hNz : N z = ∑ a ∈ Finset.range n, (N ^ (1 + a)) (y (1 + a)) := by
    simp [hz, map_sum, pow_add, _root_.mul_apply_eq_comp]
  have hy' : IsSummandFamily N F c (i + 2) n fun a => y (1 + a) := hy.shift (by omega) (by ring)
  have hzF : z ∈ F (i + 2) := hF.sum_pow_apply_mem_of_isSummandFamily hy'
  -- The vector `y 0` lies in `F (i - 1)`, by the directness of the recursive decomposition.
  have hsum' : N z + y 0 ∈ F (i - 1) := by
    rw [hNz, add_comm]
    simpa using hsum
  have hy0 : y 0 ∈ F (i - 1) := by
    obtain h | ⟨r, hr, hy0⟩ := hy 0 (by omega)
    · simp [h]
    obtain rfl : i = c + r := by push_cast at hr; omega
    rw [← hF.inf_comap_pow_inf_map_sup r]
    exact ⟨hy0, mem_sup.2 ⟨-N z, neg_mem (mem_map_of_mem hzF), N z + y 0, hsum', by abel⟩⟩
  have hNzF : N z ∈ F (i - 1) := by
    simpa using sub_mem hsum' hy0
  -- Since `N` is injective on `gr_{i + 2}`, the vector `z` lies in `F (i + 1)`.
  have hz1 : z ∈ F (i + 2 - 1) := by
    rw [← hF.inf_comap_of_lt (i := i + 2) (by omega)]
    exact ⟨hzF, by rwa [SetLike.mem_coe, mem_comap, show i + 2 - 3 = i - 1 by ring]⟩
  obtain _ | a := a
  · simpa using hy0
  have := ih n _ hy' hz1 a (by omega)
  rw [pow_succ', _root_.mul_apply_eq_comp, Nat.add_comm a 1]
  exact hF.monotone (by omega) (hF.map_le _ (mem_map_of_mem this))

/-- Independence at and above the degree `c - 1`, by descending induction. -/
private theorem indepAt_of_le (hF : N.IsMonodromyFiltration c F) {i : ℤ} (hi : c - 1 ≤ i) :
    IndepAt N F c i := by
  induction i using hF.descending_induction with
  | top i htop =>
    intro _ _ _ _ _ _
    rw [htop]
    exact mem_top
  | step i ih => exact hF.indepAt_of_indepAt_add_two hi (ih (by omega))

/-- Independence in every degree: below `c - 1`, the summands `(r, a)` with `a < c - i` vanish,
and `N ^ (c - i)` carries the others injectively from the degree `2 c - i`. -/
private theorem indepAt (hF : N.IsMonodromyFiltration c F) (i : ℤ) : IndepAt N F c i := by
  rcases le_or_gt (c - 1) i with hi | hi
  · exact hF.indepAt_of_le hi
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, i = c - s := ⟨(c - i).toNat, by omega⟩
  intro n y hy hsum
  -- The summands `(r, a)` with `a < s` vanish.
  have hlow : ∀ a < n, a < s → (N ^ a) (y a) ∈ F (c - s - 1) := fun a ha has => by
    obtain h | ⟨r, hr, hy⟩ := hy a ha
    · simp [h]
    · exact hF.monotone (by omega) (pow_apply_mem_of_lt hF.map_le (d := c - r) (by omega) hy.2)
  rcases le_or_gt n s with hns | hns
  · exact fun a ha => hlow a ha (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = s + m := ⟨n - s, by omega⟩
  rw [Finset.sum_range_add] at hsum
  -- The other summands are the images under `N ^ s` of those of the degree `c + s`.
  set z := ∑ a ∈ Finset.range m, (N ^ a) (y (s + a)) with hz
  have hy' : IsSummandFamily N F c (c + s) m fun a => y (s + a) := hy.shift le_rfl (by ring)
  have hzF : z ∈ F (c + s) := hF.sum_pow_apply_mem_of_isSummandFamily hy'
  have hNz : (N ^ s) z ∈ F (c - s - 1) := by
    have hlow' : ∑ a ∈ Finset.range s, (N ^ a) (y a) ∈ F (c - s - 1) :=
      sum_mem fun a ha => hlow a (by simp at ha; omega) (Finset.mem_range.1 ha)
    simpa [hz, map_sum, pow_add, _root_.mul_apply_eq_comp] using sub_mem hsum hlow'
  -- Since `N ^ s` is injective on `gr_{c + s}`, the vector `z` lies in `F (c + s - 1)`.
  have hz1 : z ∈ F (c + s - 1) := by
    rw [← hF.inf_comap_pow s]
    exact ⟨hzF, hNz⟩
  have hup := hF.indepAt_of_le (i := c + s) (by omega) m _ hy' hz1
  intro a ha
  rcases lt_or_ge a s with has | has
  · exact hlow a ha has
  obtain ⟨b, rfl⟩ : ∃ b, a = s + b := ⟨a - s, by omega⟩
  rw [pow_add, _root_.mul_apply_eq_comp]
  exact hF.le_comap_pow (by omega) (hup b (by omega))

/-- **Primitive decomposition, independence.** If a finite sum of vectors `N ^ a y_p` lies in
`F (i - 1)`, where `p = (r, a)` runs over distinct pairs with `r - 2 a = i - c`, and
`y_p ∈ F (c + r)` with `N ^ (r + 1) y_p ∈ F (c - r - 3)`, then each `N ^ a y_p` lies in
`F (i - 1)`. -/
theorem pow_apply_mem_of_sum_mem (hF : N.IsMonodromyFiltration c F) {i : ℤ}
    (s : Finset {p : ℕ × ℕ // (p.1 : ℤ) - 2 * p.2 = i - c}) (y : {p : ℕ × ℕ //
      (p.1 : ℤ) - 2 * p.2 = i - c} → V)
    (hy : ∀ p ∈ s, y p ∈ F (c + p.val.1) ⊓ (F (c - p.val.1 - 3)).comap (N ^ (p.val.1 + 1)))
    (hsum : ∑ p ∈ s, (N ^ p.val.2) (y p) ∈ F (i - 1)) :
    ∀ p ∈ s, (N ^ p.val.2) (y p) ∈ F (i - 1) := by
  classical
  -- Distinct pairs of the same degree have distinct second coordinates.
  have hinj : ∀ p q : {p : ℕ × ℕ // (p.1 : ℤ) - 2 * p.2 = i - c}, p.val.2 = q.val.2 → p = q :=
    fun p q h => Subtype.ext (Prod.ext (by have := p.property; have := q.property; omega) h)
  -- Collect the family by the power of `N`, as a family indexed by `a < n`.
  have hn : ∀ p ∈ s, p.val.2 < s.sup (fun p => p.val.2) + 1 := fun p hp =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun p => p.val.2) hp)
  obtain ⟨y', hy'⟩ : ∃ y' : ℕ → V, ∀ a, y' a = ∑ p ∈ s with p.val.2 = a, y p := ⟨_, fun _ => rfl⟩
  have hy'p : ∀ p ∈ s, y' p.val.2 = y p := fun p hp => by
    rw [hy']
    exact Finset.sum_eq_single_of_mem p (by simpa using hp) fun q hq hqp =>
      absurd (hinj q p (Finset.mem_filter.1 hq).2) hqp
  have hfam : IsSummandFamily N F c i (s.sup (fun p => p.val.2) + 1) y' := by
    intro a _
    by_cases h : ∃ p ∈ s, p.val.2 = a
    · obtain ⟨p, hp, rfl⟩ := h
      exact Or.inr ⟨p.val.1, p.property, hy'p p hp ▸ hy p hp⟩
    · simp only [not_exists, not_and] at h
      rw [hy']
      exact Or.inl (Finset.sum_eq_zero fun q hq =>
        absurd (Finset.mem_filter.1 hq).2 (h q (Finset.mem_filter.1 hq).1))
  have hsum' : ∑ a ∈ Finset.range (s.sup (fun p => p.val.2) + 1), (N ^ a) (y' a) =
      ∑ p ∈ s, (N ^ p.val.2) (y p) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p.val.2)
      (fun p hp => Finset.mem_range.2 (hn p hp))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hy', map_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  intro p hp
  rw [← hy'p p hp]
  exact hF.indepAt i _ y' hfam (hsum' ▸ hsum) p.val.2 (hn p hp)

/-- **Primitive decomposition** (Deligne, *Weil II*, 1.6.4). For a monodromy filtration `F` of
`N` centred at `c`, each graded piece `gr_i` is the internal direct sum of the summands
`N ^ a (N ^ r)⁻¹ P_{c - r}`, for the pairs `(r, a)` of natural numbers with `r - 2 a = i - c`:
the images under `N ^ a : gr_{c + r} → gr_i` of the preimages of the primitive parts
`P_{c - r}` under the isomorphisms `N ^ r : gr_{c + r} ≅ gr_{c - r}`. The summands with `a > r`
are zero, by `Module.End.map_comap_primitivePart_eq_bot`. -/
theorem isInternal_map_comap_primitivePart (hF : N.IsMonodromyFiltration c F) (i : ℤ) :
    DirectSum.IsInternal fun p : {p : ℕ × ℕ // (p.1 : ℤ) - 2 * p.2 = i - c} =>
      ((N.primitivePart hF.map_le (c - p.val.1)).comap
        (N.gradedPiecePowMap hF.map_le p.val.1 (a := c + p.val.1) (by ring))).map
        (N.gradedPiecePowMap hF.map_le p.val.2 (a := c + p.val.1) (b := i)
          (by have := p.property; omega)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum
    -- Lift each class to a vector `N ^ a y_p` of its summand, up to `F (i - 1)`.
    have hlift : ∀ p ∈ s, ∃ x : F i, v p = Submodule.Quotient.mk x ∧ ∃ y ∈ F (c + p.val.1) ⊓
        (F (c - p.val.1 - 3)).comap (N ^ (p.val.1 + 1)), (x : V) - (N ^ p.val.2) y ∈ F (i - 1) := by
      intro p hp
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (v p)
      have := (mk_mem_map_comap_primitivePart_iff hF.map_le (by ring)
        (by have := p.property; omega) x).1 (hx ▸ hv p hp)
      obtain ⟨_, ⟨y, hy, rfl⟩, w, hw, hyw⟩ := mem_sup.1 this
      exact ⟨x, hx.symm, y, hy, by rw [← hyw, add_sub_cancel_left]; exact hw⟩
    choose! x hx y hy hxy using hlift
    have hsumx : ∑ p ∈ s, (x p : V) ∈ F (i - 1) := by
      have h0 : Submodule.Quotient.mk (∑ p ∈ s, x p) = (0 : GradedPiece F i) := by
        rw [← hsum, ← Submodule.mkQ_apply, map_sum]
        exact Finset.sum_congr rfl fun p hp => (hx p hp).symm
      simpa using (Submodule.Subquotient.mk_eq_zero_iff _).1 h0
    have hsumy : ∑ p ∈ s, (N ^ p.val.2) (y p) ∈ F (i - 1) := by
      simpa [Finset.sum_sub_distrib] using sub_mem hsumx (sum_mem hxy)
    intro p hp
    rw [hx p hp, Submodule.Subquotient.mk_eq_zero_iff]
    simpa using add_mem (hxy p hp) (hF.pow_apply_mem_of_sum_mem s y hy hsumy p hp)
  · -- Write a representative as a sum of vectors of the summands, modulo `F (i - 1)`.
    have hle := le_sup_left.trans (hF.iSup_map_pow_inf_comap_pow_sup i).le
    refine eq_top_iff.2 fun z _ => ?_
    induction z using Submodule.Quotient.induction_on with | _ x
    obtain ⟨u, hu, w, hw, hx⟩ :=
      mem_sup.1 ((hF.iSup_map_pow_inf_comap_pow_sup i).ge x.property)
    rw [show Submodule.Quotient.mk x = Submodule.Quotient.mk ⟨u, hle hu⟩ by
      rw [Submodule.Subquotient.mk_eq_mk_iff, ← hx]
      simpa using hw]
    clear hx
    induction hu using Submodule.iSup_induction' with
    | mem p u hu =>
      exact mem_iSup_of_mem p ((mk_mem_map_comap_primitivePart_iff hF.map_le (by ring)
        (by have := p.property; omega) _).2 (mem_sup_left hu))
    | zero => exact zero_mem _
    | add u₁ u₂ _ _ h₁ h₂ =>
      -- The class of a sum is the sum of the classes.
      exact add_mem h₁ h₂

end IsMonodromyFiltration

end Module.End
