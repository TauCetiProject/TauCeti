/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import TauCeti.AlgebraicTopology.CyclicCategory.Basic
public import TauCeti.Data.Int.Range
public import TauCeti.RingTheory.CyclicCohomology.Cochain
import TauCeti.AlgebraicTopology.CyclicCategory.Relations
import TauCeti.AlgebraicTopology.CyclicCategory.Factorization
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The action of the paracyclic category on tuples of elements of a monoid

Let `M` be a monoid. A morphism `f : [m] ⟶ [n]` of the paracyclic category `Λ_∞`, that is, a
monotone map `f : ℤ → ℤ` with `f (j + (m + 1)) = f j + (n + 1)`, sends a tuple `x = (x₀, …, xₙ)` to
the tuple `(y₀, …, yₘ)` with

```text
yⱼ = ∏ xᵢ   over f (j - 1) < i ≤ f j, in increasing order of i,
```

where `x` is extended to a function on `ℤ` of period `n + 1`. This is a contravariant action, and it
depends only on the image of `f` in Connes' cyclic category `Λ`. The coface maps act by the
Hochschild faces, the codegeneracy maps insert `1`, and the cyclic operator rotates. So the
simplicial and cyclic identities of the cyclic bar construction all follow from the functoriality of
this one formula.

## Main definitions

* `TauCeti.ParacyclicCategory.periodicExtension x`: the periodic extension of a tuple to `ℤ`.
* `TauCeti.ParacyclicCategory.barMap f x`: the action of `f` on the tuple `x`.

## Main results

* `TauCeti.ParacyclicCategory.barMap_comp`: functoriality.
* `TauCeti.ParacyclicCategory.barMap_eq_of_homRel`: morphisms with the same image in `Λ` act in the
  same way.
* `TauCeti.ParacyclicCategory.barMap_τ`, `TauCeti.ParacyclicCategory.barMap_fromSimplex_map_δ`,
  `TauCeti.ParacyclicCategory.barMap_fromSimplex_map_σ`: the cyclic operator, faces and
  degeneracies.
* `TauCeti.ParacyclicCategory.prod_barMap`: in a commutative monoid the action preserves the product
  of all entries.
* `TauCeti.ParacyclicCategory.exists_barMap_eq_zero`: in a monoid with zero the action preserves the
  tuples with a zero entry.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.
* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*,
  [arXiv:1903.08295](https://arxiv.org/abs/1903.08295), §1.
-/

public section

open CategoryTheory

namespace TauCeti.ParacyclicCategory

variable {M N : Type*} {n : ℕ} {a b c : ParacyclicCategory}

/-- The extension of a tuple `(x₀, …, xₙ)` to a function on `ℤ` of period `n + 1`. -/
def periodicExtension (x : Fin (n + 1) → M) (i : ℤ) : M :=
  x (Int.divModEquiv (n + 1) i).2

/-- The periodic extension takes the value `x r` at `r + q (n + 1)`. -/
@[simp]
lemma periodicExtension_add_mul (x : Fin (n + 1) → M) (r : Fin (n + 1)) (q : ℤ) :
    periodicExtension x ((r : ℕ) + q * ((n : ℤ) + 1)) = x r := by
  have h := (Int.divModEquiv (n + 1)).apply_symm_apply (q, r)
  rw [Int.divModEquiv_symm_apply, add_comm (_ * _), Nat.cast_succ] at h
  rw [periodicExtension, h]

/-- The periodic extension agrees with `x` on `0, …, n`. -/
@[simp]
lemma periodicExtension_natCast (x : Fin (n + 1) → M) (r : Fin (n + 1)) :
    periodicExtension x (r : ℕ) = x r := by
  simpa using periodicExtension_add_mul x r 0

/-- The entry before `x₀` in the periodic extension is `xₙ`. -/
@[simp]
lemma periodicExtension_neg_one (x : Fin (n + 1) → M) :
    periodicExtension x (-1) = x (Fin.last n) := by
  simpa using periodicExtension_add_mul x (Fin.last n) (-1)

/-- Every integer is `r + q (n + 1)` with `0 ≤ r ≤ n`. -/
private lemma exists_eq_add_mul (n : ℕ) (i : ℤ) :
    ∃ (r : Fin (n + 1)) (q : ℤ), i = (r : ℕ) + q * ((n : ℤ) + 1) := by
  refine ⟨(Int.divModEquiv (n + 1) i).2, (Int.divModEquiv (n + 1) i).1, ?_⟩
  have h := (Int.divModEquiv (n + 1)).symm_apply_apply i
  rw [Int.divModEquiv_symm_apply, add_comm] at h
  exact_mod_cast h.symm

/-- The periodic extension has period `n + 1`. -/
lemma periodic_periodicExtension (x : Fin (n + 1) → M) :
    Function.Periodic (periodicExtension x) ((n : ℤ) + 1) := by
  intro i
  obtain ⟨r, q, rfl⟩ := exists_eq_add_mul n i
  rw [add_assoc, ← add_one_mul, periodicExtension_add_mul, periodicExtension_add_mul]

/-- Applying a map to every entry commutes with the periodic extension. -/
lemma comp_periodicExtension (φ : M → N) (x : Fin (n + 1) → M) :
    φ ∘ periodicExtension x = periodicExtension (φ ∘ x) := (rfl)

section Monoid

variable [Monoid M] [Monoid N]

/-- The action of a morphism `f : [m] ⟶ [n]` of the paracyclic category on tuples of elements of a
monoid: the `j`-th entry of `barMap f x` is the product of the `xᵢ` with `f (j - 1) < i ≤ f j`, in
increasing order of `i`, where `x` is extended periodically to all integers `i`. -/
def barMap (f : a ⟶ b) (x : Fin (b.len + 1) → M) (j : Fin (a.len + 1)) : M :=
  ((Int.range (f ((j : ℕ) - 1) + 1) (f (j : ℕ) + 1)).map (periodicExtension x)).prod

/-- The defining formula of `barMap`. -/
lemma barMap_apply (f : a ⟶ b) (x : Fin (b.len + 1) → M) (j : Fin (a.len + 1)) :
    barMap f x j =
      ((Int.range (f ((j : ℕ) - 1) + 1) (f (j : ℕ) + 1)).map (periodicExtension x)).prod :=
  (rfl)

/-- `barMap_apply` with the end points of the window given separately. The objects of `Λ_∞` in the
image of `fromSimplex` are `mk n` only up to unfolding, so the end points cannot be rewritten in
`barMap_apply` itself. -/
private lemma barMap_apply_of_eq {f : a ⟶ b} {j : Fin (a.len + 1)} {u v : ℤ}
    (h₁ : f ((j : ℕ) - 1) = u) (h₂ : f (j : ℕ) = v) (x : Fin (b.len + 1) → M) :
    barMap f x j = ((Int.range (u + 1) (v + 1)).map (periodicExtension x)).prod := by
  rw [barMap_apply, h₁, h₂]

/-- The entry of `barMap f x` at `j` when the window of `f` at `j` is `(l - 1, l]`. -/
private lemma barMap_apply_of_eq_natCast {f : a ⟶ b} {j : Fin (a.len + 1)} {l : Fin (b.len + 1)}
    (h₁ : f ((j : ℕ) - 1) = (l : ℕ) - 1) (h₂ : f (j : ℕ) = (l : ℕ)) (x : Fin (b.len + 1) → M) :
    barMap f x j = x l := by
  rw [barMap_apply_of_eq h₁ h₂, sub_add_cancel, Int.range_add_one_right, List.map_singleton,
    List.prod_singleton, periodicExtension_natCast]

/-- Translating a window by a multiple of the period does not change the product over it. -/
private lemma prod_map_range_add_mul (x : Fin (n + 1) → M) (u v q : ℤ) :
    ((Int.range (u + q * ((n : ℤ) + 1) + 1) (v + q * ((n : ℤ) + 1) + 1)).map
      (periodicExtension x)).prod =
      ((Int.range (u + 1) (v + 1)).map (periodicExtension x)).prod := by
  rw [add_right_comm u, add_right_comm v, ← Int.map_add_right_range, List.map_map]
  exact congrArg List.prod
    (List.map_congr_left fun i _ ↦ (periodic_periodicExtension x).int_mul q i)

/-- The formula defining `barMap f x` holds for the periodic extension at every integer. -/
lemma periodicExtension_barMap (f : a ⟶ b) (x : Fin (b.len + 1) → M) (i : ℤ) :
    periodicExtension (barMap f x) i =
      ((Int.range (f (i - 1) + 1) (f i + 1)).map (periodicExtension x)).prod := by
  obtain ⟨r, q, rfl⟩ := exists_eq_add_mul a.len i
  rw [periodicExtension_add_mul, barMap_apply, map_add_mul_len, add_sub_right_comm,
    map_add_mul_len, prod_map_range_add_mul]

/-- The products over the windows of `barMap f x` telescope. -/
lemma prod_map_range_periodicExtension_barMap (f : a ⟶ b) (x : Fin (b.len + 1) → M) (i j : ℤ) :
    ((Int.range (i + 1) (j + 1)).map (periodicExtension (barMap f x))).prod =
      ((Int.range (f i + 1) (f j + 1)).map (periodicExtension x)).prod := by
  rcases le_total j i with hij | hij
  · rw [Int.range_eq_nil (by omega), Int.range_eq_nil (by have := f.monotone_coe hij; omega)]
    rfl
  induction j, hij using Int.leInduction with
  | base => simp [Int.range_eq_nil]
  | succ j hij ih =>
    have hf : f i ≤ f j := f.monotone_coe hij
    have hf' : f j ≤ f (j + 1) := f.monotone_coe (by omega)
    rw [← Int.range_append_range (a := i + 1) (b := j + 1) (by omega) (by omega),
      ← Int.range_append_range (a := f i + 1) (b := f j + 1) (by omega) (by omega),
      List.map_append, List.map_append, List.prod_append, List.prod_append, ih]
    simp [periodicExtension_barMap]

/-- The identity of `[m]` acts as the identity. -/
@[simp]
lemma barMap_id (x : Fin (a.len + 1) → M) : barMap (𝟙 a) x = x := by
  ext j
  simp [barMap]

/-- **The action of `Λ_∞` on tuples is contravariantly functorial.** -/
@[simp]
lemma barMap_comp (f : a ⟶ b) (g : b ⟶ c) (x : Fin (c.len + 1) → M) :
    barMap (f ≫ g) x = barMap f (barMap g x) := by
  ext j
  exact (prod_map_range_periodicExtension_barMap g x _ _).symm

/-- Morphisms of `Λ_∞` with the same image in `Λ` act in the same way on tuples. -/
lemma barMap_eq_of_homRel {f g : a ⟶ b} (h : homRel f g) (x : Fin (b.len + 1) → M) :
    barMap f x = barMap g x := by
  obtain ⟨k, hk⟩ := (homRel_iff f g).1 h
  ext j
  rw [barMap_apply, barMap_apply, hk, hk, prod_map_range_add_mul]

/-- A homomorphism of monoids commutes with the action of `Λ_∞` on tuples. -/
lemma comp_barMap {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (φ : F) (f : a ⟶ b)
    (x : Fin (b.len + 1) → M) : φ ∘ barMap f x = barMap f (φ ∘ x) := by
  ext j
  simp [barMap, map_list_prod, comp_periodicExtension]

/-- The cyclic operator `τ_n` acts on tuples by `(x₀, …, xₙ) ↦ (xₙ, x₀, …, xₙ₋₁)`. -/
@[simp]
lemma barMap_τ (x : Fin (n + 1) → M) : barMap (τ n) x = x ∘ (finRotate (n + 1)).symm := by
  ext j
  have h : barMap (τ n) x j = periodicExtension x ((j : ℕ) - 1) := by
    rw [barMap_apply, τ_apply, τ_apply, sub_add_cancel]
    nth_rw 2 [← sub_add_cancel ((j : ℕ) : ℤ) 1]
    rw [add_sub_cancel_right, Int.range_add_one_right, List.map_singleton, List.prod_singleton]
  rw [h, Function.comp_apply]
  cases j using Fin.cases with
  | zero => simp [Fin.finRotate_symm_zero, -finRotate_symm_apply]
  | succ j => simpa [Fin.finRotate_symm_succ, -finRotate_symm_apply] using
      periodicExtension_natCast x j.castSucc

/-- The coface map `δ i` acts on tuples by the Hochschild face `dᵢ`. -/
@[simp]
lemma barMap_fromSimplex_map_δ (i : Fin (n + 2)) (x : Fin (n + 2) → M) :
    barMap (fromSimplex.map (SimplexCategory.δ i)) x = hochschildFace i x := by
  -- The last face is the zeroth face after a rotation, for both sides.
  suffices h : ∀ (i : Fin (n + 1)) (x : Fin (n + 2) → M),
      barMap (fromSimplex.map (SimplexCategory.δ i.castSucc)) x = hochschildFace i.castSucc x by
    induction i using Fin.lastCases with
    | cast i => exact h i x
    | last =>
      rw [← δ_zero_comp_τ, ← hochschildFace_zero_comp_finRotate_symm, ← barMap_τ]
      exact (barMap_comp _ _ x).trans (h 0 _)
  intro i x
  refine funext fun (k : Fin (n + 1)) ↦ ?_
  have h₁ : fromSimplex.map (SimplexCategory.δ i.castSucc) ((k : ℕ) - 1) =
      if (k : ℕ) ≤ i then ((k : ℕ) : ℤ) - 1 else (k : ℕ) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.cast_zero, zero_sub, fromSimplex_map_δ_apply_neg_one _ (by simp; omega)]
      simp
    · rw [show ((k : ℕ) : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
        fromSimplex_map_δ_apply_natCast _ (by omega), Fin.val_castSucc]
      split_ifs <;> omega
  have h₂ := fromSimplex_map_δ_apply_natCast i.castSucc (Nat.le_of_lt_succ k.isLt)
  rw [Fin.val_castSucc] at h₂
  rw [hochschildFace_castSucc]
  rcases lt_trichotomy (k : ℕ) i with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
    rw [ite_eq_left h.le] at h₁
    rw [ite_eq_left h] at h₂
    exact barMap_apply_of_eq_natCast (l := k.castSucc) h₁ h₂ x
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
    rw [ite_eq_left h.le] at h₁
    rw [ite_eq_right h.not_lt] at h₂
    refine (barMap_apply_of_eq h₁ h₂ x).trans ?_
    rw [← Int.range_append_range (b := (k : ℕ) + 1) (by omega) (by omega), sub_add_cancel,
      Int.range_add_one_right, Int.range_add_one_right, List.singleton_append, List.map_cons,
      List.map_singleton, List.prod_pair]
    exact congrArg₂ (· * ·) (periodicExtension_natCast x k.castSucc)
      (by simpa using periodicExtension_natCast x k.succ)
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
    rw [ite_eq_right h.not_ge] at h₁
    rw [ite_eq_right h.not_gt] at h₂
    exact barMap_apply_of_eq_natCast (l := k.succ) (h₁.trans (by simp)) (h₂.trans (by simp)) x

/-- The codegeneracy map `σ i` acts on tuples by inserting `1` after the `i`-th entry. -/
@[simp]
lemma barMap_fromSimplex_map_σ (i : Fin (n + 1)) (x : Fin (n + 1) → M) :
    barMap (fromSimplex.map (SimplexCategory.σ i)) x = i.succ.insertNth 1 x := by
  refine funext fun (k : Fin (n + 2)) ↦ ?_
  have h₁ : fromSimplex.map (SimplexCategory.σ i) ((k : ℕ) - 1) =
      if (i : ℕ) + 1 < k then ((k : ℕ) : ℤ) - 2 else (k : ℕ) - 1 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.cast_zero, zero_sub, fromSimplex_map_σ_apply_neg_one]
      simp
    · rw [show ((k : ℕ) : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
        fromSimplex_map_σ_apply_natCast _ (by omega)]
      split_ifs <;> omega
  have h₂ := fromSimplex_map_σ_apply_natCast i (Nat.le_of_lt_succ k.isLt)
  induction k using Fin.succAboveCases i.succ with
  | x =>
    rw [Fin.insertNth_apply_same]
    refine (barMap_apply_of_eq h₁ h₂ x).trans ?_
    simp [Int.range_eq_nil]
  | p l =>
    rw [Fin.insertNth_apply_succAbove]
    have hl := Fin.val_succAbove i.succ l
    rw [Fin.val_succ] at hl
    refine barMap_apply_of_eq_natCast (l := l) (h₁.trans ?_) (h₂.trans ?_) x <;>
      split_ifs at hl ⊢ <;> omega

end Monoid

section CommMonoid

variable [CommMonoid M]

/-- In a commutative monoid, the product over a window of length `n + 1` is the product of all
entries of the tuple. -/
private lemma prod_map_range_period (x : Fin (n + 1) → M) (u : ℤ) :
    ((Int.range (u + 1) (u + ((n : ℤ) + 1) + 1)).map (periodicExtension x)).prod = ∏ i, x i := by
  let c (u : ℤ) := ((Int.range (u + 1) (u + ((n : ℤ) + 1) + 1)).map (periodicExtension x)).prod
  have hc (u : ℤ) : c (u + 1) = c u := by
    -- Both windows contain `(u + 1, u + n + 1]`; the entries left over are one period apart.
    have h := periodic_periodicExtension x (u + 1)
    simp only [c]
    rw [← Int.range_append_range (a := u + 1 + 1) (b := u + 1 + ((n : ℤ) + 1)) (by omega)
        (by omega), add_right_comm u ((n : ℤ) + 1) 1,
      ← Int.range_append_range (a := u + 1) (b := u + 1 + 1) (by omega) (by omega),
      Int.range_add_one_right, Int.range_add_one_right, List.map_append, List.map_append,
      List.prod_append, List.prod_append, mul_comm, List.map_singleton, List.map_singleton, h]
  have h₀ : c (-1) = ∏ i, x i := by
    simp only [c]
    rw [neg_add_cancel, neg_add_eq_sub, sub_add_cancel, ← Nat.cast_succ, Int.range_zero_natCast,
      List.map_ofFn, List.prod_ofFn]
    simp
  suffices h : c u = c 0 by
    have := hc (-1)
    rw [neg_add_cancel] at this
    exact h.trans (this.trans h₀)
  induction u using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [hc, ih]
  | pred i ih => rw [← hc, sub_add_cancel, ih]

/-- In a commutative monoid, the action of `Λ_∞` on tuples preserves the product of the entries. -/
@[simp]
lemma prod_barMap (f : a ⟶ b) (x : Fin (b.len + 1) → M) : ∏ j, barMap f x j = ∏ i, x i := by
  have h := map_add_mul_len f (-1) 1
  rw [← prod_map_range_period (barMap f x) (-1), prod_map_range_periodicExtension_barMap f x,
    ← one_mul ((a.len : ℤ) + 1), h, one_mul, prod_map_range_period]

end CommMonoid

section MonoidWithZero

variable {P : Type*} [MonoidWithZero P]

/-- The action of `Λ_∞` on tuples of elements of a monoid with zero preserves the tuples with a
zero entry: the windows of a morphism of `Λ_∞` cover all of `ℤ`. -/
lemma exists_barMap_eq_zero (f : a ⟶ b) {x : Fin (b.len + 1) → P} (hx : ∃ i, x i = 0) :
    ∃ j, barMap f x j = 0 := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨m⟩ := a
  obtain ⟨n⟩ := b
  -- `i` lies in the window of `f` at `z`, the least integer with `i ≤ f z`.
  let g : mk m ⟶ mk n := f ≫ τZPow n (i : ℕ)
  have hg (z : ℤ) : g z = f z - (i : ℕ) := by rw [comp_apply, τZPow_apply]
  obtain ⟨z, h₁, h₂⟩ : ∃ z, 0 ≤ g z ∧ g (z - 1) < 0 :=
    ⟨rotationIndex g, apply_rotationIndex_nonneg g, apply_rotationIndex_sub_one_neg g⟩
  rw [hg] at h₁ h₂
  have hz : periodicExtension (barMap f x) z = 0 := by
    rw [periodicExtension_barMap]
    exact List.prod_eq_zero (List.mem_map.2
      ⟨(i : ℕ), Int.mem_range_iff.2 ⟨by omega, by omega⟩, by rw [periodicExtension_natCast, hi]⟩)
  obtain ⟨r, q, h⟩ := exists_eq_add_mul m z
  rw [h, periodicExtension_add_mul] at hz
  exact ⟨r, hz⟩

end MonoidWithZero

end TauCeti.ParacyclicCategory
