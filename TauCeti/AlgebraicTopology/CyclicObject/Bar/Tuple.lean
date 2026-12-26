/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Basic
public import TauCeti.Data.Int.Periodic
public import TauCeti.RingTheory.CyclicCohomology.Cochain
import TauCeti.AlgebraicTopology.CyclicCategory.Relations
import TauCeti.AlgebraicTopology.CyclicCategory.Factorization
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Data.List.Rotate
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The action of the paracyclic category on tuples of elements of a monoid

Let `M` be a monoid. A morphism `f : [m] ⟶ [n]` of the paracyclic category `Λ_∞`, that is, a
monotone map `f : ℤ → ℤ` with `f (j + (m + 1)) = f j + (n + 1)`, sends a tuple `x = (x₀, …, xₙ)` to
the tuple `(y₀, …, yₘ)` with

```text
yⱼ = ∏ xᵢ   over f (j - 1) < i ≤ f j, in increasing order of i,
```

where `x` is extended to a function on `ℤ` of period `n + 1` (`TauCeti.periodicExtension`). This is
a contravariant action, and it depends only on the image of `f` in Connes' cyclic category `Λ`. The
coface maps act by the Hochschild faces, the codegeneracy maps insert `1`, and the cyclic operator
rotates. So the simplicial and cyclic identities of the cyclic bar construction all follow from the
functoriality of this one formula.

## Main definitions

* `TauCeti.ParacyclicCategory.barMap f x`: the action of `f` on the tuple `x`.

## Main results

* `TauCeti.ParacyclicCategory.barMap_comp`: functoriality.
* `TauCeti.ParacyclicCategory.barMap_eq_of_homRel`: morphisms with the same image in `Λ` act in the
  same way.
* `TauCeti.ParacyclicCategory.barMap_τ`, `TauCeti.ParacyclicCategory.barMap_fromSimplex_map_δ`,
  `TauCeti.ParacyclicCategory.barMap_fromSimplex_map_σ`: the cyclic operator, faces and
  degeneracies.
* `TauCeti.ParacyclicCategory.apply_prod_ofFn_barMap`: the action preserves the ordered product of
  the entries up to cyclic rotation.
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
  rw [barMap_apply_of_eq h₁ h₂, sub_add_cancel, Int.range_succ_singleton, List.map_singleton,
    List.prod_singleton, periodicExtension_natCast]

/-- The formula defining `barMap f x` holds for the periodic extension at every integer. -/
lemma periodicExtension_barMap (f : a ⟶ b) (x : Fin (b.len + 1) → M) (i : ℤ) :
    periodicExtension (barMap f x) i =
      ((Int.range (f (i - 1) + 1) (f i + 1)).map (periodicExtension x)).prod := by
  -- The right hand side is periodic in `i`, and agrees with `barMap f x` on `0, …, m`.
  have h : Function.Periodic
      (fun i ↦ ((Int.range (f (i - 1) + 1) (f i + 1)).map (periodicExtension x)).prod)
      ((a.len + 1 : ℕ) : ℤ) := fun i ↦ by
    have hf (i : ℤ) : f (i + ((a.len + 1 : ℕ) : ℤ)) = f i + ((b.len + 1 : ℕ) : ℤ) := by
      simpa using map_add_mul_len f i 1
    simp only [add_sub_right_comm i, hf, add_right_comm _ _ (1 : ℤ),
      (periodic_periodicExtension x).map_intRange_add_add]
  exact (congrArg (periodicExtension · i) (funext (barMap_apply f x))).trans
    (congrFun h.periodicExtension_eq i)

/-- The product of the periodic extension of `barMap f x` over `(i, j]` is the product of the
periodic extension of `x` over `(f i, f j]`. -/
lemma prod_map_intRange_periodicExtension_barMap (f : a ⟶ b) (x : Fin (b.len + 1) → M) (i j : ℤ) :
    ((Int.range (i + 1) (j + 1)).map (periodicExtension (barMap f x))).prod =
      ((Int.range (f i + 1) (f j + 1)).map (periodicExtension x)).prod := by
  rcases le_total j i with hij | hij
  · have := f.monotone_coe hij
    rw [Int.range_eq_nil.2 (by omega), Int.range_eq_nil.2 (by omega)]
    rfl
  induction j, hij using Int.leInduction with
  | base => rw [Int.range_eq_nil.2 le_rfl, Int.range_eq_nil.2 le_rfl]; rfl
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
  rw [barMap_apply, barMap_apply, prod_map_intRange_periodicExtension_barMap, comp_apply,
    comp_apply]

/-- Morphisms of `Λ_∞` with the same image in `Λ` act in the same way on tuples. -/
lemma barMap_eq_of_homRel {f g : a ⟶ b} (h : homRel f g) (x : Fin (b.len + 1) → M) :
    barMap f x = barMap g x := by
  obtain ⟨k, hk⟩ := (homRel_iff f g).1 h
  ext j
  have hx : Function.Periodic (periodicExtension x) (k * ((b.len : ℤ) + 1)) := by
    simpa using (periodic_periodicExtension x).int_mul k
  rw [barMap_apply, barMap_apply, hk, hk, add_right_comm (f (_ - 1)), add_right_comm (f (j : ℕ)),
    hx.map_intRange_add_add]

/-- A homomorphism of monoids commutes with the action of `Λ_∞` on tuples. -/
lemma comp_barMap {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (φ : F) (f : a ⟶ b)
    (x : Fin (b.len + 1) → M) : φ ∘ barMap f x = barMap f (φ ∘ x) := by
  ext j
  simp [barMap, map_list_prod, comp_periodicExtension]

/-- The action of `Λ_∞` on tuples preserves the constant tuple `1`. -/
@[simp]
lemma barMap_one (f : a ⟶ b) : barMap f (1 : Fin (b.len + 1) → M) = 1 :=
  (comp_barMap (1 : M →* M) f 1).symm

/-- The action of `Λ_∞` on tuples of pairs is the action on both components. -/
lemma barMap_prodMk (f : a ⟶ b) (x : Fin (b.len + 1) → M) (y : Fin (b.len + 1) → N) :
    barMap f (fun i ↦ (x i, y i)) = fun i ↦ (barMap f x i, barMap f y i) :=
  funext fun i ↦ Prod.ext (congrFun (comp_barMap (MonoidHom.fst M N) f fun i ↦ (x i, y i)) i)
    (congrFun (comp_barMap (MonoidHom.snd M N) f fun i ↦ (x i, y i)) i)

/-- The cyclic operator `τ_n` acts on tuples by `(x₀, …, xₙ) ↦ (xₙ, x₀, …, xₙ₋₁)`. -/
@[simp]
lemma barMap_τ (x : Fin (n + 1) → M) : barMap (τ n) x = x ∘ (finRotate (n + 1)).symm := by
  ext j
  have h : barMap (τ n) x j = periodicExtension x ((j : ℕ) - 1) := by
    rw [barMap_apply_of_eq (τ_apply n _) (τ_apply n _), sub_add_cancel, Int.range_succ_singleton,
      List.map_singleton, List.prod_singleton]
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
  have h₁ := fromSimplex_map_δ_apply_natCast_sub_one i.castSucc (Nat.le_of_lt_succ i.isLt) k.isLt.le
  have h₂ := fromSimplex_map_δ_apply_natCast i.castSucc (Nat.le_of_lt_succ k.isLt)
  rw [Fin.val_castSucc] at h₁ h₂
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
      Int.range_succ_singleton, Int.range_succ_singleton, List.singleton_append, List.map_cons,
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
  have h₁ := fromSimplex_map_σ_apply_natCast_sub_one i k.isLt.le
  have h₂ := fromSimplex_map_σ_apply_natCast i (Nat.le_of_lt_succ k.isLt)
  induction k using Fin.succAboveCases i.succ with
  | x =>
    rw [Fin.insertNth_apply_same]
    refine (barMap_apply_of_eq h₁ h₂ x).trans ?_
    rw [Int.range_eq_nil.2 (by rw [Fin.val_succ]; split_ifs <;> omega)]
    rfl
  | p l =>
    rw [Fin.insertNth_apply_succAbove]
    have hl := Fin.val_succAbove i.succ l
    rw [Fin.val_succ] at hl
    refine barMap_apply_of_eq_natCast (l := l) (h₁.trans ?_) (h₂.trans ?_) x <;>
      split_ifs at hl ⊢ <;> omega

/-- **The action of `Λ_∞` on tuples preserves the cyclic product.** If `t (a * b) = t (b * a)` for
all `a` and `b`, for example for the projection of a free monoid to cyclic words, then the action
preserves the value of `t` at the ordered product of the entries. -/
lemma apply_prod_ofFn_barMap {T : Type*} {t : M → T} (ht : ∀ a b, t (a * b) = t (b * a))
    (f : a ⟶ b) (x : Fin (b.len + 1) → M) :
    t (List.ofFn (barMap f x)).prod = t (List.ofFn x).prod := by
  -- Both sides are values of `t` at products of a periodic extension over the length of a period.
  have key {n : ℕ} (y : Fin (n + 1) → M) (u : ℤ) :
      t (List.ofFn y).prod =
        t ((Int.range (u + 1) (u + 1 * ((n : ℤ) + 1) + 1)).map (periodicExtension y)).prod := by
    have h := ((periodic_periodicExtension y).isRotated_map_intRange_add (u + 1)).apply_prod_eq ht
    rw [add_right_comm, Nat.cast_succ] at h
    simpa using h.symm
  rw [key _ (-1), prod_map_intRange_periodicExtension_barMap, map_add_mul_len, ← key]

end Monoid

section CommMonoid

variable [CommMonoid M]

/-- In a commutative monoid, the action of `Λ_∞` on tuples preserves the product of the entries. -/
@[simp]
lemma prod_barMap (f : a ⟶ b) (x : Fin (b.len + 1) → M) : ∏ j, barMap f x j = ∏ i, x i := by
  simpa only [List.prod_ofFn, id] using apply_prod_ofFn_barMap (t := id) mul_comm f x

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
  rw [periodicExtension_apply] at hz
  exact ⟨_, hz⟩

end MonoidWithZero

end TauCeti.ParacyclicCategory
