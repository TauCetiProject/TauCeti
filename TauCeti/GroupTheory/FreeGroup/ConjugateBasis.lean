/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Conjugates of letters by the powers of another letter

Let `c` be a letter of the free group `F(α)`. The conjugates `cⁿ x c⁻ⁿ` of the letters `x ≠ c`
by the powers of `c`, for `n ∈ ℤ`, are pairwise distinct and freely generate a free subgroup of
`F(α)`. For `α = {a, b}` and `c = b` this is the classical embedding of a free group of countable
rank in the free group of rank two, sending the `i`-th generator to `bⁱ a b⁻ⁱ`. Transported along
an injective homomorphism `FreeGroup (Fin 2) →* G`, the same holds for the conjugates `bⁿ a b⁻ⁿ`
of any two elements `a` and `b` of a group `G` that freely generate a free subgroup.

## Main results

* `FreeGroup.injective_lift_conj_zpow_iff`: for a family of letters `f : ι → α` avoiding `c` and
  a family of exponents `k : ι → ℤ`, the homomorphism `FreeGroup ι →* FreeGroup α` sending `i` to
  `cᵏ⁽ⁱ⁾ f(i) c⁻ᵏ⁽ⁱ⁾` is injective exactly when the pairs `(f i, k i)` are pairwise distinct.
* `FreeGroup.injective_lift_conj_zpow_iff_of_ne`: for a letter `x ≠ c`, the family of conjugates
  `cᵏ⁽ⁱ⁾ x c⁻ᵏ⁽ⁱ⁾` freely generates a free subgroup of `FreeGroup α` exactly when the exponents
  `k i` are pairwise distinct.
* `TauCeti.injective_freeGroup_lift_conj_zpow_iff`: if `a` and `b` freely generate a free
  subgroup of a group `G`, then the family of conjugates `bᵏ⁽ⁱ⁾ a b⁻ᵏ⁽ⁱ⁾` freely generates a free
  subgroup exactly when the exponents `k i` are pairwise distinct. With the ping-pong lemma this
  finds free groups of every countable rank inside `SL(2, ℤ)`.

## Implementation notes

The conjugates `cⁿ x c⁻ⁿ`, for `x ≠ c` and `n ∈ ℤ`, form the Reidemeister–Schreier basis of the
kernel of the homomorphism `F(α) → ℤ` counting the exponent of `c`. Their freeness is made
concrete by the homomorphism from `F(α)` to the semidirect product `F(α × ℤ) ⋊ ℤ`, with `ℤ`
shifting the second coordinate of the letters, which sends `c` to the generator of `ℤ` and a
letter `x ≠ c` to the letter `(x, 0)`, hence `cⁿ x c⁻ⁿ` to the letter `(x, n)`.
-/

public section

namespace FreeGroup

variable {α ι : Type*}

variable (α) in
/-- The action of `ℤ` on `FreeGroup (α × ℤ)` by automorphisms, the integer `n` adding `n` to the
second coordinate of every letter. -/
private def shiftAction : Multiplicative ℤ →* MulAut (FreeGroup (α × ℤ)) where
  toFun n := freeGroupCongr ((Equiv.refl α).prodCongr (Equiv.addRight n.toAdd))
  map_one' := by
    ext
    simp
  map_mul' m n := by
    rw [MulAut.mul_def, freeGroupCongr_trans]
    congr 1
    ext ⟨x, z⟩ <;> simp [add_comm]

private theorem shiftAction_ofAdd_of (n : ℤ) (x : α) (m : ℤ) :
    shiftAction α (Multiplicative.ofAdd n) (of (x, m)) = of (x, m + n) := by
  simp [shiftAction]

/-- The homomorphism from `FreeGroup α` to the semidirect product `F(α × ℤ) ⋊ ℤ` sending the
letter `c` to the generator of `ℤ` and every other letter `x` to the letter `(x, 0)`. -/
private def toShiftSemidirect [DecidableEq α] (c : α) :
    FreeGroup α →* FreeGroup (α × ℤ) ⋊[shiftAction α] Multiplicative ℤ :=
  lift fun x => if x = c then SemidirectProduct.inr (Multiplicative.ofAdd 1)
    else SemidirectProduct.inl (of (x, 0))

private theorem toShiftSemidirect_conj_zpow [DecidableEq α] {c x : α} (hx : x ≠ c) (n : ℤ) :
    toShiftSemidirect c (of c ^ n * of x * (of c ^ n)⁻¹) = SemidirectProduct.inl (of (x, n)) := by
  -- `cⁿ` is sent to `n : ℤ`, and conjugation by `n` shifts the letter `(x, 0)` to `(x, n)`.
  have hc : toShiftSemidirect c (of c) ^ n = SemidirectProduct.inr (Multiplicative.ofAdd n) := by
    simp [toShiftSemidirect, ← map_zpow, ← ofAdd_zsmul]
  rw [← zero_add n, ← shiftAction_ofAdd_of, SemidirectProduct.inl_aut, _root_.map_inv, ← hc]
  simp [toShiftSemidirect, hx]

/- Composed with `toShiftSemidirect c`, the homomorphism of `injective_lift_conj_zpow_iff` is the
one induced by the map of letters `i ↦ (f i, k i)`. -/
private theorem toShiftSemidirect_comp_lift_conj_zpow [DecidableEq α] {c : α} {f : ι → α}
    (hc : ∀ i, f i ≠ c) (k : ι → ℤ) :
    (toShiftSemidirect c).comp (lift fun i => of c ^ k i * of (f i) * (of c ^ k i)⁻¹) =
      SemidirectProduct.inl.comp (map fun i => (f i, k i)) :=
  ext_hom _ _ fun i => by simp [toShiftSemidirect_conj_zpow (hc i)]

/-- Let `c` be a letter of `α`, `f : ι → α` a family of letters different from `c`, and
`k : ι → ℤ` a family of exponents. The homomorphism `FreeGroup ι →* FreeGroup α` sending `i` to
the conjugate `cᵏ⁽ⁱ⁾ f(i) c⁻ᵏ⁽ⁱ⁾` is injective, that is, these conjugates freely generate a free
subgroup of `FreeGroup α`, if and only if the pairs `(f i, k i)` are pairwise distinct. -/
theorem injective_lift_conj_zpow_iff {c : α} {f : ι → α} {k : ι → ℤ} (hc : ∀ i, f i ≠ c) :
    Function.Injective (lift fun i => of c ^ k i * of (f i) * (of c ^ k i)⁻¹) ↔
      Function.Injective fun i => (f i, k i) := by
  classical
  -- Equal pairs give equal generators, so injectivity of the lift forces distinct pairs.
  refine ⟨fun h i j hij => of_injective (h ?_), fun hfk => ?_⟩
  · simp only [Prod.mk.injEq] at hij
    simp [hij]
  refine Function.Injective.of_comp (f := toShiftSemidirect c) ?_
  rw [← MonoidHom.coe_comp, toShiftSemidirect_comp_lift_conj_zpow hc, MonoidHom.coe_comp]
  exact SemidirectProduct.inl_injective.comp (map_injective hfk)

/-- Let `x ≠ c` be two letters of `α`. The family of conjugates `cᵏ⁽ⁱ⁾ x c⁻ᵏ⁽ⁱ⁾` freely generates
a free subgroup of `FreeGroup α`, that is, its `lift` is injective, if and only if the exponents
`k i` are pairwise distinct. For `α = {a, b}`, `c = b` and `x = a`, this embeds `FreeGroup (Fin n)`
in `FreeGroup (Fin 2)` by sending the `i`-th generator to `bⁱ a b⁻ⁱ`. -/
theorem injective_lift_conj_zpow_iff_of_ne {c x : α} (hx : x ≠ c) {k : ι → ℤ} :
    Function.Injective (lift fun i => of c ^ k i * of x * (of c ^ k i)⁻¹) ↔
      Function.Injective k :=
  (injective_lift_conj_zpow_iff (f := fun _ => x) fun _ => hx).trans
    ⟨fun h _ _ hij => h (congrArg (Prod.mk x) hij), fun hk _ _ h => hk (Prod.ext_iff.1 h).2⟩

end FreeGroup

namespace TauCeti

variable {ι G : Type*} [Group G]

/-- **Free subgroups from conjugates.** Let `a` and `b` freely generate a free subgroup of `G`:
`FreeGroup.lift ![a, b]` is injective. For a family of exponents `k : ι → ℤ`, the indexed family
of conjugates `i ↦ b ^ k i * a * (b ^ k i)⁻¹` freely generates a free subgroup, that is, its
`FreeGroup.lift` is injective, if and only if `k` is injective. Indices with equal exponents give
the same conjugate twice, which breaks injectivity of the lift, though not freeness of the set of
conjugates. -/
theorem injective_freeGroup_lift_conj_zpow_iff {a b : G}
    (h : Function.Injective (FreeGroup.lift ![a, b])) {k : ι → ℤ} :
    Function.Injective (FreeGroup.lift fun i => b ^ k i * a * (b ^ k i)⁻¹) ↔
      Function.Injective k := by
  -- Equal exponents give equal generators, so injectivity of the lift forces distinct exponents.
  refine ⟨fun hl i j hij => FreeGroup.of_injective (hl (by simp [hij])), fun hk => ?_⟩
  -- The family is the image under `FreeGroup.lift ![a, b]` of the conjugates `bᵏ a b⁻ᵏ` of the
  -- letter `0` by powers of the letter `1` in `FreeGroup (Fin 2)`, which are a free basis.
  have hcomp : (FreeGroup.lift fun i => b ^ k i * a * (b ^ k i)⁻¹) =
      (FreeGroup.lift ![a, b]).comp (FreeGroup.lift fun i =>
        FreeGroup.of (1 : Fin 2) ^ k i * FreeGroup.of 0 * (FreeGroup.of 1 ^ k i)⁻¹) := by
    ext i
    simp
  rw [hcomp, MonoidHom.coe_comp]
  exact h.comp ((FreeGroup.injective_lift_conj_zpow_iff_of_ne Fin.zero_ne_one).2 hk)

end TauCeti
