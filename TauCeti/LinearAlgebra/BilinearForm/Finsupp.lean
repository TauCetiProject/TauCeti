/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic.Ring

/-!
# Bilinear forms on finitely supported functions

Coordinate expansions and exchange of bilinear forms on `I →₀ R` over a commutative ring.
Exchange keeps a form on the vectors vanishing at a chosen coordinate and prescribes its cross
terms by a linear functional on that kernel. The exchanged form is alternating when the
original form vanishes on the diagonal of the kernel.

## Main definitions

* `LinearMap.BilinForm.exchange`: the form with the prescribed restriction and cross terms.

## Main results

* `LinearMap.BilinForm.IsAlt.apply_eq_erase`: an alternating form is determined by its values on
  the coefficient-erased arguments and its cross terms with a coordinate vector.
* `LinearMap.BilinForm.isAlt_exchange`: the exchanged form is alternating if the original form
  vanishes on the diagonal of the kernel.
* `LinearMap.BilinForm.IsAlt.eq_exchange`: an alternating form is determined by its restriction
  to the kernel and its cross terms.
-/

public section

namespace LinearMap.BilinForm

variable {I : Type*}

/-- An alternating form on `I →₀ R`, expanded along `a = a_k e_k + a°` and `b = b_k e_k + b°`
with `a° = a - a_k e_k`: `Λ'(a, b) = Λ'(a°, b°) + a_k * Λ'(e_k, b°) - b_k * Λ'(e_k, a°)`. -/
theorem IsAlt.apply_eq_erase {R : Type*} [CommRing R] {Λ' : LinearMap.BilinForm R (I →₀ R)}
    (hΛ' : Λ'.IsAlt) (k : I) (a b : I →₀ R) :
    Λ' a b = Λ' (a.erase k) (b.erase k) + a k * Λ' (Finsupp.single k 1) (b.erase k) -
      b k * Λ' (Finsupp.single k 1) (a.erase k) := by
  have hs (n : R) : Finsupp.single k n = n • Finsupp.single k (1 : R) := by
    rw [Finsupp.smul_single_one]
  conv_lhs => rw [← Finsupp.single_add_erase k a, ← Finsupp.single_add_erase k b,
    hs (a k), hs (b k)]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hΛ'.self_eq_zero, ← hΛ'.neg_eq (a.erase k)]
  ring

variable {R : Type*} [CommRing R]

/-- The exchanged bilinear form in direction `k` with cross terms `l`, a linear functional on the
exponents vanishing at `k`: it agrees with `Λ` on these exponents and pairs `e_k` with them by
`l`, namely `Λ'(a, b) = Λ(a°, b°) + a_k * l(b°) - b_k * l(a°)` with `a° = a - a_k e_k`. -/
noncomputable def exchange (Λ : LinearMap.BilinForm R (I →₀ R)) (k : I)
    (l : Module.Dual R (FunLike.evalLinearMap R (I →₀ R) k).ker) : LinearMap.BilinForm R (I →₀ R) :=
  let erase : (I →₀ R) →ₗ[R] I →₀ R :=
    { Finsupp.eraseAddHom k with
      map_smul' := fun r a ↦ by
        classical
        ext i
        simp [Finsupp.eraseAddHom, Finsupp.erase_apply] }
  let l' := l ∘ₗ erase.codRestrict _ fun _ ↦ LinearMap.mem_ker.mpr Finsupp.erase_same
  Λ.compl₁₂ erase erase +
    (FunLike.evalLinearMap R (I →₀ R) k).smulRight l' -
      ((FunLike.evalLinearMap R (I →₀ R) k).smulRight l').flip

/-- The exchanged form is `Λ'(a, b) = Λ(a°, b°) + a_k * l(b°) - b_k * l(a°)`. -/
@[simp low]
theorem exchange_apply (Λ : LinearMap.BilinForm R (I →₀ R)) (k : I)
    (l : Module.Dual R (FunLike.evalLinearMap R (I →₀ R) k).ker) (a b : I →₀ R) :
    Λ.exchange k l a b = Λ (a.erase k) (b.erase k) +
      a k * l ⟨b.erase k, LinearMap.mem_ker.mpr Finsupp.erase_same⟩ -
        b k * l ⟨a.erase k, LinearMap.mem_ker.mpr Finsupp.erase_same⟩ := by
  simp [exchange, LinearMap.codRestrict]

/-- The exchanged form is alternating when `Λ` vanishes on the diagonal of the exponents
vanishing at `k`, in particular when `Λ` is alternating. -/
theorem isAlt_exchange {Λ : LinearMap.BilinForm R (I →₀ R)} (k : I)
    (hΛ : ∀ a : I →₀ R, a k = 0 → Λ a a = 0)
    (l : Module.Dual R (FunLike.evalLinearMap R (I →₀ R) k).ker) : (Λ.exchange k l).IsAlt :=
  fun a ↦ by rw [exchange_apply, hΛ _ Finsupp.erase_same, zero_add, sub_self]

/-- The exchanged form agrees with `Λ` on exponents vanishing at `k`. -/
@[simp]
theorem exchange_apply_of_apply_eq_zero (Λ : LinearMap.BilinForm R (I →₀ R)) {k : I}
    (l : Module.Dual R (FunLike.evalLinearMap R (I →₀ R) k).ker) {a b : I →₀ R} (ha : a k = 0)
    (hb : b k = 0) : Λ.exchange k l a b = Λ a b := by
  rw [exchange_apply, ha, hb, zero_mul, zero_mul, add_zero, sub_zero,
    Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr ha),
    Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hb)]

/-- The exchanged form pairs `e_k` with `b` by `l(b°)`. -/
@[simp]
theorem exchange_single_self_apply (Λ : LinearMap.BilinForm R (I →₀ R)) (k : I)
    (l : Module.Dual R (FunLike.evalLinearMap R (I →₀ R) k).ker) (b : I →₀ R) :
    Λ.exchange k l (Finsupp.single k 1) b =
      l ⟨b.erase k, LinearMap.mem_ker.mpr Finsupp.erase_same⟩ := by
  have hzero : (⟨0, (FunLike.evalLinearMap R (I →₀ R) k).map_zero⟩ :
      (FunLike.evalLinearMap R (I →₀ R) k).ker) = 0 := Subtype.ext rfl
  simp [exchange_apply, hzero]

/-- An alternating form that agrees with `Λ` on the exponents vanishing at `k` and pairs `e_k`
with them by `l` is the exchanged form `Λ.exchange k l`. -/
theorem IsAlt.eq_exchange {Λ Λ' : LinearMap.BilinForm R (I →₀ R)} (hΛ' : Λ'.IsAlt) {k : I}
    {l : Module.Dual R (FunLike.evalLinearMap R (I →₀ R) k).ker}
    (hΛΛ' : ∀ a b : I →₀ R, a k = 0 → b k = 0 → Λ' a b = Λ a b)
    (hl : ∀ b : (FunLike.evalLinearMap R (I →₀ R) k).ker, Λ' (Finsupp.single k 1) b = l b) :
    Λ' = Λ.exchange k l :=
  LinearMap.BilinForm.ext fun a b ↦ by
    rw [hΛ'.apply_eq_erase k, exchange_apply, hΛΛ' _ _ Finsupp.erase_same Finsupp.erase_same,
      ← hl, ← hl]

end LinearMap.BilinForm
