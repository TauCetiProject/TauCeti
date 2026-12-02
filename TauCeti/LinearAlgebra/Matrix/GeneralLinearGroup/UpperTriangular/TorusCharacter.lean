/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Int.WithZero
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Interval.Finset.Fin

/-!
# Modulus-normalized characters of the diagonal torus of `GL_m`

For a finite preordered index type `m`, a commutative monoid `G`, a commutative group `A`, and a
base character `δ : G →* A`, `TauCeti.normalizedTorusChar δ : (m → G →* A) ≃ ((m → G) →* A)` sends
`θ` to `t ↦ ∏ i : m, θ i (t i) * δ (t i) ^ #(Finset.univ.filter (i < ·))`, matching the
upper-triangular modulus shift for pro-`p` Iwahori exponents of `GL_m`.

## Main definitions

* `TauCeti.normalizedTorusChar`: `(m → G →* A) ≃ ((m → G) →* A)` twisted by
  `i ↦ δ ^ #(Finset.univ.filter (i < ·))`.
* `TauCeti.valuationPowChar`: `Rˣ →* A` sending `x ↦ u ^ WithZero.log (v x)`.

## Main results

* `TauCeti.normalizedTorusChar_apply`, `TauCeti.normalizedTorusChar_mulSingle`,
  `TauCeti.normalizedTorusChar_symm_apply`, `TauCeti.normalizedTorusChar_mulSingle_fin`,
  `TauCeti.normalizedTorusChar_comp_perm`, `TauCeti.normalizedTorusChar_comp_swap`.
* `TauCeti.valuationPowChar_apply`,
  `TauCeti.normalizedTorusChar_valuationPowChar_eq_prod_of_valuation_eq_one`,
  `TauCeti.comp_swap_mem_dominantTorus_of_valuation_eq`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC): `New.normAbsChar`, `New.torusChar`, `New.torusChar_mulSingle`
(`src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`) and `New.torusChar_comp_swap`
(`src/Lib/LocalGL/Iwahori/SortedExponents.lean`).
-/

public section

namespace TauCeti

open scoped Finset

section NormalizedTorusChar

variable {m G A : Type*} [Fintype m] [Preorder m] [DecidableEq m] [DecidableLT m]
  [CommMonoid G] [CommGroup A]

/-- Bijection from coordinate character families `θ : m → G →* A` to characters of `m → G`,
twisted by `i ↦ δ ^ #(Finset.univ.filter (i < ·))`. -/
def normalizedTorusChar (δ : G →* A) : (m → G →* A) ≃ ((m → G) →* A) :=
  (Equiv.mulRight fun i : m ↦ δ ^ #(Finset.univ.filter (i < ·))).trans
    (Pi.monoidHomMulEquiv (fun _ : m ↦ G) A).symm.toEquiv

@[simp]
theorem normalizedTorusChar_apply (δ : G →* A) (θ : m → G →* A) (t : m → G) :
    normalizedTorusChar δ θ t =
      ∏ i : m, θ i (t i) * δ (t i) ^ #(Finset.univ.filter (i < ·)) := by
  simp [normalizedTorusChar, Pi.monoidHomMulEquiv]

@[simp]
theorem normalizedTorusChar_mulSingle (δ : G →* A) (θ : m → G →* A) (i : m) (x : G) :
    normalizedTorusChar δ θ (Pi.mulSingle i x) = θ i x * δ x ^ #(Finset.univ.filter (i < ·)) := by
  rw [normalizedTorusChar_apply, Finset.prod_eq_single i]
  · simp
  · exact fun j _ hji ↦ by simp [Pi.mulSingle_eq_of_ne hji]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

@[simp]
theorem normalizedTorusChar_symm_apply (δ : G →* A) (ξ : (m → G) →* A) (i : m) (x : G) :
    (normalizedTorusChar δ).symm ξ i x =
      ξ (Pi.mulSingle i x) / δ x ^ #(Finset.univ.filter (i < ·)) := by
  simp [normalizedTorusChar, Pi.monoidHomMulEquiv, div_eq_mul_inv]

/-- Permuting `θ` by `σ : Equiv.Perm m` pulls back to `t ∘ σ.symm` up to the modulus coboundary
`∏ a : m, δ (t a) ^ ((#(Finset.univ.filter (a < ·)) : ℤ) - #(Finset.univ.filter (σ a < ·)))`. -/
theorem normalizedTorusChar_comp_perm (δ : G →* A) (θ : m → G →* A) (σ : Equiv.Perm m)
    (t : m → G) :
    normalizedTorusChar δ (θ ∘ σ) t =
      normalizedTorusChar δ θ (t ∘ σ.symm) *
        ∏ a : m,
          δ (t a) ^ ((#(Finset.univ.filter (a < ·)) : ℤ) - #(Finset.univ.filter (σ a < ·))) := by
  rw [normalizedTorusChar_apply, normalizedTorusChar_apply,
    ← Equiv.prod_comp σ fun b ↦
      θ b ((t ∘ σ.symm) b) * δ ((t ∘ σ.symm) b) ^ #(Finset.univ.filter (b < ·)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply, mul_assoc, ← zpow_natCast, ← zpow_add]
  congr 2; omega

end NormalizedTorusChar

section AdjacentSwap

variable {m G A : Type*} [Fintype m] [LinearOrder m] [CommMonoid G] [CommGroup A]

/-- Swapping two adjacent indices `i ⋖ j` in a finite linear order `m` swaps the corresponding
entries of `t` in `normalizedTorusChar` up to the ratio `δ (t i) / δ (t j)`. -/
theorem normalizedTorusChar_comp_swap (δ : G →* A) (θ : m → G →* A) {i j : m} (hcov : i ⋖ j)
    (t : m → G) :
    normalizedTorusChar δ (θ ∘ Equiv.swap i j) t =
      normalizedTorusChar δ θ (t ∘ Equiv.swap i j) * (δ (t i) / δ (t j)) := by
  have hfilter : Finset.univ.filter (i < ·) = insert j (Finset.univ.filter (j < ·)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hix ↦ eq_or_lt_of_le' (hcov.ge_of_gt hix),
      fun h ↦ h.elim (fun hxj ↦ hxj ▸ hcov.lt) hcov.lt.trans⟩
  have hcard : #(Finset.univ.filter (i < ·)) = #(Finset.univ.filter (j < ·)) + 1 := by
    rw [hfilter, Finset.card_insert_of_notMem (by simp)]
  rw [normalizedTorusChar_comp_perm, Equiv.symm_swap, Finset.prod_eq_mul i j hcov.ne]
  · simp [hcard, div_eq_mul_inv]
  · exact fun a _ ⟨hai, haj⟩ ↦ by simp [Equiv.swap_apply_of_ne_of_ne hai haj]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- On `Fin N`, the modulus exponent `#(Finset.univ.filter (i < ·))` at index `i` is `i.rev.val`. -/
theorem normalizedTorusChar_mulSingle_fin {N : ℕ} (δ : G →* A) (θ : Fin N → G →* A)
    (i : Fin N) (x : G) :
    normalizedTorusChar δ θ (Pi.mulSingle i x) = θ i x * δ x ^ i.rev.val := by
  have hIoi : Finset.univ.filter (i < ·) = Finset.Ioi i := by ext; simp
  have hcard : #(Finset.univ.filter (i < ·)) = i.rev.val := by
    rw [hIoi, Fin.card_Ioi, Fin.val_rev]; omega
  rw [normalizedTorusChar_mulSingle, hcard]

end AdjacentSwap

/-- The valuation-power character `Rˣ →* A` sending `x` to `u ^ WithZero.log (v x)`. -/
def valuationPowChar {R A : Type*} [Ring R] [Group A]
    (v : Valuation R (WithZero (Multiplicative ℤ))) (u : A) : Rˣ →* A where
  toFun x := u ^ WithZero.log (v (x : R))
  map_one' := by simp
  map_mul' x y := by
    have hne (z : Rˣ) : v (z : R) ≠ 0 := fun hz ↦ by
      have h1 : v ((z : R) * (z⁻¹ : Rˣ)) = 0 := by rw [map_mul, hz, zero_mul]
      rw [Units.mul_inv, map_one] at h1; exact one_ne_zero h1
    rw [Units.val_mul, map_mul, WithZero.log_mul (hne x) (hne y), zpow_add]

@[simp]
theorem valuationPowChar_apply {R A : Type*} [Ring R] [Group A]
    (v : Valuation R (WithZero (Multiplicative ℤ))) (u : A) (x : Rˣ) :
    valuationPowChar v u x = u ^ WithZero.log (v (x : R)) := by rfl

/-- On a tuple `t : m → Rˣ` of valuation-`1` units, the modulus twist drops out. -/
theorem normalizedTorusChar_valuationPowChar_eq_prod_of_valuation_eq_one {m R A : Type*}
    [Fintype m] [Preorder m] [DecidableEq m] [DecidableLT m] [CommRing R] [CommGroup A]
    (v : Valuation R (WithZero (Multiplicative ℤ))) (u : A) (θ : m → Rˣ →* A) {t : m → Rˣ}
    (ht : ∀ i : m, v (t i : R) = 1) :
    normalizedTorusChar (valuationPowChar v u) θ t = ∏ i : m, θ i (t i) := by
  simp [ht]

/-- Swapping two equal-valuation entries preserves membership in `dominantTorus m v`. -/
theorem comp_swap_mem_dominantTorus_of_valuation_eq {m R Γ₀ : Type*} [Preorder m] [DecidableEq m]
    [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] {v : Valuation R Γ₀} {t : m → Rˣ}
    (ht : t ∈ dominantTorus m v) {i j : m} (hv : v (t i : R) = v (t j : R)) :
    t ∘ Equiv.swap i j ∈ dominantTorus m v := by
  have hval (a : m) : v (t (Equiv.swap i j a) : R) = v (t a : R) := by
    rcases eq_or_ne a i with rfl | hai
    · simp [hv]
    · rcases eq_or_ne a j with rfl | haj
      · simp [hv]
      · simp [Equiv.swap_apply_of_ne_of_ne hai haj]
  rw [mem_dominantTorus_iff] at ht ⊢
  exact fun a b hab ↦ by simpa [Function.comp_apply, hval] using ht hab

end TauCeti
