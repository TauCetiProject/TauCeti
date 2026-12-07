/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Fin.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Step
public import TauCeti.RingTheory.Valuation.Discrete.Order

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

## Main results

* `TauCeti.normalizedTorusChar_apply`, `TauCeti.normalizedTorusChar_mulSingle`,
  `TauCeti.normalizedTorusChar_symm_apply`, `TauCeti.normalizedTorusChar_mulSingle_fin`,
  `TauCeti.normalizedTorusChar_comp_perm`, `TauCeti.normalizedTorusChar_comp_swap`,
  `TauCeti.normalizedTorusChar_comp_swap_stepTorus`,
  `TauCeti.normalizedTorusChar_comp_swap_stepTorus_ne`,
  `TauCeti.normalizedTorusChar_stepTorus_comp_swap_ne`.
* `TauCeti.normalizedTorusChar_powChar_eq_prod_of_valuation_eq_one`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC): `New.torusChar`, `New.torusChar_mulSingle`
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

/-- Evaluating `normalizedTorusChar δ (θ ∘ Equiv.swap i j)` at `stepTorus ϖ j` for a covering pair
`i ⋖ j` multiplies `normalizedTorusChar δ θ (stepTorus ϖ j)` by `θ j ϖ / θ i ϖ` (written
fraction-free). -/
theorem normalizedTorusChar_comp_swap_stepTorus {m G A : Type*} [Fintype m] [LinearOrder m]
    [CommGroup G] [CommGroup A] (δ : G →* A) (θ : m → G →* A) {i j : m} (hcov : i ⋖ j) (ϖ : G) :
    normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) * θ i ϖ =
      normalizedTorusChar δ θ (stepTorus ϖ j) * θ j ϖ := by
  have hw_swap : stepTorus ϖ j ∘ Equiv.swap i j =
      stepTorus ϖ j * Pi.mulSingle j ϖ * Pi.mulSingle i ϖ⁻¹ := by
    ext a
    simp only [Function.comp_apply, Pi.mul_apply, stepTorus_apply, Pi.mulSingle_apply]
    by_cases hai : a = i
    · subst hai; simp [hcov.lt, hcov.ne]
    · by_cases haj : a = j
      · subst haj; simp [hcov.lt, hcov.ne']
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj]; simp [hai, haj]
  have hcard : #(Finset.univ.filter (i < ·)) = #(Finset.univ.filter (j < ·)) + 1 := by
    have hf : Finset.univ.filter (i < ·) = insert j (Finset.univ.filter (j < ·)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (hcov.ge_of_gt h).eq_or_lt.imp Eq.symm id,
        fun h ↦ h.elim (· ▸ hcov.lt) (hcov.lt.trans ·)⟩
    rw [hf, Finset.card_insert_of_notMem (by simp)]
  rw [normalizedTorusChar_comp_swap δ θ hcov, stepTorus_of_lt _ hcov.lt,
    stepTorus_of_not_lt _ (lt_irrefl j), map_one, div_one, hw_swap, map_mul, map_mul,
    normalizedTorusChar_mulSingle, normalizedTorusChar_mulSingle, map_inv, map_inv, hcard,
    pow_succ, inv_pow]
  calc normalizedTorusChar δ θ (stepTorus ϖ j) * (θ j ϖ * δ ϖ ^ #(Finset.univ.filter (j < ·))) *
        ((θ i ϖ)⁻¹ * ((δ ϖ ^ #(Finset.univ.filter (j < ·)))⁻¹ * (δ ϖ)⁻¹)) * δ ϖ * θ i ϖ
      = normalizedTorusChar δ θ (stepTorus ϖ j) * θ j ϖ *
          (δ ϖ ^ #(Finset.univ.filter (j < ·)) * (δ ϖ ^ #(Finset.univ.filter (j < ·)))⁻¹) *
          ((δ ϖ)⁻¹ * δ ϖ) * ((θ i ϖ)⁻¹ * θ i ϖ) := by ac_rfl
    _ = normalizedTorusChar δ θ (stepTorus ϖ j) * θ j ϖ := by
      simp only [mul_inv_cancel, inv_mul_cancel, mul_one]

private theorem normalizedTorusChar_comp_swap_stepTorus_ne_mul {m G R : Type*} [Fintype m]
    [LinearOrder m] [CommGroup G] [CommRing R] (δ : G →* Rˣ) (θ : m → G →* Rˣ) {i j : m}
    (hcov : i ⋖ j) (ϖ : G) {c : R} (hne : (θ i ϖ : R) * c ≠ θ j ϖ) :
    (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) ≠
      (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * c := by
  intro heq
  have hmul : (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) * (θ i ϖ : R) =
      (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * (θ j ϖ : R) := by
    exact_mod_cast congrArg Units.val (normalizedTorusChar_comp_swap_stepTorus δ θ hcov ϖ)
  rw [heq] at hmul
  have h0 : (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * ((θ i ϖ : R) * c - θ j ϖ) = 0 := by
    linear_combination hmul
  exact hne (sub_eq_zero.mp
    ((normalizedTorusChar δ θ (stepTorus ϖ j)).isUnit.mul_right_eq_zero.mp h0))

/-- If `(θ i ϖ : R) ≠ θ j ϖ` for a covering pair `i ⋖ j`, then the swapped normalized torus
character differs from the original one at `stepTorus ϖ j`. -/
theorem normalizedTorusChar_comp_swap_stepTorus_ne {m G R : Type*} [Fintype m] [LinearOrder m]
    [CommGroup G] [CommRing R] (δ : G →* Rˣ) (θ : m → G →* Rˣ) {i j : m} (hcov : i ⋖ j) (ϖ : G)
    (hne : (θ i ϖ : R) ≠ θ j ϖ) :
    (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) ≠
      normalizedTorusChar δ θ (stepTorus ϖ j) := by
  simpa only [mul_one] using
    normalizedTorusChar_comp_swap_stepTorus_ne_mul δ θ hcov ϖ (c := 1) (by simpa only [mul_one])

/-- If `q * (δ ϖ : R) = 1` and `(θ i ϖ : R) ≠ q * θ j ϖ` for a covering pair `i ⋖ j`, then
`normalizedTorusChar δ θ` takes distinct values at `stepTorus ϖ j ∘ swap i j` and
`stepTorus ϖ j`. -/
theorem normalizedTorusChar_stepTorus_comp_swap_ne {m G R : Type*} [Fintype m] [LinearOrder m]
    [CommGroup G] [CommRing R] (δ : G →* Rˣ) (θ : m → G →* Rˣ) {i j : m} (hcov : i ⋖ j)
    (ϖ : G) (q : R) (hδ : q * (δ ϖ : R) = 1) (hne : (θ i ϖ : R) ≠ q * θ j ϖ) :
    (normalizedTorusChar δ θ (stepTorus ϖ j ∘ Equiv.swap i j) : R) ≠
      normalizedTorusChar δ θ (stepTorus ϖ j) := by
  intro heq
  have h1 : (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) =
      (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * (δ ϖ : R) := by
    have h := congrArg Units.val (normalizedTorusChar_comp_swap δ θ hcov (stepTorus ϖ j))
    simpa only [stepTorus_of_lt _ hcov.lt, stepTorus_of_not_lt _ (lt_irrefl j), map_one, div_one,
      Units.val_mul, heq] using h
  refine normalizedTorusChar_comp_swap_stepTorus_ne_mul δ θ hcov ϖ (c := (δ ϖ : R)) (fun h2 ↦ ?_) h1
  exact hne (by linear_combination congrArg (q * ·) h2 - (θ i ϖ : R) * hδ)

/-- On `Fin N`, the modulus exponent `#(Finset.univ.filter (i < ·))` at index `i` is `i.rev.val`. -/
theorem normalizedTorusChar_mulSingle_fin {N : ℕ} (δ : G →* A) (θ : Fin N → G →* A)
    (i : Fin N) (x : G) :
    normalizedTorusChar δ θ (Pi.mulSingle i x) = θ i x * δ x ^ i.rev.val := by
  have hcard : #(Finset.univ.filter (i < ·)) = i.rev.val := by
    rw [Finset.filter_lt_eq_Ioi, Fin.card_Ioi, Fin.val_rev]; omega
  rw [normalizedTorusChar_mulSingle, hcard]

end AdjacentSwap

/-- On a tuple `t : m → Rˣ` of valuation-`1` units, the modulus twist drops out. -/
theorem normalizedTorusChar_powChar_eq_prod_of_valuation_eq_one {m R A : Type*}
    [Fintype m] [Preorder m] [DecidableEq m] [DecidableLT m] [CommRing R] [CommGroup A]
    (v : Valuation R (WithZero (Multiplicative ℤ))) (u : A) (θ : m → Rˣ →* A) {t : m → Rˣ}
    (ht : ∀ i : m, v (t i : R) = 1) :
    normalizedTorusChar (v.powChar u) θ t = ∏ i : m, θ i (t i) := by
  simp [ht]

end TauCeti
