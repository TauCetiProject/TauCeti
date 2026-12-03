/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Order.Cover
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Fintype.BigOperators

/-!
# Shifted torus characters for `GL_m`

For a finite index type `m` with a strict order `<`, a monoid `G`, a commutative group `H`, and a
base character `ν : G →* H`, `TauCeti.shiftedTorusChar ν` is the bijection
`(m → G →* H) ≃ ((m → G) →* H)` sending `θ` to `t ↦ ∏ i : m, θ i (t i) * ν (t i) ^ #{k | i < k}`.
For `m = Fin N`, `#{k : Fin N | i < k} = N - 1 - i`, recovering the unnormalized principal-series
torus character `ξ_θ(t) = ∏ i, θ_i(t_i) · |t_i|^{N - 1 - i}` for `GL_N`. Transporting along
`TauCeti.diagGL` yields `Valuation.shiftedDominantChar` on `v.dominantDiagSubmonoid m`.

## Main definitions and results

* `TauCeti.shiftedTorusChar`, `TauCeti.shiftedTorusChar_apply`,
  `TauCeti.shiftedTorusChar_mulSingle`, `TauCeti.shiftedTorusChar_symm_apply`: the shifted torus
  character bijection and its evaluation / inverse formulas.
* `TauCeti.shiftedTorusChar_eq_prod_of_map_eq_one`: reduction when `∀ i, ν (t i) = 1`.
* `TauCeti.shiftedTorusChar_comp_equiv`, `TauCeti.shiftedTorusChar_comp_swap`: permutation and
  adjacent-swap (`i ⋖ j`) transformation laws.
* `Valuation.shiftedDominantChar`, `Valuation.shiftedDominantChar_diagGL`: induced character on
  `v.dominantDiagSubmonoid m`.

## References

* W. Casselman, *The unramified principal series of p-adic groups I*, Compositio Math. 40 (1980),
  387–406.
* T. J. Haines, R. E. Kottwitz, and A. Prasad, *Iwahori–Hecke algebras*, J. Ramanujan Math. Soc.
  25 (2010), 113–145.

## Provenance

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` (`New.torusChar`, `New.torusChar_mulSingle`)
  and `src/Lib/LocalGL/Iwahori/SortedExponents.lean` (`New.torusChar_comp_swap`), generalized to
  arbitrary monoids `G`, commutative groups `H`, characters `ν : G →* H`, and finite ordered `m`.
-/

public section

namespace TauCeti

open Finset

section Basic

variable {m G H : Type*} [Fintype m] [DecidableEq m] [LT m] [DecidableLT m]
  [Monoid G] [CommGroup H]

/-- The bijection `(m → G →* H) ≃ ((m → G) →* H)` twisting each coordinate character `θ i` by
`ν ^ #{k : m | i < k}` before taking the product over `i : m`. -/
def shiftedTorusChar (ν : G →* H) : (m → G →* H) ≃ ((m → G) →* H) where
  toFun θ :=
    { toFun t := ∏ i : m, θ i (t i) * ν (t i) ^ #{k : m | i < k}
      map_one' := by simp
      map_mul' t₁ t₂ := by
        simp only [Pi.mul_apply, map_mul, mul_pow, prod_mul_distrib]; ac_rfl }
  invFun ξ i :=
    { toFun x := ξ (Pi.mulSingle i x) / ν x ^ #{k : m | i < k}
      map_one' := by simp
      map_mul' x y := by rw [Pi.mulSingle_mul, map_mul, map_mul, mul_pow, mul_div_mul_comm] }
  left_inv θ := by
    ext i x
    have hprod : ∏ j : m, θ j (Pi.mulSingle (M := fun _ ↦ G) i x j) *
        ν (Pi.mulSingle (M := fun _ ↦ G) i x j) ^ #{k : m | j < k} =
        θ i x * ν x ^ #{k : m | i < k} := by
      rw [prod_eq_single i (fun j _ hji ↦ by simp [Pi.mulSingle_eq_of_ne hji]) (by simp)]; simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]; rw [hprod, mul_div_cancel_right]
  right_inv ξ := by
    ext t
    have haux (s : Finset m) :
        ∏ i ∈ s, ξ (Pi.mulSingle i (t i)) = ξ (fun j ↦ if j ∈ s then t j else 1) := by
      induction s using Finset.induction_on with
      | empty => simp only [prod_empty, notMem_empty, ↓reduceIte]; exact (map_one ξ).symm
      | insert a s ha ih =>
        rw [prod_insert ha, ih, ← map_mul]; congr 1; ext j; by_cases hja : j = a <;> simp_all
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, div_mul_cancel]; simpa using haux univ

/-- Explicit product formula for `shiftedTorusChar ν θ t`. -/
theorem shiftedTorusChar_apply (ν : G →* H) (θ : m → G →* H) (t : m → G) :
    shiftedTorusChar ν θ t = ∏ i : m, θ i (t i) * ν (t i) ^ #{k : m | i < k} := by rfl

/-- Evaluation of `shiftedTorusChar ν θ` on a single-coordinate tuple `Pi.mulSingle i x`. -/
@[simp]
theorem shiftedTorusChar_mulSingle (ν : G →* H) (θ : m → G →* H) (i : m) (x : G) :
    shiftedTorusChar ν θ (Pi.mulSingle i x) = θ i x * ν x ^ #{k : m | i < k} := by
  rw [shiftedTorusChar_apply,
    prod_eq_single i (fun j _ hji ↦ by simp [Pi.mulSingle_eq_of_ne hji]) (by simp)]; simp

/-- Explicit formula for the inverse `(shiftedTorusChar ν).symm`. -/
@[simp]
theorem shiftedTorusChar_symm_apply (ν : G →* H) (ξ : (m → G) →* H) (i : m) (x : G) :
    (shiftedTorusChar ν).symm ξ i x = ξ (Pi.mulSingle i x) / ν x ^ #{k : m | i < k} := by rfl

/-- If every entry of `t` lies in the kernel of `ν`, then `shiftedTorusChar ν θ t` reduces to
`∏ i, θ i (t i)`. -/
theorem shiftedTorusChar_eq_prod_of_map_eq_one (ν : G →* H) (θ : m → G →* H) {t : m → G}
    (ht : ∀ i : m, ν (t i) = 1) :
    shiftedTorusChar ν θ t = ∏ i : m, θ i (t i) := by
  simp [shiftedTorusChar_apply, ht]

/-- Permuting `θ` by `σ : Equiv.Perm m` corresponds to permuting `t` by `σ.symm` up to the modulus
discrepancy `∏ i, ν (t i) ^ ((#{k : m | i < k} : ℤ) - #{k : m | σ i < k})`. -/
theorem shiftedTorusChar_comp_equiv (ν : G →* H) (θ : m → G →* H) (σ : Equiv.Perm m) (t : m → G) :
    shiftedTorusChar ν (θ ∘ σ) t =
      shiftedTorusChar ν θ (t ∘ σ.symm) *
        ∏ i : m, ν (t i) ^ ((#{k : m | i < k} : ℤ) - #{k : m | σ i < k}) := by
  have hshift : shiftedTorusChar ν θ (t ∘ σ.symm) =
      ∏ i : m, θ (σ i) (t i) * ν (t i) ^ #{k : m | σ i < k} := by
    rw [shiftedTorusChar_apply]
    exact Fintype.prod_equiv σ.symm _ _ fun j ↦ by simp [Function.comp_apply]
  rw [shiftedTorusChar_apply, hshift, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, mul_assoc, ← zpow_natCast (ν (t i)) #{k : m | σ i < k},
    ← zpow_add, add_sub_cancel, zpow_natCast]

end Basic

section LinearOrder

variable {m G H : Type*} [Fintype m] [LinearOrder m] [Monoid G] [CommGroup H]

/-- Exchanging two adjacent coordinate characters (`i ⋖ j`) in `shiftedTorusChar ν θ` amounts to
exchanging the corresponding entries of `t`, up to the factor `ν (t i) / ν (t j)`. -/
theorem shiftedTorusChar_comp_swap (ν : G →* H) (θ : m → G →* H) {i j : m} (hcov : i ⋖ j)
    (t : m → G) :
    shiftedTorusChar ν (θ ∘ Equiv.swap i j) t =
      shiftedTorusChar ν θ (t ∘ Equiv.swap i j) * (ν (t i) / ν (t j)) := by
  have hcard : #{k : m | i < k} = #{k : m | j < k} + 1 := by
    have hset : (univ.filter fun k : m ↦ i < k) = insert j (univ.filter fun k : m ↦ j < k) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert]
      exact ⟨fun hik ↦ (hcov.ge_of_gt hik).eq_or_lt.imp Eq.symm id,
        fun h ↦ h.elim (fun hk ↦ hk ▸ hcov.lt) hcov.lt.trans⟩
    rw [hset, card_insert_of_notMem (by simp)]
  rw [shiftedTorusChar_comp_equiv, Equiv.symm_swap]
  congr 1
  have hterm :
      ∏ a : m, ν (t a) ^ ((#{k : m | a < k} : ℤ) - #{k : m | Equiv.swap i j a < k}) =
        ∏ a ∈ ({i, j} : Finset m),
          ν (t a) ^ ((#{k : m | a < k} : ℤ) - #{k : m | Equiv.swap i j a < k}) := by
    refine (prod_subset (subset_univ _) fun a _ ha ↦ ?_).symm
    have ⟨hai, haj⟩ : a ≠ i ∧ a ≠ j := by simpa using ha
    simp [Equiv.swap_apply_of_ne_of_ne hai haj]
  rw [hterm, prod_pair hcov.ne, Equiv.swap_apply_left, Equiv.swap_apply_right, hcard]
  push_cast; simp [sub_add_cancel_left, div_eq_mul_inv]

end LinearOrder

end TauCeti

namespace Valuation

variable {R Γ₀ m H : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]
  [Fintype m] [DecidableEq m] [Preorder m] [DecidableLT m] [CommGroup H]

/-- The shifted torus character `TauCeti.shiftedTorusChar ν θ` transported along `TauCeti.diagGL`
to the dominant diagonal submonoid `v.dominantDiagSubmonoid m` of `GL_m(R)`. -/
noncomputable def shiftedDominantChar (v : Valuation R Γ₀) (ν : Rˣ →* H) (θ : m → Rˣ →* H) :
    v.dominantDiagSubmonoid m →* H where
  toFun g := TauCeti.shiftedTorusChar ν θ (v.mem_dominantDiagSubmonoid_iff.mp g.property).choose
  map_one' := by
    have h := (v.mem_dominantDiagSubmonoid_iff.mp
      (1 : v.dominantDiagSubmonoid m).property).choose_spec.right
    simp [TauCeti.diagGL_injective (by simpa using h : TauCeti.diagGL _ = TauCeti.diagGL 1)]
  map_mul' g₁ g₂ := by
    have h₁ := (v.mem_dominantDiagSubmonoid_iff.mp g₁.property).choose_spec.right
    have h₂ := (v.mem_dominantDiagSubmonoid_iff.mp g₂.property).choose_spec.right
    have h₁₂ := (v.mem_dominantDiagSubmonoid_iff.mp (g₁ * g₂).property).choose_spec.right
    exact (congrArg (TauCeti.shiftedTorusChar ν θ)
      (TauCeti.diagGL_injective (by rw [h₁₂, map_mul, h₁, h₂]; rfl))).trans (map_mul _ _ _)

/-- Evaluating `v.shiftedDominantChar ν θ` at a dominant diagonal matrix `diagGL t` recovers
`TauCeti.shiftedTorusChar ν θ t`. -/
@[simp]
theorem shiftedDominantChar_diagGL (v : Valuation R Γ₀) (ν : Rˣ →* H) (θ : m → Rˣ →* H)
    {t : m → Rˣ} (ht : TauCeti.diagGL t ∈ v.dominantDiagSubmonoid m) :
    v.shiftedDominantChar ν θ ⟨TauCeti.diagGL t, ht⟩ = TauCeti.shiftedTorusChar ν θ t :=
  congrArg (TauCeti.shiftedTorusChar ν θ)
    (TauCeti.diagGL_injective (v.mem_dominantDiagSubmonoid_iff.mp ht).choose_spec.right)

end Valuation
