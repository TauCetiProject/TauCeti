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
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Fintype.BigOperators

/-!
# Shifted torus characters for `GL_m`

For a finite index type `m` with a strict order `<`, a monoid `G`, a commutative monoid `H`, and a
base character `ν : G →* H`, `TauCeti.shiftedTorusChar ν θ` is the character `(m → G) →* H`
sending `t` to `∏ i : m, θ i (t i) * ν (t i) ^ #{k | i < k}`. When `H` is a commutative group,
`TauCeti.shiftedTorusCharEquiv ν` packages `shiftedTorusChar ν` as a bijection
`(m → G →* H) ≃ ((m → G) →* H)`. For `m = Fin N`, `#{k : Fin N | i < k} = N - 1 - i`, recovering
the unnormalized principal-series torus character `ξ_θ(t) = ∏ i, θ_i(t_i) · |t_i|^{N - 1 - i}`
for `GL_N`.

For a valuation `v` on a ring `R` and a preorder on `m`, `Valuation.dominantDiagChar` restricts any
character `χ : (m → Rˣ) →* H` of the torus along `Matrix.GeneralLinearGroup.diagonal` to the
dominant diagonal
submonoid `v.dominantDiagSubmonoid m` of `GL_m(R)`; for instance `v.dominantDiagChar
(shiftedTorusChar ν θ)` is the shifted torus character on dominant diagonal matrices.

## Main definitions and results

* `TauCeti.shiftedTorusChar`, `TauCeti.shiftedTorusChar_apply`,
  `TauCeti.shiftedTorusChar_mulSingle`, `TauCeti.shiftedTorusChar_eq_prod_of_map_eq_one`: the
  shifted torus character and its basic evaluation lemmas.
* `TauCeti.shiftedTorusCharEquiv`, `TauCeti.shiftedTorusCharEquiv_apply`,
  `TauCeti.shiftedTorusCharEquiv_symm_apply`: the bijection `(m → G →* H) ≃ ((m → G) →* H)` when
  `H` is a commutative group.
* `TauCeti.shiftedTorusChar_comp_equiv`, `TauCeti.shiftedTorusChar_comp_swap`: permutation and
  adjacent-swap (`i ⋖ j`) transformation laws.
* `Valuation.dominantDiagChar`, `Valuation.dominantDiagChar_diagGL`: the restriction of a torus
  character to `v.dominantDiagSubmonoid m`.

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
  arbitrary monoids `G`, commutative monoids/groups `H`, characters `ν : G →* H`, and finite
  ordered `m`.
-/

public section

namespace TauCeti

open Finset

section Monoid

variable {m G H : Type*} [Fintype m] [LT m] [DecidableLT m] [Monoid G] [CommMonoid H]

/-- The shifted torus character `(m → G) →* H` twisting each coordinate character `θ i` by
`ν ^ #{k : m | i < k}` before taking the product over `i : m`. -/
def shiftedTorusChar (ν : G →* H) (θ : m → G →* H) : (m → G) →* H where
  toFun t := ∏ i : m, θ i (t i) * ν (t i) ^ #{k : m | i < k}
  map_one' := by simp
  map_mul' t₁ t₂ := by
    simp only [Pi.mul_apply, map_mul, mul_pow, prod_mul_distrib]; ac_rfl

/-- Explicit product formula for `shiftedTorusChar ν θ t`. -/
theorem shiftedTorusChar_apply (ν : G →* H) (θ : m → G →* H) (t : m → G) :
    shiftedTorusChar ν θ t = ∏ i : m, θ i (t i) * ν (t i) ^ #{k : m | i < k} := by rfl

/-- Evaluation of `shiftedTorusChar ν θ` on a single-coordinate tuple `Pi.mulSingle i x`. -/
@[simp]
theorem shiftedTorusChar_mulSingle [DecidableEq m] (ν : G →* H) (θ : m → G →* H) (i : m) (x : G) :
    shiftedTorusChar ν θ (Pi.mulSingle i x) = θ i x * ν x ^ #{k : m | i < k} := by
  rw [shiftedTorusChar_apply,
    prod_eq_single i (fun j _ hji ↦ by simp [Pi.mulSingle_eq_of_ne hji]) (by simp)]; simp

/-- If every entry of `t` lies in the kernel of `ν`, then `shiftedTorusChar ν θ t` reduces to
`∏ i, θ i (t i)`. -/
theorem shiftedTorusChar_eq_prod_of_map_eq_one (ν : G →* H) (θ : m → G →* H) {t : m → G}
    (ht : ∀ i : m, ν (t i) = 1) :
    shiftedTorusChar ν θ t = ∏ i : m, θ i (t i) := by
  simp [shiftedTorusChar_apply, ht]

end Monoid

section CommGroup

variable {m G H : Type*} [Fintype m] [LT m] [DecidableLT m] [Monoid G] [CommGroup H]

/-- The bijection `(m → G →* H) ≃ ((m → G) →* H)` induced by `shiftedTorusChar ν`. -/
def shiftedTorusCharEquiv [DecidableEq m] (ν : G →* H) : (m → G →* H) ≃ ((m → G) →* H) where
  toFun := shiftedTorusChar ν
  invFun ξ i :=
    { toFun x := ξ (Pi.mulSingle i x) / ν x ^ #{k : m | i < k}
      map_one' := by simp
      map_mul' x y := by rw [Pi.mulSingle_mul, map_mul, map_mul, mul_pow, mul_div_mul_comm] }
  left_inv θ := by
    ext i x
    simp [shiftedTorusChar_mulSingle]
  right_inv ξ := by
    apply MonoidHom.pi_ext
    intro i x
    simp [shiftedTorusChar_mulSingle]

/-- `shiftedTorusCharEquiv ν` acts by `shiftedTorusChar ν`. -/
@[simp]
theorem shiftedTorusCharEquiv_apply [DecidableEq m] (ν : G →* H) (θ : m → G →* H) :
    shiftedTorusCharEquiv ν θ = shiftedTorusChar ν θ := by rfl

/-- Explicit formula for the inverse `(shiftedTorusCharEquiv ν).symm`. -/
@[simp]
theorem shiftedTorusCharEquiv_symm_apply [DecidableEq m] (ν : G →* H) (ξ : (m → G) →* H)
    (i : m) (x : G) :
    (shiftedTorusCharEquiv ν).symm ξ i x = ξ (Pi.mulSingle i x) / ν x ^ #{k : m | i < k} := by rfl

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
  simp [zpow_sub, mul_assoc]

end CommGroup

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
  [Fintype m] [DecidableEq m] [Preorder m] [MulOneClass H] (v : Valuation R Γ₀)

/-- The restriction of a character `χ` of the torus `m → Rˣ` to the dominant diagonal submonoid
`v.dominantDiagSubmonoid m` of `GL_m(R)`, along `Matrix.GeneralLinearGroup.diagonal`. -/
noncomputable def dominantDiagChar (χ : (m → Rˣ) →* H) : v.dominantDiagSubmonoid m →* H :=
  (χ.comp (MonoidHom.ofInjective
      Matrix.GeneralLinearGroup.diagonal_injective).symm.toMonoidHom).comp
    (Submonoid.inclusion (fun _ hg ↦
      let ⟨t, _, ht⟩ := v.mem_dominantDiagSubmonoid_iff.mp hg
      ⟨t, ht⟩))

/-- On a dominant diagonal matrix `Matrix.GeneralLinearGroup.diagonal t`, `v.dominantDiagChar χ`
takes the value `χ t`. -/
@[simp]
theorem dominantDiagChar_diagGL (χ : (m → Rˣ) →* H) {t : m → Rˣ}
    (ht : Matrix.GeneralLinearGroup.diagonal t ∈ v.dominantDiagSubmonoid m) :
    v.dominantDiagChar χ ⟨Matrix.GeneralLinearGroup.diagonal t, ht⟩ = χ t := by
  rw [dominantDiagChar, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  congr 1
  exact (MonoidHom.ofInjective Matrix.GeneralLinearGroup.diagonal_injective).symm_apply_eq.mpr
    (Subtype.ext (MonoidHom.ofInjective_apply Matrix.GeneralLinearGroup.diagonal_injective).symm)

end Valuation
