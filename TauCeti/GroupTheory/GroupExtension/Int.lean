/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Splitting
import TauCeti.Algebra.Group.Hom.Conj
import TauCeti.GroupTheory.GroupExtension.Lift

/-!
# Group extensions of the integers

Let `1 → N → E → ℤ → 1` be a group extension, and let `t ∈ E` be an element over `1 ∈ ℤ`. The
powers of `t` split the extension. So a homomorphism from `E` to a group `H` is the same as a
homomorphism `φ : N → H` together with an element `h ∈ H` such that `φ (t n t⁻¹) = h φ(n) h⁻¹`
for all `n ∈ N`.

## Main definitions

* `GroupExtension.splittingOfInt`: the splitting `k ↦ t ^ k`.
* `GroupExtension.liftOfInt`: the homomorphism `E →* H` with given restriction to `N` and given
  value at `t`.

## Main results

* `GroupExtension.monoidHom_ext_of_int`: a homomorphism from `E` is determined by its restriction
  to `N` and its value at `t`.
-/

public section

noncomputable section

namespace GroupExtension

open Multiplicative

variable {N E : Type*} [Group N] [Group E] (S : GroupExtension N E (Multiplicative ℤ)) {t : E}
  (ht : S.rightHom t = ofAdd 1)

/-- The splitting `k ↦ t ^ k` of an extension of `ℤ`, for an element `t` over `1`. -/
def splittingOfInt : S.Splitting where
  toMonoidHom := zpowersHom E t
  rightInverse_rightHom k := by simp [ht, ← ofAdd_zsmul]

@[simp]
theorem splittingOfInt_apply (k : Multiplicative ℤ) : S.splittingOfInt ht k = t ^ k.toAdd := by
  rw [splittingOfInt, Splitting.coe_mk, zpowersHom_apply]

include ht in
/-- A homomorphism from an extension of `ℤ` by `N` is determined by its restriction to `N` and by
its value at one element over `1`. -/
theorem monoidHom_ext_of_int {M : Type*} [Monoid M] {ψ ψ' : E →* M}
    (hN : ψ.comp S.inl = ψ'.comp S.inl) (h : ψ t = ψ' t) : ψ = ψ' := by
  have hs : ψ.comp (zpowersHom E t) = ψ'.comp (zpowersHom E t) :=
    MonoidHom.ext_mint (by simpa using h)
  exact (S.splittingOfInt ht).toSection.hom_ext (fun n ↦ DFunLike.congr_fun hN n)
    fun k ↦ DFunLike.congr_fun hs k

variable {H : Type*} [Group H] (φ : N →* H) (h : H)
  (hφ : ∀ n, φ (S.conjAct t n) = h * φ n * h⁻¹)

/-- **Homomorphisms from an extension of `ℤ`.** Let `t` be an element over `1`. A homomorphism
`φ : N →* H` and an element `h : H` with `φ (t n t⁻¹) = h * φ n * h⁻¹` give a homomorphism
`E →* H` that restricts to `φ` and sends `t` to `h`. -/
def liftOfInt : E →* H :=
  (SemidirectProduct.lift φ (zpowersHom H h) fun k ↦ by
    ext n
    have hk := φ.map_mulAut_zpow_apply_eq_conj hφ k.toAdd n
    rw [← MulAut.conj_apply, map_zpow] at hk
    simpa using hk).comp
    (S.splittingOfInt ht).semidirectProductMulEquiv.symm.toMonoidHom

@[simp]
theorem liftOfInt_inl (n : N) : S.liftOfInt ht φ h hφ (S.inl n) = φ n := by
  simp [liftOfInt]

@[simp]
theorem liftOfInt_apply_self : S.liftOfInt ht φ h hφ t = h := by
  have hs := (S.splittingOfInt ht).semidirectProductMulEquiv_symm_splitting (ofAdd 1)
  rw [splittingOfInt_apply, toAdd_ofAdd, zpow_one] at hs
  simp [liftOfInt, hs]

end GroupExtension
