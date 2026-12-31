/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.Transvection.Opposite

/-!
# Products of opposite transvections in the general linear group

Let `xᵢⱼ(a) = 1 + a Eᵢⱼ` be the elementary matrices in `GL n A` over a commutative ring, `i ≠ j`. If
`c = 1 + ab` is a unit, then `xᵢⱼ(a) xⱼᵢ(b) = xⱼᵢ(c⁻¹ b) h xᵢⱼ(c⁻¹ a)`, where `h` is the diagonal
matrix with entries `c` and `c⁻¹` at `i` and `j`. This file states the relation
`Matrix.transvection_mul_transvection_eq_mul_diagonal_mul` in the general linear group, and proves
it for the products of two commuting elementary matrices, which are the short root elements of the
classical groups.

## Main results

* `TauCeti.transvectionUnit_mul_opposite`: the relation above.
* `TauCeti.transvectionUnit_pair_mul_opposite` and
  `TauCeti.transvectionUnit_pair_mul_opposite_swap`: the relation for two disjoint pairs of indices.
-/

public section

open Matrix

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [CommRing A]

/-- **The relation between opposite elementary matrices**, in the general linear group: if
`c = 1 + ab` is a unit, then `xᵢⱼ(a) xⱼᵢ(b) = xⱼᵢ(c⁻¹ b) h xᵢⱼ(c⁻¹ a)`, where `h` is the diagonal
matrix with `c` at `i`, `c⁻¹` at `j` and `1` elsewhere. -/
theorem transvectionUnit_mul_opposite {i j : n} (hij : i ≠ j) (a b : A) (c : Aˣ)
    (hc : (c : A) = 1 + a * b) (d : n → Aˣ) (hi : d i = c) (hj : d j = c⁻¹)
    (hd : ∀ k, k ≠ i → k ≠ j → d k = 1) :
    transvectionUnit hij a * transvectionUnit hij.symm b =
      transvectionUnit hij.symm (↑c⁻¹ * b) * GeneralLinearGroup.diagonal d *
        transvectionUnit hij (↑c⁻¹ * a) := by
  ext1
  simp only [Units.val_mul, coe_transvectionUnit, GeneralLinearGroup.coe_diagonal_apply]
  exact transvection_mul_transvection_eq_mul_diagonal_mul hij a b c ↑c⁻¹ hc c.mul_inv _
    (congrArg Units.val hi) (congrArg Units.val hj) fun k hki hkj ↦ by simp [hd k hki hkj]

/-- The relation between opposite elementary matrices for two disjoint pairs of indices at once: the
products `xᵢⱼ(a) xₖₗ(a')` and `xⱼᵢ(b) xₗₖ(b')` satisfy the relation of
`TauCeti.transvectionUnit_mul_opposite` if `1 + ab` and `1 + a'b'` are the same unit `c`. -/
theorem transvectionUnit_pair_mul_opposite {i j k l : n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (a b a' b' : A) (c : Aˣ)
    (hc : (c : A) = 1 + a * b) (hc' : (c : A) = 1 + a' * b') (d : n → Aˣ) (hi : d i = c)
    (hj : d j = c⁻¹) (hk : d k = c) (hl : d l = c⁻¹)
    (hd : ∀ p, p ≠ i → p ≠ j → p ≠ k → p ≠ l → d p = 1) :
    transvectionUnit hij a * transvectionUnit hkl a' *
        (transvectionUnit hij.symm b * transvectionUnit hkl.symm b') =
      transvectionUnit hij.symm (↑c⁻¹ * b) * transvectionUnit hkl.symm (↑c⁻¹ * b') *
        GeneralLinearGroup.diagonal d *
          (transvectionUnit hij (↑c⁻¹ * a) * transvectionUnit hkl (↑c⁻¹ * a')) := by
  -- Split the diagonal matrix into its parts at `{i, j}` and at `{k, l}`.
  let d₁ : n → Aˣ := fun p ↦ if p = k ∨ p = l then 1 else d p
  let d₂ : n → Aˣ := fun p ↦ if p = k ∨ p = l then d p else 1
  have hd₁₂ : d = d₁ * d₂ := by
    funext p
    simp only [d₁, d₂, Pi.mul_apply]
    split_ifs <;> simp
  have h₁ := transvectionUnit_mul_opposite hij a b c hc d₁ (by simp [d₁, hik, hil, hi])
    (by simp [d₁, hjk, hjl, hj]) fun p hpi hpj ↦ by
      by_cases hp : p = k ∨ p = l
      · simp [d₁, hp]
      · obtain ⟨hpk, hpl⟩ := not_or.mp hp
        simp [d₁, hp, hd p hpi hpj hpk hpl]
  have h₂ := transvectionUnit_mul_opposite hkl a' b' c hc' d₂ (by simp [d₂, hk])
    (by simp [d₂, hl]) fun p hpk hpl ↦ by simp [d₂, hpk, hpl]
  -- Everything attached to `{i, j}` commutes with everything attached to `{k, l}`.
  have hcomm₁ : Commute (transvectionUnit hkl a') (transvectionUnit hij.symm b) :=
    commute_transvectionUnit hkl hij.symm hjl.symm hik _ _
  have hcomm₂ : Commute (transvectionUnit hij (↑c⁻¹ * a)) (transvectionUnit hkl.symm (↑c⁻¹ * b')) :=
    commute_transvectionUnit hij hkl.symm hjl hik.symm _ _
  have hdk : d₁ k = 1 := by simp [d₁]
  have hdl : d₁ l = 1 := by simp [d₁]
  have hdi : d₂ i = 1 := by simp [d₂, hik, hil]
  have hdj : d₂ j = 1 := by simp [d₂, hjk, hjl]
  have hcomm₃ :
      Commute (GeneralLinearGroup.diagonal d₁) (transvectionUnit hkl.symm (↑c⁻¹ * b')) := by
    refine (commute_iff_eq _ _).mpr (mul_inv_eq_iff_eq_mul.mp ?_)
    rw [diagGL_mul_transvectionUnit_mul_inv, hdk, hdl]
    simp
  have hcomm₄ : Commute (transvectionUnit hij (↑c⁻¹ * a)) (GeneralLinearGroup.diagonal d₂) := by
    refine ((commute_iff_eq _ _).mpr (mul_inv_eq_iff_eq_mul.mp ?_)).symm
    rw [diagGL_mul_transvectionUnit_mul_inv, hdi, hdj]
    simp
  rw [hd₁₂, map_mul]
  calc _ = transvectionUnit hij a * (transvectionUnit hkl a' * transvectionUnit hij.symm b) *
        transvectionUnit hkl.symm b' := by simp only [mul_assoc]
    _ = (transvectionUnit hij a * transvectionUnit hij.symm b) *
        (transvectionUnit hkl a' * transvectionUnit hkl.symm b') := by
      rw [hcomm₁.eq]; simp only [mul_assoc]
    _ = transvectionUnit hij.symm (↑c⁻¹ * b) * GeneralLinearGroup.diagonal d₁ *
        (transvectionUnit hij (↑c⁻¹ * a) * transvectionUnit hkl.symm (↑c⁻¹ * b')) *
          GeneralLinearGroup.diagonal d₂ * transvectionUnit hkl (↑c⁻¹ * a') := by
      rw [h₁, h₂]; simp only [mul_assoc]
    _ = transvectionUnit hij.symm (↑c⁻¹ * b) *
        (GeneralLinearGroup.diagonal d₁ * transvectionUnit hkl.symm (↑c⁻¹ * b')) *
          (transvectionUnit hij (↑c⁻¹ * a) * GeneralLinearGroup.diagonal d₂) *
            transvectionUnit hkl (↑c⁻¹ * a') := by
      rw [hcomm₂.eq]; simp only [mul_assoc]
    _ = _ := by
      rw [hcomm₃.eq, hcomm₄.eq]; simp only [mul_assoc]

/-- `TauCeti.transvectionUnit_pair_mul_opposite` with the two opposite factors in the other order,
for equal parameters in the two pairs. -/
theorem transvectionUnit_pair_mul_opposite_swap {i j k l : n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (a b : A) (c : Aˣ)
    (hc : (c : A) = 1 + a * b) (d : n → Aˣ) (hi : d i = c)
    (hj : d j = c⁻¹) (hk : d k = c) (hl : d l = c⁻¹)
    (hd : ∀ p, p ≠ i → p ≠ j → p ≠ k → p ≠ l → d p = 1) :
    transvectionUnit hij a * transvectionUnit hkl a *
        (transvectionUnit hkl.symm b * transvectionUnit hij.symm b) =
      transvectionUnit hkl.symm (↑c⁻¹ * b) * transvectionUnit hij.symm (↑c⁻¹ * b) *
        GeneralLinearGroup.diagonal d *
          (transvectionUnit hij (↑c⁻¹ * a) * transvectionUnit hkl (↑c⁻¹ * a)) := by
  have h (x y : A) : Commute (transvectionUnit hkl.symm x) (transvectionUnit hij.symm y) :=
    commute_transvectionUnit hkl.symm hij.symm hjk.symm hil _ _
  rw [(h b b).eq, (h _ _).eq]
  exact transvectionUnit_pair_mul_opposite hij hkl hik hil hjk hjl a b a b c hc hc d hi hj hk hl hd

end TauCeti
