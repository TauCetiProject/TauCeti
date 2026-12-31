/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandTrick
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EntriesAndInv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection.Conjugation

/-!
# Hecke functions for `GL_n` over a local ring with infinite residue field

Let `R` be a commutative local ring with infinite residue field and `F` a commutative `R`-algebra,
and let `HeckeRing.GLn.integralGL R F n` be the image of `GL_n(R)` in `GL_n(F)`. A Hecke function
for this subgroup is supported on finitely many left cosets. This is a strong restriction here:
for `i ≠ j` the products `xᵢⱼ(c) g` with the transvections over `R` lie in infinitely many left
cosets, unless the entries of `g⁻¹ Eᵢⱼ g` are in the image of `R`.

## Main results

* `Subgroup.IsHeckeFunction.inv_apply_mul_apply_mem_range_of_apply_ne_zero`: a Hecke function for
  `integralGL R F n` is supported on matrices `g` for which conjugation by `g⁻¹` preserves the
  matrices over the image of `R`.
-/

public section

open Matrix HeckeRing.GLn

variable {n A R F : Type*} [Fintype n] [DecidableEq n] [CommSemiring A] [CommRing R]
  [IsLocalRing R] [Infinite (IsLocalRing.ResidueField R)] [CommRing F] [Algebra R F]

/-- `Subgroup.IsHeckeFunction.inv_apply_mul_apply_mem_range_of_apply_ne_zero` for `i ≠ j`: if some
product of entries were not in the image of `R`, then the products `xᵢⱼ(c) g` with the transvections
over `R` would lie in infinitely many left cosets of `integralGL R F n`. -/
private theorem inv_apply_mul_apply_mem_range_of_apply_ne_zero_of_ne {f : GL n F → A}
    (hf : (integralGL R F n).IsHeckeFunction f) {g : GL n F} (hg : f g ≠ 0) {i j : n}
    (hij : i ≠ j) (a b : n) :
    ((g⁻¹ : GL n F) : Matrix n n F) a i * (g : Matrix n n F) j b ∈ (algebraMap R F).range := by
  choose ρ hρ using IsLocalRing.residue_surjective (R := R)
  have := hf.finite_support.to_subtype
  obtain ⟨x, y, hxy, h⟩ := Finite.exists_ne_map_eq_of_infinite
    fun x : IsLocalRing.ResidueField R ↦
      (⟨((TauCeti.transvectionUnit hij (algebraMap R F (ρ x)) * g : GL n F) :
          GL n F ⧸ integralGL R F n),
        (QuotientGroup.apply_out_mk (fun g _ hk ↦ hf.mul_right g hk) _).trans_ne
          ((hf.mul_left g (transvectionUnit_algebraMap_mem_integralGL hij (ρ x))).trans_ne hg)⟩ :
        {q : GL n F ⧸ integralGL R F n | f q.out ≠ 0})
  obtain ⟨u, hu⟩ : IsUnit (-ρ x + ρ y) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, map_neg, hρ, hρ, neg_add_eq_sub,
      sub_ne_zero]
    exact hxy.symm
  have hmem := QuotientGroup.eq.1 (congrArg Subtype.val h)
  have hprod : (TauCeti.transvectionUnit hij (algebraMap R F (ρ x)) * g)⁻¹ *
      (TauCeti.transvectionUnit hij (algebraMap R F (ρ y)) * g) =
        g⁻¹ * TauCeti.transvectionUnit hij (algebraMap R F u) * g := by
    rw [hu, map_add, map_neg, TauCeti.transvectionUnit_add, ← TauCeti.transvectionUnit_inv]
    simp [mul_assoc]
  rw [hprod] at hmem
  obtain ⟨B, hB⟩ := hmem
  have hentry := GeneralLinearGroup.map_apply (algebraMap R F) a b B
  rw [hB, TauCeti.coe_inv_mul_transvectionUnit_mul_apply, mul_right_comm] at hentry
  have hone : (1 : Matrix n n F) a b ∈ (algebraMap R F).range :=
    one_mem ((algebraMap R F).range.matrix (n := n)) a b
  have hmul := (add_mem_cancel_left hone).1 (hentry ▸ (algebraMap R F).mem_range_self (B a b))
  -- cancel the image of the unit `u`
  simpa [mul_assoc, ← map_mul] using mul_mem hmul ((algebraMap R F).mem_range_self ↑u⁻¹)

/-- **The support of a Hecke function over an infinite residue field.** Let `f` be a Hecke function
for `(GL n F, integralGL R F n)`, where `R` is a local ring with infinite residue field and `F` is a
commutative `R`-algebra. If `f g ≠ 0`, then the products of an entry of `g⁻¹` and an entry of `g`
are in the image of `R`, that is, `g⁻¹ Eᵢⱼ g` is a matrix over the image of `R` for all `i` and
`j`. -/
theorem Subgroup.IsHeckeFunction.inv_apply_mul_apply_mem_range_of_apply_ne_zero {f : GL n F → A}
    (hf : (integralGL R F n).IsHeckeFunction f) {g : GL n F} (hg : f g ≠ 0) (a i j b : n) :
    ((g⁻¹ : GL n F) : Matrix n n F) a i * (g : Matrix n n F) j b ∈ (algebraMap R F).range := by
  obtain hij | rfl := ne_or_eq i j
  · exact inv_apply_mul_apply_mem_range_of_apply_ne_zero_of_ne hf hg hij a b
  by_cases hn : ∃ k, i ≠ k
  · -- insert `∑ l, g k l * g⁻¹ l k = 1` for an index `k ≠ i`
    obtain ⟨k, hk⟩ := hn
    rw [← mul_one (_ * _), ← g.sum_mul_inv_apply_self k, Finset.mul_sum]
    refine sum_mem fun l _ ↦ ?_
    convert mul_mem (inv_apply_mul_apply_mem_range_of_apply_ne_zero_of_ne hf hg hk a l)
      (inv_apply_mul_apply_mem_range_of_apply_ne_zero_of_ne hf hg hk.symm l b) using 1
    ring
  · push Not at hn
    have h1 : ((g⁻¹ : GL n F) : Matrix n n F) i i * (g : Matrix n n F) i i = 1 := by
      have h := g⁻¹.sum_mul_inv_apply_self i
      rwa [inv_inv, Finset.sum_eq_single i (fun k _ hk ↦ absurd (hn k).symm hk) (by simp)] at h
    rw [← hn a, ← hn b, h1]
    exact one_mem _
