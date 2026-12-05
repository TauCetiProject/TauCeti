/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import Mathlib.NumberTheory.NumberField.House
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import Mathlib.Algebra.Order.Round
import TauCeti.NumberTheory.NumberField.Cyclotomic.ShortBasis

/-!
# Bounded representatives modulo the integral finite adeles

Every finite adele has a principal representative modulo the integral finite adeles.
Rounding its coordinates in an integral rational basis preserves the congruence and bounds
all complex conjugates, even if the basis spans a proper sublattice of the ring of integers.

This is a basis-rounding approach to the finite congruence and zero archimedean target in
`New.exists_principal_near_of_mem_differentIdeal`, from
`grh/src/Lib/Adelic/Adeles/SemilocalProducts.lean` in [lsernau/grh-lean at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead1/grh
-/

public section

open NumberField IsDedekindDomain.FiniteAdeleRing Module
open scoped NumberField NumberField.AdeleRing

namespace IsDedekindDomain.FiniteAdeleRing

/-- Given a rational basis of algebraic integers, every finite adele has a representative
modulo the integral finite adeles whose house is at most half the sum of the basis houses. -/
theorem exists_sub_algebraMap_mem_integralAdeles_and_house_le_of_basis
    {K ι : Type*} [Field K] [NumberField K] [Fintype ι] (a : 𝔸ᶠ[K])
    (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) :
    ∃ x : K, a - algebraMap K 𝔸ᶠ[K] x ∈ integralAdeles (𝓞 K) K ∧
      house x ≤ (∑ i, house (b i)) / 2 := by
  classical
  obtain ⟨y, hy⟩ := exists_sub_algebraMap_mem_integralAdeles a
  let c : ι → ℚ := fun i ↦ b.repr y i - round (b.repr y i)
  let x : K := ∑ i, c i • b i
  have hxy : y - x = ∑ i, round (b.repr y i) • b i := by
    calc
      y - x = (∑ i, b.repr y i • b i) - ∑ i, c i • b i := by rw [b.sum_repr]
      _ = ∑ i, round (b.repr y i) • b i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [c, sub_smul, Int.cast_smul_eq_zsmul]
  have hint : IsIntegral ℤ (y - x) := by
    rw [hxy]
    exact IsIntegral.sum _ fun i _ ↦ by
      rw [zsmul_eq_mul]
      exact (isIntegral_intCast (R := ℤ) _).mul (hb i)
  refine ⟨x, ?_, ?_⟩
  · have himage := (algebraMap_mem_integralAdeles_iff (R := 𝓞 K) (y - x)).2
      (Set.mem_range.mpr ⟨(⟨y - x, hint⟩ : 𝓞 K), rfl⟩)
    rw [map_sub] at himage
    simpa only [sub_add_sub_cancel] using add_mem hy himage
  · rw [house_eq_sup']
    obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun σ : K →+* ℂ ↦ ‖σ x‖₊)
    rw [hσ, coe_nnNorm]
    simp only [x, map_sum, Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]
    calc
      ‖∑ i, (c i : ℂ) * σ (b i)‖ ≤ ∑ i, (1 / 2 : ℝ) * house (b i) := by
        refine norm_sum_le_of_le _ fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_ratCast]
        have hc : |c i| ≤ (1 / 2 : ℚ) := abs_sub_round (b.repr y i)
        have hc' : (↑|c i| : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hc
        norm_num at hc'
        exact mul_le_mul hc' (norm_embedding_le_house _ σ) (norm_nonneg _) (by norm_num)
      _ = _ := by rw [← Finset.mul_sum, one_div_mul_eq_div]

/-- If `K` embeds into a rational cyclotomic field of level `n`, each finite adele of `K` has a
principal representative modulo the integral finite adeles with house at most `φ(n) / 2`.
The bound is uniform in the adele and does not depend on its finite-place denominators. -/
theorem exists_sub_algebraMap_mem_integralAdeles_of_cyclotomic
    {K : Type*} [Field K] [NumberField K] (a : 𝔸ᶠ[K])
    {L : Type*} [Field L] [Algebra ℚ L] (e : K →ₐ[ℚ] L)
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ L] :
    ∃ x : K, a - algebraMap K 𝔸ᶠ[K] x ∈ integralAdeles (𝓞 K) K ∧
      house x ≤ (n.totient : ℝ) / 2 := by
  let : Algebra K L := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q ↦ (e.commutes q).symm
  obtain ⟨b, hb⟩ := exists_basis_isIntegral_house_le_of_cyclotomic K L n
  obtain ⟨x, hx, hxhouse⟩ := a.exists_sub_algebraMap_mem_integralAdeles_and_house_le_of_basis b
    (fun i ↦ (hb i).1)
  have hdegree : (finrank ℚ K : ℝ) * finrank K L = n.totient := by
    exact_mod_cast (finrank_mul_finrank ℚ K L).trans
      (IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)))
  have hsum : ∑ i, house (b i) ≤ (n.totient : ℝ) := calc
    _ ≤ ∑ _i : Fin (finrank ℚ K), (finrank K L : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ (hb i).2
    _ = _ := by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨x, hx, hxhouse.trans (div_le_div_of_nonneg_right hsum (by norm_num))⟩

end IsDedekindDomain.FiniteAdeleRing
