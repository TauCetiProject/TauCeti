/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Enriques.NumericalLattice
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Rank
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.NegativeChain
public import TauCeti.LinearAlgebra.IntegralLattice.Unit

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.NumberTheory.IntegralLattice.Dyadic.Unimodular
import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import TauCeti.LinearAlgebra.Matrix.Cartan.Chain
import TauCeti.LinearAlgebra.Matrix.Cartan.EChainOrder
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Basic

/-!
# Numerical classification of square-zero cycles in rank-ten lattices

We bound the cycle length by nine in nondegenerate rank-ten lattices, exclude
`(n, s) = (4, 2)` when `M^sat / ℤδ` is even, and prove that the exact set of pairs `(n, s)` for
rank-ten unimodular lattices with even isotropic quotient is
`{(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (9, 3)}`.
All ten pairs are realized in `U ⊕ E₈(-1)`, and `(4, 2)` is realized in `U ⊕ I₈(-1)`.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. (2) 114 (1981).
* H. Sakai, *Rational surfaces associated with affine root systems*, Comm. Math. Phys. 220 (2001).
* Y. Mizuno, *q-Painlevé equations on cluster Poisson varieties*, Selecta Math. 30 (2024).
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice.SquareZeroCycle

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

include C in
/-- A square-zero cycle in a nondegenerate lattice of rank `10` has length at most `9`. -/
theorem le_nine_of_finrank_eq_ten [L.IsNondegenerate] (hrank : Module.finrank ℤ L = 10) :
    n ≤ 9 := by
  have := C.add_one_le_finrank; omega

/-- A square-zero cycle of length `9` in a unimodular rank-ten lattice has `s = 3`. -/
theorem saturationIndex_eq_three_of_nine {C : SquareZeroCycle L 9} (hL : L.IsUnimodular)
    (hrank : Module.finrank ℤ L = 10) : C.saturationIndex = 3 := by
  have hsq : C.saturationIndex ^ 2 = 9 := C.saturationIndex_sq_eq_of_finrank_eq hL (by omega)
  nlinarith

/-! ## Exclusion of `(n, s) = (4, 2)` for even overlattices -/

/-- If the saturation index squared equals the cycle length, evenness of the saturated
quotient forces its rank to be even. -/
theorem even_sub_one_of_isEven_of_saturationIndex_sq_eq
    (heven : C.saturatedCycleQuotientLattice.IsEven) (h : C.saturationIndex ^ 2 = n) :
    Even (n - 1) := by
  have hd : C.saturatedCycleQuotientLattice.discriminant = 1 := by
    have hdisc := C.discriminant_saturatedCycleQuotientLattice_mul_saturationIndex_sq
    rw [h] at hdisc
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) (by rwa [one_mul])
  have hu := C.saturatedCycleQuotientLattice.isUnimodular_iff_discriminant_eq_one.mpr hd
  have hdet := C.saturatedCycleQuotientLattice.isUnimodular_iff_isUnit_determinant.mp hu
  have hev := heven.even_finrank_of_isUnit_determinant (hdet.map (Int.castRingHom _))
  rw [C.finrank_saturatedCycleQuotientLattice] at hev
  exact hev

/-- For a square-zero cycle of length `4` whose saturated quotient `M^sat / ℤδ` is even,
the saturation index must be `1`. -/
theorem saturationIndex_eq_one_of_four_of_isEven {C : SquareZeroCycle L 4}
    (heven : C.saturatedCycleQuotientLattice.IsEven) : C.saturationIndex = 1 := by
  have hle : C.saturationIndex ≤ 2 := by
    nlinarith [Nat.le_of_dvd (by decide) C.saturationIndex_sq_dvd, C.saturationIndex_pos]
  by_contra hne
  have hs : C.saturationIndex = 2 := by have := C.saturationIndex_pos; omega
  have hev := C.even_sub_one_of_isEven_of_saturationIndex_sq_eq heven (by rw [hs]; decide)
  exact (by decide : ¬ Even (4 - 1 : ℕ)) hev

/-- For a square-zero cycle of length `4` in a lattice with even isotropic quotient,
the saturation index must be `1`. -/
theorem saturationIndex_eq_one_of_four_of_isEven_isotropicQuotient {C : SquareZeroCycle L 4}
    (heven : (L.isotropicQuotient C.nullClass).IsEven) : C.saturationIndex = 1 :=
  C.saturationIndex_eq_one_of_four_of_isEven
    (C.isEven_saturatedCycleQuotientLattice_of_isEven_isotropicQuotient heven)

/-! ## The ten numerical pairs and exhaustion -/

/-- The ten pairs `(n, s)` of boundary component count and saturation index for square-zero
cycles in unimodular rank-ten lattices with even isotropic quotient. -/
def multiplicativeNumericalPairs : Finset (ℕ × ℕ) :=
  {(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (9, 3)}

/-- There are exactly ten numerical pairs in `multiplicativeNumericalPairs`. -/
@[simp] theorem card_multiplicativeNumericalPairs : multiplicativeNumericalPairs.card = 10 := by
  decide

theorem multiplicativeNumericalPairs_def : multiplicativeNumericalPairs =
    {(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (9, 3)} := by rfl

@[simp] theorem mem_multiplicativeNumericalPairs_iff {a b : ℕ} :
    (a, b) ∈ multiplicativeNumericalPairs ↔
      (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 1) ∨
      (a = 5 ∧ b = 1) ∨ (a = 6 ∧ b = 1) ∨ (a = 7 ∧ b = 1) ∨ (a = 8 ∧ b = 1) ∨
      (a = 8 ∧ b = 2) ∨ (a = 9 ∧ b = 3) := by
  simp [multiplicativeNumericalPairs_def]

/-- Every cycle in a unimodular rank-ten lattice with even saturated quotient has
`(n, s) ∈ multiplicativeNumericalPairs`. -/
theorem mem_multiplicativeNumericalPairs_of_isEven (hL : L.IsUnimodular)
    (hrank : Module.finrank ℤ L = 10)
    (heven : C.saturatedCycleQuotientLattice.IsEven) :
    (n, C.saturationIndex) ∈ multiplicativeNumericalPairs := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  have hn1 := NeZero.pos n; have hn9 := C.le_nine_of_finrank_eq_ten hrank
  have hspos := C.saturationIndex_pos; have hdvd := C.saturationIndex_sq_dvd
  have hle : C.saturationIndex ^ 2 ≤ n := Nat.le_of_dvd hn1 hdvd
  have hs12 : n ≤ 8 → C.saturationIndex = 1 ∨ C.saturationIndex = 2 := fun _ ↦ by
    have : C.saturationIndex ≤ 2 := by nlinarith
    omega
  by_cases h3 : n ≤ 3
  · rw [show C.saturationIndex = 1 by nlinarith]; interval_cases n <;> decide
  · by_cases h4 : n = 4
    · subst h4; simp [multiplicativeNumericalPairs,
        C.saturationIndex_eq_one_of_four_of_isEven heven]
    · by_cases h9 : n = 9
      · subst h9; simp [multiplicativeNumericalPairs, C.saturationIndex_eq_three_of_nine hL hrank]
      · rcases hs12 (by omega) with hs | hs
        · rw [hs]; interval_cases n <;> first | contradiction | decide
        · rw [hs] at hdvd ⊢; interval_cases n <;>
            first | contradiction | (norm_num at hdvd; done) | decide

/-- Evenness of the isotropic quotient suffices for the classification. -/
theorem mem_multiplicativeNumericalPairs (hL : L.IsUnimodular) (hrank : Module.finrank ℤ L = 10)
    (heven : (L.isotropicQuotient C.nullClass).IsEven) :
    (n, C.saturationIndex) ∈ multiplicativeNumericalPairs :=
  C.mem_multiplicativeNumericalPairs_of_isEven hL hrank
    (C.isEven_saturatedCycleQuotientLattice_of_isEven_isotropicQuotient heven)

/-- Variant of `mem_multiplicativeNumericalPairs` when `δ` is characteristic in `L`. -/
theorem mem_multiplicativeNumericalPairs_of_isCharacteristicVector (hL : L.IsUnimodular)
    (hrank : Module.finrank ℤ L = 10) (hchar : L.IsCharacteristicVector C.nullClass) :
    (n, C.saturationIndex) ∈ multiplicativeNumericalPairs :=
  C.mem_multiplicativeNumericalPairs hL hrank
    (L.isEven_isotropicQuotient_of_isCharacteristicVector hchar)

/-! ## Realization of all ten pairs in `U ⊕ E₈(-1)` and sharpness counterexample -/

section Realization

private def e8ChainIdx (i : Fin 7) : Fin 8 := CartanMatrix.eChainEquiv 8 i.castSucc
private theorem e8Chain_pairing (i j : Fin 7) :
    CartanMatrix.E 8 (e8ChainIdx i) (e8ChainIdx j) = CartanMatrix.A 7 i j := by
  rw [e8ChainIdx, e8ChainIdx, CartanMatrix.E_eChainEquiv_apply, CartanMatrix.eChain_apply,
    ← TauCeti.chainEntry_eq_cartanMatrix_A, TauCeti.chainEntry_def]
  simp only [Fin.ext_iff, Fin.val_castSucc]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> omega

private theorem exists_enriques_cycle_one (n : ℕ) [NeZero n] (hn : n ≤ 8) :
    ∃ C : SquareZeroCycle enriquesNumericalLattice n, C.saturationIndex = 1 := by
  rw [enriquesNumericalLattice_def]
  let β : Fin (n - 1) → typeE₈RootLattice :=
    fun k ↦ typeE₈SimpleRootBasis (e8ChainIdx ⟨k.val, by omega⟩)
  have hβ : IsAChain typeE₈RootLattice β := isAChain_iff.mpr fun i j ↦ by
    simp only [β, integralForm_typeE₈SimpleRootBasis, e8Chain_pairing,
      ← TauCeti.chainEntry_eq_cartanMatrix_A]
  refine ⟨ofNegativeChain hβ, saturationIndex_ofNegativeChain_eq_one hβ fun k y hk hky ↦ ?_⟩
  let g : Fin (n - 1) → Fin 8 := fun i ↦ e8ChainIdx ⟨i.val, by omega⟩
  have he : Set.range β = typeE₈SimpleRootBasis '' Set.range g :=
    Set.range_comp' typeE₈SimpleRootBasis g
  rw [he, typeE₈SimpleRootBasis.mem_span_image] at hky ⊢
  rw [map_smul, Finsupp.support_smul_eq hk] at hky
  exact hky

private theorem e8ChainIdx_eq (i : Fin 7) :
    e8ChainIdx i = ⟨if i.val = 0 then 0 else i.val + 1, by
      have := i.isLt
      split_ifs <;> omega⟩ := by
  have hi := i.isLt
  simp only [e8ChainIdx, Fin.ext_iff, CartanMatrix.eChainEquiv_apply_val, Fin.val_castSucc]
  split_ifs <;> omega

private def a7PrimeE8Coords : Fin 7 → Fin 8 → ℤ :=
  Fin.cons (Fin.snoc (-DynkinType.e7Coroot 62) 0)
    (fun k : Fin 6 ↦ Pi.single (e8ChainIdx k.castSucc) 1)

private def a8E8Coords : Fin 8 → Fin 8 → ℤ :=
  Fin.snoc (fun k ↦ Pi.single (e8ChainIdx k) 1) (-DynkinType.e8Coroot 119)

private theorem exists_enriques_cycle_eight_two :
    ∃ C : SquareZeroCycle enriquesNumericalLattice 8, C.saturationIndex = 2 := by
  rw [enriquesNumericalLattice_def]
  let β : Fin 7 → typeE₈RootLattice := fun k ↦ typeE₈CoordinateEquiv (a7PrimeE8Coords k)
  have hβ : IsAChain typeE₈RootLattice β := isAChain_iff.mpr fun i j ↦ by
    simp only [β, integralForm_typeE₈CoordinateEquiv, CartanMatrix.A, Matrix.of_apply,
      a7PrimeE8Coords, DynkinType.e7Coroot_apply_62, e8ChainIdx_eq]
    revert i j
    decide
  let y : typeE₈RootLattice := typeE₈CoordinateEquiv (Pi.single 1 1)
  refine ⟨ofNegativeChain hβ, saturationIndex_ofNegativeChain_eq_two hβ (by decide) (y := y)
    (fun hy ↦ ?_) ((Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨![-1, -2, -3, -4, -3, -2, -1],
      by apply typeE₈CoordinateEquiv.symm.injective; ext j
         simp only [map_sum, map_zsmul, β, LinearEquiv.symm_apply_apply, y,
           a7PrimeE8Coords, DynkinType.e7Coroot_apply_62, e8ChainIdx_eq]
         revert j
         decide⟩)⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  have h := congrArg (fun z ↦ typeE₈CoordinateEquiv.symm z 1) hc
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    β, LinearEquiv.symm_apply_apply, y] at h
  have h0 : a7PrimeE8Coords 0 1 = -2 := by
    simp only [a7PrimeE8Coords, DynkinType.e7Coroot_apply_62]
    decide
  have hs : ∀ k : Fin 6, a7PrimeE8Coords k.succ 1 = 0 := by
    simp only [a7PrimeE8Coords, Fin.cons_succ, e8ChainIdx_eq]
    decide
  simp only [Fin.sum_univ_succ, h0, hs, mul_zero, Finset.sum_const_zero, add_zero,
    Pi.single_eq_same] at h
  omega

private theorem exists_enriques_cycle_nine_three :
    ∃ C : SquareZeroCycle enriquesNumericalLattice 9, C.saturationIndex = 3 := by
  have hU : (hyperbolicPlane.orthogonalSum (-typeE₈RootLattice)).IsUnimodular :=
    enriquesNumericalLattice_def ▸ isUnimodular_enriquesNumericalLattice
  have hrank : Module.finrank ℤ (hyperbolicPlane.orthogonalSum (-typeE₈RootLattice)) = 10 :=
    enriquesNumericalLattice_def ▸ finrank_enriquesNumericalLattice
  rw [enriquesNumericalLattice_def]
  have hβ : IsAChain typeE₈RootLattice (fun k : Fin 8 ↦ typeE₈CoordinateEquiv (a8E8Coords k)) :=
    isAChain_iff.mpr fun i j ↦ by
      simp only [integralForm_typeE₈CoordinateEquiv, CartanMatrix.A, Matrix.of_apply,
        a8E8Coords, DynkinType.e8Coroot_apply_last_positive, e8ChainIdx_eq]
      revert i j
      decide
  exact ⟨ofNegativeChain hβ, saturationIndex_eq_three_of_nine hU hrank⟩

/-- Every pair `(n, s) ∈ multiplicativeNumericalPairs` is realized by a square-zero cycle in the
Enriques lattice `U ⊕ E₈(-1)`. -/
theorem exists_enriquesNumericalLattice_cycle_of_mem {n s : ℕ} [NeZero n]
    (h : (n, s) ∈ multiplicativeNumericalPairs) :
    ∃ C : SquareZeroCycle enriquesNumericalLattice n, C.saturationIndex = s := by
  simp only [multiplicativeNumericalPairs, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact exists_enriques_cycle_one _ (by decide)
          | exact exists_enriques_cycle_eight_two | exact exists_enriques_cycle_nine_three

/-- **Exact numerical exhaustion of square-zero cycles in rank-ten unimodular lattices with even
isotropic quotient.** -/
theorem mem_multiplicativeNumericalPairs_iff_exists_cycle {n s : ℕ} [NeZero n] :
    (n, s) ∈ multiplicativeNumericalPairs ↔
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (L : IntegralLattice V),
        L.IsUnimodular ∧ Module.finrank ℤ L = 10 ∧ ∃ C : SquareZeroCycle L n,
          (L.isotropicQuotient C.nullClass).IsEven ∧ C.saturationIndex = s :=
  ⟨fun h ↦ let ⟨C, hC⟩ := exists_enriquesNumericalLattice_cycle_of_mem h
      ⟨_, _, _, enriquesNumericalLattice, isUnimodular_enriquesNumericalLattice,
        finrank_enriquesNumericalLattice, C,
        isEven_isotropicQuotient_of_isEven isEven_enriquesNumericalLattice C.nullClass, hC⟩,
    fun ⟨_, _, _, _, hL, hrank, C, heven, hs⟩ ↦
      hs ▸ C.mem_multiplicativeNumericalPairs hL hrank heven⟩

private def oddFourTwoCoords : Fin 3 → Fin 8 → ℤ :=
  ![![1, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, -1, 0, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0, 0]]

/-- **Sharpness of the evenness hypothesis at `(n, s) = (4, 2)`.** There exists a square-zero
cycle of length `4` and saturation index `2` in `U ⊕ I₈(-1)` of signature `(1, 0, 9)`. -/
theorem exists_four_saturationIndex_two_unimodular_rank_ten :
    (hyperbolicPlane.orthogonalSum (-(unitLattice (Fin 8)))).IsUnimodular ∧
      Module.finrank ℤ (hyperbolicPlane.orthogonalSum (-(unitLattice (Fin 8)))) = 10 ∧
      (hyperbolicPlane.orthogonalSum (-(unitLattice (Fin 8)))).signature = (1, 0, 9) ∧
      ∃ C : SquareZeroCycle (hyperbolicPlane.orthogonalSum (-(unitLattice (Fin 8)))) 4,
        C.saturationIndex = 2 := by
  let L := hyperbolicPlane.orthogonalSum (-(unitLattice (Fin 8)))
  have hU : L.IsUnimodular := (isUnimodular_orthogonalSum_iff _ _).mpr
    ⟨isUnimodular_hyperbolicPlane, (isUnimodular_neg_iff _).mpr (isUnimodular_unitLattice _)⟩
  have hsig : L.signature = (1, 0, 9) := by
    have hU' := hyperbolicPlane_signature; have hI' := unitLattice_signature (Fin 8)
    have hIn := signature_neg (unitLattice (Fin 8)); simp only [signature, Prod.mk.injEq] at *
    simp [L, hU', hI', hIn]
  have hrank : Module.finrank ℤ L = 10 := by
    have hsum := L.signature_sum_eq_finrank; rw [← L.finrank_carrier] at hsum
    simp only [signature, Prod.mk.injEq] at hsig; omega
  let β : Fin 3 → unitLattice (Fin 8) :=
    fun k ↦ unitLatticeCarrierEquiv (Fin 8) (oddFourTwoCoords k)
  have hβ : IsAChain (unitLattice (Fin 8)) β := isAChain_iff.mpr fun i j ↦ by
    simp only [β, integralForm_unitLatticeCarrierEquiv, CartanMatrix.A, Matrix.of_apply]
    revert i j; decide
  let y : unitLattice (Fin 8) := unitLatticeCarrierEquiv (Fin 8) (Pi.single 0 1)
  refine ⟨hU, hrank, hsig, ofNegativeChain hβ,
    saturationIndex_ofNegativeChain_eq_two hβ (by decide) (y := y) (fun hy ↦ ?_)
      ((Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨![1, 0, 1], by
        apply (unitLatticeCarrierEquiv (Fin 8)).symm.injective; ext j
        simp only [map_sum, map_zsmul, β, LinearEquiv.symm_apply_apply, y]; revert j; decide⟩)⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  have hev : Even (∑ j : Fin 8, (unitLatticeCarrierEquiv (Fin 8)).symm y j) := by
    rw [← hc, map_sum]; simp_rw [Finset.sum_apply]; rw [Finset.sum_comm]
    refine Finset.even_sum _ fun k _ ↦ ?_
    simp only [map_zsmul, β, LinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]
    exact (by fin_cases k <;> decide : Even (∑ j : Fin 8, oddFourTwoCoords k j)).mul_left _
  have h1 : ∑ j : Fin 8, (unitLatticeCarrierEquiv (Fin 8)).symm y j = 1 := by
    simp [y, Pi.single_apply]
  exact Int.not_even_one (h1 ▸ hev)

end Realization

end TauCeti.IntegralLattice.SquareZeroCycle
