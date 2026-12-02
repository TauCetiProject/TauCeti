/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.NumberTheory.Padics.NormedAlgebra
import TauCeti.RingTheory.RootsOfUnity.LocalRing

/-!
# Coefficient rings with a large residue field

Adjoining a primitive `(p ^ k - 1)`-th root of unity to a finite Galois extension `K₀` of `ℚ_[p]`
inside `PadicAlgCl p` multiplies the degree over `ℚ_[p]` by at most `k` and produces a residue
field with at least `p ^ k - 1` elements. Because the ramification index `addVal O.val p` of a
coefficient ring `O` is bounded above by the degree of any finite extension containing it, while
`p ^ k` grows exponentially in `k`, cofinally many coefficient rings have residue field arbitrarily
large compared with any affine function of their ramification index.

## Main results

* `TauCeti.PadicAlgCl.CoeffRing.addVal_p_le_finrank`: if a coefficient ring `O` is contained in a
  finite intermediate extension `K / ℚ_[p]`, then `addVal O.val (p : O.val) ≤ finrank ℚ_[p] K`.
* `TauCeti.PadicAlgCl.CoeffRing.isUnit_natCast_of_not_dvd`: any natural number `m` not divisible by
  `p` is a unit in every coefficient ring `O : CoeffRing p`.
* `TauCeti.PadicAlgCl.CoeffRing.frequently_lt_natCard_residueField`: for any `c b : ℕ`, cofinally
  many coefficient rings `O : CoeffRing p` satisfy
  `c * addVal O.val (p : O.val) + b < Nat.card (ResidueField O.val)`.

## Provenance

Adapted from `New.Selmer.addVal_ell_le_finrank`, `New.Selmer.exists_mul_add_one_lt_pow_sub_one`,
and `New.Selmer.frequently_lt_card_residueField` in
`grh/src/Lib/General/NumberTheory/LargeResidueField.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), unified onto `TauCeti.PadicAlgCl.CoeffRing`,
`TauCeti.norm_pow_natDegree_minpoly_le`, `IsPrimitiveRoot.le_natCard_residueField`, and
`TauCeti.PadicAlgCl.natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one`, and generalized to
arbitrary affine offsets `b : ℕ`.
-/

public section

noncomputable section

open IntermediateField IsDiscreteValuationRing IsLocalRing Module

namespace TauCeti.PadicAlgCl.CoeffRing

variable {p : ℕ} [Fact p.Prime]

/-- If a coefficient ring `O` is contained in a finite extension `K` of `ℚ_[p]` inside
`PadicAlgCl p`, then its ramification index `addVal O.val p` is at most `[K : ℚ_[p]]`. -/
theorem addVal_p_le_finrank (O : CoeffRing p) (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] (hK : ∀ x ∈ O.val, x ∈ K) :
    addVal O.val (p : O.val) ≤ finrank ℚ_[p] K := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O.val
  let d : ℕ := (minpoly ℚ_[p] (ϖ : PadicAlgCl p)).natDegree
  have hnorm : ‖(ϖ : PadicAlgCl p)‖ < 1 := norm_lt_one_of_not_isUnit hϖ.not_isUnit
  have hdvd : (p : O.val) ∣ ϖ ^ d := by
    rw [dvd_iff_norm_le]
    push_cast
    rw [norm_pow, TauCeti.norm_natCast_p]
    exact TauCeti.norm_pow_natDegree_minpoly_le (Algebra.IsAlgebraic.isAlgebraic _) hnorm
  have hdeg : d ≤ finrank ℚ_[p] K := by
    simpa only [d, K.minpoly_eq] using
      minpoly.natDegree_le (A := ℚ_[p]) (⟨(ϖ : PadicAlgCl p), hK _ ϖ.property⟩ : K)
  calc
    addVal O.val (p : O.val) ≤ addVal O.val (ϖ ^ d) := addVal_le_iff_dvd.mpr hdvd
    _ = d := hϖ.addVal_pow d
    _ ≤ finrank ℚ_[p] K := Nat.cast_le.mpr hdeg

/-- Any natural number `m` not divisible by `p` is a unit in every coefficient ring `O`. -/
theorem isUnit_natCast_of_not_dvd (O : CoeffRing p) {m : ℕ} (hm : ¬ p ∣ m) :
    IsUnit (m : O.val) := by
  rw [isUnit_iff_norm_eq_one]
  push_cast
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm)

private theorem exists_mul_add_lt_pow_sub_one {p : ℕ} (hp : 1 < p) (a b : ℕ) :
    ∃ k : ℕ, 0 < k ∧ a * k + b < p ^ k - 1 := by
  let j : ℕ := 2 * a + b + 1
  refine ⟨j * 2, by positivity, Nat.lt_sub_of_add_lt ?_⟩
  have hj : j + 1 ≤ p ^ j := Nat.succ_le_of_lt (Nat.lt_pow_self hp)
  calc
    a * (j * 2) + b + 1 < (j + 1) ^ 2 := by dsimp only [j]; nlinarith
    _ ≤ (p ^ j) ^ 2 := Nat.pow_le_pow_left hj 2
    _ = p ^ (j * 2) := (pow_mul p j 2).symm

/-- For every `c b : ℕ` and every coefficient ring `O₀ : CoeffRing p`, there is a coefficient ring
`O ≥ O₀` whose residue field has more than `c * addVal O.val p + b` elements. -/
theorem frequently_lt_natCard_residueField (p : ℕ) [Fact p.Prime] (c b : ℕ) :
    ∃ᶠ O : CoeffRing p in Filter.atTop,
      c * addVal O.val (p : O.val) + b < Nat.card (ResidueField O.val) := by
  refine Filter.frequently_atTop.mpr fun O₀ ↦ ?_
  obtain ⟨K₀, rfl⟩ := ofField_surjective O₀
  let d : ℕ := finrank ℚ_[p] K₀
  obtain ⟨k, hk_pos, hk⟩ : ∃ k : ℕ, 0 < k ∧ c * (d * k) + b < p ^ k - 1 := by
    simpa only [← mul_assoc] using
      exists_mul_add_lt_pow_sub_one (Fact.out : p.Prime).one_lt (c * d) b
  have hm_ne : p ^ k - 1 ≠ 0 := by
    have : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt hk_pos.ne'
    omega
  have : NeZero (p ^ k - 1) := ⟨hm_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ k - 1)
  have hζ_int : IsIntegral ℚ_[p] ζ := Algebra.IsIntegral.isIntegral ζ
  have : IsCyclotomicExtension {p ^ k - 1} ℚ_[p] ℚ_[p]⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ_[p]
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮ζ⟯ := adjoin.finiteDimensional hζ_int
  have : IsGalois ℚ_[p] ℚ_[p]⟮ζ⟯ := IsCyclotomicExtension.isGalois {p ^ k - 1} _ _
  let K : FiniteGaloisIntermediateField ℚ_[p] (PadicAlgCl p) := ⟨K₀.toIntermediateField ⊔ ℚ_[p]⟮ζ⟯⟩
  have hζ_mem : ζ ∈ (ofField K).val :=
    mem_ofField_iff.mpr ⟨(hζ.isOfFinOrder hm_ne).norm_eq_one.le,
      (le_sup_right : ℚ_[p]⟮ζ⟯ ≤ K.toIntermediateField) (mem_adjoin_simple_self _ ζ)⟩
  have hdeg : finrank ℚ_[p] K ≤ d * k := by
    have hmin : (minpoly ℚ_[p] ζ).natDegree ≤ k :=
      Nat.le_of_dvd hk_pos (natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one hζ.pow_eq_one)
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left d ((adjoin.finrank hζ_int).trans_le hmin))
  have hnot_dvd : ¬ p ∣ p ^ k - 1 := by
    intro hdvd
    have hpow : p ∣ p ^ k := dvd_pow_self p hk_pos.ne'
    have hsub : p ^ k - (p ^ k - 1) = 1 :=
      Nat.sub_sub_self (Nat.one_le_pow k p (Fact.out : p.Prime).pos)
    exact (Fact.out : p.Prime).not_dvd_one (hsub ▸ Nat.dvd_sub hpow hdvd)
  have haddVal : addVal (ofField K).val (p : (ofField K).val) ≤ (d * k : ℕ) :=
    (addVal_p_le_finrank (ofField K) K.toIntermediateField fun _ hx ↦
      (mem_ofField_iff.mp hx).2).trans (Nat.cast_le.mpr hdeg)
  have hζO : IsPrimitiveRoot (⟨ζ, hζ_mem⟩ : (ofField K).val) (p ^ k - 1) :=
    hζ.of_map_of_injective (f := (ofField K).val.val.toRingHom) Subtype.val_injective
  refine ⟨ofField K, ofField_le_iff.mpr (le_sup_left : K₀.toIntermediateField ≤ K), ?_⟩
  calc
    c * addVal (ofField K).val (p : (ofField K).val) + b ≤ c * (d * k : ℕ) + b := by gcongr
    _ < (p ^ k - 1 : ℕ) := by exact_mod_cast hk
    _ ≤ Nat.card (ResidueField (ofField K).val) := Nat.cast_le.mpr <|
      hζO.le_natCard_residueField (isUnit_natCast_of_not_dvd (ofField K) hnot_dvd)

end TauCeti.PadicAlgCl.CoeffRing
