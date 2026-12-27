/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.SecondMoment.Filling
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The finite residue group of filling data

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ` of cardinality `k = #κ`, `f` infinite places, level primes
`p₀, p₁` with product `M = p₀ p₁`, and `f` chosen places above each `pᵢ`.

The **finite residue group** `S.ResidueGL` is the product over `i : Fin 2` and the chosen
places `w ∈ S.chosen i` of the general linear groups `GL_r(k_w)` of rank `r = 2ϱ + k + 1` over the
residue fields `k_w = IsLocalRing.ResidueField (w.adicCompletionIntegers E)`. It is the codomain
of reduction at the chosen places and indexes the blocks `A(c, s, c')` in the unfolded second
moment of Poincaré series.

Since each chosen place `w ∈ S.chosen i` has residue field of order `pᵢ` and there are `f` chosen
places above each `pᵢ`, the group `S.ResidueGL` is finite of exact order
`∏ i : Fin 2, (∏ j : Fin r, (pᵢ ^ r - pᵢ ^ j)) ^ f`. In particular, its cardinality is bounded by
`(M ^ (r ^ 2)) ^ f`, and the size conditions of `Filling` imply
`#ResidueGL · b ^ 40 ≤ b ^ (2 k³ f)`.

## Main definitions

* `TauCeti.SecondMoment.Filling.ResidueGL`: the finite product group `∏_{i, w} GL_r(k_w)`.

## Main results

* `TauCeti.SecondMoment.Filling.finite_residueGL`: `S.ResidueGL` is finite.
* `TauCeti.SecondMoment.Filling.natCard_residueGL_eq_prod`: the exact order of `S.ResidueGL` in
  terms of `p₀`, `p₁`, `r = 2ϱ + k + 1`, and `f`.
* `TauCeti.SecondMoment.Filling.natCard_residueGL_le`: `#ResidueGL ≤ (M ^ (r ^ 2)) ^ f`.
* `TauCeti.SecondMoment.Filling.natCard_residueGL_mul_b_pow_le`:
  `#ResidueGL · b ^ 40 ≤ b ^ (2 k³ f)`.

## References

* Adapted from `New.Filling.ResidueGL` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/New/Spanning/Unfolding/Setup.lean`,
  and `New.Filling.card_residueGL_mul_b_pow_le` in `grh/src/New/Spanning/RemainingTerms/Size.lean`.
-/

public section

open IsDedekindDomain Matrix NumberField

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-- The **finite residue group** `∏_{i : Fin 2} ∏_{w ∈ S.chosen i} GL_r(k_w)` of filling data,
where `r = 2ϱ + #κ + 1` is the cardinality of `BesselIndex ϱ κ` and `k_w` is the residue field of
`𝒪_w`. -/
abbrev ResidueGL : Type _ :=
  ∀ (i : Fin 2) (w : S.chosen i),
    GL (BesselIndex ϱ κ) (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))

/-- The finite residue group `S.ResidueGL` is finite. -/
instance finite_residueGL : Finite S.ResidueGL := by
  have (i : Fin 2) (w : S.chosen i) :
      Finite (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) := by
    have : Finite (𝓞 E ⧸ w.val.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
    exact w.val.finite_residueField_adicCompletionIntegers
  infer_instance

/-- **Exact order of `S.ResidueGL`.** Each chosen place `w ∈ S.chosen i` has residue field of order
`pᵢ`, and there are `f` chosen places above each `pᵢ`, so `#ResidueGL` is the product over
`i : Fin 2` of `(#GL_r(𝔽_{pᵢ})) ^ f` where `r = 2ϱ + #κ + 1`. -/
theorem natCard_residueGL_eq_prod :
    Nat.card S.ResidueGL =
      ∏ i : Fin 2, (∏ j : Fin (2 * ϱ + Fintype.card κ + 1),
        (S.p i ^ (2 * ϱ + Fintype.card κ + 1) - S.p i ^ (j : ℕ))) ^
        Fintype.card (InfinitePlace E) := by
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.card_pi]
  have hfactor (w : S.chosen i) :
      Nat.card (GL (BesselIndex ϱ κ)
        (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))) =
        ∏ j : Fin (2 * ϱ + Fintype.card κ + 1),
          (S.p i ^ (2 * ϱ + Fintype.card κ + 1) - S.p i ^ (j : ℕ)) := by
    have : Finite (𝓞 E ⧸ w.val.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
    have : Finite (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) :=
      w.val.finite_residueField_adicCompletionIntegers
    let : Fintype (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) :=
      Fintype.ofFinite _
    let e : BesselIndex ϱ κ ≃ Fin (2 * ϱ + Fintype.card κ + 1) :=
      Fintype.equivFinOfCardEq (by simp [BesselIndex, SplitIndex]; omega)
    have hcongr : GL (BesselIndex ϱ κ)
        (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) ≃
        GL (Fin (2 * ϱ + Fintype.card κ + 1))
          (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) :=
      (Units.mapEquiv (Matrix.reindexRingEquiv
        (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) e).toMulEquiv).toEquiv
    rw [Nat.card_congr hcongr, Matrix.card_GL_field]
    have hq : Fintype.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) = S.p i := by
      rw [← Nat.card_eq_fintype_card,
        w.val.natCard_residueField_adicCompletionIntegers_eq_absNorm,
        S.absNorm_of_mem_chosen w.prop]
    simp [hq]
  simp only [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_coe, S.card_chosen i]

/-- **Upper bound on `#ResidueGL`.** The order of `S.ResidueGL` is at most `(M ^ (r ^ 2)) ^ f`,
where `M = p₀ p₁`, `r = 2ϱ + #κ + 1`, and `f` is the number of infinite places of `E`. -/
theorem natCard_residueGL_le :
    Nat.card S.ResidueGL ≤
      (S.M ^ (2 * ϱ + Fintype.card κ + 1) ^ 2) ^ Fintype.card (InfinitePlace E) := by
  rw [S.natCard_residueGL_eq_prod]
  set r : ℕ := 2 * ϱ + Fintype.card κ + 1
  have hfactor (i : Fin 2) :
      (∏ j : Fin r, (S.p i ^ r - S.p i ^ (j : ℕ))) ≤ S.p i ^ (r ^ 2) := by
    calc ∏ j : Fin r, (S.p i ^ r - S.p i ^ (j : ℕ))
        ≤ ∏ _j : Fin r, S.p i ^ r := Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _
      _ = (S.p i ^ r) ^ r := by simp
      _ = S.p i ^ (r ^ 2) := by rw [← pow_mul, sq]
  calc ∏ i : Fin 2, (∏ j : Fin r, (S.p i ^ r - S.p i ^ (j : ℕ))) ^
          Fintype.card (InfinitePlace E)
      ≤ ∏ i : Fin 2, (S.p i ^ (r ^ 2)) ^ Fintype.card (InfinitePlace E) :=
        Finset.prod_le_prod fun i _ ↦ Nat.pow_le_pow_left (hfactor i) _
    _ = (S.M ^ (r ^ 2)) ^ Fintype.card (InfinitePlace E) := by
        simp [Fin.prod_univ_two, Filling.M, mul_pow]

/-- **Size bound for `#ResidueGL`.** Under the size conditions of `Filling`,
`#ResidueGL · b ^ 40 ≤ b ^ (2 k³ f)`, where `k = #κ` and `f` is the number of infinite places
of `E`. -/
theorem natCard_residueGL_mul_b_pow_le :
    (Nat.card S.ResidueGL : ℝ) * S.b ^ 40 ≤
      S.b ^ (2 * Fintype.card κ ^ 3 * Fintype.card (InfinitePlace E)) := by
  set k : ℕ := Fintype.card κ
  set f : ℕ := Fintype.card (InfinitePlace E)
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  have hcard : (Nat.card S.ResidueGL : ℝ) ≤ ((S.M : ℝ) ^ (2 * ϱ + k + 1) ^ 2) ^ f := by
    exact_mod_cast S.natCard_residueGL_le
  have h_exp : 23 * (2 * ϱ + k + 1) ^ 2 * f + 40 ≤ 2 * k ^ 3 * f := by
    have hf : 1 ≤ f := Fintype.card_pos
    have hk : 1000 ≤ k := S.thousand_le_card
    have h2ϱ : 2 * ϱ + 2 ≤ k :=
      (Nat.le_self_pow (by norm_num : 9 ≠ 0) (2 * ϱ + 2)).trans
        ((Nat.le_mul_of_pos_left _ (by norm_num)).trans S.pow_le_card)
    have : 2 * ϱ + k + 1 ≤ 2 * k := by omega
    have hsq : (2 * ϱ + k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
    have hmul : 23 * (2 * ϱ + k + 1) ^ 2 * f ≤ 92 * k ^ 2 * f := by nlinarith
    have h40 : 40 ≤ k ^ 3 * f :=
      ((by norm_num : 40 ≤ 1000).trans hk).trans
        ((Nat.le_self_pow (by norm_num : 3 ≠ 0) k).trans (Nat.le_mul_of_pos_right _ hf))
    have h92 : 92 * k ^ 2 * f ≤ k ^ 3 * f := by
      have : 92 * k ^ 2 ≤ k ^ 3 := by rw [pow_succ]; nlinarith
      exact Nat.mul_le_mul_right f this
    linarith
  calc (Nat.card S.ResidueGL : ℝ) * S.b ^ 40
      ≤ ((S.M : ℝ) ^ (2 * ϱ + k + 1) ^ 2) ^ f * S.b ^ 40 := by gcongr
    _ ≤ ((S.b ^ 23) ^ (2 * ϱ + k + 1) ^ 2) ^ f * S.b ^ 40 := by gcongr; exact S.M_mem_Icc.2
    _ = S.b ^ (23 * (2 * ϱ + k + 1) ^ 2 * f + 40) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, mul_assoc]
    _ ≤ S.b ^ (2 * k ^ 3 * f) := pow_le_pow_right₀ hb h_exp

end TauCeti.SecondMoment.Filling
