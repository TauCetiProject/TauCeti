/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import TauCeti.Combinatorics.Matroid.Flat.Lattice
public import TauCeti.Combinatorics.Matroid.MotivicZeta.FlagExpansion
public import TauCeti.RingTheory.PowerSeries.TopologicalSpecialization
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Flats
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Tutte
import TauCeti.Combinatorics.Matroid.Flat.Geometric
import TauCeti.Combinatorics.Matroid.Initial.CharacteristicPolynomial
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# The topological zeta function of a matroid

Let `M` be a matroid of rank `r` with finite ground set `E`. Its topological zeta function
`Z_M^top(s)` is the specialization at `q = 1`, `T = q^{-s}` of its motivic zeta function `Z_M`
(`Matroid.topologicalZeta`), a rational function of `s` over `ℚ`. The specialization
`TauCeti.topologicalSpecialization` applies because in the flag expansion of `Z_M` each factor
`A_F = (q - 1) q^{-r(F)} T^{|F|} / (1 - q^{-r(F)} T^{|F|})` has a finite limit, namely
`1 / (|F| s + r(F))`.

The local motivic zeta function `Z_M^0 = q^{-r} T^{|E|} Z_M` has the same specialization. Its flag
expansion gives, for `E` nonempty,

`Z_M^top(s) = ∑_𝓕 (χ_{M_𝓕}(q) / (q - 1)^{|𝓕|})|_{q = 1} ∏_{F ∈ 𝓕} 1 / (|F| s + r(F))`,

the sum over the flags `𝓕` of flats containing `E`. Splitting these flags by their greatest member
other than `E` gives the recurrence

`Z_M^top(s) = (\bar{χ}_M(1) + ∑_F \bar{χ}_{M / F}(1) Z_{M|F}^top(s)) / (|E| s + r)`,

the sum over the flats `F` other than `E` and the minimal flat. If `M` has a loop, both sides of
these formulas vanish.

## Main definitions

* `Matroid.topologicalZeta`: the topological zeta function.

## Main results

* `Matroid.topologicalSpecialization_localMotivicZeta`: the global and local motivic zeta functions
  have the same topological specialization.
* `Matroid.topologicalZeta_eq_sum_flatFlags`: the expansion over flags of flats.
* `Matroid.topologicalZeta_eq_sum_Ioo_div`: the recurrence over the flats of the matroid.
* `Matroid.topologicalZeta_of_eRank_eq_one`: the case of a loopless matroid of rank one.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Theorem 1.11 and §7.
-/

public section

open Finset Polynomial TauCeti

namespace Matroid

variable {α : Type*} (M : Matroid α) [M.Finite]

/-! ### The specialization of the factors of the flag expansion -/

section Factor

omit [M.Finite]
variable {F : Set α}

/-- The factor `A_F` of a finite nonempty set `F` is a regular rational series. -/
theorem motivicZetaFactor_mem_regularRationalSeries (hF : F.Nonempty) (hfin : F.Finite) :
    M.motivicZetaFactor F ∈ regularRationalSeries :=
  mem_regularRationalSeries_of_one_sub_mul_eq ((Set.ncard_pos hfin).2 hF).ne'
    (M.one_sub_mul_motivicZetaFactor hF hfin)

/-- The topological specialization of the factor `A_F` of a finite nonempty set `F` is
`1 / (|F| s + r(F))`. -/
theorem topologicalSpecialization_motivicZetaFactor (hF : F.Nonempty) (hfin : F.Finite) (h) :
    topologicalSpecialization ⟨M.motivicZetaFactor F, h⟩ =
      1 / ((F.ncard : RatFunc ℚ) * RatFunc.X + ((M.eRk F).toNat : RatFunc ℚ)) := by
  rw [topologicalSpecialization_of_one_sub_mul_eq ((Set.ncard_pos hfin).2 hF).ne'
    (M.one_sub_mul_motivicZetaFactor hF hfin)]
  push_cast
  rw [sub_neg_eq_add]

end Factor

/-- A sum over flags of flats as in the flag expansions of the motivic zeta functions is a regular
rational series, and is specialized term by term. -/
private theorem sum_mem_and_topologicalSpecialization {S : Finset (Finset (Set α))}
    (hS : S ⊆ M.flatFlags) (b : ℤ) (P : Finset (Set α) → ℤ[X]) :
    ∃ h : PowerSeries.C (LaurentPolynomial.T b) * ∑ 𝓕 ∈ S,
        PowerSeries.C (Polynomial.toLaurent (P 𝓕)) * ∏ F ∈ 𝓕, M.motivicZetaFactor F ∈
          regularRationalSeries,
      topologicalSpecialization ⟨_, h⟩ = ∑ 𝓕 ∈ S, (((P 𝓕).eval 1 : ℤ) : RatFunc ℚ) *
        ∏ F ∈ 𝓕, 1 / ((F.ncard : RatFunc ℚ) * RatFunc.X + ((M.eRk F).toNat : RatFunc ℚ)) := by
  have hflat {𝓕} (h𝓕 : 𝓕 ∈ S) {F} (hF : F ∈ 𝓕) : F.Nonempty ∧ F.Finite := by
    obtain ⟨hF, hne⟩ := (mem_flatFlags.1 (hS h𝓕)).2 F hF
    exact ⟨hF.nonempty_of_ne_loops hne, M.ground_finite.subset hF.subset_ground⟩
  have hA {𝓕} (h𝓕 : 𝓕 ∈ S) {F} (hF : F ∈ 𝓕) : M.motivicZetaFactor F ∈ regularRationalSeries :=
    M.motivicZetaFactor_mem_regularRationalSeries (hflat h𝓕 hF).1 (hflat h𝓕 hF).2
  let z : regularRationalSeries := ⟨_, C_mem_regularRationalSeries (LaurentPolynomial.T b)⟩ *
    ∑ 𝓕 : S, ⟨_, C_mem_regularRationalSeries (Polynomial.toLaurent (P 𝓕))⟩ *
      ∏ F : 𝓕.val, ⟨_, hA 𝓕.property F.property⟩
  have hz : (z : PowerSeries (LaurentPolynomial ℤ)) = PowerSeries.C (LaurentPolynomial.T b) *
      ∑ 𝓕 ∈ S, PowerSeries.C (Polynomial.toLaurent (P 𝓕)) * ∏ F ∈ 𝓕, M.motivicZetaFactor F := by
    simp only [z, Subring.coe_mul, AddSubmonoidClass.coe_finsetSum,
      SubmonoidClass.coe_finsetProd]
    rw [← sum_coe_sort S]
    simp only [prod_coe_sort _ M.motivicZetaFactor]
  refine ⟨hz ▸ z.property, ?_⟩
  simp only [← hz, Subtype.coe_eta]
  simp only [z, map_mul, map_sum, map_prod, topologicalSpecialization_C, LaurentPolynomial.eval₂_T,
    LaurentPolynomial.eval₂_toLaurent, one_zpow, Units.val_one, one_mul, eval₂_at_one, eq_intCast]
  rw [← sum_coe_sort S]
  refine sum_congr rfl fun 𝓕 _ ↦ ?_
  rw [← prod_coe_sort 𝓕.val]
  congr 1
  exact prod_congr rfl fun F _ ↦ M.topologicalSpecialization_motivicZetaFactor
    (hflat 𝓕.property F.property).1 (hflat 𝓕.property F.property).2 _

/-! ### The topological zeta function -/

/-- The motivic zeta function of a matroid is a regular rational series. -/
theorem motivicZeta_mem_regularRationalSeries : M.motivicZeta ∈ regularRationalSeries := by
  rw [motivicZeta_eq_sum_flatFlags]
  exact (M.sum_mem_and_topologicalSpecialization subset_rfl _ _).1

/-- The local motivic zeta function of a matroid is a regular rational series. -/
theorem localMotivicZeta_mem_regularRationalSeries :
    M.localMotivicZeta ∈ regularRationalSeries := by
  rw [localMotivicZeta_eq]
  exact mul_mem (mul_mem (C_mem_regularRationalSeries _) (pow_mem X_mem_regularRationalSeries _))
    M.motivicZeta_mem_regularRationalSeries

/-- The topological zeta function `Z_M^top(s) ∈ ℚ(s)` of a matroid `M` with finite ground set: the
topological specialization `q = 1`, `T = q^{-s}` of its motivic zeta function. -/
noncomputable def topologicalZeta : RatFunc ℚ :=
  topologicalSpecialization ⟨M.motivicZeta, M.motivicZeta_mem_regularRationalSeries⟩

/-- The topological specialization of the motivic zeta function is, by definition, the topological
zeta function. -/
@[simp] theorem topologicalSpecialization_motivicZeta (h) :
    topologicalSpecialization ⟨M.motivicZeta, h⟩ = M.topologicalZeta := (rfl)

/-- The local motivic zeta function has the same topological specialization as the global one. -/
@[simp] theorem topologicalSpecialization_localMotivicZeta (h) :
    topologicalSpecialization ⟨M.localMotivicZeta, h⟩ = M.topologicalZeta := by
  have heq : (⟨M.localMotivicZeta, h⟩ : regularRationalSeries) =
      ⟨_, C_mem_regularRationalSeries (LaurentPolynomial.T (-(M.eRank.toNat : ℤ)))⟩ *
        ⟨_, X_mem_regularRationalSeries⟩ ^ M.E.ncard *
        ⟨_, M.motivicZeta_mem_regularRationalSeries⟩ :=
    Subtype.ext (by simpa only [Subring.coe_mul, Subring.coe_pow] using M.localMotivicZeta_eq)
  rw [heq, map_mul, map_mul, map_pow, topologicalSpecialization_motivicZeta]
  simp

/-- **Flag expansion of the topological zeta function.** For a matroid `M` with finite nonempty
ground set `E`,
`Z_M^top(s) = ∑_𝓕 (χ_{M_𝓕}(q) / (q - 1)^{|𝓕|})|_{q = 1} ∏_{F ∈ 𝓕} 1 / (|F| s + r(F))`, the sum over
the chains `𝓕` of flats other than the minimal flat that contain `E`. For `E` empty the left side
is `1` and the sum is empty. -/
theorem topologicalZeta_eq_sum_flatFlags [DecidableEq (Set α)] (hE : M.E.Nonempty) :
    M.topologicalZeta = ∑ 𝓕 ∈ M.flatFlags with M.E ∈ 𝓕,
      ((((M.flagInitial 𝓕).characteristicPolynomial /ₘ (X - 1) ^ #𝓕).eval 1 : ℤ) : RatFunc ℚ) *
        ∏ F ∈ 𝓕, 1 / ((F.ncard : RatFunc ℚ) * RatFunc.X + ((M.eRk F).toNat : RatFunc ℚ)) := by
  obtain ⟨h, h'⟩ := M.sum_mem_and_topologicalSpecialization (filter_subset (M.E ∈ ·) M.flatFlags)
    (-(M.eRank.toNat : ℤ)) fun 𝓕 ↦ (M.flagInitial 𝓕).characteristicPolynomial /ₘ (X - 1) ^ #𝓕
  rw [← h', ← topologicalSpecialization_localMotivicZeta]
  · simp only [M.localMotivicZeta_eq_sum_flatFlags hE]
  · exact M.localMotivicZeta_mem_regularRationalSeries

/-- The topological zeta function of a matroid with a loop is zero. -/
theorem topologicalZeta_eq_zero_of_not_loopless (hM : ¬ M.Loopless) : M.topologicalZeta = 0 := by
  classical
  have hE : M.E.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    exact fun h ↦ hM ((loopless_iff M).2 (Set.subset_empty_iff.1 (h ▸ M.loops_subset_ground)))
  rw [topologicalZeta_eq_sum_flatFlags M hE]
  refine sum_eq_zero fun 𝓕 h𝓕 ↦ ?_
  obtain ⟨hchain, hflat⟩ := mem_flatFlags.1 (mem_filter.1 h𝓕).1
  rw [characteristicPolynomial_eq_zero_of_not_loopless _ fun h ↦ hM
    ((flagInitial_loopless_iff hchain fun F hF ↦ (hflat F hF).1.subset_ground).1 h).1]
  simp

/-- The topological zeta function of the empty matroid is `1`. -/
@[simp] theorem topologicalZeta_emptyOn : (emptyOn α).topologicalZeta = 1 := by
  have hflags : (emptyOn α).flatFlags = {∅} := by
    ext 𝓕
    rw [mem_flatFlags, mem_singleton]
    refine ⟨fun h ↦ eq_empty_of_forall_notMem fun F hF ↦ (h.2 F hF).2 ?_, by rintro rfl; simp⟩
    rw [Set.subset_empty_iff.1 (h.2 F hF).1.subset_ground,
      Set.subset_empty_iff.1 (emptyOn α).loops_subset_ground]
  obtain ⟨h, h'⟩ := (emptyOn α).sum_mem_and_topologicalSpecialization subset_rfl
    (-((emptyOn α).eRank.toNat : ℤ))
    fun 𝓕 ↦ ((emptyOn α).flagInitial 𝓕).characteristicPolynomial /ₘ (X - 1) ^ #𝓕
  simp only [← motivicZeta_eq_sum_flatFlags] at h'
  rw [← topologicalSpecialization_motivicZeta _ (motivicZeta_mem_regularRationalSeries _), h',
    hflags]
  simp

/-- **Recurrence for the topological zeta function.** For a matroid `M` of rank `r` with finite
nonempty ground set `E`,
`Z_M^top(s) = (\bar{χ}_M(1) + ∑_F \bar{χ}_{M / F}(1) Z_{M|F}^top(s)) / (|E| s + r)`, the sum over
the flats `F` strictly between the minimal flat and `E`. -/
theorem topologicalZeta_eq_sum_Ioo_div (hE : M.E.Nonempty) :
    M.topologicalZeta =
      (((M.reducedCharacteristicPolynomial.eval 1 : ℤ) : RatFunc ℚ) +
        ∑ F ∈ Ioo (⊥ : M.Flat) ⊤,
          (((M ／ (F : Set α)).reducedCharacteristicPolynomial.eval 1 : ℤ) : RatFunc ℚ) *
            (M ↾ (F : Set α)).topologicalZeta) /
      ((M.E.ncard : RatFunc ℚ) * RatFunc.X + (M.eRank.toNat : RatFunc ℚ)) := by
  classical
  by_cases hM : M.Loopless
  swap
  · have h (F : M.Flat) : (M ↾ (F : Set α)).topologicalZeta = 0 :=
      topologicalZeta_eq_zero_of_not_loopless _ fun h ↦ hM <| by
        rw [loopless_iff, restrict_loops_eq F.coe_subset_ground,
          Set.inter_eq_left.2 F.isFlat.loops_subset] at h
        exact (loopless_iff M).2 h
    simp [topologicalZeta_eq_zero_of_not_loopless M hM, h, reducedCharacteristicPolynomial_def,
      characteristicPolynomial_eq_zero_of_not_loopless _ hM]
  have hloops : M.loops ≠ M.E := by rw [M.loops_eq_empty]; exact hE.ne_empty.symm
  rw [topologicalZeta_eq_sum_flatFlags M hE, sum_flatFlags_ground_mem_eq_add_sum_Ioo M hloops,
    add_div, sum_div]
  congr 1
  · have h : (M.flagInitial {M.E}).characteristicPolynomial = M.characteristicPolynomial := by
      simp only [← insert_empty_eq, flagInitial_insert_ground, flagInitial_empty]
    simp [h, reducedCharacteristicPolynomial_def, div_eq_mul_inv]
  · refine sum_congr rfl fun F hF ↦ ?_
    obtain ⟨hFloops, hFtop⟩ := Flat.mem_Ioo_bot_top_iff.1 hF
    have hFE : (F : Set α) ⊂ M.E := F.coe_subset_ground.ssubset_of_ne hFtop
    have hF0 : (F : Set α).Nonempty := F.isFlat.nonempty_of_ne_loops hFloops
    rw [topologicalZeta_eq_sum_flatFlags _ (by simpa using hF0), mul_sum, sum_div]
    simp only [restrict_ground_eq]
    refine sum_congr rfl fun 𝓖 h𝓖 ↦ ?_
    obtain ⟨hflag, hF𝓖⟩ := mem_filter.1 h𝓖
    obtain ⟨hflag, hsub⟩ := (mem_flatFlags_restrict F.isFlat).1 hflag
    obtain ⟨hchain, hflat⟩ := mem_flatFlags.1 hflag
    have hnot : M.E ∉ 𝓖 := fun h ↦ hFE.not_subset (hsub _ h)
    have hprod : ∏ G ∈ 𝓖, 1 / ((G.ncard : RatFunc ℚ) * RatFunc.X +
          (((M ↾ (F : Set α)).eRk G).toNat : RatFunc ℚ)) =
        ∏ G ∈ 𝓖, 1 / ((G.ncard : RatFunc ℚ) * RatFunc.X + ((M.eRk G).toNat : RatFunc ℚ)) :=
      prod_congr rfl fun G hG ↦ by rw [restrict_eRk_eq _ (hsub G hG)]
    rw [prod_insert hnot, characteristicPolynomial_flagInitial_insert_ground_divByMonic hchain
      (fun h ↦ (hflat _ h).2 M.loops_eq_empty.symm) ⟨hF𝓖, hsub⟩ hFE, hprod, eval_mul, eRk_ground]
    push_cast
    ring

/-- The topological zeta function of a loopless matroid of rank one on `m` elements is
`1 / (m s + 1)`. -/
theorem topologicalZeta_of_eRank_eq_one [M.Loopless] (h : M.eRank = 1) :
    M.topologicalZeta = 1 / ((M.E.ncard : RatFunc ℚ) * RatFunc.X + 1) := by
  classical
  have hcov : (⊥ : M.Flat) ⋖ ⊤ := Flat.bot_covBy_top_iff_eRank_eq_one.2 h
  have hIoo : Ioo (⊥ : M.Flat) ⊤ = ∅ := by
    rw [← coe_eq_empty, coe_Ioo, hcov.Ioo_eq]
  have hE : M.E.Nonempty := M.ground_nonempty_of_eRank_ne_zero (by simp [h])
  rw [topologicalZeta_eq_sum_Ioo_div M hE, hIoo,
    M.reducedCharacteristicPolynomial_of_eRank_eq_one h, h]
  simp

end Matroid
