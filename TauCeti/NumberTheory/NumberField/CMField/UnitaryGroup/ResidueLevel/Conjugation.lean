/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.AdicCompletion
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.Ideal.PrincipalUnitGroup

/-!
# Conjugates of congruence levels under `q`-power exponentiation

At a finite place `w` of a Dedekind domain `R` with fraction field `K`, an invertible matrix
`u ∈ GL_n(𝒪_w)` reducing to `1` modulo the maximal ideal `𝔪_w` lies in the principal unit group of
the matrix ideal `M_n(𝔪_w)`. If a natural number `q` lies in `𝔪_w`, then `u ^ (q ^ n)` lies in
`1 + M_n(𝔪_w ^ (n + 1))` by `Ideal.pow_pow_mem_principalUnitGroup_pow`. For any fixed
`g ∈ GL_n(K_w)`, taking `n` large enough makes `g * (u ^ (q ^ n) - 1) * g⁻¹` and the analogous
difference for `u⁻¹` integral, so `(g * u * g⁻¹) ^ (q ^ n) ∈ GL_n(𝒪_w)` for all `u` in the
principal congruence subgroup
(`IsDedekindDomain.HeightOneSpectrum.exists_conj_pow_mem_range_map_subtype`).

Globally, for a CM field `E`, a finite set `Q` of finite places, a natural number `q` lying in
`w.asIdeal` for every `w ∈ Q`, and a subgroup `J ≤ K₀` whose elements reduce to `1` at every
`w ∈ Q`, any `x ∈ G_f` integral outside `Q ∪ conj Q` admits `n : ℕ` such that
`(x * u * x⁻¹) ^ (q ^ n) ∈ K₀` for every `u ∈ J`
(`TauCeti.finiteAdelicUnitaryGroup.exists_conj_pow_mem_integralAdelicUnitaryGroup`). This supplies
the conjugation-power hypothesis of `Subgroup.exists_finset_coverMultiplicity_dvd_pow_of_le` when
building finite stage cuts for the outer variables of theta lift chains.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_conj_pow_mem_range_map_subtype`: local conjugation
  power integrality at a single place `w`.
* `TauCeti.finiteAdelicUnitaryGroup.exists_conj_pow_mem_integralAdelicUnitaryGroup`: global
  conjugation power integrality for elements integral away from `Q ∪ conj Q`.

## Attribution

Adapted from `New.Data.exists_conj_pow_mem_stdLevel` in `src/New/UpperBound/Seesaw/Cut.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC). Here the
local congruence-power step uses `Ideal.pow_pow_mem_principalUnitGroup_pow` and the explicit
valuation characterization `IsDedekindDomain.HeightOneSpectrum.mem_maximalIdeal_pow_iff` in place
of topological congruence neighborhoods.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Matrix NumberField
open NumberField.IsCMField
open scoped NumberField.AdeleRing WithZero

namespace IsDedekindDomain.HeightOneSpectrum

section Local

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a fixed `g ∈ GL_ι(K_w)`, there is `n : ℕ` large enough that
`v(g i a) * exp (-(n + 1)) * v(g⁻¹ b j) ≤ 1` for all indices `i, a, b, j`. -/
private theorem exists_mul_exp_neg_succ_mul_le_one (w : HeightOneSpectrum R)
    (g : GL ι (w.adicCompletion K)) :
    ∃ n : ℕ, ∀ i a b j : ι,
      Valued.v ((g : Matrix ι ι (w.adicCompletion K)) i a) * WithZero.exp (-((n + 1 : ℕ) : ℤ)) *
        Valued.v ((g⁻¹ : Matrix ι ι (w.adicCompletion K)) b j) ≤ 1 := by
  have hex (i a b j : ι) : ∃ m : ℕ,
      Valued.v ((g : Matrix ι ι (w.adicCompletion K)) i a) * WithZero.exp (-((m + 1 : ℕ) : ℤ)) *
        Valued.v ((g⁻¹ : Matrix ι ι (w.adicCompletion K)) b j) ≤ 1 := by
    set c : ℤᵐ⁰ := Valued.v ((g : Matrix ι ι (w.adicCompletion K)) i a) *
      Valued.v ((g⁻¹ : Matrix ι ι (w.adicCompletion K)) b j)
    by_cases hc : c = 0
    · refine ⟨0, ?_⟩
      have hmul : Valued.v ((g : Matrix ι ι (w.adicCompletion K)) i a) *
          WithZero.exp (-((0 + 1 : ℕ) : ℤ)) *
          Valued.v ((g⁻¹ : Matrix ι ι (w.adicCompletion K)) b j) =
          c * WithZero.exp (-((0 + 1 : ℕ) : ℤ)) := mul_right_comm _ _ _
      rw [hmul, hc, zero_mul]
      exact zero_le_one' _
    · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hc
      refine ⟨(Multiplicative.toAdd k).toNat, ?_⟩
      have hmul : Valued.v ((g : Matrix ι ι (w.adicCompletion K)) i a) *
          WithZero.exp (-(((Multiplicative.toAdd k).toNat + 1 : ℕ) : ℤ)) *
          Valued.v ((g⁻¹ : Matrix ι ι (w.adicCompletion K)) b j) =
          c * WithZero.exp (-(((Multiplicative.toAdd k).toNat + 1 : ℕ) : ℤ)) :=
        mul_right_comm _ _ _
      have hkc : WithZero.exp (Multiplicative.toAdd k) = c := hk
      rw [hmul, ← hkc, ← WithZero.exp_add, ← WithZero.exp_zero]
      exact WithZero.exp_le_exp.mpr (by omega)
  choose m hm using hex
  refine ⟨Finset.univ.sup fun p : (ι × ι) × (ι × ι) ↦ m p.1.1 p.1.2 p.2.1 p.2.2,
    fun i a b j ↦ ?_⟩
  have hmn : m i a b j ≤ Finset.univ.sup fun p : (ι × ι) × (ι × ι) ↦ m p.1.1 p.1.2 p.2.1 p.2.2 :=
    Finset.le_sup (f := fun p : (ι × ι) × (ι × ι) ↦ m p.1.1 p.1.2 p.2.1 p.2.2)
      (Finset.mem_univ ((i, a), (b, j)))
  refine le_trans ?_ (hm i a b j)
  gcongr
  exact WithZero.exp_le_exp.mpr (by omega)

/-- Under the valuation bound of `exists_mul_exp_neg_succ_mul_le_one`, conjugating a principal unit
of `M_ι(𝔪_w) ^ (n + 1)` by `g` produces a matrix with integral entries. -/
private theorem conj_entry_mem_adicCompletionIntegers (w : HeightOneSpectrum R)
    (g : GL ι (w.adicCompletion K)) {n : ℕ}
    (hn : ∀ i a b j : ι,
      Valued.v ((g : Matrix ι ι (w.adicCompletion K)) i a) * WithZero.exp (-((n + 1 : ℕ) : ℤ)) *
        Valued.v ((g⁻¹ : Matrix ι ι (w.adicCompletion K)) b j) ≤ 1)
    {v : GL ι (w.adicCompletionIntegers K)}
    (hv : v ∈ (((maximalIdeal (w.adicCompletionIntegers K)).toTwoSided.matrix ι).asIdeal ^
      (n + 1)).principalUnitGroup) (i j : ι) :
    ((g * GeneralLinearGroup.map (w.adicCompletionIntegers K).subtype v * g⁻¹ :
      GL ι (w.adicCompletion K)) : Matrix ι ι (w.adicCompletion K)) i j ∈
      w.adicCompletionIntegers K := by
  let 𝒪w := w.adicCompletionIntegers K
  let 𝔪 : Ideal 𝒪w := maximalIdeal 𝒪w
  have hpow_entry : ∀ {k : ℕ} {M : Matrix ι ι 𝒪w},
      M ∈ (𝔪.toTwoSided.matrix ι).asIdeal ^ k → ∀ a b, M a b ∈ 𝔪 ^ k := by
    intro k
    induction k with
    | zero => intro _ _ _ _; simp
    | succ k ih =>
      intro M hM a b
      rw [Submodule.pow_succ] at hM
      rw [pow_succ]
      refine Submodule.mul_induction_on hM (fun A hA B hB ↦ ?_) fun _ _ ↦ (𝔪 ^ k * 𝔪).add_mem
      rw [Matrix.mul_apply]
      exact Ideal.sum_mem _ fun l _ ↦
        Ideal.mul_mem_mul (ih hA a l)
          (Ideal.mem_toTwoSided.mp ((TwoSidedIdeal.mem_asIdeal.mp hB) l b))
  have hsum : ((g * GeneralLinearGroup.map 𝒪w.subtype v * g⁻¹ : GL ι (w.adicCompletion K)) :
      Matrix ι ι (w.adicCompletion K)) i j =
      (1 : Matrix ι ι (w.adicCompletion K)) i j +
        ((g : Matrix ι ι (w.adicCompletion K)) *
          ((GeneralLinearGroup.map 𝒪w.subtype v : Matrix ι ι (w.adicCompletion K)) - 1) *
          (g⁻¹ : Matrix ι ι (w.adicCompletion K))) i j := by
    have hdiff : (g : Matrix ι ι (w.adicCompletion K)) *
        ((GeneralLinearGroup.map 𝒪w.subtype v : Matrix ι ι (w.adicCompletion K)) - 1) *
        (g⁻¹ : Matrix ι ι (w.adicCompletion K)) =
        ((g * GeneralLinearGroup.map 𝒪w.subtype v * g⁻¹ : GL ι (w.adicCompletion K)) :
          Matrix ι ι (w.adicCompletion K)) - 1 := by
      simp [mul_sub, sub_mul, Matrix.mul_assoc]
    rw [hdiff, Matrix.sub_apply, add_sub_cancel]
  rw [hsum]
  refine add_mem (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]) ?_
  rw [Matrix.mul_apply]
  refine sum_mem fun b _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine sum_mem fun a _ ↦ ?_
  have hv_le : Valued.v (((v : Matrix ι ι 𝒪w) a b - (1 : Matrix ι ι 𝒪w) a b : 𝒪w) :
      w.adicCompletion K) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) :=
    (w.mem_maximalIdeal_pow_iff (K := K)).mp (hpow_entry (Ideal.mem_principalUnitGroup.mp hv) a b)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  simp only [Matrix.sub_apply, GeneralLinearGroup.val_map_apply, Matrix.map_apply,
    ValuationSubring.coe_subtype, map_mul]
  have h1 : (1 : Matrix ι ι (w.adicCompletion K)) a b =
      (((1 : Matrix ι ι 𝒪w) a b : 𝒪w) : w.adicCompletion K) := by
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  rw [h1, ← AddSubgroupClass.coe_sub]
  exact le_trans (by gcongr) (hn i a b j)

/-- **Local conjugation power integrality.** At a finite place `w`, if `q : ℕ` lies in the maximal
ideal of `𝒪_w`, then for every `g ∈ GL_ι(K_w)` there exists `n : ℕ` such that
`(g * u * g⁻¹) ^ (q ^ n) ∈ GL_ι(𝒪_w)` for every `u` in the principal congruence subgroup
`localCongruenceSubgroup K w ι`. -/
theorem exists_conj_pow_mem_range_map_subtype (w : HeightOneSpectrum R)
    (g : GL ι (w.adicCompletion K)) {q : ℕ}
    (hq : (q : w.adicCompletionIntegers K) ∈ maximalIdeal (w.adicCompletionIntegers K)) :
    ∃ n : ℕ, ∀ u ∈ localCongruenceSubgroup K w ι,
      (g * GeneralLinearGroup.map (w.adicCompletionIntegers K).subtype u * g⁻¹) ^ q ^ n ∈
        (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers K).subtype).range := by
  let 𝒪w := w.adicCompletionIntegers K
  let J : Ideal (Matrix ι ι 𝒪w) := ((maximalIdeal 𝒪w).toTwoSided.matrix ι).asIdeal
  obtain ⟨n, hn⟩ := w.exists_mul_exp_neg_succ_mul_le_one g
  have hqJ : (q : Matrix ι ι 𝒪w) ∈ J := by
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_matrix]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.natCast_apply, ↓reduceIte]
      exact Ideal.mem_toTwoSided.mpr hq
    · simp [Matrix.natCast_apply, hij]
  refine ⟨n, fun u hu ↦ ?_⟩
  have huJ : u ∈ J.principalUnitGroup := by
    rw [← TauCeti.congruenceSubgroupGL_eq_principalUnitGroup,
      TauCeti.congruenceSubgroupGL_toTwoSided]
    exact hu
  have hpow : u ^ q ^ n ∈ (J ^ (n + 1)).principalUnitGroup :=
    Ideal.pow_pow_mem_principalUnitGroup_pow hqJ huJ n
  have hpow_inv : u⁻¹ ^ q ^ n ∈ (J ^ (n + 1)).principalUnitGroup :=
    Ideal.pow_pow_mem_principalUnitGroup_pow hqJ (inv_mem huJ) n
  rw [conj_pow, ← map_pow]
  have hrange : (GeneralLinearGroup.map (n := ι) 𝒪w.subtype).range =
      (GeneralLinearGroup.map (n := ι) 𝒪w.toSubring.subtype).range := rfl
  rw [hrange, GeneralLinearGroup.mem_range_map_subtype_iff 𝒪w.toSubring]
  refine ⟨fun i j ↦ w.conj_entry_mem_adicCompletionIntegers g hn hpow i j, fun i j ↦ ?_⟩
  have hinv_eq : (g * GeneralLinearGroup.map 𝒪w.subtype (u ^ q ^ n) * g⁻¹)⁻¹ =
      g * GeneralLinearGroup.map 𝒪w.subtype (u⁻¹ ^ q ^ n) * g⁻¹ := by
    simp [mul_assoc, inv_pow, map_inv]
  rw [hinv_eq]
  exact w.conj_entry_mem_adicCompletionIntegers g hn hpow_inv i j

end Local

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Global conjugation power integrality.** Let `Q` be a finite set of finite places of `E`,
`q : ℕ` a natural number lying in `w.asIdeal` for every `w ∈ Q`, `J ≤ K₀` a subgroup whose elements
reduce to `1` at every `w ∈ Q`, and `x ∈ G_f` integral away from `Q ∪ conj Q`. Then there exists
`n : ℕ` such that `(x * u * x⁻¹) ^ (q ^ n) ∈ K₀` for every `u ∈ J`. -/
theorem exists_conj_pow_mem_integralAdelicUnitaryGroup
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {q : ℕ}
    (hq : ∀ w ∈ Q, (q : 𝓞 E) ∈ w.asIdeal)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : J ≤ integralAdelicUnitaryGroup E ι)
    (hJ_res : ∀ u (hu : u ∈ J), ∀ w ∈ Q,
      integralAdelicUnitaryGroup.residueProj E ι w ⟨u, hJ hu⟩ = 1)
    {x : finiteAdelicUnitaryGroup E ι}
    (hx : x ∈ integralOn E ι ((Q : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (Q : Set (HeightOneSpectrum (𝓞 E))))ᶜ) :
    ∃ n : ℕ, ∀ u ∈ J, (x * u * x⁻¹) ^ q ^ n ∈ integralAdelicUnitaryGroup E ι := by
  have hex (w : Q) : ∃ n : ℕ, ∀ u ∈ localCongruenceSubgroup E w.val ι,
      (proj E ι w.val x * GeneralLinearGroup.map (w.val.adicCompletionIntegers E).subtype u *
        (proj E ι w.val x)⁻¹) ^ q ^ n ∈
        (GeneralLinearGroup.map (n := ι) (w.val.adicCompletionIntegers E).subtype).range := by
    have hu := w.val.under_maximalIdeal_pow_adicCompletionIntegers (K := E) 1
    rw [pow_one, pow_one] at hu
    have hq_loc : (q : w.val.adicCompletionIntegers E) ∈
        maximalIdeal (w.val.adicCompletionIntegers E) := by
      simpa only [Ideal.mem_under, map_natCast] using
        (hu.symm ▸ hq w.val w.property :
          (q : 𝓞 E) ∈ (maximalIdeal (w.val.adicCompletionIntegers E)).under (𝓞 E))
    exact w.val.exists_conj_pow_mem_range_map_subtype (proj E ι w.val x) hq_loc
  choose m hm using hex
  let n : ℕ := Q.attach.sup m
  refine ⟨n, fun u hu ↦ mem_integralAdelicUnitaryGroup_iff_forall_place.mpr fun w ↦ ?_⟩
  have h_onQ (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ Q) :
      proj E ι v ((x * u * x⁻¹) ^ q ^ n) ∈
        (GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers E).subtype).range := by
    have hmn : m ⟨v, hv⟩ ≤ n := Finset.le_sup (f := m) (Finset.mem_attach Q ⟨v, hv⟩)
    have hbase := hm ⟨v, hv⟩ _ (by
      rw [localCongruenceSubgroup, MonoidHom.mem_ker,
        ← integralAdelicUnitaryGroup.residueProj_apply]
      exact hJ_res u hu v hv)
    have hpow : (x * u * x⁻¹) ^ q ^ n =
        ((x * u * x⁻¹) ^ q ^ m ⟨v, hv⟩) ^ q ^ (n - m ⟨v, hv⟩) := by
      rw [← pow_mul, ← pow_add, add_tsub_cancel_of_le hmn]
    rw [hpow, map_pow]
    refine Subgroup.pow_mem _ ?_ _
    simpa only [map_pow, map_mul, map_inv, integralAdelicUnitaryGroup.map_subtype_integralProj]
      using hbase
  by_cases hw : w ∈ (Q : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (Q : Set (HeightOneSpectrum (𝓞 E)))
  · exact hw.elim (h_onQ w) fun h ↦ (proj_conjPlace_mem_range_iff _ w).mp (h_onQ w.conjPlace h)
  · have hxw := mem_integralOn_iff.mp hx w hw
    have huw := mem_integralAdelicUnitaryGroup_iff_forall_place.mp (hJ hu) w
    rw [map_pow, map_mul, map_mul, map_inv]
    exact Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hxw huw)
      (Subgroup.inv_mem _ hxw)) _

end TauCeti.finiteAdelicUnitaryGroup
