/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support

import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel

/-!
# Principal congruence levels with prescribed prime divisors inside an open subgroup

Let `E` be a CM field, `ι` a finite index type, and `H ≤ G_f` an open subgroup of the finite adelic
unitary group containing `K₀ ∩ supportedOn Sᶜ` for a finite set `S` of finite places. Given a
finite set `B` of finite places containing `w` or `w.conjPlace` for every `w ∈ S`, and any integer
`N₀ ∈ 𝓞 E`, this file constructs a multiple `𝔑 ∈ 𝓞 E` of `N₀` whose prime divisors are precisely
those dividing `N₀` or lying in `B`, such that `u ∈ H` whenever the inverse transpose `(uᵀ)⁻¹`
lies in `similitudePrincipalLevel E ι (Ideal.span {𝔑})`.

## Main results

* `TauCeti.natCast_dvd_algebraMap_of_intValuation_le`: local divisibility by `M ≠ 0` in
  `w.adicCompletionIntegers E` from `w.intValuation y ≤ w.intValuation M`.
* `TauCeti.exists_mem_asIdeal_iff_and_natCast_dvd`: for a finite set `B` of finite places and
  `M ≠ 0`, there is `y : 𝓞 E` supported on `B` and locally divisible by `M` at every `w ∈ B`.
* `TauCeti.inv_mem_principalUnitaryLevel_of_inverseTranspose_mem`: if `(uᵀ)⁻¹` lies in
  `similitudePrincipalLevel E ι I`, then `u⁻¹` lies in `principalUnitaryLevel E ι I`.
* `TauCeti.natCast_dvd_integralProj_conjPlace`: congruence modulo `M : ℕ` for a unitary integral
  matrix at `w` implies congruence modulo `M` at `w.conjPlace`.
* `TauCeti.cut_mem_principalUnitaryLevel_natCast`: cutting `g ∈ principalUnitaryLevel (span {y})`
  along `B ∪ conjPlace ⁻¹' B` lands in `principalUnitaryLevel (span {M})`.
* `TauCeti.exists_similitudePrincipalLevel_inverseTranspose_le`: existence of `𝔑 : 𝓞 E` with
  `N₀ ∣ 𝔑`, prescribed prime divisors `{w | N₀ ∈ w} ∪ B`, and `(uᵀ)⁻¹ ∈ K(𝔑) → u ∈ H`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/GaloisRep/Main/CuspidalTypes.lean` (`New.Variety.exists_levelGU_invTransposeGL_le`).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]

/-- If `M ≠ 0` and `w.intValuation y ≤ w.intValuation M`, then `M` divides `y` in
`w.adicCompletionIntegers E`. -/
theorem natCast_dvd_algebraMap_of_intValuation_le (w : HeightOneSpectrum (𝓞 E)) {M : ℕ}
    (hM : M ≠ 0) {y : 𝓞 E} (hval : w.intValuation y ≤ w.intValuation (M : 𝓞 E)) :
    (M : w.adicCompletionIntegers E) ∣ algebraMap (𝓞 E) (w.adicCompletionIntegers E) y := by
  have hdiv : algebraMap E (w.adicCompletion E) ((y : E) / (M : E)) ∈
      w.adicCompletionIntegers E := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    refine (w.valuedAdicCompletion_eq_valuation' ((y : E) / (M : E))).trans_le ?_
    have hM_val : w.valuation E (M : E) = w.intValuation (M : 𝓞 E) := by
      simpa [map_natCast] using w.valuation_of_algebraMap (M : 𝓞 E)
    rw [map_div₀, hM_val, w.valuation_of_algebraMap y]
    exact div_le_one_of_le₀ hval zero_le
  refine ⟨⟨algebraMap E (w.adicCompletion E) ((y : E) / (M : E)), hdiv⟩, Subtype.ext ?_⟩
  have hEq := congrArg (algebraMap E (w.adicCompletion E))
    (mul_div_cancel₀ (y : E) (Nat.cast_ne_zero.mpr hM)).symm
  rwa [map_mul, map_natCast] at hEq

/-- For a finite set `B` of finite places and `M ≠ 0`, there is `y : 𝓞 E` whose prime divisors are
precisely `B` such that `M` divides `y` in `w.adicCompletionIntegers E` for every `w ∈ B`. -/
theorem exists_mem_asIdeal_iff_and_natCast_dvd (B : Finset (HeightOneSpectrum (𝓞 E))) {M : ℕ}
    (hM : M ≠ 0) :
    ∃ y : 𝓞 E, (∀ w : HeightOneSpectrum (𝓞 E), y ∈ w.asIdeal ↔ w ∈ B) ∧
      ∀ w ∈ B, (M : w.adicCompletionIntegers E) ∣
        algebraMap (𝓞 E) (w.adicCompletionIntegers E) y := by
  have hexp (w : HeightOneSpectrum (𝓞 E)) : ∃ k : ℕ,
      w.intValuation (M : 𝓞 E) = Multiplicative.ofAdd (-(k : ℤ)) := by
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp
      (w.intValuation_ne_zero (M : 𝓞 E) (Nat.cast_ne_zero.mpr hM))
    obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat
      (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp (ha.trans_le (w.intValuation_le_one _))))
    exact ⟨k, by rw [← ha, ← hk, ofAdd_toAdd]⟩
  choose k hk using hexp
  let J : Ideal (𝓞 E) := ∏ w ∈ B, w.asIdeal ^ (k w + 1)
  have hJ_ne : J ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ w.ne_bot
  let d : ℕ := Nat.card (ClassGroup (𝓞 E))
  have hd : d ≠ 0 := Nat.card_pos.ne'
  have hprinc : Submodule.IsPrincipal (J ^ d) :=
    (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero d hJ_ne))).mp <| by
      have hpow : (⟨J ^ d, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero d hJ_ne)⟩ :
          (Ideal (𝓞 E))⁰) = (⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩ : (Ideal (𝓞 E))⁰) ^ d :=
        Subtype.ext rfl
      rw [hpow, map_pow, pow_card_eq_one']
  obtain ⟨y, hy⟩ := hprinc
  have hy_span : J ^ d = Ideal.span {y} := hy.trans Ideal.submodule_span_eq
  refine ⟨y, fun w ↦ ?_, fun w hwB ↦ natCast_dvd_algebraMap_of_intValuation_le w hM ?_⟩
  · rw [← Ideal.span_singleton_le_iff_mem, ← hy_span]
    refine ⟨fun hle ↦ ?_, fun hwB ↦ (Ideal.pow_le_self hd).trans
      ((Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hwB)).trans
        (Ideal.pow_le_self (Nat.succ_ne_zero _)))⟩
    have hJle : (∏ w' ∈ B, w'.asIdeal ^ (k w' + 1)) ≤ w.asIdeal := fun x hx ↦
      w.isPrime.mem_of_pow_mem d (hle (Ideal.pow_mem_pow hx d))
    classical
    obtain ⟨w', hw'B, hw'le⟩ : ∃ w' ∈ B, w'.asIdeal ^ (k w' + 1) ≤ w.asIdeal := by
      clear hJ_ne hy hy_span hle
      induction B using Finset.induction_on with
      | empty => exact absurd ((Ideal.eq_top_iff_one _).mpr (hJle (by simp))) w.isPrime.ne_top
      | insert a s ha ih =>
        rw [Finset.prod_insert ha] at hJle
        rcases w.isPrime.mul_le.mp hJle with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨w', hw's, hw'le⟩ := ih h2; exact ⟨w', Finset.mem_insert_of_mem hw's, hw'le⟩
    have hle' : w'.asIdeal ≤ w.asIdeal :=
      fun x hx ↦ w.isPrime.mem_of_pow_mem _ (hw'le (Ideal.pow_mem_pow hx _))
    exact (HeightOneSpectrum.ext (w'.isMaximal.eq_of_le w.isPrime.ne_top hle')) ▸ hw'B
  · rw [hk w]
    exact (w.intValuation_le_pow_iff_mem y (k w)).mpr (((hy_span ▸ Ideal.pow_le_self hd).trans
      ((Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hwB)).trans
        (Ideal.pow_le_pow_right (Nat.le_succ _)))) (Ideal.subset_span rfl))

section UnitaryGroup

variable [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the inverse transpose `(uᵀ)⁻¹` of `u ∈ G_f` lies in `similitudePrincipalLevel E ι I`, then
`u⁻¹` lies in `principalUnitaryLevel E ι I`. -/
theorem inv_mem_principalUnitaryLevel_of_inverseTranspose_mem {I : Ideal (𝓞 E)}
    {u : finiteAdelicUnitaryGroup E ι}
    (hu : GeneralLinearGroup.inverseTranspose (u : GL ι 𝔸ᶠ[E]) ∈ similitudePrincipalLevel E ι I) :
    u⁻¹ ∈ principalUnitaryLevel E ι I := by
  have hmem : GeneralLinearGroup.inverseTranspose (u : GL ι 𝔸ᶠ[E]) ∈ principalLevel E ι I :=
    (mem_similitudePrincipalLevel_iff.mp hu).right
  rw [principalLevel_eq_map_ker] at hmem
  obtain ⟨h, hker, hh⟩ := hmem
  refine mem_principalUnitaryLevel_iff.mpr
    ⟨GeneralLinearGroup.inverseTranspose h⁻¹, ?_, fun i j ↦ ?_⟩
  · refine Units.ext (Matrix.ext fun i j ↦ ?_)
    have hij := congrArg (fun x : GL ι 𝔸ᶠ[E] ↦ x.val j i) hh
    simp only [GeneralLinearGroup.coe_inverseTranspose, transpose_apply, integralGL_apply,
      inv_inv] at hij ⊢
    exact hij
  · have hq := congrArg (fun x : GL ι (integralAdeles (𝓞 E) E ⧸ completedIdeal E I) ↦
      x.val j i) (MonoidHom.mem_ker.mp hker)
    simp only [GeneralLinearGroup.map_apply, Units.val_one] at hq
    rw [GeneralLinearGroup.coe_inverseTranspose, inv_inv, transpose_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq] at hq ⊢
      exact Ideal.Quotient.eq.mp (hq.trans (map_one _).symm)
    · rw [Matrix.one_apply_ne (Ne.symm hij)] at hq
      rw [Matrix.one_apply_ne hij, sub_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq

/-- If an integral matrix `h` representing `g ∈ G_f` is congruent to `1` modulo `M : ℕ` at `w`,
then it is also congruent to `1` modulo `M` at `w.conjPlace`. -/
theorem natCast_dvd_integralProj_conjPlace {M : ℕ} {g : finiteAdelicUnitaryGroup E ι}
    {h : GL ι (integralAdeles (𝓞 E) E)} (hh : integralGL E ι h = g)
    {w : HeightOneSpectrum (𝓞 E)}
    (hM : ∀ a b : ι, (M : w.adicCompletionIntegers E) ∣
      integralProj E w ((h : Matrix ι ι (integralAdeles (𝓞 E) E)) a b -
        (1 : Matrix ι ι (integralAdeles (𝓞 E) E)) a b)) (i j : ι) :
    (M : w.conjPlace.adicCompletionIntegers E) ∣
      integralProj E w.conjPlace ((h : Matrix ι ι (integralAdeles (𝓞 E) E)) i j -
        (1 : Matrix ι ι (integralAdeles (𝓞 E) E)) i j) := by
  have hinv : (M : w.adicCompletionIntegers E) ∣
      integralProj E w ((↑h⁻¹ : Matrix ι ι (integralAdeles (𝓞 E) E)) j i -
        (1 : Matrix ι ι (integralAdeles (𝓞 E) E)) j i) := by
    have hmat : (↑h⁻¹ : Matrix ι ι (integralAdeles (𝓞 E) E)) - 1 =
        -((h : Matrix ι ι (integralAdeles (𝓞 E) E)) - 1) *
          (↑h⁻¹ : Matrix ι ι (integralAdeles (𝓞 E) E)) := by simp [sub_mul]
    have hab := congrArg (integralProj E w) (congr_fun₂ hmat j i)
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      map_neg, map_sum, map_mul] at hab
    rw [hab]; exact Finset.dvd_sum fun l _ ↦ (dvd_neg.mpr (hM j l)).mul_right _
  obtain ⟨z, hz⟩ := hinv
  let σ := adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w)
  refine ⟨⟨σ (z : w.adicCompletion E),
    (adicCompletionCongr_mem_adicCompletionIntegers_iff _).mpr z.property⟩, Subtype.ext ?_⟩
  have h1 := finiteAdelicUnitaryGroup.proj_conjPlace_apply g w i j
  rw [finiteAdelicUnitaryGroup.proj_eq_map, finiteAdelicUnitaryGroup.proj_eq_map, ← hh] at h1
  have h2 : (integralProj E w.conjPlace ((h : Matrix ι ι _) i j) :
        w.conjPlace.adicCompletion E) =
      σ (integralProj E w ((↑h⁻¹ : Matrix ι ι _) j i) : w.adicCompletion E) := by
    simpa [σ, GeneralLinearGroup.map_apply, ← map_inv] using h1
  have hz' : σ (integralProj E w ((↑h⁻¹ : Matrix ι ι _) j i -
        (1 : Matrix ι ι _) j i) : w.adicCompletion E) =
      (M : w.conjPlace.adicCompletion E) * σ (z : w.adicCompletion E) := by
    simpa [map_mul, map_natCast] using congrArg (fun x : w.adicCompletionIntegers E ↦ σ x.val) hz
  rw [MulMemClass.coe_mul, SubringClass.coe_natCast, ← hz']
  by_cases hij : i = j
  · subst hij; simpa [Matrix.one_apply, map_sub, coe_integralProj_apply] using h2
  · simpa [Matrix.one_apply, hij, eq_comm, map_sub, coe_integralProj_apply] using h2

/-- If `M` divides `y` locally at every `w ∈ B`, then cutting
`g ∈ principalUnitaryLevel E ι (span {y})` along `B ∪ conjPlace ⁻¹' B` lands in
`principalUnitaryLevel E ι (span {M})`. -/
theorem cut_mem_principalUnitaryLevel_natCast {B : Finset (HeightOneSpectrum (𝓞 E))} {M : ℕ}
    {y : 𝓞 E}
    (hy : ∀ w ∈ B, (M : w.adicCompletionIntegers E) ∣
      algebraMap (𝓞 E) (w.adicCompletionIntegers E) y)
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ principalUnitaryLevel E ι (Ideal.span {y})) :
    finiteAdelicUnitaryGroup.cut E ι ((B : Set _) ∪ conjPlace ⁻¹' (B : Set _))
      (by ext v; simp [or_comm]) g ∈ principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)}) := by
  let A : Set (HeightOneSpectrum (𝓞 E)) := (B : Set _) ∪ conjPlace ⁻¹' (B : Set _)
  have hA : conjPlace ⁻¹' A = A := by ext v; simp [A, or_comm]
  obtain ⟨h, hh, hcong⟩ := mem_principalUnitaryLevel_iff.mp hg
  have hM_at (w : HeightOneSpectrum (𝓞 E)) (hwB : w ∈ B) (i j : ι) :
      (M : w.adicCompletionIntegers E) ∣
        integralProj E w ((h : Matrix ι ι _) i j - (1 : Matrix ι ι _) i j) := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (completedIdeal_span_singleton (K := E) y ▸ hcong i j)
    have hproj : integralProj E w (algebraMap (𝓞 E) (integralAdeles (𝓞 E) E) y) =
        algebraMap (𝓞 E) (w.adicCompletionIntegers E) y :=
      Subtype.ext (by rw [coe_integralProj_apply, Subalgebra.coe_algebraMap]; rfl)
    rw [congrArg (integralProj E w) hc, map_mul, hproj]; exact (hy w hwB).mul_right _
  obtain ⟨hA_gl, hhA⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.mp
    (finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup hA
      (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι _ hg))
  refine mem_principalUnitaryLevel_iff.mpr ⟨hA_gl, hhA, fun i j ↦ ?_⟩
  rw [completedIdeal_span_natCast, Ideal.mem_span_singleton]
  have hdiv_all (v : HeightOneSpectrum (𝓞 E)) : (M : v.adicCompletionIntegers E) ∣
      integralProj E v ((hA_gl : Matrix ι ι _) i j - (1 : Matrix ι ι _) i j) := by
    by_cases hv : v ∈ A
    · have hproj_eq : integralProj E v ((hA_gl : Matrix ι ι _) i j) =
          integralProj E v ((h : Matrix ι ι _) i j) := Subtype.ext <| by
        simpa [finiteAdelicUnitaryGroup.proj_eq_map, ← hhA, ← hh, GeneralLinearGroup.map_apply]
          using congrArg (fun x : GL ι (v.adicCompletion E) ↦ x.val i j)
            (finiteAdelicUnitaryGroup.proj_cut_of_mem hA g hv)
      rw [map_sub, hproj_eq, ← map_sub]
      rcases hv with hvB | hvC
      · exact hM_at v hvB i j
      · have hc := natCast_dvd_integralProj_conjPlace hh (hM_at v.conjPlace hvC) i j
        rwa [conjPlace_conjPlace] at hc
    · have hproj_zero : integralProj E v ((hA_gl : Matrix ι ι _) i j - (1 : Matrix ι ι _) i j) =
          0 := Subtype.ext <| by
        have h1 := congrArg (fun x : GL ι (v.adicCompletion E) ↦ x.val i j)
          (finiteAdelicUnitaryGroup.proj_cut_of_notMem hA g hv)
        by_cases hij : i = j
        · subst hij
          rw [Matrix.one_apply_eq, map_sub, map_one, AddSubgroupClass.coe_sub,
            coe_integralProj_apply, OneMemClass.coe_one, ZeroMemClass.coe_zero, sub_eq_zero]
          simpa [finiteAdelicUnitaryGroup.proj_eq_map, ← hhA, GeneralLinearGroup.map_apply] using h1
        · simpa [finiteAdelicUnitaryGroup.proj_eq_map, ← hhA, GeneralLinearGroup.map_apply,
            Matrix.one_apply, hij, coe_integralProj_apply] using h1
      rw [hproj_zero]; exact dvd_zero _
  choose q hq using hdiv_all
  refine ⟨(integralAdelesEquivPi E).symm q, (integralAdelesEquivPi E).injective (funext fun v ↦
    by simpa [map_mul, map_natCast, integralProj_integralAdelesEquivPi_symm] using hq v)⟩

/-- For any open subgroup `H ≤ G_f` containing `K₀ ∩ supportedOn Sᶜ`, any finite set `B` containing
`w` or `w.conjPlace` for every `w ∈ S`, and any `N₀ : 𝓞 E`, there is `𝔑 : 𝓞 E` with `N₀ ∣ 𝔑`,
prime divisors `{w | N₀ ∈ w} ∪ B`, and `u ∈ H` whenever
`(uᵀ)⁻¹ ∈ similitudePrincipalLevel E ι (Ideal.span {𝔑})`. -/
theorem exists_similitudePrincipalLevel_inverseTranspose_le
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E ι)))
    {S B : Finset (HeightOneSpectrum (𝓞 E))}
    (hS : integralAdelicUnitaryGroup E ι ⊓
      finiteAdelicUnitaryGroup.supportedOn E ι (S : Set _)ᶜ ≤ H)
    (hB : ∀ w ∈ S, w ∈ B ∨ w.conjPlace ∈ B) (N₀ : 𝓞 E) :
    ∃ 𝔑 : 𝓞 E, N₀ ∣ 𝔑 ∧
      (∀ w : HeightOneSpectrum (𝓞 E), 𝔑 ∈ w.asIdeal ↔ N₀ ∈ w.asIdeal ∨ w ∈ B) ∧
      ∀ u : finiteAdelicUnitaryGroup E ι,
        GeneralLinearGroup.inverseTranspose (u : GL ι 𝔸ᶠ[E]) ∈
          similitudePrincipalLevel E ι (Ideal.span {𝔑}) → u ∈ H := by
  obtain ⟨M, hM, hM_le⟩ := (hasBasis_nhds_one_principalUnitaryLevel_natCast E ι).mem_iff.mp
    (hH.mem_nhds H.one_mem)
  obtain ⟨y, hy_mem, hy_div⟩ := exists_mem_asIdeal_iff_and_natCast_dvd B hM
  let A : Set (HeightOneSpectrum (𝓞 E)) := (B : Set _) ∪ conjPlace ⁻¹' (B : Set _)
  have hA : conjPlace ⁻¹' A = A := by ext v; simp [A, or_comm]
  refine ⟨N₀ * y, dvd_mul_right N₀ y, fun w ↦ by rw [w.isPrime.mul_mem_iff_mem_or_mem, hy_mem],
    fun u hu ↦ ?_⟩
  have hinv_y : u⁻¹ ∈ principalUnitaryLevel E ι (Ideal.span {y}) :=
    principalUnitaryLevel_mono E ι
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left y N₀))
      (inv_mem_principalUnitaryLevel_of_inverseTranspose_mem hu)
  have hcut_A : finiteAdelicUnitaryGroup.cut E ι A hA u⁻¹ ∈ H :=
    hM_le (cut_mem_principalUnitaryLevel_natCast hy_div hinv_y)
  have hsub : Aᶜ ⊆ (S : Set (HeightOneSpectrum (𝓞 E)))ᶜ := fun v hv hvS ↦ by
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, A, not_or] at hv
    exact (hB v hvS).elim hv.left hv.right
  have hcut_compl : finiteAdelicUnitaryGroup.cut E ι Aᶜ (by rw [Set.preimage_compl, hA]) u⁻¹ ∈ H :=
    hS ⟨finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup _
      (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι _ hinv_y),
      finiteAdelicUnitaryGroup.supportedOn_mono hsub
        (finiteAdelicUnitaryGroup.cut_mem_supportedOn _ _)⟩
  exact inv_mem_iff.mp (finiteAdelicUnitaryGroup.cut_mul_cut_compl hA u⁻¹ ▸
    H.mul_mem hcut_A hcut_compl)

end UnitaryGroup
end TauCeti
