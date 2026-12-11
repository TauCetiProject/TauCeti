/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support

import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Principal levels with prescribed prime divisors inside an open subgroup

Let `E` be a CM field, `H ≤ G_f` an open subgroup containing `K₀ ∩ supportedOn Sᶜ` for a finite
set `S` of finite places, and `B` a finite set containing `w` or `w.conjPlace` for every `w ∈ S`.
For any `N₀ ∈ 𝓞 E` we construct a multiple `𝔑 = N₀ y` of `N₀`, lying in exactly the primes that
contain `N₀` or belong to `B`, such that `u ∈ H` whenever `(uᵀ)⁻¹ ∈ K(𝔑)`.

The modulus `M` of the auxiliary level `K(M) ⊆ H` is taken in `ℕ`, so that complex conjugation
fixes it and congruence modulo `M` at `w` controls the component at `w.conjPlace`.

## Main results

* `TauCeti.mem_principalUnitaryLevel_of_inverseTranspose_mem`: if `(uᵀ)⁻¹` lies in
  `similitudePrincipalLevel E ι I`, then `u` lies in `principalUnitaryLevel E ι I`.
* `TauCeti.cut_mem_principalUnitaryLevel_natCast`: if `w.intValuation y ≤ w.intValuation M` for
  every `w ∈ B`, the cut of `g ∈ K(y)` along `B ∪ conjPlace ⁻¹' B` lies in `K(M)`.
* `TauCeti.exists_mem_of_inverseTranspose_mem_similitudePrincipalLevel`: the level `K(𝔑)` above.

## References

* weiwensangsang, *principal levels with prescribed prime divisors inside open subgroups*
  (closed TauCeti PR #54325), the source of this file.
* https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/CuspidalTypes.lean
  (`New.Variety.exists_levelGU_invTransposeGL_le`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The set `B ∪ conjPlace ⁻¹' B` of finite places is stable under `conjPlace`. -/
theorem preimage_conjPlace_union_preimage (B : Set (HeightOneSpectrum (𝓞 E))) :
    conjPlace ⁻¹' (B ∪ conjPlace ⁻¹' B) = B ∪ conjPlace ⁻¹' B := by
  ext v
  simp only [Set.mem_preimage, Set.mem_union, conjPlace_conjPlace, or_comm]

/-- If the inverse transpose `(uᵀ)⁻¹` of `u ∈ G_f` lies in `similitudePrincipalLevel E ι I`, then
`u` lies in `principalUnitaryLevel E ι I`. -/
theorem mem_principalUnitaryLevel_of_inverseTranspose_mem {I : Ideal (𝓞 E)}
    {u : finiteAdelicUnitaryGroup E ι}
    (hu : GeneralLinearGroup.inverseTranspose (u : GL ι 𝔸ᶠ[E]) ∈ similitudePrincipalLevel E ι I) :
    u ∈ principalUnitaryLevel E ι I := by
  rw [principalUnitaryLevel_eq_subgroupOf, Subgroup.mem_subgroupOf,
    mem_similitudePrincipalLevel_iff]
  exact ⟨finiteAdelicUnitaryGroup_le_unitarySimilitudes u.property,
    inverseTranspose_mem_principalLevel_iff.mp (mem_similitudePrincipalLevel_iff.mp hu).2⟩

/-- If `w.intValuation y ≤ w.intValuation M` at every `w ∈ B`, then cutting
`g ∈ principalUnitaryLevel E ι (span {y})` along `B ∪ conjPlace ⁻¹' B` lands in
`principalUnitaryLevel E ι (span {M})`. -/
theorem cut_mem_principalUnitaryLevel_natCast {B : Set (HeightOneSpectrum (𝓞 E))} {M : ℕ}
    {y : 𝓞 E} (hy : ∀ w ∈ B, w.intValuation y ≤ w.intValuation (M : 𝓞 E))
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ principalUnitaryLevel E ι (Ideal.span {y})) :
    finiteAdelicUnitaryGroup.cut E ι (B ∪ conjPlace ⁻¹' B) (preimage_conjPlace_union_preimage B)
      g ∈ principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)}) := by
  -- The congruence of `g` (or `g⁻¹`) modulo `𝔭_w ^ k` at `w ∈ B` whenever `M ∈ 𝔭_w ^ k`.
  have hloc {g' : finiteAdelicUnitaryGroup E ι} (hg' : g' ∈ principalUnitaryLevel E ι
      (Ideal.span {y})) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ B) {k : ℕ} (hk : 0 < k)
      (hMk : (M : 𝓞 E) ∈ w.asIdeal ^ k) (i j : ι) :
      Valued.v ((finiteAdelicUnitaryGroup.proj E ι w g' : Matrix ι ι (w.adicCompletion E)) i j -
        (1 : Matrix ι ι (w.adicCompletion E)) i j) ≤ WithZero.exp (-(k : ℤ)) :=
    (finiteAdelicUnitaryGroup.mem_principalUnitaryLevel_iff_forall_valued_le.mp hg').2 w k hk
      ((Ideal.span_singleton_le_iff_mem _).mpr ((w.intValuation_le_pow_iff_mem y k).mp
        ((hy w hw).trans ((w.intValuation_le_pow_iff_mem _ k).mpr hMk)))) i j
  refine finiteAdelicUnitaryGroup.mem_principalUnitaryLevel_iff_forall_valued_le.mpr
    ⟨finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup _
      (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι _ hg), fun w k hk hle i j ↦ ?_⟩
  have hMk := (Ideal.span_singleton_le_iff_mem _).mp hle
  by_cases hw : w ∈ B ∪ conjPlace ⁻¹' B
  · rw [finiteAdelicUnitaryGroup.proj_cut_of_mem _ g hw]
    rcases hw with hw | hw
    · exact hloc hg hw hk hMk i j
    -- At `w = w'.conjPlace` with `w' ∈ B`, the entry `(i, j)` of `g_w` is `σ` of the entry
    -- `(j, i)` of `(g⁻¹)_{w'}`, and `σ : E_{w'} ≃ E_w` preserves valuations.
    obtain ⟨w', rfl⟩ : ∃ w', w = w'.conjPlace := ⟨w.conjPlace, (conjPlace_conjPlace w).symm⟩
    rw [Set.mem_preimage, conjPlace_conjPlace] at hw
    have hconj := valuation_conjPlace w' (algebraMap (𝓞 E) E (M : 𝓞 E))
    rw [show complexConj E (algebraMap (𝓞 E) E M) = algebraMap (𝓞 E) E M by
      simp only [map_natCast], valuation_of_algebraMap, valuation_of_algebraMap] at hconj
    rw [← intValuation_le_pow_iff_mem, hconj, intValuation_le_pow_iff_mem] at hMk
    have h1 : (1 : Matrix ι ι (w'.conjPlace.adicCompletion E)) i j =
        adicCompletionCongr w' w'.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w')
          ((1 : Matrix ι ι (w'.adicCompletion E)) j i) := by
      rcases eq_or_ne i j with rfl | hij
      · simp only [one_apply_eq, map_one]
      · simp only [one_apply_ne hij, one_apply_ne hij.symm, map_zero]
    rw [finiteAdelicUnitaryGroup.proj_conjPlace_apply, h1, ← map_sub, valued_adicCompletionCongr,
      ← map_inv]
    exact hloc (inv_mem hg) hw hk hMk j i
  · simp only [finiteAdelicUnitaryGroup.proj_cut_of_notMem _ g hw, Units.val_one, sub_self,
      map_zero, zero_le]

/-- **Principal levels with prescribed prime divisors inside an open subgroup.** If `H ≤ G_f` is
open and contains `K₀ ∩ supportedOn Sᶜ`, and `B` meets `{w, w.conjPlace}` for every `w ∈ S`, then
some multiple `𝔑` of `N₀`, lying in exactly the primes that contain `N₀` or belong to `B`, has
`u ∈ H` whenever `(uᵀ)⁻¹ ∈ similitudePrincipalLevel E ι (Ideal.span {𝔑})`. -/
theorem exists_mem_of_inverseTranspose_mem_similitudePrincipalLevel
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E ι)))
    {S : Set (HeightOneSpectrum (𝓞 E))} {B : Finset (HeightOneSpectrum (𝓞 E))}
    (hS : integralAdelicUnitaryGroup E ι ⊓ finiteAdelicUnitaryGroup.supportedOn E ι Sᶜ ≤ H)
    (hB : ∀ w ∈ S, w ∈ B ∨ w.conjPlace ∈ B) (N₀ : 𝓞 E) :
    ∃ 𝔑 : 𝓞 E, N₀ ∣ 𝔑 ∧
      (∀ w : HeightOneSpectrum (𝓞 E), 𝔑 ∈ w.asIdeal ↔ N₀ ∈ w.asIdeal ∨ w ∈ B) ∧
      ∀ u : finiteAdelicUnitaryGroup E ι,
        GeneralLinearGroup.inverseTranspose (u : GL ι 𝔸ᶠ[E]) ∈
          similitudePrincipalLevel E ι (Ideal.span {𝔑}) → u ∈ H := by
  obtain ⟨M, hM, hM_le⟩ := (hasBasis_nhds_one_principalUnitaryLevel_natCast E ι).mem_iff.mp
    (hH.mem_nhds H.one_mem)
  obtain ⟨y, -, hy_mem, hy_val⟩ := exists_ne_zero_mem_iff_mem_finset_and_intValuation_le
    (B := B) (fun _ _ ↦ isOfFinOrder_of_finite _) (Nat.cast_ne_zero.mpr hM : (M : 𝓞 E) ≠ 0)
  refine ⟨N₀ * y, dvd_mul_right N₀ y, fun w ↦ by rw [w.isPrime.mul_mem_iff_mem_or_mem, hy_mem],
    fun u hu ↦ ?_⟩
  have hu_y : u ∈ principalUnitaryLevel E ι (Ideal.span {y}) :=
    principalUnitaryLevel_mono E ι
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left y N₀))
      (mem_principalUnitaryLevel_of_inverseTranspose_mem hu)
  have hA := preimage_conjPlace_union_preimage (B : Set (HeightOneSpectrum (𝓞 E)))
  have hcut_compl : finiteAdelicUnitaryGroup.cut E ι ((B : Set _) ∪ conjPlace ⁻¹' B)ᶜ
      (by rw [Set.preimage_compl, hA]) u ∈ H :=
    hS ⟨finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup _
      (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι _ hu_y),
      finiteAdelicUnitaryGroup.supportedOn_mono (Set.compl_subset_compl.mpr fun v hvS ↦ hB v hvS)
        (finiteAdelicUnitaryGroup.cut_mem_supportedOn _ _)⟩
  exact finiteAdelicUnitaryGroup.cut_mul_cut_compl hA u ▸ H.mul_mem
    (hM_le (cut_mem_principalUnitaryLevel_natCast hy_val hu_y)) hcut_compl

end TauCeti
