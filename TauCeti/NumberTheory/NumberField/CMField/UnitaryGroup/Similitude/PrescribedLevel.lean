/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Set.Image
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support

import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum

/-!
# Principal levels with prescribed prime divisors inside an open subgroup

Let `E` be a CM field, `H ≤ G_f` an open subgroup containing `K₀ ∩ supportedOn Sᶜ` for a set `S`
of finite places, and `B` a finite set of finite places meeting `{w, w.conjPlace}` for every
`w ∈ S` (this forces `S` to be finite). For any `N₀ ∈ 𝓞 E` we construct a multiple `𝔑 = N₀ y` of
`N₀`, lying in exactly the primes that contain `N₀` or belong to `B`, such that the unitary level
`principalUnitaryLevel E ι (span {𝔑})` lies in `H`. Hence `u ∈ H` whenever `(uᵀ)⁻¹` lies in the
similitude level `similitudePrincipalLevel E ι (span {𝔑})`.

The modulus `M` of the auxiliary level `K(M) ⊆ H` is taken in `ℕ`, so that complex conjugation
fixes it and congruence modulo `M` at `w` controls the component at `w.conjPlace`.

## Main results

* `TauCeti.cut_mem_principalUnitaryLevel`: if `I ≤ 𝔭_w ^ k` whenever `J ≤ 𝔭_w ^ k` or
  `J ≤ 𝔭_{conj w} ^ k` (`w ∈ B`, `k > 0`), the cut of `g ∈ principalUnitaryLevel E ι I` along
  `B ∪ conjPlace ⁻¹' B` lies in `principalUnitaryLevel E ι J`.
* `TauCeti.exists_principalUnitaryLevel_le`: `principalUnitaryLevel E ι (span {𝔑}) ≤ H`.
* `TauCeti.exists_mem_of_inverseTranspose_mem_similitudePrincipalLevel`: `u ∈ H` whenever
  `(uᵀ)⁻¹ ∈ similitudePrincipalLevel E ι (span {𝔑})`.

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

/-- Complex conjugation preserves the integer valuation of a natural number. -/
private lemma intValuation_conjPlace_natCast (w : HeightOneSpectrum (𝓞 E)) (M : ℕ) :
    w.conjPlace.intValuation (M : 𝓞 E) = w.intValuation (M : 𝓞 E) := by
  have h := valuation_conjPlace w (M : E)
  rwa [map_natCast, ← map_natCast (algebraMap (𝓞 E) E), valuation_of_algebraMap,
    valuation_of_algebraMap] at h

/-- If for `w ∈ B` and `k > 0` we have `I ≤ 𝔭_w ^ k` whenever `J ≤ 𝔭_w ^ k` or
`J ≤ 𝔭_{conj w} ^ k`, then cutting `g ∈ principalUnitaryLevel E ι I` along
`B ∪ conjPlace ⁻¹' B` lands in `principalUnitaryLevel E ι J`. -/
theorem cut_mem_principalUnitaryLevel {B : Set (HeightOneSpectrum (𝓞 E))} {I J : Ideal (𝓞 E)}
    (hIJ : ∀ w ∈ B, ∀ k : ℕ, 0 < k →
      J ≤ w.asIdeal ^ k ∨ J ≤ w.conjPlace.asIdeal ^ k → I ≤ w.asIdeal ^ k)
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ principalUnitaryLevel E ι I) :
    finiteAdelicUnitaryGroup.cut E ι (B ∪ conjPlace ⁻¹' B)
      (Function.Involutive.preimage_union_preimage conjPlace_conjPlace B) g ∈
        principalUnitaryLevel E ι J := by
  -- The congruence of `g` (or `g⁻¹`) modulo `𝔭_w ^ k` whenever `I ≤ 𝔭_w ^ k`.
  have hloc {g' : finiteAdelicUnitaryGroup E ι} (hg' : g' ∈ principalUnitaryLevel E ι I)
      {w : HeightOneSpectrum (𝓞 E)} {k : ℕ} (hk : 0 < k) (hIk : I ≤ w.asIdeal ^ k) (i j : ι) :
      Valued.v ((finiteAdelicUnitaryGroup.proj E ι w g' : Matrix ι ι (w.adicCompletion E)) i j -
        (1 : Matrix ι ι (w.adicCompletion E)) i j) ≤ WithZero.exp (-(k : ℤ)) :=
    (finiteAdelicUnitaryGroup.mem_principalUnitaryLevel_iff_forall_valued_le.mp hg').2 w k hk
      hIk i j
  refine finiteAdelicUnitaryGroup.mem_principalUnitaryLevel_iff_forall_valued_le.mpr
    ⟨finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup _
      (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι _ hg), fun w k hk hle i j ↦ ?_⟩
  by_cases hw : w ∈ B ∪ conjPlace ⁻¹' B
  · rw [finiteAdelicUnitaryGroup.proj_cut_of_mem _ g hw]
    rcases (Set.mem_union _ _ _).mp hw with hw | hw
    · exact hloc hg hk (hIJ w hw k hk (.inl hle)) i j
    -- At `w = w'.conjPlace` with `w' ∈ B`, the entry `(i, j)` of `g_w` is `σ` of the entry
    -- `(j, i)` of `(g⁻¹)_{w'}`, and `σ : E_{w'} ≃ E_w` preserves valuations.
    obtain ⟨w', rfl⟩ : ∃ w', w = w'.conjPlace := ⟨w.conjPlace, (conjPlace_conjPlace w).symm⟩
    rw [Set.mem_preimage, conjPlace_conjPlace] at hw
    have h1 := congr_fun₂ (Matrix.map_one (adicCompletionCongr w' w'.conjPlace
      (complexConj E).toRingEquiv (valuation_conjPlace w')) (map_zero _) (map_one _)) j i
    rw [finiteAdelicUnitaryGroup.proj_conjPlace_apply, ← transpose_one, transpose_apply, ← h1,
      map_apply, ← map_sub, valued_adicCompletionCongr, ← map_inv]
    exact hloc (inv_mem hg) hk (hIJ w' hw k hk (.inr hle)) j i
  · simp only [finiteAdelicUnitaryGroup.proj_cut_of_notMem _ g hw, Units.val_one, sub_self,
      map_zero, zero_le]

/-- **Principal levels with prescribed prime divisors inside an open subgroup.** If `H ≤ G_f` is
open and contains `K₀ ∩ supportedOn Sᶜ`, and the finite set `B` meets `{w, w.conjPlace}` for every
`w ∈ S`, then some multiple `𝔑` of `N₀`, lying in exactly the primes that contain `N₀` or belong
to `B`, has `principalUnitaryLevel E ι (Ideal.span {𝔑}) ≤ H`. -/
theorem exists_principalUnitaryLevel_le {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E ι)))
    {S : Set (HeightOneSpectrum (𝓞 E))} {B : Finset (HeightOneSpectrum (𝓞 E))}
    (hS : integralAdelicUnitaryGroup E ι ⊓ finiteAdelicUnitaryGroup.supportedOn E ι Sᶜ ≤ H)
    (hB : ∀ w ∈ S, w ∈ B ∨ w.conjPlace ∈ B) (N₀ : 𝓞 E) :
    ∃ 𝔑 : 𝓞 E, N₀ ∣ 𝔑 ∧
      (∀ w : HeightOneSpectrum (𝓞 E), 𝔑 ∈ w.asIdeal ↔ N₀ ∈ w.asIdeal ∨ w ∈ B) ∧
      principalUnitaryLevel E ι (Ideal.span {𝔑}) ≤ H := by
  obtain ⟨M, hM, hM_le⟩ := (hasBasis_nhds_one_principalUnitaryLevel_natCast E ι).mem_iff.mp
    (hH.mem_nhds H.one_mem)
  obtain ⟨y, -, hy_mem, hy_val⟩ := exists_ne_zero_mem_iff_mem_finset_and_intValuation_le
    (B := B) (fun _ _ ↦ isOfFinOrder_of_finite _) (Nat.cast_ne_zero.mpr hM : (M : 𝓞 E) ≠ 0)
  refine ⟨N₀ * y, dvd_mul_right N₀ y, fun w ↦ by rw [w.isPrime.mul_mem_iff_mem_or_mem, hy_mem],
    fun u hu ↦ ?_⟩
  have hu_y : u ∈ principalUnitaryLevel E ι (Ideal.span {y}) := principalUnitaryLevel_mono E ι
    (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left y N₀)) hu
  have hA := Function.Involutive.preimage_union_preimage conjPlace_conjPlace
    (B : Set (HeightOneSpectrum (𝓞 E)))
  have hcut_compl : finiteAdelicUnitaryGroup.cut E ι ((B : Set _) ∪ conjPlace ⁻¹' B)ᶜ
      (by rw [Set.preimage_compl, hA]) u ∈ H :=
    hS ⟨finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup _
      (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι _ hu_y),
      finiteAdelicUnitaryGroup.supportedOn_mono (Set.compl_subset_compl.mpr fun v hvS ↦
        (Set.mem_union _ _ _).mpr ((hB v hvS).imp id Set.mem_preimage.mpr))
        (finiteAdelicUnitaryGroup.cut_mem_supportedOn _ _)⟩
  refine finiteAdelicUnitaryGroup.cut_mul_cut_compl hA u ▸ H.mul_mem (hM_le
    (cut_mem_principalUnitaryLevel (fun w hw k _ h ↦ ?_) hu_y)) hcut_compl
  simp only [Ideal.span_singleton_le_iff_mem, ← intValuation_le_pow_iff_mem,
    intValuation_conjPlace_natCast, or_self] at h ⊢
  exact (hy_val w hw).trans h

/-- **Principal levels with prescribed prime divisors inside an open subgroup.** If `H ≤ G_f` is
open and contains `K₀ ∩ supportedOn Sᶜ`, and the finite set `B` meets `{w, w.conjPlace}` for every
`w ∈ S`, then some multiple `𝔑` of `N₀`, lying in exactly the primes that contain `N₀` or belong
to `B`, has `u ∈ H` whenever `(uᵀ)⁻¹ ∈ similitudePrincipalLevel E ι (Ideal.span {𝔑})`. -/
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
  obtain ⟨𝔑, h𝔑, hmem, hle⟩ := exists_principalUnitaryLevel_le hH hS hB N₀
  exact ⟨𝔑, h𝔑, hmem, fun u hu ↦ hle (mem_principalUnitaryLevel_of_inverseTranspose_mem hu)⟩

end TauCeti
