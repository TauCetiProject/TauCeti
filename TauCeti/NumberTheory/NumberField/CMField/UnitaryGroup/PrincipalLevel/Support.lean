/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Set.Image
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support

/-!
# Supports and principal unitary levels

An integral adelic unitary matrix supported away from the prime divisors of the level ideal
belongs to the principal congruence level. In particular, a vector fixed by that level is
spherical at any conjugate pair of finite places away from the level ideal. An element of the
principal level of `N` that is `1` at a finite set `Q` of places lies in the principal level of
`N * ∏_{w ∈ Q} w` (`principalUnitaryLevel_inf_supportedOn_compl_le`).
Cutting `g ∈ principalUnitaryLevel E ι I` along the conjugation-stable set `B ∪ conjPlace ⁻¹' B`
lands in `principalUnitaryLevel E ι J` whenever `I ≤ 𝔭_w ^ k` follows from `J ≤ 𝔭_w ^ k` or
`J ≤ 𝔭_{conj w} ^ k` for `w ∈ B`.

The supported-subgroup inclusion is the principal-congruence step of
`New.Data.IsMarked.maxCompactAt_le_levelX` in
`grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean` of lsernau/grh-lean at `72fead1`.
The second inclusion is the principal-level form of `New.Data.chosenLevel_inf_trivialOn_le` in
`grh/src/New/UpperBound/Seesaw/LevelIdeles.lean` of the same formalization.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
  NumberField.IsCMField

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- An integral subgroup supported on `S` is contained in the principal level of `N` if no
place in `S` divides `N`. No squarefreeness or splitness is required. -/
theorem inf_supportedOn_le_principalUnitaryLevel {S : Set (HeightOneSpectrum (𝓞 E))}
    {N : Ideal (𝓞 E)} (hS : ∀ w ∈ S, ¬ N ≤ w.asIdeal) :
    integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι S ≤ principalUnitaryLevel E ι N := by
  rintro g ⟨hg, hgs⟩
  refine mem_principalUnitaryLevel_iff_forall_valued_le.mpr ⟨hg, fun w k hk hle i j ↦ ?_⟩
  have hw : w ∉ S := fun hw ↦ hS w hw (hle.trans (Ideal.pow_le_self hk.ne'))
  simp [mem_supportedOn_iff.mp hgs w hw]

/-- An element of the principal level of `N` that is `1` at the places of a finite set `Q`
lies in the principal level of `N * ∏_{w ∈ Q} w`. -/
theorem principalUnitaryLevel_inf_supportedOn_compl_le (N : Ideal (𝓞 E))
    (Q : Finset (HeightOneSpectrum (𝓞 E))) :
    principalUnitaryLevel E ι N ⊓ supportedOn E ι (↑Q)ᶜ ≤
      principalUnitaryLevel E ι (N * ∏ w ∈ Q, w.asIdeal) := by
  rintro g ⟨hg, hgs⟩
  replace hg := mem_principalUnitaryLevel_iff_forall_valued_le.mp hg
  refine mem_principalUnitaryLevel_iff_forall_valued_le.mpr ⟨hg.1, fun w k hk hle i j ↦ ?_⟩
  by_cases hw : w ∈ Q
  · simp [mem_supportedOn_iff.mp hgs w (by simpa using hw)]
  · refine hg.2 w k hk ?_ i j
    have hcop : IsCoprime (w.asIdeal ^ k) (∏ v ∈ Q, v.asIdeal) :=
      (IsCoprime.prod_right fun v hv ↦
        w.isCoprime_of_ne v fun h ↦ hw (h ▸ hv)).pow_left
    rw [← Ideal.dvd_iff_le] at hle ⊢
    exact hcop.dvd_of_dvd_mul_right hle

/-- If for `w ∈ B` and `k > 0` we have `I ≤ 𝔭_w ^ k` whenever `J ≤ 𝔭_w ^ k` or
`J ≤ 𝔭_{conj w} ^ k`, then cutting `g ∈ principalUnitaryLevel E ι I` along
`B ∪ conjPlace ⁻¹' B` lands in `principalUnitaryLevel E ι J`. -/
theorem cut_mem_principalUnitaryLevel {B : Set (HeightOneSpectrum (𝓞 E))} {I J : Ideal (𝓞 E)}
    (hIJ : ∀ w ∈ B, ∀ k : ℕ, 0 < k →
      J ≤ w.asIdeal ^ k ∨ J ≤ w.conjPlace.asIdeal ^ k → I ≤ w.asIdeal ^ k)
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ principalUnitaryLevel E ι I) :
    cut E ι (B ∪ conjPlace ⁻¹' B)
      (Function.Involutive.preimage_union_preimage conjPlace_conjPlace B) g ∈
        principalUnitaryLevel E ι J := by
  -- The congruence of `g` (or `g⁻¹`) modulo `𝔭_w ^ k` whenever `I ≤ 𝔭_w ^ k`.
  have hloc {g' : finiteAdelicUnitaryGroup E ι} (hg' : g' ∈ principalUnitaryLevel E ι I)
      {w : HeightOneSpectrum (𝓞 E)} {k : ℕ} (hk : 0 < k) (hIk : I ≤ w.asIdeal ^ k) (i j : ι) :
      Valued.v ((proj E ι w g' : Matrix ι ι (w.adicCompletion E)) i j -
        (1 : Matrix ι ι (w.adicCompletion E)) i j) ≤ WithZero.exp (-(k : ℤ)) :=
    (mem_principalUnitaryLevel_iff_forall_valued_le.mp hg').2 w k hk hIk i j
  refine mem_principalUnitaryLevel_iff_forall_valued_le.mpr
    ⟨cut_mem_integralAdelicUnitaryGroup _
      (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι _ hg), fun w k hk hle i j ↦ ?_⟩
  by_cases hw : w ∈ B ∪ conjPlace ⁻¹' B
  · rw [proj_cut_of_mem _ g hw]
    rcases (Set.mem_union _ _ _).mp hw with hw | hw
    · exact hloc hg hk (hIJ w hw k hk (.inl hle)) i j
    -- At `w = w'.conjPlace` with `w' ∈ B`, the entry `(i, j)` of `g_w` is `σ` of the entry
    -- `(j, i)` of `(g⁻¹)_{w'}`, and `σ : E_{w'} ≃ E_w` preserves valuations.
    obtain ⟨w', rfl⟩ : ∃ w', w = w'.conjPlace := ⟨w.conjPlace, (conjPlace_conjPlace w).symm⟩
    rw [Set.mem_preimage, conjPlace_conjPlace] at hw
    have hconj : Valued.v
        ((proj E ι w'.conjPlace g : Matrix ι ι (w'.conjPlace.adicCompletion E)) i j -
          (1 : Matrix ι ι _) i j) =
        Valued.v ((proj E ι w' g⁻¹ : Matrix ι ι (w'.adicCompletion E)) j i -
          (1 : Matrix ι ι _) j i) := by
      rw [proj_conjPlace_apply, map_inv, ← valued_adicCompletionCongr
        (σ := (complexConj E).toRingEquiv) (valuation_conjPlace w'),
        map_sub (adicCompletionCongr _ _ _ _)]
      congr 2
      simp [Matrix.one_apply, apply_ite, @eq_comm _ j i]
    exact hconj.trans_le (hloc (inv_mem hg) hk (hIJ w' hw k hk (.inr hle)) j i)
  · simp only [proj_cut_of_notMem _ g hw, Units.val_one, sub_self, map_zero, zero_le]

end TauCeti.finiteAdelicUnitaryGroup
