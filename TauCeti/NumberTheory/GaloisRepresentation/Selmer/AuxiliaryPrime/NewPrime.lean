/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime.Tied
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Sah

import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime.Existence
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Existence of new auxiliary primes

Let `T` be a Selmer datum over the CM field `E` with `Ω = Eᵃˡᵍ`, and let `(J, P₀)` be a set of tied
primes for `S₀`, with tame generator `γ₀ = γ P₀` at the first prime. Let the condition `U i` hold at
every `g` with `ρ(g) ≡ 1 (mod a)`, for some `a ≠ 0`. For every `h` in the Sah group `H_T`, every
finite set `R` of places and every neighbourhood `X` of `γ₀ h`, there is a new auxiliary prime `P`
for `i` with `P, conj P ∉ R` and Frobenius element in `X`
(`TauCeti.GaloisRep.SelmerDatum.exists_isNewAuxiliaryPrime`).

The endomorphism `c` of `G_E` is asked to behave as the conjugation by a complex conjugation does:
it is continuous, `c (c γ_*) = γ_*`, and it maps the inertia above a set of places into the inertia
above its conjugate.

The proof applies the existence of auxiliary primes with a prescribed Frobenius element
(`TauCeti.GaloisRep.exists_isAuxPrimeData`) to `γ₀ h`. This element lies in the normal closure of
the inertia above a set of places avoiding `S₀`, `J` and their conjugates: `γ₀` is inertial at
`P₀`, and `H_T` lies in the normal closure of the inertia above the places of `T` and their
conjugates (`TauCeti.GaloisRep.SelmerDatum.sahGroup_le_normalClosure`). Near `γ₀ h` one stays in
`X`; in the open subgroup of the `g` with `ρ(g) ≡ ρ(c g) ≡ 1 (mod a)`, which contains `γ₀` and
`H_T`; and at the values of the characters `χ v`, `v ∈ J`, which are locally constant. These
characters kill `H_T`, as their target is commutative, so their values at `γ₀ h` are those at
`γ₀`, given by `TauCeti.GaloisRep.IsTiedPrimes.apply_tameGenerator_eq_ite`.

## Main results

* `TauCeti.GaloisRep.SelmerDatum.exists_isNewAuxiliaryPrime`: the existence of a new auxiliary
  prime with Frobenius element near `γ₀ h`, avoiding `R` and its conjugate.

## Provenance

This is `New.Selmer.SelmerDatum.exists_isNewAuxiliaryPrime` in
`grh/src/New/Congruences/Selmer/Mirror.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
`TauCeti.GaloisRep.SelmerDatum.tameGenerator_mul_mem_normalClosure_inertiaAbove` is
`New.Selmer.SelmerDatum.γ₀_mul_mem_normalClosure_inertiaAbove` there, and
`TauCeti.GaloisRep.SelmerDatum.eventually_map_mk_eq_one` replaces the lemmas on the subgroup
`New.Selmer.SelmerDatum.reductionKerInfConj` (its definition, `mem_reductionKerInfConj`,
`isOpen_reductionKerInfConj`, `sahGroup_le_reductionKerInfConj`,
`mem_reductionKerInfConj_of_mem_inertiaGroup` and `γ₀_mem_reductionKerInfConj`). There
complex conjugation is fixed and `U i g` is `ρ(g) ≡ 1 (mod ℓ ^ M)`; here `c` is a parameter with
the three properties above, and `U i` need only hold where `ρ(g) ≡ 1 (mod a)`.
-/

public section

open IsDedekindDomain NumberField Subgroup
open scoped Topology

namespace TauCeti.GaloisRep.SelmerDatum

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ℓ : ℕ} {O n ι : Type*} [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] [Fintype n] [DecidableEq n]
  {S₀ : Finset (HeightOneSpectrum (𝓞 E))} {g₀ : Field.absoluteGaloisGroup E}
  {χ₀ : Field.absoluteGaloisGroup E →* Oˣ}
  {c : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E}

variable (T : SelmerDatum O n ℓ S₀ g₀ χ₀ c)
  (hci : ∀ (S : Set (HeightOneSpectrum (𝓞 E))), ∀ g ∈ inertiaAbove E (AlgebraicClosure E) S,
    c g ∈ inertiaAbove E (AlgebraicClosure E) (HeightOneSpectrum.conjPlace ⁻¹' S))
  {U : ι → Field.absoluteGaloisGroup E → Prop} {W : Set (Field.absoluteGaloisGroup E)} {N : ℕ}
  {P₀ : HeightOneSpectrum (𝓞 E)} {J : Finset (HeightOneSpectrum (𝓞 E))}
  {Q : HeightOneSpectrum (𝓞 E) → Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))}
  [∀ v, (Q v).IsPrime] {φ γ : HeightOneSpectrum (𝓞 E) → Field.absoluteGaloisGroup E}
  {χ : HeightOneSpectrum (𝓞 E) → Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N))}
  {s : HeightOneSpectrum (𝓞 E) → ι → O} (hp : IsTiedPrimes ℓ S₀ c U W N P₀ J Q φ γ χ s)
  {h : Field.absoluteGaloisGroup E} (hh : h ∈ T.sahGroup)

omit [IsDomain O] [IsDiscreteValuationRing O] in
include hp in
/-- The tame generator `γ₀ = γ P₀` at the first prime is inertial at `P₀`. -/
private theorem tameGenerator_mem_inertiaAbove :
    γ P₀ ∈ inertiaAbove E (AlgebraicClosure E) {P₀} :=
  have hd := hp.isAuxPrimeData P₀ hp.first_mem
  have := hd.liesOver
  inertiaGroup_subset_inertiaAbove (Q P₀) rfl this.over.symm hd.mem_inertiaGroup

include hci hp hh

/-- **`γ₀ h` lies in the normal closure of inertia.** Let `R` contain `P₀` and the places of `T`
prime to `ℓ` together with their conjugates. Then `γ₀ h` lies in the normal closure of the inertia
above the places of `R` outside `(J ∖ {P₀}) ∪ {w ∣ ℓ}` and the conjugates of these, the set being
written in the form `exists_isAuxPrimeData` expects: `γ₀` is inertial at `P₀`, and `H_T` lies in
the normal closure of the inertia above the places of `T` prime to `ℓ` and their conjugates. -/
theorem tameGenerator_mul_mem_normalClosure_inertiaAbove {R : Set (HeightOneSpectrum (𝓞 E))}
    (hP₀R : P₀ ∈ R)
    (hR : ∀ v ∈ T.places, (ℓ : 𝓞 E) ∉ v.asIdeal → v ∈ R ∧ v.conjPlace ∈ R) :
    γ P₀ * h ∈ normalClosure (inertiaAbove E (AlgebraicClosure E)
      (R \ ((↑J \ {P₀}) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal} ∪
        HeightOneSpectrum.conjPlace ⁻¹' ((↑J \ {P₀}) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal}) ∪
        {w | ((ℓ ^ N : ℕ) : 𝓞 E) ∈ w.asIdeal}))) := by
  set L : Set (HeightOneSpectrum (𝓞 E)) := {w | (ℓ : 𝓞 E) ∈ w.asIdeal}
  -- a place prime to `ℓ` outside `J ∖ {P₀}` and its conjugates is aimed at
  have hZ (w : HeightOneSpectrum (𝓞 E)) (hwR : w ∈ R) (hwJ : w ∉ J ∨ w = P₀)
      (hwJ' : w.conjPlace ∉ J ∨ w.conjPlace = P₀) (hwℓ : w ∉ L) :
      w ∈ R \ ((↑J \ {P₀}) ∪ L ∪ HeightOneSpectrum.conjPlace ⁻¹' ((↑J \ {P₀}) ∪ L) ∪
        {w | ((ℓ ^ N : ℕ) : 𝓞 E) ∈ w.asIdeal}) := by
    have hwL' : w.conjPlace ∉ L := fun hm ↦ hwℓ (by
      simpa [L] using (HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff w ℓ).1 hm)
    have hwq : (ℓ : 𝓞 E) ^ N ∉ w.asIdeal := fun hm ↦ hwℓ (w.isPrime.mem_of_pow_mem N hm)
    refine ⟨hwR, ?_⟩
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_preimage, Finset.mem_coe,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, Nat.cast_pow, not_or, not_and, not_not]
    exact ⟨⟨⟨fun hm ↦ hwJ.resolve_left (not_not.2 hm), hwℓ⟩,
      ⟨fun hm ↦ hwJ'.resolve_left (not_not.2 hm), hwL'⟩⟩, hwq⟩
  have hS₀J (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ S₀) : v ∉ J ∧ v.conjPlace ∉ J :=
    ⟨fun hm ↦ hp.isAuxiliarySet.notMem_left hm hv, fun hm ↦ hp.isAuxiliarySet.conjPlace_notMem_left
      hm (by rwa [HeightOneSpectrum.conjPlace_conjPlace])⟩
  have hγ₀ := tameGenerator_mem_inertiaAbove hp
  have hP₀S₀ := hp.isAuxiliarySet.notMem_left hp.first_mem
  refine mul_mem (subset_normalClosure (inertiaAbove_mono (Set.singleton_subset_iff.2
    (hZ P₀ hP₀R (.inr rfl) (.inl (hp.isAuxiliarySet.conjPlace_notMem_self hp.first_mem))
      fun hm ↦ hP₀S₀ (T.subset (T.mem_places _ hm)))) hγ₀))
    (T.sahGroup_le_normalClosure (fun w hw ↦ hZ w (hR w hw.1 hw.2).1
      (.inl (hS₀J w (T.subset hw.1)).1) (.inl (hS₀J w (T.subset hw.1)).2) hw.2)
      (fun g hg ↦ ?_) hh)
  refine inertiaAbove_mono (show HeightOneSpectrum.conjPlace ⁻¹'
    {w | w ∈ T.places ∧ (ℓ : 𝓞 E) ∉ w.asIdeal} ⊆ _ from fun w hw' ↦ ?_) (hci _ g hg)
  obtain ⟨hw, hwℓ⟩ := hw'
  have hwℓ' : w ∉ L := fun hm ↦ hwℓ (by
    simpa [L] using (HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff w ℓ).2 hm)
  have := hS₀J _ (T.subset hw)
  rw [HeightOneSpectrum.conjPlace_conjPlace] at this
  exact hZ w (by simpa [HeightOneSpectrum.conjPlace_conjPlace] using (hR _ hw hwℓ).2)
    (.inl this.2) (.inl this.1) hwℓ'

/-- **Near `γ₀ h`, `g` and `(c g)⁻¹` act trivially modulo `a`.** If `c` is continuous, with
`c (c γ_*) = γ_*`, and maps the inertia above a set of places into the inertia above its conjugate,
then for `a ≠ 0` every `g` near `γ₀ h` has `ρ(g) ≡ ρ((c g)⁻¹) ≡ 1 (mod a)`: these `g` form an open
subgroup, which contains `γ₀` and `c γ₀`, inertial at `P₀` and `conj P₀` outside `S₀`, and
`H_T`. -/
theorem eventually_map_mk_eq_one (hcont : Continuous c) (hc : c (c T.γ) = T.γ) {a : O}
    (ha : a ≠ 0) : ∀ᶠ g in 𝓝 (γ P₀ * h),
      (T.ρ g).map (Ideal.Quotient.mk (Ideal.span {a})) = 1 ∧
        (T.ρ (c g)⁻¹).map (Ideal.Quotient.mk (Ideal.span {a})) = 1 := by
  let K := ((RingHom.mapMatrix (Ideal.Quotient.mk (Ideal.span {a}))).toMonoidHom.comp T.ρ).ker
  have hK : IsOpen (K : Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)) :=
    (T.isLocallyConstant a ha).isOpen_fiber 1
  have hρ1 (g : Field.absoluteGaloisGroup E) (hg : T.ρ g = 1) : g ∈ K :=
    MonoidHom.mem_ker.2 <|
      (congrArg (RingHom.mapMatrix (Ideal.Quotient.mk (Ideal.span {a}))).toMonoidHom hg).trans
        (map_one _)
  have hunram (S' : Set (HeightOneSpectrum (𝓞 E))) (hS' : ∀ w ∈ S', w ∉ S₀) :
      ∀ g ∈ inertiaAbove E (AlgebraicClosure E) S', T.ρ g = 1 :=
    fun g hg ↦ T.unramified g (inertiaAbove_mono
      (show S' ⊆ (T.places : Set _)ᶜ from fun w hw hm ↦ hS' w hw (T.subset hm)) hg)
  have hγ₀ := tameGenerator_mem_inertiaAbove hp
  have hργ₀ := hunram _ (by simpa using hp.isAuxiliarySet.notMem_left hp.first_mem) _ hγ₀
  have hρcγ₀ := hunram _ (fun w hw ↦ by
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hw
    rw [← HeightOneSpectrum.conjPlace_conjPlace w, hw]
    exact hp.isAuxiliarySet.conjPlace_notMem_left hp.first_mem) _ (hci _ _ hγ₀)
  have hzK : γ P₀ * h ∈ K ⊓ K.comap c :=
    ⟨hρ1 _ ((map_mul T.ρ (γ P₀) h).trans
        ((congrArg₂ (· * ·) hργ₀ (T.ρ_eq_one_of_mem_sahGroup hh)).trans (mul_one 1))),
      hρ1 _ ((congrArg T.ρ (map_mul c (γ P₀) h)).trans ((map_mul T.ρ (c (γ P₀)) (c h)).trans
        ((congrArg₂ (· * ·) hρcγ₀ (T.ρ_eq_one_of_mem_sahGroup (T.apply_mem_sahGroup hc hh))).trans
          (mul_one 1))))⟩
  filter_upwards [(hK.inter (hK.preimage hcont)).mem_nhds hzK] with g hg
  exact ⟨MonoidHom.mem_ker.1 hg.1, MonoidHom.mem_ker.1 (inv_mem (hg.2 : c g ∈ K))⟩

/-- **New auxiliary primes near `γ₀ h`.** Let `T` be a Selmer datum and `(J, P₀)` a set of tied
primes for `S₀`, with tame generator `γ₀ = γ P₀` at `P₀`, and let `U i` hold wherever
`ρ(g) ≡ 1 (mod a)`, for some `a ≠ 0`. Let `c` be continuous, with `c (c γ_*) = γ_*`, mapping the
inertia above a set of places into the inertia above its conjugate. Then for every `h ∈ H_T`, every
finite set `R` of places and every neighbourhood `X` of `γ₀ h`, some `P` with `P, conj P ∉ R` is a
new auxiliary prime for `i`, with data `(Q', φ', γ', χ')` and `φ' ∈ X`. -/
theorem exists_isNewAuxiliaryPrime (hcont : Continuous c) (hc : c (c T.γ) = T.γ) {i : ι} {a : O}
    (ha : a ≠ 0) (hU : ∀ g, (T.ρ g).map (Ideal.Quotient.mk (Ideal.span {a})) = 1 → U i g)
    {R : Set (HeightOneSpectrum (𝓞 E))} (hR : R.Finite) {X : Set (Field.absoluteGaloisGroup E)}
    (hX : X ∈ 𝓝 (γ P₀ * h)) :
    ∃ P : HeightOneSpectrum (𝓞 E), P ∉ R ∧ P.conjPlace ∉ R ∧
      ∃ (Q' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) (_ : Q'.IsPrime)
        (φ' γ' : Field.absoluteGaloisGroup E)
        (χ' : Field.absoluteGaloisGroup E →* Multiplicative (ZMod (ℓ ^ N))),
        IsNewAuxiliaryPrime ℓ S₀ c U N P₀ J χ i P Q' φ' γ' χ' ∧ φ' ∈ X := by
  classical
  have hprime := hp.isAuxiliarySet.prime_card hp.first_mem
  have hq : ℓ ^ N ≠ 0 := fun h0 ↦ by
    have hmod := (hp.isAuxPrimeData P₀ hp.first_mem).card_modEq
    rw [Nat.ModEq, show ℓ ^ N = 0 from h0, Nat.mod_zero, Nat.mod_zero] at hmod
    exact hprime.ne_one hmod
  -- also avoid `J`, `S₀`, their conjugates and the primes dividing the norm of `P₀`
  set R' : Set (HeightOneSpectrum (𝓞 E)) := R ∪ ↑J ∪ (↑S₀ ∪ HeightOneSpectrum.conjPlace ⁻¹' ↑S₀) ∪
    {w | ((Nat.card (𝓞 E ⧸ P₀.asIdeal) : ℕ) : 𝓞 E) ∈ w.asIdeal}
  have hR'fin : R'.Finite := ((hR.union J.finite_toSet).union
    S₀.finite_toSet.union_preimage_conjPlace).union
    (finite_setOf_mem_asIdeal (Nat.cast_ne_zero.2 hprime.ne_zero))
  have hout (w : HeightOneSpectrum (𝓞 E)) (hw : w ∉ R') : w ∉ R ∧ w ∉ J ∧ w ∉ S₀ ∧
      ((Nat.card (𝓞 E ⧸ P₀.asIdeal) : ℕ) : 𝓞 E) ∉ w.asIdeal := by
    simp only [R', Set.mem_union, Set.mem_preimage, Finset.mem_coe, Set.mem_ofPred_eq,
      not_or] at hw
    exact ⟨hw.1.1.1, hw.1.1.2, hw.1.2.1, hw.2⟩
  have hz := T.tameGenerator_mul_mem_normalClosure_inertiaAbove hci hp hh (R := R')
    (by simp [R', hp.first_mem])
    fun v hv _ ↦ ⟨by simp [R', T.subset hv],
      by simp [R', T.subset hv, HeightOneSpectrum.conjPlace_conjPlace]⟩
  -- near `γ₀ h` one stays in `X`, `ρ` is trivial modulo `a` and the characters of `J` are constant
  have hnear : ∀ᶠ g in 𝓝 (γ P₀ * h), ∀ v ∈ J, χ v g = χ v (γ P₀ * h) :=
    J.eventually_all.2 fun v hv ↦ (hp.isAuxPrimeData v hv).isLocallyConstant.eventually_eq _
  obtain ⟨P, hPR', hPcR', hPcard, Q', hQ', φ', γ', χ', ⟨hφX, hφK, hφχ⟩, hχφ', hdata⟩ :=
    exists_isAuxPrimeData hq ((J.finite_toSet.sdiff).union (T.places.finite_toSet.subset
      fun w hw ↦ T.mem_places w hw)) hR'fin hz (Filter.inter_mem hX
      (Filter.inter_mem (T.eventually_map_mk_eq_one hci hp hh hcont hc ha) hnear))
  -- the characters of `J` kill `H_T`, so their values at `φ'` are those at `γ₀`
  have hχ (v : HeightOneSpectrum (𝓞 E)) (hv : v ∈ J) :
      χ v φ' = if v = P₀ then Multiplicative.ofAdd 1 else 1 := by
    have hker := Group.Abelianization.commutator_le_ker (χ v)
    have hχh : χ v h = 1 := T.sahGroup_le_iff.2
      ⟨fun g ↦ hker (commutator_mem_commutator (mem_top g) (mem_top _)),
        fun g ↦ hker (commutator_mem_commutator (mem_top g) (mem_top _))⟩ hh
    rw [hφχ v hv, map_mul, hχh, mul_one, hp.apply_tameGenerator_eq_ite hp.first_mem hv]
  obtain ⟨hPR, hPJ, hPS₀, hPcard₀⟩ := hout P hPR'
  obtain ⟨hPcR, hPcJ, hPcS₀, -⟩ := hout _ hPcR'
  exact ⟨P, hPR, hPcR, Q', hQ', φ', γ', χ',
    { prime_card := hPcard
      notMem := hPJ
      conjPlace_notMem := hPcJ
      notMem_left := hPS₀
      conjPlace_notMem_left := hPcS₀
      card_first_notMem := hPcard₀
      isAuxPrimeData := hdata _ Set.subset_union_left
      apply_φ' := hχφ'
      apply_first := by simpa using hχ P₀ hp.first_mem
      apply_of_ne_first := fun v hv hvP₀ ↦ by simpa [hvP₀] using hχ v hv
      U_φ' := ⟨hU _ hφK.1, hU _ hφK.2⟩ }, hφX⟩

end TauCeti.GaloisRep.SelmerDatum
