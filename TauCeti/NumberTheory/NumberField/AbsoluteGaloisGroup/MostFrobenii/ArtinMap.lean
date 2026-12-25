/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.GlobalArtinMap
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Frobenius data and the Artin map on finite ideles

Let `K` be a number field and `(w, Q, s)` a Frobenius datum over `K`
(`TauCeti.GaloisRep.FrobeniusDatum K`): a finite place `w` whose residue field has prime order
`q_w`, a maximal ideal `Q` of the integral closure of `𝓞 K` in `Kᵃˡᵍ` above `w`, and a geometric
Frobenius `s` at `Q`. Then the class of `s` in `G_K^ab` is the image under the Artin map on finite
ideles (`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`) of the finite idele concentrated at `w`
whose component is some uniformizer `π` of `K_w`. Not every uniformizer works: `s` is determined
only up to inertia.

The proof realizes `Q` by a `p`-adic embedding `e : Kᵃˡᵍ → ℚ_pᵃˡᵍ`
(`ValuationSubring.exists_padicEmbedding_of_liesOver`), reads `s⁻¹` as an element of the
decomposition group of the place of `e` acting on its residue field as `y ↦ y ^ q_w`
(`TauCeti.GaloisRep.isArithFrobAtIntegralPrime_iff_residue`), so that the class of `s` is the
local Artin symbol of a uniformizer
(`TauCeti.PadicAlgCl.exists_isUniformizer_and_geometricArtinMapAt_eq`), and reads that symbol in
`G_K^ab`
(`TauCeti.PadicAlgCl.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq`).

## Main results

* `TauCeti.GaloisRep.FrobeniusDatum.exists_finiteIdeleArtinMap_eq`: the class in `G_K^ab` of the
  Frobenius element of a Frobenius datum at `w` is the Artin symbol of the finite idele
  concentrated at `w` with some uniformizer `π` of `K_w` as component.
* `ValuationSubring.LiesOver.exists_finiteIdeleArtinMap_eq_of_isFrob`: more generally, if `s⁻¹`
  is a Frobenius element for `q_v ^ m` at a place `A` of `Kᵃˡᵍ` over `v`, the class of `s` is the
  Artin symbol of the finite idele concentrated at `v` with a component of valuation `exp (-m)`.

## Provenance

This is the global form of `New.IsPlaceOver.exists_localArtin_eq_of_isFrob` in
`src/Lib/ClassField/Local/ArtinMap.lean` of https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright
2026 Anthropic, PBC), as used in `New.AlgHeckeChar.avatar_frob` in
`src/Lib/PadicHodge/Characters.lean` there. The proof is new, on Tau Ceti's local Artin maps at
places of `Kᵃˡᵍ`.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.
-/

public section

open IsDedekindDomain NumberField
open scoped WithZero

namespace TauCeti.GaloisRep

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {K : Type} [Field K] [NumberField K]

/-- **The Frobenius element of a Frobenius datum is an Artin symbol of a uniformizer.** For a
Frobenius datum `(w, Q, s)` over a number field `K`, the class of the geometric Frobenius `s` in
`G_K^ab` is the global Artin symbol of the finite idele concentrated at `w` whose component is
some uniformizer `π` of `K_w`. -/
theorem FrobeniusDatum.exists_finiteIdeleArtinMap_eq (y : FrobeniusDatum K) :
    ∃ π : (y.place.adicCompletion K)ˣ,
      Valued.v (π : y.place.adicCompletion K) = WithZero.exp (-1) ∧
      ClassFieldTheory.finiteIdeleArtinMap K
          (FiniteAdeleRing.unitsOfAdicCompletion K y.place π) =
        (QuotientGroup.mk y.frob : Field.absoluteGaloisGroupAbelianization K) := by
  have : y.primeAbove.LiesOver y.place.asIdeal := ⟨y.under_primeAbove.symm⟩
  -- A `p`-adic embedding `e` of `Kᵃˡᵍ` whose place is the valuation subring of `Q`.
  obtain ⟨e, he, hv⟩ := ValuationSubring.exists_padicEmbedding_of_liesOver y.place y.primeAbove
  have hfrob := y.isArithFrobAtIntegralPrime_inv_frob
  rw [isArithFrobAtIntegralPrime_iff_residue, ← he, y.under_primeAbove] at hfrob
  obtain ⟨hσ, hres⟩ := hfrob
  have : Fact (ringChar (𝓞 K ⧸ y.place.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  -- `s⁻¹` acts on the residue field of the place of `e` as `y ↦ y ^ q_w`, so the class of `s` is
  -- the local Artin symbol of a uniformizer `π`.
  obtain ⟨π, hπ, hπg⟩ := PadicAlgCl.exists_isUniformizer_and_geometricArtinMapAt_eq K e
    (g := (⟨y.frob⁻¹, hσ⟩ :
      ((PadicAlgCl.integerValuationSubring _).comap e).decompositionSubgroup K)⁻¹)
    fun z ↦ by
      rw [inv_inv, HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, hv,
        Ideal.absNorm_apply, Submodule.cardQuot_apply, IsLocalRing.ResidueField.residue_smul]
      exact hres _
  have h := PadicAlgCl.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq K e
    AlgEquiv.refl hπg
  rw [HeightOneSpectrum.isUniformizer_iff_valued_eq_exp_neg_one] at hπ
  -- Move from the place of `e` to `w`, which is the same place.
  clear hπg
  revert π
  rw [hv]
  refine fun π hπ h ↦ ⟨π, hπ, h.trans ?_⟩
  simp only [AlgEquiv.autCongr_refl, MulEquiv.refl_apply, Subgroup.coe_inv]
  exact congrArg _ (inv_inv y.frob)

end TauCeti.GaloisRep

namespace ValuationSubring

open IsDedekindDomain.FiniteAdeleRing TauCeti.ClassFieldTheory
open scoped Pointwise

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
  {A : ValuationSubring (AlgebraicClosure K)}

/-- **Inverse Frobenius elements at a place over `v` are Artin symbols.** Let `A` be a place of
`Kᵃˡᵍ` over `v` and let `s⁻¹` be a Frobenius element for `q_v ^ m` at `A`. Then the class of `s`
in `G_K^ab` is the Artin symbol of the finite idele concentrated at `v` with a component `x` of
valuation `exp (-m)`. For `m = 0`, `s⁻¹` is an element of the inertia group of `A`; for `m = 1`,
`s` is a geometric Frobenius element and `x` a uniformizer. -/
theorem LiesOver.exists_finiteIdeleArtinMap_eq_of_isFrob (hA : A.LiesOver v) {m : ℕ}
    {s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K}
    (hs : A.IsFrob (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (Nat.card (𝓞 K ⧸ v.asIdeal) ^ m) s⁻¹) :
    ∃ x : (v.adicCompletion K)ˣ, Valued.v (x : v.adicCompletion K) = WithZero.exp (-(m : ℤ)) ∧
      finiteIdeleArtinMap K (unitsOfAdicCompletion K v x) =
        (QuotientGroup.mk s : Field.absoluteGaloisGroupAbelianization K) := by
  have hpv : ((ringChar (𝓞 K ⧸ v.asIdeal) : ℕ) : 𝓞 K) ∈ v.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast, ringChar.Nat.cast_ringChar])
  have : Fact (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  -- `A` is the place of a `p`-adic embedding `e`, whose place on `K` is `v`.
  obtain ⟨e, rfl⟩ := hA.exists_comap_integerValuationSubring_eq _ hpv
  have hv := LiesOver.unique _ (liesOver_comap_integerValuationSubring _ e rfl) hA
  rw [isFrob_iff] at hs
  obtain ⟨hmem, hres⟩ := hs
  have hmem' : s ∈ ((PadicAlgCl.integerValuationSubring _).comap e).decompositionSubgroup K :=
    MulAction.mem_stabilizer_iff.mpr
      ((mem_decompositionGroup_iff _ _).mp (inv_inv s ▸ inv_mem hmem))
  obtain ⟨x, hx, hxs⟩ :=
    TauCeti.PadicAlgCl.exists_normalizedValuation_eq_and_geometricArtinMapAt_eq K e
      (g := ⟨s, hmem'⟩) (n := m) fun y ↦ by
      rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, hv,
        Ideal.absNorm_apply, Submodule.cardQuot_apply]
      exact (residue_smul_eq_pow_iff _ _ y _).mpr (hres y y.prop)
  have h :=
    TauCeti.PadicAlgCl.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq K e
      AlgEquiv.refl hxs
  have hx' : Valued.v x.val = WithZero.exp (-(m : ℤ)) := by
    have h1 : (TauCeti.normalizedValuation _ x : ℤᵐ⁰) = (Valued.v x.val)⁻¹ := by
      rw [← TauCeti.normalizedValuationWithZero_coe,
        HeightOneSpectrum.normalizedValuationWithZero_adicCompletion]
    rw [hx] at h1
    rw [← inv_inv (Valued.v _), ← h1]
    rfl
  clear hxs hx
  revert x
  rw [hv]
  exact fun x h hx ↦ ⟨x, hx, h.trans (by simp)⟩

end ValuationSubring
