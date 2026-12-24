/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup

/-!
# The tame symbol at a place of an algebraic closure

Let `A` be the place of an algebraic closure `Ω` of a number field `K` given by an embedding
`e : Ω →+* ℚ_pᵃˡᵍ`, over the place `v` of `K`, and let `n` be prime to the residue characteristic,
with `K_v` containing the `n`-th roots of unity. Let `y` be a unit and `π` a uniformizer of `K_v`
that both have `n`-th roots in `Ω`, read in `K_vᵃˡᵍ` through the embedding `Ω → K_vᵃˡᵍ` given by
`e`; this holds for instance when `y` and `π` come from `K`. The geometric local Artin symbol of `y`
moves an `n`-th root of `π` in `Ω` by the same root of unity as an arithmetic Frobenius at `A` moves
an `n`-th root of `y` in `Ω`. This is the tame formula for the norm residue symbol, read in `Ω`.

## Main results

* `TauCeti.PadicAlgCl.apply_div_eq_apply_div_of_geometricArtinMap_eq`: the statement above.
* `TauCeti.PadicAlgCl.apply_eq_mul_of_geometricArtinMap_eq`: the case of `π, y ∈ K`.
-/

public section

open IsDedekindDomain NumberField PadicAlgCl
open scoped ValuativeRel

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- **The tame symbol at a place of `Ω`.** Let `A` be the place of `Ω` given by `e`, `n` prime to
the residue characteristic, with `K_v` containing the `n`-th roots of unity. Let `π` be a
uniformizer and `y` a unit of `K_v`, with `n`-th roots `r` and `s` in `Ω` (read in `K_vᵃˡᵍ`), let
`φ ∈ D_A` be an arithmetic Frobenius and `τ` represent the geometric Artin symbol of `y`. Then the
image of `τ` in `D_A` moves `r` by the same root of unity as `φ` moves `s`. -/
theorem apply_div_eq_apply_div_of_geometricArtinMap_eq {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity Kᵥ n] (hp : ¬ ringChar 𝓀[Kᵥ] ∣ n) {π y : (Kᵥ)ˣ}
    (hπ : IsUniformizer Kᵥ π) (hy : y ∈ unitFiltration Kᵥ 0) {r s : Ω}
    (hr : toAlgebraicClosureAdicCompletion K e r ^ n =
      algebraMap Kᵥ (AlgebraicClosure Kᵥ) (π : Kᵥ))
    (hs : toAlgebraicClosureAdicCompletion K e s ^ n =
      algebraMap Kᵥ (AlgebraicClosure Kᵥ) (y : Kᵥ))
    {φ : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hφ : ∀ x : (integerValuationSubring p).comap e,
      IsLocalRing.residue _ (φ • x) = IsLocalRing.residue _ x ^ Nat.card 𝓀[Kᵥ])
    {τ : Field.absoluteGaloisGroup Kᵥ}
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ y) :
    toAlgebraicClosureAdicCompletion K e
        ((absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) r) /
        toAlgebraicClosureAdicCompletion K e r =
      toAlgebraicClosureAdicCompletion K e ((φ : Ω ≃ₐ[K] Ω) s) /
        toAlgebraicClosureAdicCompletion K e s := by
  set σ := (absoluteGaloisGroupEquivDecompositionSubgroup K e).symm φ
  have hσφ : absoluteGaloisGroupEquivDecompositionSubgroup K e σ = φ :=
    ContinuousMulEquiv.apply_symm_apply _ φ
  -- `σ` is an arithmetic Frobenius lift, so it represents the Artin symbol of a uniformizer
  have hFrob := restrictMaximalUnramifiedHom_eq_frobenius_pow_of_residue_smul_eq_pow K e
    (τ := σ) (n := 1) (by rw [hσφ, pow_one]; exact hφ)
  obtain ⟨π', hπ', hπ'σ⟩ := ClassFieldTheory.exists_normalizedValuation_eq_and_geometricArtinMap_eq
    Kᵥ (σ := σ⁻¹) (n := 1) (by rw [inv_inv, hFrob, zpow_one, pow_one])
  have hσ : (σ : Field.absoluteGaloisGroupAbelianization Kᵥ) = ClassFieldTheory.artinMap Kᵥ π' := by
    rw [ClassFieldTheory.geometricArtinMap_apply] at hπ'σ
    rw [← inv_inv (ClassFieldTheory.artinMap Kᵥ π'), hπ'σ]
    rfl
  have hτ' : (τ : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.artinMap Kᵥ y⁻¹ := by
    rw [hτ, ClassFieldTheory.geometricArtinMap_apply, map_inv]
  have hr0 := ne_zero_of_pow_eq_algebraMap hr
  have hs0 := ne_zero_of_pow_eq_algebraMap hs
  have h1 : toAlgebraicClosureAdicCompletion K e
      ((absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) r) =
      DFunLike.coe (F := AlgebraicClosure Kᵥ ≃ₐ[Kᵥ] AlgebraicClosure Kᵥ) τ
        (toAlgebraicClosureAdicCompletion K e r) :=
    toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e τ r
  have h2 : toAlgebraicClosureAdicCompletion K e ((φ : Ω ≃ₐ[K] Ω) s) =
      DFunLike.coe (F := AlgebraicClosure Kᵥ ≃ₐ[Kᵥ] AlgebraicClosure Kᵥ) σ
        (toAlgebraicClosureAdicCompletion K e s) := by
    rw [← hσφ]
    exact toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e
      σ s
  rw [h1, h2, normResidueSymbol_spec _ _ τ hτ' hr, normResidueSymbol_spec _ _ σ hσ hs,
    mul_div_cancel_right₀ _ hr0, mul_div_cancel_right₀ _ hs0,
    normResidueSymbol_inv_uniformizer_eq hp hπ ((isUniformizer_def π').2 hπ') hy]

/-- **The local Artin symbol of a unit on a root of a uniformizer.** Let `A` be the place of `Ω`
given by `e`, over the place `v` of `K`, let `m` be prime to `v` and suppose that `K_v` contains a
primitive `m`-th root of unity. Let `r` be an `m`-th root of a uniformizer `π ∈ K` and `s` an `m`-th
root of a `v`-unit `y ∈ K` that an arithmetic Frobenius `φ` at `A` moves by `c`. Then the image in
`D_A` of a representative `τ` of the geometric local Artin symbol of `y` moves `r` by `c`. -/
theorem apply_eq_mul_of_geometricArtinMap_eq {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity Kᵥ m]
    (hp : ¬ ringChar 𝓀[Kᵥ] ∣ m) {π : Kˣ}
    (hπ : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K π = WithZero.exp (-1)) {r : Ω}
    (hr : r ^ m = algebraMap K Ω π) {φ : Ω ≃ₐ[K] Ω}
    (hφ : ((integerValuationSubring p).comap e).IsFrob (Ω ≃ₐ[K] Ω)
      (Nat.card (𝓞 K ⧸ ((e.comp (algebraMap K Ω)).padicPrime p).asIdeal)) φ)
    {y : Kˣ} (hy : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K (y : K) = 1) {s : Ω}
    (hs : s ^ m = algebraMap K Ω y) {c : Ω} (hφs : φ s = c * s)
    {τ : Field.absoluteGaloisGroup Kᵥ}
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ (Units.map (algebraMap K Kᵥ : K →* Kᵥ) y)) :
    (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) r = c * r := by
  -- an `m`-th root in `Ω` of a unit of `K`, read in `K_vᵃˡᵍ`
  have hroot {t : Ω} {a : Kˣ} (ht : t ^ m = algebraMap K Ω a) :
      toAlgebraicClosureAdicCompletion K e t ^ m = algebraMap Kᵥ (AlgebraicClosure Kᵥ)
        (Units.map (algebraMap K Kᵥ : K →* Kᵥ) a : Kᵥ) := by
    rw [← map_pow, ht, AlgHom.commutes, IsScalarTower.algebraMap_apply K Kᵥ, Units.coe_map,
      MonoidHom.coe_ofClass]
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
    ← HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm (K := K),
    ValuationSubring.isFrob_algEquiv_iff] at hφ
  obtain ⟨hdec, hφ⟩ := hφ
  have h := apply_div_eq_apply_div_of_geometricArtinMap_eq K e hp
    ((HeightOneSpectrum.isUniformizer_unitsMap_algebraMap_iff _).mpr hπ)
    ((HeightOneSpectrum.unitsMap_algebraMap_mem_unitFiltration_zero_iff _ y).mpr hy)
    (hroot hr) (hroot hs) hφ hτ
  rw [hφs, map_mul, mul_div_cancel_right₀ _ ((map_ne_zero _).mpr (ne_zero_of_pow_eq_algebraMap hs)),
    div_eq_iff ((map_ne_zero _).mpr (ne_zero_of_pow_eq_algebraMap hr)), ← map_mul] at h
  exact (toAlgebraicClosureAdicCompletion K e).injective h

end TauCeti.PadicAlgCl
