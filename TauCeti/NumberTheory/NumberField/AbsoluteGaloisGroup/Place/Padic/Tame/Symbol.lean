/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap

/-!
# The tame symbol at a place of an algebraic closure

Let `A` be the place of an algebraic closure `Ω` of a number field `K` given by an embedding
`e : Ω →+* ℚ_pᵃˡᵍ`, over the place `v` of `K`, and let `n` be prime to the residue characteristic,
with `K_v` containing the `n`-th roots of unity. The local Artin symbol of a unit `y` of `K_v`
moves an `n`-th root of a uniformizer by the same root of unity as an arithmetic Frobenius at `A`
moves an `n`-th root of `y`. This is the tame formula for the norm residue symbol, read in `Ω`.

## Main results

* `TauCeti.normResidueSymbol_inv_uniformizer_eq`: `(y⁻¹, π) = (π', y)` for a unit `y` and
  uniformizers `π, π'`.
* `TauCeti.PadicAlgCl.apply_div_eq_apply_div_of_geometricArtinMap_eq`: the statement above.
-/

public section

open IsDedekindDomain NumberField PadicAlgCl
open scoped ValuativeRel

namespace TauCeti

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity F n]

/-- **The tame symbol of a unit against a uniformizer.** For `n` prime to the residue
characteristic, uniformizers `π, π'` and a unit `y`, `(y⁻¹, π) = (π', y)`. -/
theorem normResidueSymbol_inv_uniformizer_eq (hp : ¬ ringChar 𝓀[F] ∣ n) {π π' y : Fˣ}
    (hπ : IsUniformizer F π) (hπ' : IsUniformizer F π')
    (hy : normalizedValuation F y = 1) :
    normResidueSymbol F n y⁻¹ π = normResidueSymbol F n π' y := by
  have hy0 : y ∈ unitFiltration F 0 := by
    rw [← ker_normalizedValuation]
    exact hy
  have hu : π' * π⁻¹ ∈ unitFiltration F 0 := by
    rw [← ker_normalizedValuation, MonoidHom.mem_ker, map_mul, map_inv,
      (isUniformizer_def π).1 hπ, (isUniformizer_def π').1 hπ', mul_inv_cancel]
  have h1 := normResidueSymbol_eq_one_of_mem_unitFiltration_zero hp hu hy0
  rw [normResidueSymbol_swap π y⁻¹, normResidueSymbol_inv_right, inv_inv,
    show π' = π' * π⁻¹ * π by group, normResidueSymbol_mul_left, h1, one_mul]

end TauCeti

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
    (hπ : IsUniformizer Kᵥ π) (hy : normalizedValuation Kᵥ y = 1) {r s : Ω}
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
  have hr0 : toAlgebraicClosureAdicCompletion K e r ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne n)] at hr
    exact π.ne_zero ((algebraMap _ (AlgebraicClosure Kᵥ)).injective
      (by rw [map_zero]; exact hr.symm))
  have hs0 : toAlgebraicClosureAdicCompletion K e s ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne n)] at hs
    exact y.ne_zero ((algebraMap _ (AlgebraicClosure Kᵥ)).injective
      (by rw [map_zero]; exact hs.symm))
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

end TauCeti.PadicAlgCl
