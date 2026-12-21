/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.NumberTheory.LocalField.Tame.Character
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame
import TauCeti.NumberTheory.LocalField.RootsOfUnity.AlgebraicClosure
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import TauCeti.NumberTheory.LocalField.Units.Decomposition

/-!
# Tame units of a local field

Let `F` be a nonarchimedean local field with residue field of order `q`, and let `τ` be an element
of the inertia subgroup of `G_F` whose tame character topologically generates `ℤ̂^{(p')}(1)`. Then
`τ` represents the geometric Artin symbol of a unit `u` of `𝒪_F` whose residue generates `𝔽_qˣ`.

Indeed `τ` represents the geometric Artin symbol of some unit `u`
(`TauCeti.ClassFieldTheory.exists_normalizedValuation_eq_and_geometricArtinMap_eq`). For a
uniformizer `π` and a root `α` of `X ^ (q - 1) - π`, the quotient `τ α / α` is on the one hand the
level-`(q - 1)` component of the tame character of `τ`, a primitive `(q - 1)`-st root of unity, and
on the other hand the norm-residue symbol `(u⁻¹, π)`, which the tame formula identifies with the
Teichmüller representative `ω(u)` (`TauCeti.coe_normResidueSymbol_uniformizer`). So `ω(u)` is a
primitive `(q - 1)`-st root of unity, and its residue, which is the residue of `u`, generates
`𝔽_qˣ`.

## Main results

* `TauCeti.PrimeToPTateModule.topologicalClosure_zpowers_eq_top_iff`: over a domain with all
  prime-to-`p` roots of unity, a point of the prime-to-`p` Tate module topologically generates it
  if and only if each of its components is a primitive root of unity.
* `TauCeti.ClassFieldTheory.exists_zpowers_residue_eq_top_and_geometricArtinMap_eq`: an inertia
  element whose tame character topologically generates is the geometric Artin symbol of a unit
  whose residue generates the multiplicative group of the residue field.

## Provenance

This is the local counterpart of `New.IsPlaceOver.exists_isTameUnit` and of the predicate
`New.IsPlaceOver.IsTameUnit` in `grh/src/Lib/ClassField/Local/ArtinMap.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). The statement there concerns one chosen tame generator;
here it is proved for every tame generator. The proof goes through the tame formula for the
norm-residue symbol and the tame character of the local field.

## References

* J.-P. Serre, *Local Fields*, Chapter XIV, Section 3.
-/

public section

noncomputable section

open IsLocalRing
open scoped ValuativeRel

namespace TauCeti

namespace PrimeToPTateModule

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R]

/-- Over a domain with all prime-to-`p` roots of unity, a point of the prime-to-`p` Tate module
that topologically generates it has a primitive `m`-th root of unity as its level-`m` component. -/
theorem isPrimitiveRoot_proj_of_topologicalClosure_zpowers_eq_top
    (hR : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime p}, ∃ ζ : R, IsPrimitiveRoot ζ m)
    {ζ : PrimeToPTateModule p R} (hζ : (Subgroup.zpowers ζ).topologicalClosure = ⊤)
    (m : {m : ℕ // m ≠ 0 ∧ m.Coprime p}) :
    IsPrimitiveRoot (proj m ζ : Rˣ) m := by
  have : NeZero (m : ℕ) := ⟨m.property.1⟩
  have : HasEnoughRootsOfUnity R m := ⟨hR m, rootsOfUnity.isCyclic R m⟩
  -- the preimage of `⟨proj m ζ⟩` is a closed subgroup containing `ζ`, hence everything
  set S := (Subgroup.zpowers (proj m ζ)).comap (proj m)
  have hS : IsClosed (S : Set (PrimeToPTateModule p R)) :=
    isOpen_compl_iff.mp (isLocallyConstant_proj m
      ((Subgroup.zpowers (proj m ζ) : Set (rootsOfUnity (m : ℕ) R))ᶜ))
  have hle : (Subgroup.zpowers ζ).topologicalClosure ≤ S :=
    Subgroup.topologicalClosure_minimal _
      ((Subgroup.zpowers_le).mpr (Subgroup.mem_zpowers _)) hS
  have htop : Subgroup.zpowers (proj m ζ) = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    obtain ⟨x, rfl⟩ := proj_surjective hR m y
    exact hle (hζ ▸ Subgroup.mem_top x)
  rw [IsPrimitiveRoot.coe_submonoidClass_iff, IsPrimitiveRoot.iff_orderOf, ← Nat.card_zpowers,
    htop, Subgroup.card_top, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

/-- Over a domain with all prime-to-`p` roots of unity, a point of the prime-to-`p` Tate module
topologically generates it if and only if each of its level-`m` components is a primitive `m`-th
root of unity. -/
theorem topologicalClosure_zpowers_eq_top_iff
    (hR : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime p}, ∃ ζ : R, IsPrimitiveRoot ζ m)
    {ζ : PrimeToPTateModule p R} :
    (Subgroup.zpowers ζ).topologicalClosure = ⊤ ↔
      ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime p}, IsPrimitiveRoot (proj m ζ : Rˣ) m :=
  ⟨isPrimitiveRoot_proj_of_topologicalClosure_zpowers_eq_top hR, topologicalClosure_zpowers_eq_top⟩

end PrimeToPTateModule

namespace ClassFieldTheory

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- If `σ` represents the geometric Artin symbol of a unit `u` and `α ^ (q - 1)` is a uniformizer,
then `σ α / α` is the Teichmüller representative of `u`. -/
private theorem algebraMap_teichmuller_eq_div (hp : ¬ ringChar 𝓀[F] ∣ Nat.card 𝓀[F] - 1)
    {u : Fˣ} (hu : u ∈ unitFiltration F 0)
    {σ : Field.absoluteGaloisGroup F} (hσ : (σ : Field.absoluteGaloisGroupAbelianization F) =
      geometricArtinMap F u) {π : Fˣ} (hπ : IsUniformizer F π) {α : AlgebraicClosure F}
    (hα : α ^ (Nat.card 𝓀[F] - 1) = algebraMap F (AlgebraicClosure F) (π : F)) :
    algebraMap F (AlgebraicClosure F) (((unitFiltrationZeroEquivProd F ⟨u, hu⟩).1 : Fˣ) : F) =
      DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σ α / α := by
  have : NeZero (Nat.card 𝓀[F] - 1) := ⟨card_residueField_sub_one_ne_zero 𝒪[F]⟩
  have := hasEnoughRootsOfUnity_natCard_residueField_sub_one F
  have hσ' : (σ : Field.absoluteGaloisGroupAbelianization F) = artinMap F u⁻¹ := by
    rw [hσ, geometricArtinMap_apply, map_inv]
  rw [← algebraMap_normResidueSymbol u⁻¹ π σ hσ' hα, normResidueSymbol_swap π u⁻¹,
    normResidueSymbol_inv_right, inv_inv, coe_normResidueSymbol_uniformizer hp hπ hu,
    Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne _)), pow_one]

/-- **Tame units.** If the tame character of an element `τ` of the inertia subgroup of `G_F`
topologically generates `ℤ̂^{(p')}(1)`, then `τ` represents the geometric Artin symbol of a unit
`u` of `𝒪[F]` whose residue generates the multiplicative group of the residue field. -/
theorem exists_zpowers_residue_eq_top_and_geometricArtinMap_eq {τ : inertiaSubgroup F}
    (hgen : (Subgroup.zpowers (inertiaTameCharacter F τ)).topologicalClosure = ⊤) :
    ∃ u : 𝒪[F]ˣ, Subgroup.zpowers (Units.map (residue 𝒪[F] : 𝒪[F] →* 𝓀[F]) u) = ⊤ ∧
      geometricArtinMap F (Units.map (algebraMap 𝒪[F] F : 𝒪[F] →* F) u) =
        ((τ : Field.absoluteGaloisGroup F) : Field.absoluteGaloisGroupAbelianization F) := by
  have : NeZero (Nat.card 𝓀[F] - 1) := ⟨card_residueField_sub_one_ne_zero 𝒪[F]⟩
  -- `τ` represents the geometric symbol of a unit `x`
  have hτ' : restrictMaximalUnramifiedHom F (τ : Field.absoluteGaloisGroup F)⁻¹ =
      maximalUnramifiedFrobenius F (AlgebraicClosure F) ^ (0 : ℤ) := by
    rw [zpow_zero, ← MonoidHom.mem_ker, ker_restrictMaximalUnramifiedHom]
    exact inv_mem τ.property
  obtain ⟨x, hx, hxτ⟩ := exists_normalizedValuation_eq_and_geometricArtinMap_eq F hτ'
  have hx0 : x ∈ unitFiltration F 0 := by
    rw [← ker_normalizedValuation]
    exact hx
  -- `τ α / α` is both the Teichmüller representative of `x` and a primitive root of unity
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := F)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) (π : F))
    (Nat.pos_of_ne_zero (NeZero.ne (Nat.card 𝓀[F] - 1)))
  have hp : ¬ ringChar 𝓀[F] ∣ Nat.card 𝓀[F] - 1 := by
    simpa using isUnit_natCast_iff_not_dvd.mp (isUnit_natCast_natCard_pow_sub_one F one_ne_zero)
  set m : {m : ℕ // m ≠ 0 ∧ m.Coprime (ringChar 𝓀[F])} :=
    ⟨_, NeZero.ne _, ((CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd.mpr hp).symm⟩
  have hprim := PrimeToPTateModule.isPrimitiveRoot_proj_of_topologicalClosure_zpowers_eq_top
    (fun m ↦ by
      have := hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar F m.property.2
      exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _) hgen m
  rw [← IsPrimitiveRoot.coe_units_iff] at hprim
  rw [coe_proj_inertiaTameCharacter_apply τ.property hπ m hα] at hprim
  rw [← algebraMap_teichmuller_eq_div F hp hx0 hxτ.symm hπ hα] at hprim
  set t := (unitFiltrationZeroEquivProd F ⟨x, hx0⟩).1
  have ht : IsPrimitiveRoot t (Nat.card 𝓀[F] - 1) := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff, ← IsPrimitiveRoot.coe_units_iff]
    exact hprim.of_map_of_injective (algebraMap F (AlgebraicClosure F)).injective
  -- the unit `x` of `𝒪[F]`, whose residue is the residue of `t`
  refine ⟨unitFiltrationToIntegerUnits 0 ⟨x, hx0⟩, ?_, ?_⟩
  · have hres : Units.map (residue 𝒪[F] : 𝒪[F] →* 𝓀[F]) (unitFiltrationToIntegerUnits 0 ⟨x, hx0⟩) =
        rootsOfUnityAlgebraMulEquivUnitsResidueField 𝒪[F] F t := by
      rw [rootsOfUnityAlgebraMulEquivUnitsResidueField_unitFiltrationZeroEquivProd_apply_fst]
      exact Units.ext (coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk _).symm
    rw [hres]
    refine Subgroup.eq_top_of_card_eq _ ?_
    rw [Nat.card_zpowers, ← (ht.map_of_injective (MulEquiv.injective _)).eq_orderOf,
      Nat.card_units]
  · rw [← hxτ]
    congr 1
    exact Units.ext (coe_unitFiltrationToIntegerUnits 0 ⟨x, hx0⟩)

end ClassFieldTheory

end TauCeti
