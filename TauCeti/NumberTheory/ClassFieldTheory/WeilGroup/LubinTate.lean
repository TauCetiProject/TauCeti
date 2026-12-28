/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.LubinTate
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ArtinMap
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The Lubin–Tate reciprocity map of the Weil group

Let `K` be a nonarchimedean local field, of any characteristic, with Weil group `W_K`, and let `π`
be a uniformizer of `K`. Write `χ_π` for the Lubin–Tate character and `deg` for the degree of
`W_K`, normalized so that arithmetic Frobenius lifts have degree `1`. This file studies the
homomorphism

`lubinTateReciprocity hπ : W_K^ab → Kˣ`, `γ ↦ π ^ (-deg γ) · χ_π(γ)`,

out of the topological abelianization of `W_K`, and proves that it is an isomorphism of topological
groups, `lubinTateReciprocityEquiv hπ : W_K^ab ≃ₜ* Kˣ`. Its normalization is fixed by three
properties:

* on inertia it is the Lubin–Tate character;
* the normalized valuation of its value at `γ` is `-deg γ`;
* a Frobenius lift that fixes the Lubin–Tate extension `K_π` goes to `π⁻¹`.

These are the properties of the action of `W_K` on the geometric components of the Lubin–Tate tower
of the multiplicative group (Fargues and Scholze, Corollary II.2.4 and §IV.7). That action is not
constructed here: the map is defined by the formula above, for a chosen uniformizer `π`.

Every class in `W_K^ab` is the Artin symbol `Art(x)` of some `x ∈ Kˣ`, and the composite with the
Artin map is `π ^ n u ↦ π ^ (-n) χ_π(Art(u))` for a unit `u`, because `χ_π(Art(π)) = 1`. It is
bijective because `u ↦ χ_π(Art(u))` is a bijection of the units of `𝒪[K]`, which follows from the
norm groups of the Lubin–Tate division fields
(`TauCeti.ClassFieldTheory.normGroup_divisionField`). The inverse is continuous by the open mapping
theorem.

## Main definitions

* `TauCeti.ClassFieldTheory.lubinTateReciprocity`: the continuous homomorphism `W_K^ab → Kˣ`.
* `TauCeti.ClassFieldTheory.lubinTateReciprocityEquiv`: the isomorphism of topological groups
  `W_K^ab ≃ₜ* Kˣ`.

## Main results

* `TauCeti.ClassFieldTheory.lubinTateReciprocity_inertiaToWeil`,
  `TauCeti.ClassFieldTheory.normalizedValuation_lubinTateReciprocity` and
  `TauCeti.ClassFieldTheory.lubinTateReciprocity_mk_of_isArithFrobeniusLift`: the three properties
  above.
* `TauCeti.ClassFieldTheory.lubinTateReciprocity_weilArtinMap_uniformizer`: the Artin symbol of `π`
  goes to `π⁻¹`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Corollary II.2.4 and §IV.7.
* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §3.
-/

public section

noncomputable section

open Polynomial ValuativeRel

namespace TauCeti.ClassFieldTheory

open LubinTate

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {π : 𝒪[K]}

/-- **The Lubin–Tate reciprocity map** `W_K^ab → Kˣ`, `γ ↦ π ^ (-deg γ) · χ_π(γ)`, attached to a
uniformizer `π` of `K`, where `χ_π` is the Lubin–Tate character and `deg` is `1` on arithmetic
Frobenius lifts. -/
def lubinTateReciprocity (hπ : Irreducible π) : TopologicalAbelianization (WeilGroup K) →ₜ* Kˣ where
  toMonoidHom := (unitsProdHom hπ).comp <|
    ((weilDegreeAbelianization K).toMonoidHom⁻¹).prod
      ((lubinTateCharacter hπ).comp (weilToAbsoluteAbelianization K)).toMonoidHom
  continuous_toFun := (continuous_unitsProdHom hπ).comp <|
    (map_continuous (weilDegreeAbelianization K)).inv.prodMk
      (map_continuous ((lubinTateCharacter hπ).comp (weilToAbsoluteAbelianization K)))

section Apply

variable (hπ : Irreducible π) (w : TopologicalAbelianization (WeilGroup K))

/-- In the coordinates `Kˣ ≃ ℤ × 𝒪[K]ˣ` attached to `π`, the reciprocity map is the inverse of the
degree together with the Lubin–Tate character. -/
@[simp]
theorem unitsEquivProd_lubinTateReciprocity :
    unitsEquivProd hπ (lubinTateReciprocity hπ w) =
      ((weilDegreeAbelianization K w)⁻¹,
        lubinTateCharacter hπ (weilToAbsoluteAbelianization K w)) := by
  rw [← MulEquiv.eq_symm_apply, unitsEquivProd_symm_apply]
  -- `lubinTateReciprocity hπ w` is by definition `unitsProdHom hπ` of the pair.
  rfl

/-- The defining formula of the reciprocity map: `γ ↦ π ^ (-deg γ) · χ_π(γ)`. -/
theorem lubinTateReciprocity_apply {ϖ : Kˣ} (hϖ : (ϖ : K) = π) :
    lubinTateReciprocity hπ w =
      ϖ ^ (-(weilDegreeAbelianization K w).toAdd) *
        Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K)
          (lubinTateCharacter hπ (weilToAbsoluteAbelianization K w)) := by
  obtain rfl : ϖ = Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h) := Units.ext hϖ
  rw [← (unitsEquivProd hπ).symm_apply_apply (lubinTateReciprocity hπ w),
    unitsEquivProd_lubinTateReciprocity, unitsEquivProd_symm_apply, unitsProdHom_apply, toAdd_inv]

/-- The normalized valuation of the reciprocity map is the inverse of the degree. -/
@[simp]
theorem normalizedValuation_lubinTateReciprocity :
    normalizedValuation K (lubinTateReciprocity hπ w) = (weilDegreeAbelianization K w)⁻¹ := by
  rw [← fst_unitsEquivProd hπ, unitsEquivProd_lubinTateReciprocity]

end Apply

/-- **On inertia, the reciprocity map is the Lubin–Tate character.** -/
theorem lubinTateReciprocity_inertiaToWeil (hπ : Irreducible π) {f : 𝒪[K][X]}
    (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f) (σ : inertiaSubgroup K) :
    haveI : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
    lubinTateReciprocity hπ (inertiaToWeil K σ : TopologicalAbelianization (WeilGroup K)) =
      Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K)
        (hf.character K hπ (hf.splits_map_iterate_of_isSepClosed hπ (AlgebraicClosure K))
          (σ : Field.absoluteGaloisGroup K)) := by
  rw [lubinTateReciprocity_apply hπ _ (Units.val_mk0 fun h ↦ hπ.ne_zero (Subtype.ext h)),
    weilDegreeAbelianization_mk, weilDegree_inertiaToWeil, weilToAbsoluteAbelianization_mk,
    weilToAbsolute_inertiaToWeil, lubinTateCharacter_mk hπ hf]
  simp

/-- The composite of the reciprocity map attached to `π` with the Artin map is
`π ^ n u ↦ π ^ (-n) · χ_π(Art(u))`, for a unit `u` of `𝒪[K]`. -/
theorem lubinTateReciprocity_weilArtinMap_unitsProdHom (hπ : Irreducible π)
    (p : Multiplicative ℤ × 𝒪[K]ˣ) :
    lubinTateReciprocity hπ (weilArtinMap K (unitsProdHom hπ p)) =
      unitsProdHom hπ (p.1⁻¹, lubinTateCharacter hπ
        (artinMap K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) p.2))) := by
  apply (unitsEquivProd hπ).injective
  rw [unitsEquivProd_lubinTateReciprocity, weilDegreeAbelianization_weilArtinMap,
    weilToAbsoluteAbelianization_weilArtinMap, lubinTateCharacter_artinMap_unitsProdHom,
    ← fst_unitsEquivProd hπ, ← unitsEquivProd_symm_apply, ← unitsEquivProd_symm_apply,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

section Uniformizer

variable (hπ : Irreducible π) {ϖ : Kˣ} (hϖ : (ϖ : K) = π)
include hϖ

/-- The reciprocity map attached to `π` sends the Artin symbol of `π` to `π⁻¹`. -/
theorem lubinTateReciprocity_weilArtinMap_uniformizer :
    lubinTateReciprocity hπ (weilArtinMap K ϖ) = ϖ⁻¹ := by
  rw [lubinTateReciprocity_apply hπ _ hϖ, weilToAbsoluteAbelianization_weilArtinMap,
    lubinTateCharacter_artinMap_uniformizer hπ hϖ, map_one, mul_one,
    weilDegreeAbelianization_weilArtinMap, (isUniformizer_def ϖ).mp
      ((isUniformizer_iff_exists_irreducible K ϖ).mpr ⟨π, hπ, hϖ.symm⟩), toAdd_ofAdd, zpow_neg_one]

/-- **The Frobenius lift fixing the Lubin–Tate extension goes to `π⁻¹`.** If a Weil element `w` is
an arithmetic Frobenius lift and fixes the field `K_π` generated by the roots of all iterates of a
Lubin–Tate polynomial for `π`, then the reciprocity map attached to `π` sends `w` to `π⁻¹`. -/
theorem lubinTateReciprocity_mk_of_isArithFrobeniusLift {f : 𝒪[K][X]}
    (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f) {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w))
    (hwf : weilToAbsolute K w ∈ (torsionField K (AlgebraicClosure K) f).fixingSubgroup) :
    lubinTateReciprocity hπ (w : TopologicalAbelianization (WeilGroup K)) = ϖ⁻¹ := by
  rw [lubinTateReciprocity_apply hπ _ hϖ, weilDegreeAbelianization_mk,
    weilDegree_eq_ofAdd_one_iff.mpr hw, weilToAbsoluteAbelianization_mk,
    (lubinTateCharacter_mk_eq_one_iff hπ hf).mpr hwf, toAdd_ofAdd, map_one, mul_one, zpow_neg_one]

end Uniformizer

/-- The reciprocity map attached to a uniformizer is bijective. -/
theorem bijective_lubinTateReciprocity (hπ : Irreducible π) :
    Function.Bijective (lubinTateReciprocity hπ) := by
  refine ⟨(injective_iff_map_eq_one _).mpr fun w hw ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := surjective_weilArtinMap K w
    have h := unitsEquivProd_lubinTateReciprocity hπ (weilArtinMap K x)
    rw [hw, map_one, Prod.ext_iff, weilDegreeAbelianization_weilArtinMap,
      weilToAbsoluteAbelianization_weilArtinMap] at h
    rw [eq_one_of_lubinTateCharacter_artinMap_eq_one hπ (inv_eq_one.mp h.1.symm) h.2.symm, map_one]
  · obtain ⟨⟨n, v⟩, rfl⟩ := (unitsEquivProd hπ).symm.surjective y
    obtain ⟨u, rfl⟩ := surjective_lubinTateCharacter_artinMap_unitsMap hπ v
    exact ⟨_, (lubinTateReciprocity_weilArtinMap_unitsProdHom hπ (n⁻¹, u)).trans <| by
      rw [inv_inv, unitsEquivProd_symm_apply]⟩

/-- The reciprocity map attached to a uniformizer is open. -/
theorem isOpenMap_lubinTateReciprocity (hπ : Irreducible π) :
    IsOpenMap (lubinTateReciprocity hπ) :=
  -- The composite with the Artin map is open by the open mapping theorem, as `Kˣ` is σ-compact.
  .of_comp (continuous_weilArtinMap K) (surjective_weilArtinMap K) <|
    ((lubinTateReciprocity hπ).toMonoidHom.comp (weilArtinMap K)).isOpenMap_of_sigmaCompact
      ((bijective_lubinTateReciprocity hπ).surjective.comp (surjective_weilArtinMap K))
      ((lubinTateReciprocity hπ).continuous.comp (continuous_weilArtinMap K))

/-- **The Lubin–Tate reciprocity isomorphism.** For every nonarchimedean local field `K` and every
uniformizer `π`, the map `γ ↦ π ^ (-deg γ) · χ_π(γ)` is an isomorphism of topological groups from
the topological abelianization of the Weil group onto `Kˣ`. -/
def lubinTateReciprocityEquiv (hπ : Irreducible π) :
    TopologicalAbelianization (WeilGroup K) ≃ₜ* Kˣ :=
  .mk' ((Equiv.ofBijective _ (bijective_lubinTateReciprocity hπ)).toHomeomorphOfContinuousOpen
      (lubinTateReciprocity hπ).continuous (isOpenMap_lubinTateReciprocity hπ))
    (map_mul (lubinTateReciprocity hπ))

/-- The isomorphism `W_K^ab ≃ₜ* Kˣ` is the Lubin–Tate reciprocity map. -/
@[simp]
theorem lubinTateReciprocityEquiv_apply (hπ : Irreducible π)
    (w : TopologicalAbelianization (WeilGroup K)) :
    lubinTateReciprocityEquiv hπ w = lubinTateReciprocity hπ w :=
  (rfl)

end TauCeti.ClassFieldTheory
