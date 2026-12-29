/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.LubinTate
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Reciprocity
import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitReciprocity
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The Lubin–Tate reciprocity map of the Weil group

Let `K` be a nonarchimedean local field, of any characteristic, with Weil group `W_K`, and let `π`
be a uniformizer of `K`. Write `χ_π` for the Lubin–Tate character and `deg` for the degree of
`W_K`, normalized so that arithmetic Frobenius lifts have degree `1`. This file studies the
homomorphism

`lubinTateReciprocity hπ : W_K^ab → Kˣ`, `γ ↦ π ^ (-deg γ) · χ_π(γ)`,

out of the topological abelianization of `W_K`, and proves that it is an isomorphism of topological
groups, `lubinTateReciprocityEquiv K : W_K^ab ≃ₜ* Kˣ`. Its normalization is fixed by three
properties:

* on inertia it is the Lubin–Tate character;
* the normalized valuation of its value at `γ` is `-deg γ`;
* a Frobenius lift that fixes the Lubin–Tate extension `K_π` goes to `π⁻¹`.

These are the properties of the action of `W_K` on the geometric components of the Lubin–Tate tower
of the multiplicative group (Fargues and Scholze, Corollary II.2.4 and §IV.7). That action is not
constructed here: the map is defined by the formula above.

By the explicit Lubin–Tate reciprocity law `χ_π(Art(π ^ n u)) = u⁻¹`
(`TauCeti.ClassFieldTheory.lubinTateCharacter_artinMap_unitsProdHom`), the reciprocity map sends the
Artin symbol of `x ∈ Kˣ` to `x⁻¹`. So it is the inverse of the reciprocity isomorphism
`Kˣ ≃ₜ* W_K^ab` of local class field theory, followed by inversion. In particular it is an
isomorphism, and it does not depend on the uniformizer `π`.

## Main definitions

* `TauCeti.ClassFieldTheory.lubinTateReciprocity`: the continuous homomorphism `W_K^ab → Kˣ`.
* `TauCeti.ClassFieldTheory.lubinTateReciprocityEquiv`: the isomorphism of topological groups
  `W_K^ab ≃ₜ* Kˣ`.

## Main results

* `TauCeti.ClassFieldTheory.lubinTateReciprocity_inertiaToWeil`,
  `TauCeti.ClassFieldTheory.normalizedValuation_lubinTateReciprocity` and
  `TauCeti.ClassFieldTheory.lubinTateReciprocity_mk_of_isArithFrobeniusLift`: the three properties
  above.
* `TauCeti.ClassFieldTheory.lubinTateReciprocity_weilArtinMap`: the Artin symbol of `x` goes to
  `x⁻¹`.
* `TauCeti.ClassFieldTheory.lubinTateReciprocity_eq_inv_localWeilArtinEquiv_symm`: comparison with
  the reciprocity isomorphism of local class field theory.
* `TauCeti.ClassFieldTheory.lubinTateReciprocity_eq_lubinTateReciprocity`: independence of the
  uniformizer.
* `TauCeti.ClassFieldTheory.coe_lubinTateReciprocityEquiv`: for every uniformizer `π`, the
  isomorphism is the map `lubinTateReciprocity hπ`.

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

/-- **The reciprocity map sends the Artin symbol of `x` to `x⁻¹`.** This is the explicit Lubin–Tate
reciprocity law. -/
@[simp]
theorem lubinTateReciprocity_weilArtinMap (hπ : Irreducible π) (x : Kˣ) :
    lubinTateReciprocity hπ (weilArtinMap K x) = x⁻¹ := by
  apply (unitsEquivProd hπ).injective
  rw [unitsEquivProd_lubinTateReciprocity, weilDegreeAbelianization_weilArtinMap,
    weilToAbsoluteAbelianization_weilArtinMap, map_inv]
  refine Prod.ext (by rw [Prod.fst_inv, fst_unitsEquivProd]) ?_
  conv_lhs => rw [← (unitsEquivProd hπ).symm_apply_apply x]
  rw [unitsEquivProd_symm_apply, lubinTateCharacter_artinMap_unitsProdHom, Prod.snd_inv]

/-- **Comparison with local class field theory.** The reciprocity map is the inverse of the
isomorphism `Kˣ ≃ₜ* W_K^ab` of local class field theory, followed by inversion in `Kˣ`. -/
theorem lubinTateReciprocity_eq_inv_localWeilArtinEquiv_symm (hπ : Irreducible π)
    (w : TopologicalAbelianization (WeilGroup K)) :
    lubinTateReciprocity hπ w = ((localWeilArtinEquiv K).symm w)⁻¹ := by
  obtain ⟨x, rfl⟩ := (localWeilArtinEquiv K).surjective w
  rw [localWeilArtinEquiv_apply, lubinTateReciprocity_weilArtinMap, ← localWeilArtinEquiv_apply,
    ContinuousMulEquiv.symm_apply_apply]

/-- **The reciprocity map does not depend on the uniformizer.** -/
theorem lubinTateReciprocity_eq_lubinTateReciprocity {ϖ : 𝒪[K]} (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) : lubinTateReciprocity hπ = lubinTateReciprocity hϖ := by
  ext w : 1
  simp only [lubinTateReciprocity_eq_inv_localWeilArtinEquiv_symm]

/-- **The Frobenius lift fixing the Lubin–Tate extension goes to `π⁻¹`.** If a Weil element `w` is
an arithmetic Frobenius lift and fixes the field `K_π` generated by the roots of all iterates of a
Lubin–Tate polynomial for `π`, then the reciprocity map attached to `π` sends `w` to `π⁻¹`. -/
theorem lubinTateReciprocity_mk_of_isArithFrobeniusLift (hπ : Irreducible π) {ϖ : Kˣ}
    (hϖ : (ϖ : K) = π) {f : 𝒪[K][X]}
    (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f) {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w))
    (hwf : weilToAbsolute K w ∈ (torsionField K (AlgebraicClosure K) f).fixingSubgroup) :
    lubinTateReciprocity hπ (w : TopologicalAbelianization (WeilGroup K)) = ϖ⁻¹ := by
  rw [lubinTateReciprocity_apply hπ _ hϖ, weilDegreeAbelianization_mk,
    weilDegree_eq_ofAdd_one_iff.mpr hw, weilToAbsoluteAbelianization_mk,
    (lubinTateCharacter_mk_eq_one_iff hπ hf).mpr hwf, toAdd_ofAdd, map_one, mul_one, zpow_neg_one]

variable (K) in
/-- **The Lubin–Tate reciprocity isomorphism.** For every nonarchimedean local field `K` this is the
isomorphism of topological groups from the topological abelianization of the Weil group onto `Kˣ`
given by `localWeilArtinEquiv K` inverted and followed by inversion. For every uniformizer `π` it is
the map `γ ↦ π ^ (-deg γ) · χ_π(γ)`
(`TauCeti.ClassFieldTheory.coe_lubinTateReciprocityEquiv`). -/
def lubinTateReciprocityEquiv : TopologicalAbelianization (WeilGroup K) ≃ₜ* Kˣ :=
  (localWeilArtinEquiv K).symm.trans (ContinuousMulEquiv.inv Kˣ)

/-- The Lubin–Tate reciprocity isomorphism is the inverse of `localWeilArtinEquiv K` followed by
inversion. -/
@[simp]
theorem lubinTateReciprocityEquiv_apply (w : TopologicalAbelianization (WeilGroup K)) :
    lubinTateReciprocityEquiv K w = ((localWeilArtinEquiv K).symm w)⁻¹ := by
  rw [lubinTateReciprocityEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.inv_apply]

/-- For every uniformizer `π`, the isomorphism `W_K^ab ≃ₜ* Kˣ` is the Lubin–Tate reciprocity map
`γ ↦ π ^ (-deg γ) · χ_π(γ)`. -/
theorem coe_lubinTateReciprocityEquiv (hπ : Irreducible π) :
    ⇑(lubinTateReciprocityEquiv K) = lubinTateReciprocity hπ :=
  funext fun w ↦ by
    rw [lubinTateReciprocityEquiv_apply, lubinTateReciprocity_eq_inv_localWeilArtinEquiv_symm]

/-- The inverse of the Lubin–Tate reciprocity isomorphism sends `x` to the Artin symbol of `x⁻¹`. -/
@[simp]
theorem lubinTateReciprocityEquiv_symm_apply (x : Kˣ) :
    (lubinTateReciprocityEquiv K).symm x = weilArtinMap K x⁻¹ := by
  rw [lubinTateReciprocityEquiv, ContinuousMulEquiv.symm_trans_apply, ContinuousMulEquiv.symm_inv,
    ContinuousMulEquiv.inv_apply, ContinuousMulEquiv.symm_symm, localWeilArtinEquiv_apply]

end TauCeti.ClassFieldTheory
