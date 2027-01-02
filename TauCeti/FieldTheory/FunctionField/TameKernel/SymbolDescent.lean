/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Residue.Norm
public import TauCeti.FieldTheory.FunctionField.TameKernel.Extension
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified.SeparableAlgebraic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Norm
import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Reciprocity
import TauCeti.FieldTheory.Normal.FixedField

/-!
# Galois descent for families of tame symbols

Let `F' / F` be a Galois extension of fields, finite or not, with Galois group `G`, and let
`v ∈ K₂ᴹ(F')`. The tame symbols of `v` form a family of units of the residue fields at the places of
`F'`. This file shows when the family comes from `F`, that is, when there are units `t P` of the
residue fields at the places `P` of `F` such that the tame symbol of `v` at every place `P'` is the
image of `t P` for the place `P` below `P'`.

If the tame symbols of `v` are separable over the residue fields below, for instance if the residue
extensions are separable, this holds exactly when `σ v - v` lies in the tame kernel
for every `σ ∈ G`. The tame symbols of `v` are then permuted by `G`; the one at `P'` is fixed by the
decomposition group, which maps onto the automorphism group of the residue extension at `P'`, so it
lies in the residue field of `P`, and transitivity of `G` on the places over `P` makes the choice of
`P'` irrelevant.

For an extension of the constants `F' = F · k'` the family `t` satisfies the two conditions that a
family of tame symbols of a class of `K₂ᴹ(F)` satisfies: it is trivial at all but finitely many
places, and `∏_P N_{k(P)/k} (t P) = 1`. The second condition is Weil reciprocity for `v` over `k'`:
if `k` is the exact constant field of `F`, the norm of `t P` is the product of its norms at the
places over `P`. The general case reduces to this one, because the places and their residue fields
do not change when `k` is replaced by the exact constant field.

This is a step in the proof of Hilbert's Theorem 90 for `K₂` of a quadratic extension `k' / k`. If a
constant class `u ∈ K₂ᴹ(k')` becomes `σ v - v` over the function field `F'` of a conic, the family
`t` attached to `v` satisfies the two conditions, and for a conic these imply that it is the family
of tame symbols of a class `w` of `K₂ᴹ(F)`. Then `v - w` is unramified.

## Main results

* `TauCeti.degreeMap_sub_mem_tameKernel_of_forall_tameHom_eq`: if the tame symbols of `v` come from
  `F`, then `σ v - v` is tame for every `σ`, for any algebraic extension `F' / F`.
* `TauCeti.exists_forall_tameHom_eq_iff`: the tame symbols of `v` come from `F` exactly when
  `σ v - v` is tame for every `σ`.
* `TauCeti.finite_setOf_ne_one_of_forall_tameHom_eq`: a family with the tame symbols of a class over
  an algebraic extension is trivial at all but finitely many places.
* `TauCeti.finprod_normUnits_eq_one_of_forall_tameHom_eq`: Weil reciprocity for a family with the
  tame symbols of a class over a separable extension of the constants.
* `TauCeti.exists_forall_tameHom_eq_and_finprod_normUnits_eq_one`: the descended family for a
  separable extension of the constants that is normal over `F`.

## References

* R. Elman, N. Karpenko and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), Section 47.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorems 3.7.1 and 3.8.2.
-/

public section

open Module

namespace TauCeti

/-! ### Functions with the tame symbol as residue -/

section Residue

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The function `z` is regular at `P` and its residue is the tame symbol of `v` at `P`. In this
form tame symbols at different places can be compared. -/
private def HasTameResidue (v : MilnorK.degree K 2) (P : Place k K) (z : K) : Prop :=
  ∃ hz : z ∈ P.integers,
    IsLocalRing.residue P.integers ⟨z, hz⟩ = ((P.tameHom v).toMul : P.ResidueField)

private theorem HasTameResidue.map {v : MilnorK.degree K 2} {P : Place k K} {z : K}
    (h : HasTameResidue v P z) (e : K ≃ₐ[k] K) :
    HasTameResidue (MilnorK.degreeMap (e : K →+* K) 2 v) (P.map e) (e z) := by
  obtain ⟨hz, h⟩ := h
  refine ⟨(Place.mem_integers_map_iff e P).2 (by simpa using hz), ?_⟩
  rw [P.tameHom_map_degreeMap e v, MonoidHom.toAdditive_apply_apply, toMul_ofMul, Units.coe_map,
    MonoidHom.coe_ofClass, ← h, Place.residueFieldEquivMap_residue]
  exact congrArg _ (Subtype.ext (Place.coe_integersEquivMap e P ⟨z, hz⟩).symm)

private theorem HasTameResidue.of_sub_mem {v w : MilnorK.degree K 2} {P : Place k K} {z : K}
    (h : HasTameResidue v P z) (hvw : v - w ∈ tameKernel k K) : HasTameResidue w P z := by
  have := mem_tameKernel_iff.1 hvw P
  rw [map_sub, sub_eq_zero] at this
  rwa [HasTameResidue, ← this]

private theorem HasTameResidue.tameHom_eq {v w : MilnorK.degree K 2} {P : Place k K} {z : K}
    (hv : HasTameResidue v P z) (hw : HasTameResidue w P z) : P.tameHom v = P.tameHom w :=
  Additive.toMul.injective (Units.ext (hv.choose_spec.symm.trans hw.choose_spec))

end Residue

variable {k k' F F' : Type*} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F']

/-- A family of units on the places of `F` has the tame symbol of `v` at `P'` as its image exactly
when a function of `F` with residue `t P` has it as residue. -/
private theorem tameHom_eq_iff_hasTameResidue [Algebra.IsIntegral F F'] {v : MilnorK.degree F' 2}
    {t : ∀ P : Place k F, P.ResidueFieldˣ} {P : Place k F} {f : P.integers}
    (hf : IsLocalRing.residue P.integers f = t P) {P' : Place k' F'} (hP : P'.restrict k F = P) :
    P'.tameHom v = .ofMul (Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
      (P'.restrict k F).ResidueField →* P'.ResidueField) (t (P'.restrict k F))) ↔
      HasTameResidue v P' (algebraMap F F' f) := by
  subst hP
  have hmem : algebraMap F F' f ∈ P'.integers :=
    (Place.mem_integers_restrict_iff k F P' _).1 f.property
  have hres : IsLocalRing.residue P'.integers ⟨_, hmem⟩ =
      algebraMap (P'.restrict k F).ResidueField P'.ResidueField (t (P'.restrict k F)) := by
    rw [← hf, Place.algebraMap_residueField_residue k F P' f hmem]
  rw [HasTameResidue, exists_prop_of_true hmem, hres, ← Additive.toMul.injective.eq_iff,
    toMul_ofMul, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass, eq_comm]

/-- Residues and tame symbols do not change when the constants are enlarged. -/
private theorem hasTameResidue_restrict_iff {v : MilnorK.degree F' 2} {P' : Place k' F'} {z : F'} :
    HasTameResidue v (P'.restrict k F') z ↔ HasTameResidue v P' z := by
  have htame := Place.tameHom_degreeMap_algebraMap (k := k) (F := F') P' v
  rw [Algebra.algebraMap_self, MilnorK.degreeMap_id, LinearMap.id_apply, Place.ramificationIdx_self,
    one_nsmul] at htame
  have hmem := Place.mem_integers_restrict_iff k F' P' z
  rw [Algebra.algebraMap_self, RingHom.id_apply] at hmem
  have hres (hz : z ∈ (P'.restrict k F').integers) (hz' : z ∈ P'.integers) :
      algebraMap (P'.restrict k F').ResidueField P'.ResidueField
        (IsLocalRing.residue _ ⟨z, hz⟩) = IsLocalRing.residue _ ⟨z, hz'⟩ :=
    Place.algebraMap_residueField_residue k F' P' ⟨z, hz⟩ hz'
  have hiff (hz : z ∈ (P'.restrict k F').integers) (hz' : z ∈ P'.integers) :
      IsLocalRing.residue _ ⟨z, hz⟩ =
          (((P'.restrict k F').tameHom v).toMul : (P'.restrict k F').ResidueField) ↔
        IsLocalRing.residue _ ⟨z, hz'⟩ = ((P'.tameHom v).toMul : P'.ResidueField) := by
    rw [htame, ← hres hz hz', MonoidHom.toAdditive_apply_apply, toMul_ofMul, Units.coe_map,
      MonoidHom.coe_ofClass,
      (algebraMap (P'.restrict k F').ResidueField P'.ResidueField).injective.eq_iff]
  exact ⟨fun ⟨hz, h⟩ ↦ ⟨hmem.1 hz, (hiff hz _).1 h⟩, fun ⟨hz, h⟩ ↦ ⟨hmem.2 hz, (hiff _ hz).2 h⟩⟩

omit [Algebra k k'] [Algebra k' F'] [IsScalarTower k k' F'] in
/-- `TauCeti.HasTameResidue.map` for the action of the automorphisms of `F' / F`. -/
private theorem HasTameResidue.smul_degreeMap {v : MilnorK.degree F' 2} {Q : Place k F'} {z : F'}
    (h : HasTameResidue v Q z) (σ : F' ≃ₐ[F] F') :
    HasTameResidue (MilnorK.degreeMap (σ : F' →+* F') 2 v) (σ • Q) (σ z) := by
  have hσ : ((σ.restrictScalars k : F' ≃ₐ[k] F') : F' →+* F') = σ := by ext; simp
  rw [Place.smul_eq_map, ← hσ, ← AlgEquiv.restrictScalars_apply k σ z]
  exact h.map (σ.restrictScalars k)

/-- **A class with tame symbols from `F` is fixed modulo the tame kernel**: let `F' / k'` be an
extension of `F / k` with `F' / F` and `k' / k` algebraic. If the tame symbols of a class `v` of
`K₂ᴹ(F')` are the images of a family of units `t P` of the residue fields at the places `P` of
`F / k`, then `σ v - v` lies in the tame kernel for every automorphism `σ` of `F' / F`. -/
theorem degreeMap_sub_mem_tameKernel_of_forall_tameHom_eq [Algebra.IsIntegral F F']
    [Algebra.IsIntegral k k'] {v : MilnorK.degree F' 2} {t : ∀ P : Place k F, P.ResidueFieldˣ}
    (ht : ∀ P' : Place k' F', P'.tameHom v =
      .ofMul (Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
        (P'.restrict k F).ResidueField →* P'.ResidueField) (t (P'.restrict k F))))
    (σ : F' ≃ₐ[F] F') :
    MilnorK.degreeMap (σ : F' →+* F') 2 v - v ∈ tameKernel k' F' := by
  rw [← tameKernel_eq_of_isIntegral k k' F']
  -- One function of `F` has the tame symbols of `v` as residues at all places over `P`.
  have key (Q : Place k F') : ∃ f : F, ∀ Q' : Place k F', Q'.restrict k F = Q.restrict k F →
      HasTameResidue v Q' (algebraMap F F' f) := by
    obtain ⟨f, hf⟩ := IsLocalRing.residue_surjective
      (t (Q.restrict k F) : (Q.restrict k F).ResidueField)
    refine ⟨f, fun Q' hQ' ↦ ?_⟩
    obtain ⟨P', rfl⟩ : ∃ P' : Place k' F', P'.restrict k F' = Q' :=
      ⟨_, Place.restrict_constantsEquiv Q'⟩
    rw [hasTameResidue_restrict_iff]
    exact (tameHom_eq_iff_hasTameResidue hf ((Place.restrict_restrict P').symm.trans hQ')).1 (ht P')
  refine mem_tameKernel_iff.2 fun Q ↦ ?_
  obtain ⟨f, hf⟩ := key Q
  have h := (hf (σ⁻¹ • Q) (Place.restrict_smul _ _)).smul_degreeMap σ
  rw [smul_inv_smul, AlgEquiv.commutes] at h
  rw [map_sub, sub_eq_zero]
  exact h.tameHom_eq (hf Q rfl)

/-! ### Descent along a Galois extension -/

section Galois

variable [IsGalois F F'] {v : MilnorK.degree F' 2}

omit [IsGalois F F'] in
/-- If `σ v - v` is tame, `σ` moves functions with the tame symbols of `v` as residues to such
functions. -/
private theorem HasTameResidue.smul {Q : Place k F'} {z : F'} (h : HasTameResidue v Q z)
    {σ : F' ≃ₐ[F] F'}
    (hσ : MilnorK.degreeMap (σ : F' →+* F') 2 v - v ∈ tameKernel k F') :
    HasTameResidue v (σ • Q) (σ z) :=
  (h.smul_degreeMap σ).of_sub_mem hσ

/-- **The tame symbol lies in the residue field below**: if `σ v - v` is tame for every `σ`, the
tame symbol of `v` at a place `Q`, if separable over the residue field below, is the residue of a
function of `F`. -/
private theorem exists_hasTameResidue_algebraMap
    (hv : ∀ σ : F' ≃ₐ[F] F', MilnorK.degreeMap (σ : F' →+* F') 2 v - v ∈ tameKernel k F')
    {Q : Place k F'}
    (hsep : IsSeparable (Q.restrict k F).ResidueField ((Q.tameHom v).toMul : Q.ResidueField)) :
    ∃ f : (Q.restrict k F).integers, HasTameResidue v Q (algebraMap F F' f) := by
  obtain ⟨⟨z, hz⟩, hres⟩ := IsLocalRing.residue_surjective ((Q.tameHom v).toMul : Q.ResidueField)
  have hzQ : HasTameResidue v Q z := ⟨hz, hres⟩
  have := Place.normal_residueField F Q
  -- The tame symbol is fixed by the decomposition group, hence by the automorphisms of the residue
  -- extension.
  have hfix (τ : Q.ResidueField ≃ₐ[(Q.restrict k F).ResidueField] Q.ResidueField) :
      τ (IsLocalRing.residue _ ⟨z, hz⟩) = IsLocalRing.residue _ ⟨z, hz⟩ := by
    obtain ⟨g, rfl⟩ := Place.residueAut_surjective F Q τ
    have hg : (g : F' ≃ₐ[F] F') • Q = Q := by
      rw [← MulAction.mem_stabilizer_iff, Place.stabilizer_eq_decompositionSubgroup]
      exact g.property
    obtain ⟨_, h⟩ := hg ▸ hzQ.smul (hv g)
    rw [Place.residueAut_residue, hres, ← h]
    exact congrArg _ (Subtype.ext (ValuationSubring.coe_decompositionSubgroup_smul _ g ⟨z, hz⟩))
  obtain ⟨b, hb⟩ := mem_range_algebraMap_of_isSeparable_of_fixed (hres ▸ hsep) hfix
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective b
  have hf := (Place.mem_integers_restrict_iff k F Q _).1 f.property
  exact ⟨f, hf, by rw [← Place.algebraMap_residueField_residue k F Q f hf, hb, hres]⟩

/-- **Galois descent for families of tame symbols.** Let `F' / k'` be an extension of `F / k` with
`F' / F` Galois, finite or not, and `k' / k` algebraic. Let `v` be a class of `K₂ᴹ(F')` whose tame
symbol at every place `Q` of `F' / k` is separable over the residue field of the place of `F / k`
below `Q`; this holds if the residue extensions are separable. Then there is a family of units `t P`
of the residue fields at the places `P` of `F / k` whose image at every place `P'` of `F' / k'` is
the tame symbol of `v`, if and only if `σ v - v` lies in the tame kernel for every automorphism `σ`
of `F' / F`.

Separability cannot be dropped. In characteristic 2, let `c ∈ k` be a nonsquare, `F = k(x)`,
`F' = F(y)` with `y² + x (x + 1) y = c`, and `v = {x / (x + 1), y}`. The tame symbols of `v` at the
places over `x = 0` and `x = 1` are `√c` and its inverse, up to order, and the others are trivial,
so `σ v - v` is tame; but `√c` does not lie in the residue field `k` below. -/
theorem exists_forall_tameHom_eq_iff [Algebra.IsIntegral k k']
    (hsep : ∀ Q : Place k F',
      IsSeparable (Q.restrict k F).ResidueField ((Q.tameHom v).toMul : Q.ResidueField)) :
    (∃ t : ∀ P : Place k F, P.ResidueFieldˣ, ∀ P' : Place k' F', P'.tameHom v =
        .ofMul (Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
          (P'.restrict k F).ResidueField →* P'.ResidueField) (t (P'.restrict k F)))) ↔
      ∀ σ : F' ≃ₐ[F] F', MilnorK.degreeMap (σ : F' →+* F') 2 v - v ∈ tameKernel k' F' := by
  refine ⟨fun ⟨_, ht⟩ ↦ degreeMap_sub_mem_tameKernel_of_forall_tameHom_eq ht, fun hv ↦ ?_⟩
  rw [← tameKernel_eq_of_isIntegral k k' F'] at hv
  have key (P : Place k F) : ∃ (a : P.ResidueFieldˣ) (f : P.integers),
      IsLocalRing.residue P.integers f = a ∧
        ∀ Q : Place k F', Q.restrict k F = P → HasTameResidue v Q (algebraMap F F' f) := by
    -- There is no condition on `t P` if no place lies over `P`.
    by_cases hP : ¬∃ Q : Place k F', Q.restrict k F = P
    · exact ⟨1, 1, by simp, fun Q hQ ↦ (hP ⟨Q, hQ⟩).elim⟩
    obtain ⟨Q, rfl⟩ := not_not.1 hP
    obtain ⟨f, hf⟩ := exists_hasTameResidue_algebraMap hv (hsep Q)
    have hne : IsLocalRing.residue _ f ≠ 0 := by
      intro h0
      obtain ⟨hz, h⟩ := hf
      refine (Q.tameHom v).toMul.ne_zero ?_
      rw [← h, ← Place.algebraMap_residueField_residue k F _ f hz, h0, map_zero]
    refine ⟨Units.mk0 _ hne, f, rfl, fun Q' hQ' ↦ ?_⟩
    -- The Galois group permutes the places over `P` transitively and fixes `f`.
    obtain ⟨σ, rfl⟩ := Place.exists_smul_eq_of_restrict_eq hQ'.symm
    simpa using hf.smul (hv σ)
  choose t f hft hf using key
  exact ⟨t, fun P' ↦ (tameHom_eq_iff_hasTameResidue (hft _) rfl).2 <|
    hasTameResidue_restrict_iff.1 (hf _ _ (Place.restrict_restrict P'))⟩

end Galois

/-! ### The conditions of finite support and reciprocity -/

section Reciprocity

variable [Algebra.IsIntegral F F'] {v : MilnorK.degree F' 2} {t : ∀ P : Place k F, P.ResidueFieldˣ}

/-- **A descended family is trivial at all but finitely many places**: if the image of the family
`t` of units of the residue fields at the places of `F / k` is the family of tame symbols of a class
over a function field `F' / k'` algebraic over `F`, then `t P = 1` for all but finitely many `P`. -/
theorem finite_setOf_ne_one_of_forall_tameHom_eq [Algebra.IsIntegral k k']
    (hF' : IsFunctionField k' F')
    (ht : ∀ P' : Place k' F', P'.tameHom v =
      .ofMul (Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
        (P'.restrict k F).ResidueField →* P'.ResidueField) (t (P'.restrict k F)))) :
    {P | t P ≠ 1}.Finite := by
  refine ((Place.finite_setOf_tameHom_ne_zero hF' v).image (·.restrict k F)).subset fun P hP ↦ ?_
  obtain ⟨P', rfl⟩ := Place.restrict_surjective (k := k) (F := F) hF' P
  refine ⟨P', fun h ↦ hP ?_, rfl⟩
  rw [ht P', ofMul_eq_zero] at h
  have hinj : Function.Injective (Units.map (algebraMap (P'.restrict k F).ResidueField
      P'.ResidueField : (P'.restrict k F).ResidueField →* P'.ResidueField)) :=
    Units.map_injective (algebraMap (P'.restrict k F).ResidueField P'.ResidueField).injective
  exact (map_eq_one_iff _ hinj).1 h

/-- Weil reciprocity for a descended family when `k` is the exact constant field of `F / k`. -/
private theorem finprod_normUnits_eq_one_of_isIntegrallyClosedIn [Algebra.IsSeparable k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (h : constantCompositum F k' F' = ⊤)
    (ht : ∀ P' : Place k' F', P'.tameHom v =
      .ofMul (Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
        (P'.restrict k F).ResidueField →* P'.ResidueField) (t (P'.restrict k F)))) :
    ∏ᶠ P, Algebra.normUnits k (t P) = 1 := by
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  have hinj : Function.Injective (Units.map (algebraMap k k' : k →* k')) :=
    Units.map_injective (algebraMap k k').injective
  have hfin : (Function.mulSupport fun P' : Place k' F' ↦
      Algebra.normUnits k' (P'.tameHom v).toMul).Finite :=
    (Place.finite_setOf_tameHom_ne_zero hF' v).subset fun P' hP' h0 ↦ hP' (by simp [h0])
  apply hinj
  rw [map_one, MonoidHom.map_finprod_of_injective _ hinj]
  -- Over `k'`, group the places of `F'` by the places of `F` below them.
  calc
    _ = ∏ᶠ P : Place k F, ∏ᶠ P' : {P' : Place k' F' // P'.restrict k F = P},
        Algebra.normUnits k' (P'.val.tameHom v).toMul := finprod_congr fun P ↦ by
      rw [← Place.finprod_normUnits_map_fibreResidueMap (F' := F') hF
        (linearDisjoint_fieldRange_of_isIntegrallyClosedIn hex) h P (t P)]
      refine finprod_congr fun P' ↦ ?_
      obtain ⟨P', rfl⟩ := P'
      rw [ht, toMul_ofMul, Place.fibreResidueMap_mk_rfl]
    _ = ∏ᶠ P' : Place k' F', Algebra.normUnits k' (P'.tameHom v).toMul :=
      finprod_fiberwise _ _ hfin
    _ = 1 := by
      obtain ⟨α, rfl⟩ := SymbolCandidate.toK2_surjective v
      simpa using SymbolCandidate.finprod_normUnits_tame_eq_one hF' α

/-- If the tame symbols of `v` come from a family `t` on the places of `F / k`, they also come from
the family induced by `t` on the places of `F / k₀`, for larger constants `k₀` and `L` of `F` and
`F'`. -/
private theorem forall_tameHom_eq_of_constants {k₀ L : Type*} [Field k₀] [Field L] [Algebra k k₀]
    [Algebra k₀ F] [IsScalarTower k k₀ F] [Algebra k' L] [Algebra L F'] [IsScalarTower k' L F']
    [Algebra k₀ L] [Algebra k₀ F'] [IsScalarTower k₀ L F'] [IsScalarTower k₀ F F']
    [Algebra k L] [IsScalarTower k L F']
    (ht : ∀ P' : Place k' F', P'.tameHom v =
      .ofMul (Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
        (P'.restrict k F).ResidueField →* P'.ResidueField) (t (P'.restrict k F))))
    (Q' : Place L F') :
    Q'.tameHom v = .ofMul (Units.map (algebraMap (Q'.restrict k₀ F).ResidueField Q'.ResidueField :
      (Q'.restrict k₀ F).ResidueField →* Q'.ResidueField)
        (Units.map (algebraMap ((Q'.restrict k₀ F).restrict k F).ResidueField
          (Q'.restrict k₀ F).ResidueField : ((Q'.restrict k₀ F).restrict k F).ResidueField →*
            (Q'.restrict k₀ F).ResidueField) (t ((Q'.restrict k₀ F).restrict k F)))) := by
  obtain ⟨f, hf⟩ := IsLocalRing.residue_surjective
    (t ((Q'.restrict k₀ F).restrict k F) : ((Q'.restrict k₀ F).restrict k F).ResidueField)
  have hP : (Q'.restrict k' F').restrict k F = (Q'.restrict k₀ F).restrict k F := by
    rw [Place.restrict_restrict, Place.restrict_restrict]
  have hf₀ : (f : F) ∈ (Q'.restrict k₀ F).integers :=
    (Place.mem_integers_restrict_iff k F (Q'.restrict k₀ F) _).1 f.property
  refine (tameHom_eq_iff_hasTameResidue (k := k₀) (F := F)
    (t := fun Q ↦ Units.map (algebraMap (Q.restrict k F).ResidueField Q.ResidueField :
      (Q.restrict k F).ResidueField →* Q.ResidueField) (t (Q.restrict k F)))
    (f := ⟨f, hf₀⟩) ?_ rfl).2 <|
      hasTameResidue_restrict_iff.1 ((tameHom_eq_iff_hasTameResidue hf hP).1 (ht _))
  rw [Units.coe_map, MonoidHom.coe_ofClass, ← hf, Place.algebraMap_residueField_residue k F _ f hf₀]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

/-- **Weil reciprocity for a descended family**: let `F / k` be a function field and let
`F' = F · k'` for a separable algebraic extension `k' / k`, finite or not. If the image of the
family `t` of units of the residue fields at the places of `F / k` is the family of tame symbols of
a class of `K₂ᴹ(F')`, then `∏_P N_{k(P)/k} (t P) = 1`. -/
theorem finprod_normUnits_eq_one_of_forall_tameHom_eq [Algebra.IsSeparable k k']
    (hF : IsFunctionField k F) (h : constantCompositum F k' F' = ⊤)
    (ht : ∀ P' : Place k' F', P'.tameHom v =
      .ofMul (Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
        (P'.restrict k F).ResidueField →* P'.ResidueField) (t (P'.restrict k F)))) :
    ∏ᶠ P, Algebra.normUnits k (t P) = 1 := by
  -- Replace `k` by the exact constant field `k₀` of `F` and `k'` by `L = k₀ · k'`.
  let k₀ := algebraicClosure k F
  let L := constantCompositum k₀ k' F'
  have : FiniteDimensional k k₀ := hF.finiteDimensional_algebraicClosure
  have hF₀ : IsFunctionField k₀ F := hF.algebraicClosure
  let : Algebra k' L := constantCompositumAlgebra k₀ k' F'
  have : IsScalarTower k' L F' := isScalarTower_constantCompositum k₀ k' F'
  have : IsScalarTower k k' L := isScalarTower_base_constantCompositum k k₀ k' F'
  have hL : constantCompositum F L F' = ⊤ := constantCompositum_eq_top_of_isScalarTower h
  have : Algebra.IsSeparable k₀ L := isSeparable_of_constantCompositum_eq_top (k := k) <|
    (constantCompositum_eq_top_iff k₀ k' F' L).2 rfl
  let t₀ (Q : Place k₀ F) : Q.ResidueFieldˣ := Units.map (algebraMap (Q.restrict k F).ResidueField
    Q.ResidueField : (Q.restrict k F).ResidueField →* Q.ResidueField) (t (Q.restrict k F))
  have ht₀ := forall_tameHom_eq_of_constants (k₀ := k₀) (L := L) ht
  have hprod := finprod_normUnits_eq_one_of_isIntegrallyClosedIn (t := t₀) hF₀
    isIntegrallyClosedIn_algebraicClosure hL ht₀
  have hfin := finite_setOf_ne_one_of_forall_tameHom_eq (t := t₀)
    (hF₀.of_constantCompositum_eq_top hL) ht₀
  have hbij : Function.Bijective fun Q : Place k₀ F ↦ Q.restrict k F := by
    simpa only [← Place.constantsEquiv_symm_apply] using
      (Place.constantsEquiv k k₀ F).symm.bijective
  rw [← finprod_comp _ hbij, ← map_one (Algebra.normUnits k (S := k₀)), ← hprod,
    MonoidHom.map_finprod]
  · refine finprod_congr fun Q ↦ ?_
    rw [Place.normUnits_normUnits_map_algebraMap_restrict, Place.relativeDegree_self, pow_one]
  · exact hfin.subset fun Q hQ h0 ↦ hQ (by simp only [h0, map_one])

end Reciprocity

/-- **Galois descent of tame symbols along an extension of the constants.** Let `F / k` be a
function field, let `k' / k` be a separable algebraic extension, finite or not, and let
`F' = F · k'` be normal over `F`, hence Galois; if `k' / k` is Galois, this holds
(`TauCeti.isGalois_of_constantCompositum_eq_top`). Let `v ∈ K₂ᴹ(F')` be a class
such that `σ v - v` lies in the tame kernel for every automorphism `σ` of `F' / F`; for instance,
`σ v - v` can be the image of a class of `K₂ᴹ(k')`. Then there is a family of units `t P` of the
residue fields at the places `P` of `F / k` whose image at every place of `F' / k'` is the tame
symbol of `v`. It is trivial at all but finitely many places and satisfies
`∏_P N_{k(P)/k} (t P) = 1`. -/
theorem exists_forall_tameHom_eq_and_finprod_normUnits_eq_one [Algebra.IsSeparable k k']
    [Normal F F'] {v : MilnorK.degree F' 2} (hF : IsFunctionField k F)
    (h : constantCompositum F k' F' = ⊤)
    (hv : ∀ σ : F' ≃ₐ[F] F', MilnorK.degreeMap (σ : F' →+* F') 2 v - v ∈ tameKernel k' F') :
    ∃ t : ∀ P : Place k F, P.ResidueFieldˣ,
      (∀ P' : Place k' F', P'.tameHom v =
        .ofMul (Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
          (P'.restrict k F).ResidueField →* P'.ResidueField) (t (P'.restrict k F)))) ∧
      {P | t P ≠ 1}.Finite ∧ ∏ᶠ P, Algebra.normUnits k (t P) = 1 := by
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  have : Algebra.IsSeparable F F' := isSeparable_of_constantCompositum_eq_top (k := k) h
  have : IsGalois F F' := ⟨⟩
  obtain ⟨t, ht⟩ := (exists_forall_tameHom_eq_iff (k := k) fun Q ↦ by
    obtain ⟨P', rfl⟩ : ∃ P' : Place k' F', P'.restrict k F' = Q :=
      ⟨_, Place.restrict_constantsEquiv Q⟩
    have := Place.isSeparable_residueField_of_constantCompositum_eq_top (k := k) (F := F) P' h
    have := Place.isSeparable_residueField_restrict_bot (k₀ := k) (F₀ := F) (k₁ := k)
      (F₁ := F') P'
    exact Algebra.IsSeparable.isSeparable _ _).2 hv
  exact ⟨t, ht, finite_setOf_ne_one_of_forall_tameHom_eq hF' ht,
    finprod_normUnits_eq_one_of_forall_tameHom_eq hF h ht⟩

end TauCeti
