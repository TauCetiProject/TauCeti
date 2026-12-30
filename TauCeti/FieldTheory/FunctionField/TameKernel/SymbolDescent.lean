/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueNorm
public import TauCeti.FieldTheory.FunctionField.TameKernel.Extension
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Reciprocity

/-!
# Galois descent for families of tame symbols

Let `F' / F` be a finite Galois extension of function fields with group `G`, and let
`v ∈ K₂ᴹ(F')`. The tame symbols of `v` form a family of units of the residue fields at the places of
`F'`. This file shows when the family comes from `F`, that is, when there are units `t P` of the
residue fields at the places `P` of `F` such that the tame symbol of `v` at every place `P'` is the
image of `t P` for the place `P` below `P'`.

If the residue extensions are separable, this holds exactly when `σ v - v` lies in the tame kernel
for every `σ ∈ G`. The tame symbols of `v` are then permuted by `G`; the one at `P'` is fixed by the
decomposition group, which maps onto the Galois group of the residue extension at `P'`, so it lies
in the residue field of `P`, and transitivity of `G` on the places over `P` makes the choice of `P'`
irrelevant.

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

* `TauCeti.exists_forall_tameHom_eq_iff`: the tame symbols of `v` come from `F` exactly when
  `σ v - v` is tame for every `σ`.
* `TauCeti.finite_setOf_ne_one_of_forall_tameHom_eq`: a family with the tame symbols of a class over
  an algebraic extension is trivial at all but finitely many places.
* `TauCeti.finprod_normUnits_eq_one_of_forall_tameHom_eq`: Weil reciprocity for a family with the
  tame symbols of a class over a separable extension of the constants.
* `TauCeti.exists_forall_tameHom_eq_and_finprod_normUnits_eq_one`: the descended family for a finite
  Galois extension of the constants.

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
  rw [P.tameHom_map_degreeMap e v]
  refine .trans ?_ (congrArg (P.residueFieldEquivMap e) h)
  rw [Place.residueFieldEquivMap_residue]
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
    rw [← hf, IsLocalRing.ResidueField.algebraMap_residue]
    exact congrArg _ (Subtype.ext (Place.coe_algebraMap_integers k F P' f).symm)
  rw [HasTameResidue, exists_prop_of_true hmem, hres]
  exact ⟨fun h ↦ congrArg (fun a ↦ (a.toMul : P'.ResidueField)) h.symm,
    fun h ↦ Additive.toMul.injective (Units.ext h.symm)⟩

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
        (IsLocalRing.residue _ ⟨z, hz⟩) = IsLocalRing.residue _ ⟨z, hz'⟩ := by
    rw [IsLocalRing.ResidueField.algebraMap_residue]
    exact congrArg _ (Subtype.ext (Place.coe_algebraMap_integers k F' P' ⟨z, hz⟩))
  have hiff (hz : z ∈ (P'.restrict k F').integers) (hz' : z ∈ P'.integers) :
      IsLocalRing.residue _ ⟨z, hz⟩ =
          (((P'.restrict k F').tameHom v).toMul : (P'.restrict k F').ResidueField) ↔
        IsLocalRing.residue _ ⟨z, hz'⟩ = ((P'.tameHom v).toMul : P'.ResidueField) := by
    rw [htame, ← hres hz hz']
    exact (algebraMap (P'.restrict k F').ResidueField P'.ResidueField).injective.eq_iff.symm
  exact ⟨fun ⟨hz, h⟩ ↦ ⟨hmem.1 hz, (hiff hz _).1 h⟩, fun ⟨hz, h⟩ ↦ ⟨hmem.2 hz, (hiff _ hz).2 h⟩⟩

omit [Algebra k F] [Algebra F F'] [IsScalarTower k F F'] in
/-- For an integral extension of the constants, every place of `F' / k` is a place of `F' / k'`. -/
private theorem exists_restrict_eq [Algebra.IsIntegral k k'] (Q : Place k F') :
    ∃ P' : Place k' F', P'.restrict k F' = Q :=
  ⟨Place.constantsEquiv k k' F' Q, (Place.restrict_eq_iff_integers_le k F' _ Q).2 fun f hf ↦ by
    rwa [Place.integers_constantsEquiv]⟩

/-! ### Descent along a Galois extension -/

section Galois

variable [FiniteDimensional F F'] [IsGalois F F'] {v : MilnorK.degree F' 2}

omit [FiniteDimensional F F'] [IsGalois F F'] in
/-- If `σ v - v` is tame, `σ` moves functions with the tame symbols of `v` as residues to such
functions. -/
private theorem HasTameResidue.smul {Q : Place k F'} {z : F'} (h : HasTameResidue v Q z)
    {σ : F' ≃ₐ[F] F'}
    (hσ : MilnorK.degreeMap (σ : F' →+* F') 2 v - v ∈ tameKernel k F') :
    HasTameResidue v (σ • Q) (σ z) :=
  (h.map (σ.restrictScalars k)).of_sub_mem hσ

omit [FiniteDimensional F F'] in
/-- **The tame symbol lies in the residue field below**: if `σ v - v` is tame for every `σ`, the
tame symbol of `v` at a place `Q` with separable residue extension is the residue of a function of
`F`. -/
private theorem exists_hasTameResidue_algebraMap
    (hv : ∀ σ : F' ≃ₐ[F] F', MilnorK.degreeMap (σ : F' →+* F') 2 v - v ∈ tameKernel k F')
    (Q : Place k F') [Algebra.IsSeparable (Q.restrict k F).ResidueField Q.ResidueField] :
    ∃ f : (Q.restrict k F).integers, HasTameResidue v Q (algebraMap F F' f) := by
  obtain ⟨⟨z, hz⟩, hres⟩ := IsLocalRing.residue_surjective ((Q.tameHom v).toMul : Q.ResidueField)
  have hzQ : HasTameResidue v Q z := ⟨hz, hres⟩
  have := Place.normal_residueField F Q
  have : IsGalois (Q.restrict k F).ResidueField Q.ResidueField := ⟨⟩
  -- The tame symbol is fixed by the decomposition group, hence by the Galois group of the residue
  -- extension.
  have hfix (τ : Q.ResidueField ≃ₐ[(Q.restrict k F).ResidueField] Q.ResidueField) :
      τ (IsLocalRing.residue _ ⟨z, hz⟩) = IsLocalRing.residue _ ⟨z, hz⟩ := by
    obtain ⟨g, rfl⟩ := Place.residueAut_surjective F Q τ
    have hg : (g : F' ≃ₐ[F] F') • Q = Q := by
      rw [← MulAction.mem_stabilizer_iff, Place.stabilizer_eq_decompositionSubgroup]
      exact g.property
    obtain ⟨_, h⟩ := hg ▸ hzQ.smul (hv g)
    rw [Place.residueAut_residue, hres, ← h]
    rfl
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfix
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective b
  rw [IsLocalRing.ResidueField.algebraMap_residue, hres] at hb
  exact ⟨f, (Place.mem_integers_restrict_iff k F Q _).1 f.property, hb ▸ congrArg _
    (Subtype.ext (Place.coe_algebraMap_integers k F Q f).symm)⟩

/-- **Galois descent for families of tame symbols.** Let `F' / k'` be an extension of `F / k` with
`F' / F` finite Galois, `k' / k` algebraic and separable residue extensions, and let `v` be a class
of `K₂ᴹ(F')`. Then there is a family of units `t P` of the residue fields at the places `P` of
`F / k` whose image at every place `P'` of `F' / k'` is the tame symbol of `v`, if and only if
`σ v - v` lies in the tame kernel for every automorphism `σ` of `F' / F`. -/
theorem exists_forall_tameHom_eq_iff [Algebra.IsIntegral k k']
    (hsep : ∀ P' : Place k' F',
      Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField) :
    (∃ t : ∀ P : Place k F, P.ResidueFieldˣ, ∀ P' : Place k' F', P'.tameHom v =
        .ofMul (Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
          (P'.restrict k F).ResidueField →* P'.ResidueField) (t (P'.restrict k F)))) ↔
      ∀ σ : F' ≃ₐ[F] F', MilnorK.degreeMap (σ : F' →+* F') 2 v - v ∈ tameKernel k' F' := by
  rw [← tameKernel_eq_of_isIntegral k k' F']
  have hrestrict (P' : Place k' F') : (P'.restrict k F').restrict k F = P'.restrict k F :=
    Place.restrict_restrict P'
  constructor
  · rintro ⟨t, ht⟩ σ
    -- One function of `F` has the tame symbols of `v` as residues at all places over `P`.
    have key (Q : Place k F') : ∃ f : F, ∀ Q' : Place k F', Q'.restrict k F = Q.restrict k F →
        HasTameResidue v Q' (algebraMap F F' f) := by
      obtain ⟨f, hf⟩ := IsLocalRing.residue_surjective
        (t (Q.restrict k F) : (Q.restrict k F).ResidueField)
      refine ⟨f, fun Q' hQ' ↦ ?_⟩
      obtain ⟨P', rfl⟩ := exists_restrict_eq (k' := k') Q'
      rw [hasTameResidue_restrict_iff]
      exact (tameHom_eq_iff_hasTameResidue hf ((hrestrict P').symm.trans hQ')).1 (ht P')
    refine mem_tameKernel_iff.2 fun Q ↦ ?_
    obtain ⟨f, hf⟩ := key Q
    have h : HasTameResidue (MilnorK.degreeMap (σ : F' →+* F') 2 v) (σ • σ⁻¹ • Q)
        (σ (algebraMap F F' f)) :=
      (hf (σ⁻¹ • Q) (Place.restrict_smul _ _)).map (σ.restrictScalars k)
    rw [smul_inv_smul, AlgEquiv.commutes] at h
    rw [map_sub, sub_eq_zero]
    exact h.tameHom_eq (hf Q rfl)
  · intro hv
    have key (P : Place k F) : ∃ (a : P.ResidueFieldˣ) (f : P.integers),
        IsLocalRing.residue P.integers f = a ∧
          ∀ Q : Place k F', Q.restrict k F = P → HasTameResidue v Q (algebraMap F F' f) := by
      -- There is no condition on `t P` if no place lies over `P`.
      by_cases hP : ¬∃ Q : Place k F', Q.restrict k F = P
      · exact ⟨1, 1, by simp, fun Q hQ ↦ (hP ⟨Q, hQ⟩).elim⟩
      obtain ⟨Q, rfl⟩ := not_not.1 hP
      obtain ⟨P', rfl⟩ := exists_restrict_eq (k' := k') Q
      have := hsep P'
      have := Place.isSeparable_residueField_restrict_bot (k₀ := k) (F₀ := F) (k₁ := k)
        (F₁ := F') P'
      obtain ⟨f, hf⟩ := exists_hasTameResidue_algebraMap hv (P'.restrict k F')
      have hne : IsLocalRing.residue _ f ≠ 0 := by
        intro h0
        obtain ⟨hz, h⟩ := hf
        refine ((P'.restrict k F').tameHom v).toMul.ne_zero ?_
        rw [← h, ← map_zero (algebraMap ((P'.restrict k F').restrict k F).ResidueField _), ← h0,
          IsLocalRing.ResidueField.algebraMap_residue]
        exact congrArg _ (Subtype.ext (Place.coe_algebraMap_integers k F _ f).symm)
      refine ⟨Units.mk0 _ hne, f, rfl, fun Q hQ ↦ ?_⟩
      -- The Galois group permutes the places over `P` transitively and fixes `f`.
      obtain ⟨σ, rfl⟩ := Place.exists_smul_eq_of_restrict_eq hQ.symm
      simpa using hf.smul (hv σ)
    choose t f hft hf using key
    exact ⟨t, fun P' ↦ (tameHom_eq_iff_hasTameResidue (hft _) rfl).2 <|
      hasTameResidue_restrict_iff.1 (hf _ _ (hrestrict P'))⟩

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
      rw [← Place.finprod_normUnits_map_algebraMap_restrict hF hex h t P,
        ← finprod_set_coe_eq_finprod_mem]
      exact finprod_congr fun P' ↦ by rw [ht, toMul_ofMul]
    _ = ∏ᶠ P' : Place k' F', Algebra.normUnits k' (P'.tameHom v).toMul :=
      finprod_fiberwise _ _ hfin
    _ = 1 := by
      obtain ⟨α, rfl⟩ := SymbolCandidate.toK2_surjective v
      simpa using SymbolCandidate.finprod_normUnits_tame_eq_one hF' α

/-- Enlarging the constants inside `F` by a finite extension `k₀ / k` does not change the residue
fields, so the norm to `k` of a residue is the norm from `k₀` of its norm to `k₀`. -/
private theorem normUnits_normUnits_map_algebraMap_restrict {k₀ : Type*} [Field k₀] [Algebra k k₀]
    [Algebra k₀ F] [IsScalarTower k k₀ F] [FiniteDimensional k k₀] (hF : IsFunctionField k₀ F)
    (Q : Place k₀ F) (a : (Q.restrict k F).ResidueFieldˣ) :
    Algebra.normUnits k (Algebra.normUnits k₀ (Units.map (algebraMap (Q.restrict k F).ResidueField
      Q.ResidueField : (Q.restrict k F).ResidueField →* Q.ResidueField) a)) =
        Algebra.normUnits k a := by
  let := ((algebraMap k₀ Q.ResidueField).comp (algebraMap k k₀)).toAlgebra
  have : IsScalarTower k k₀ Q.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  have := Q.finiteDimensional_residueField hF
  have hsurj : Function.Surjective
      (algebraMap (Q.restrict k F).ResidueField Q.ResidueField) := fun y ↦ by
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective y
    refine ⟨IsLocalRing.residue _ ⟨f, (Place.mem_integers_restrict_iff k F Q _).2 f.property⟩, ?_⟩
    rw [IsLocalRing.ResidueField.algebraMap_residue]
    exact congrArg _ (Subtype.ext (Place.coe_algebraMap_integers k F Q _))
  let e : (Q.restrict k F).ResidueField ≃ₐ[k] Q.ResidueField := AlgEquiv.ofBijective
    { algebraMap (Q.restrict k F).ResidueField Q.ResidueField with
      commutes' := Place.algebraMap_residueField_algebraMap (F := F) Q }
    ⟨(algebraMap (Q.restrict k F).ResidueField Q.ResidueField).injective, hsurj⟩
  ext
  rw [Algebra.coe_normUnits, Algebra.coe_normUnits, Algebra.coe_normUnits, Algebra.norm_norm]
  exact Algebra.norm_eq_of_algEquiv e (a : (Q.restrict k F).ResidueField)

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
  rw [Units.coe_map, MonoidHom.coe_ofClass, ← hf, IsLocalRing.ResidueField.algebraMap_residue]
  exact congrArg _ (Subtype.ext (Place.coe_algebraMap_integers k F _ f).symm)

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
  -- Replace `k` and `k'` by the exact constant fields `k₀` of `F` and `L` of `F'`.
  let k₀ := algebraicClosure k F
  let L := algebraicClosure k' F'
  have : FiniteDimensional k k₀ := hF.finiteDimensional_algebraicClosure
  have hF₀ : IsFunctionField k₀ F := hF.algebraicClosure
  have hmem (c : k₀) : algebraMap F F' c ∈ L :=
    mem_algebraicClosure_iff.2 <|
      ((mem_algebraicClosure_iff.1 c.property).algebraMap (A := F')).tower_top k'
  let : Algebra k₀ L := (((algebraMap F F').comp (algebraMap k₀ F)).codRestrict L hmem).toAlgebra
  have : IsScalarTower k₀ L F' := .of_algebraMap_eq fun _ ↦ rfl
  have hL : constantCompositum F L F' = ⊤ := constantCompositum_eq_top_of_isScalarTower h
  have := isSeparable_of_constantCompositum_eq_top (k := k) (k' := k') h
  have : IsScalarTower k k₀ L := .of_algebraMap_eq fun c ↦ Subtype.ext <|
    (IsScalarTower.algebraMap_apply k F F' c)
  have : Algebra.IsAlgebraic k L := .trans k k' L
  have : Algebra.IsAlgebraic k₀ L := .tower_top (K := k) k₀
  have : Algebra.IsSeparable k₀ L := isSeparable_base_of_isIntegrallyClosedIn (F' := F')
    (isIntegrallyClosedIn_algebraicClosure (k := k) (F := F))
  let t₀ (Q : Place k₀ F) : Q.ResidueFieldˣ := Units.map (algebraMap (Q.restrict k F).ResidueField
    Q.ResidueField : (Q.restrict k F).ResidueField →* Q.ResidueField) (t (Q.restrict k F))
  have ht₀ := forall_tameHom_eq_of_constants (k₀ := k₀) (L := L) ht
  have hprod := finprod_normUnits_eq_one_of_isIntegrallyClosedIn (t := t₀) hF₀
    isIntegrallyClosedIn_algebraicClosure hL ht₀
  have hfin := finite_setOf_ne_one_of_forall_tameHom_eq (t := t₀)
    (hF₀.of_constantCompositum_eq_top hL) ht₀
  have hbij : Function.Bijective fun Q : Place k₀ F ↦ Q.restrict k F := by
    convert (Place.constantsEquiv k k₀ F).symm.bijective using 2 with Q
    rw [Place.restrict_eq_iff_integers_le, Place.integers_constantsEquiv_symm]
    exact fun x hx ↦ hx
  rw [← finprod_comp _ hbij, ← map_one (Algebra.normUnits k (S := k₀)), ← hprod,
    MonoidHom.map_finprod]
  · exact finprod_congr fun Q ↦ (normUnits_normUnits_map_algebraMap_restrict hF₀ Q _).symm
  · exact hfin.subset fun Q hQ h0 ↦ hQ (by simp only [h0, map_one])

/-- **Galois descent of tame symbols along an extension of the constants.** Let `F / k` be a
function field, let `k' / k` be a finite Galois extension, and let `F' = F · k'`. Let `v ∈ K₂ᴹ(F')`
be a class such that `σ v - v` lies in the tame kernel for every automorphism `σ` of `F' / F`; for
instance, `σ v - v` can be the image of a class of `K₂ᴹ(k')`. Then there is a family of units `t P`
of the residue fields at the places `P` of `F / k` whose image at every place of `F' / k'` is the
tame symbol of `v`. It is trivial at all but finitely many places and satisfies
`∏_P N_{k(P)/k} (t P) = 1`. -/
theorem exists_forall_tameHom_eq_and_finprod_normUnits_eq_one [FiniteDimensional k k']
    [IsGalois k k'] (hF : IsFunctionField k F) (h : constantCompositum F k' F' = ⊤)
    (hv : ∀ σ : F' ≃ₐ[F] F', MilnorK.degreeMap (σ : F' →+* F') 2 v - v ∈ tameKernel k' F') :
    ∃ t : ∀ P : Place k F, P.ResidueFieldˣ,
      (∀ P' : Place k' F', P'.tameHom v =
        .ofMul (Units.map (algebraMap (P'.restrict k F).ResidueField P'.ResidueField :
          (P'.restrict k F).ResidueField →* P'.ResidueField) (t (P'.restrict k F)))) ∧
      {P | t P ≠ 1}.Finite ∧ ∏ᶠ P, Algebra.normUnits k (t P) = 1 := by
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  have := finiteDimensional_of_constantCompositum_eq_top (k := k) (k' := k') h
  have := isGalois_of_constantCompositum_eq_top (k := k) (k' := k') h
  obtain ⟨t, ht⟩ := (exists_forall_tameHom_eq_iff (k := k) fun P' ↦
    ((Place.ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt k F P').2
      (Place.isUnramifiedAt_of_constantCompositum_eq_top (k := k) h P')).2).2 hv
  exact ⟨t, ht, finite_setOf_ne_one_of_forall_tameHom_eq hF' ht,
    finprod_normUnits_eq_one_of_forall_tameHom_eq hF h ht⟩

end Reciprocity

end TauCeti
