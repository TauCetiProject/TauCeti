/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Integral.Normal
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.Integral.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Integral.Connected
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom

/-!
# Integral morphisms with lifts of field-valued points

An integral morphism between integral schemes with normal target is an isomorphism if the
canonical morphism from the function field of the target lifts. For a possibly disconnected
normal target, lifts of all field-valued points also imply integrality of the target.

A point with values in an algebraically closed field lifts along an integral morphism exactly when
it lies in the image
(`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_iff_mem_range_of_isIntegralHom`), so always when the
morphism is surjective (`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_isIntegralHom`). Its lifts
do not change when they are pulled back to a connected reduced scheme, for instance when the field
is extended
(`AlgebraicGeometry.Scheme.Hom.bijective_comp_of_isIntegralHom`).
-/

public section

open CategoryTheory IsLocalRing Limits Topology TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- An integral morphism of integral schemes with normal target is an isomorphism if the canonical
morphism from the function field of the target lifts to the source. -/
theorem isIso_of_isIntegralHom_of_section_genericPoint [IsIntegral X] [IsIntegral Y]
    [IsNormalScheme Y] [IsIntegralHom f] (x : Spec Y.functionField ⟶ X)
    (hx : x ≫ f = Y.fromSpecStalk (genericPoint Y)) : IsIso f := by
  have : IsDominant (x ≫ f) := by
    rw [hx]
    infer_instance
  have : IsDominant f := IsDominant.of_comp x f
  have hfx : f (x (closedPoint Y.functionField)) = genericPoint Y :=
    (Scheme.Hom.comp_apply x f (closedPoint Y.functionField)).symm.trans
      ((congrArg (fun m : Spec Y.functionField ⟶ Y ↦ m (closedPoint Y.functionField)) hx).trans
        Scheme.fromSpecStalk_closedPoint)
  have hη : x (closedPoint Y.functionField) = genericPoint X := by
    apply TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
    apply Order.coheight_eq_zero.mp
    rw [← f.coheight_apply_eq_coheight, hfx, Order.coheight_eq_zero]
    exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have hp : genericPoint (Spec Y.functionField) = closedPoint Y.functionField :=
    Subsingleton.elim (α := PrimeSpectrum Y.functionField) _ _
  have : IsDominant x := isDominant_iff_genericPoint_eq.mpr (congrArg (fun p ↦ x p) hp |>.trans hη)
  have := f.isIso_fromNormalization_of_isDominant_section x hx
  rw [← f.toNormalization_fromNormalization]
  infer_instance

/-- An integral morphism from an integral scheme to a normal scheme is an
isomorphism if every field-valued point of the target lifts to the source. -/
theorem isIso_of_isIntegralHom_of_fieldValuedPoint_lifts [IsIntegral X] [IsNormalScheme Y]
    [IsIntegralHom f]
    (h : ∀ (K : Type u) [Field K] (y : Spec (.of K) ⟶ Y),
      ∃ x : Spec (.of K) ⟶ X, x ≫ f = y) : IsIso f := by
  have : Surjective f := f.surjective_of_geometricPoint_lifts fun K _ _ p ↦ h K p
  have : IrreducibleSpace Y := f.surjective.irreducibleSpace f.continuous
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  obtain ⟨x, hx⟩ := h Y.functionField (Y.fromSpecStalk (genericPoint Y))
  exact f.isIso_of_isIntegralHom_of_section_genericPoint x hx

/-- **Integral morphisms lift geometric points.** Let `f : X ⟶ Y` be an integral morphism and `K`
an algebraically closed field. A point `t : Spec K ⟶ Y` lifts along `f` to a `K`-valued point of `X`
exactly when its image point is in the image of `f`. The version for morphisms locally of finite
type is `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_iff_mem_range`. -/
theorem exists_comp_eq_iff_mem_range_of_isIntegralHom [IsIntegralHom f] {K : Type u} [Field K]
    [IsAlgClosed K] (t : Spec (.of K) ⟶ Y) :
    (∃ x : Spec (.of K) ⟶ X, x ≫ f = t) ↔ t (closedPoint K) ∈ Set.range f := by
  refine ⟨?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (x.comp_apply f _).symm⟩
  -- the fibre product is the spectrum of a nonzero integral `K`-algebra, which maps to `K`
  obtain ⟨R, φ, i, hi, h⟩ := f.exists_isPullback_specMap_of_isIntegralHom t
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp
    ⟨(Scheme.exists_preimage_of_isPullback h _ _ ha).choose⟩
  obtain ⟨χ, hχ⟩ := φ.hom.exists_ringHom_comp_eq_of_isIntegral (RingHom.id K) hi
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp φ.hom.injective]; exact bot_le)
  have hφχ : φ ≫ CommRingCat.ofHom χ = 𝟙 _ := CommRingCat.hom_ext hχ
  exact ⟨Spec.map (CommRingCat.ofHom χ) ≫ i, by
    simp [h.w, ← Spec.map_comp_assoc, hφχ]⟩

/-- **Points with values in an algebraically closed field lift along integral surjections**, without
extending the field. -/
theorem exists_comp_eq_of_isIntegralHom [IsIntegralHom f] [Surjective f] {K : Type u} [Field K]
    [IsAlgClosed K] (t : Spec (.of K) ⟶ Y) : ∃ x : Spec (.of K) ⟶ X, x ≫ f = t :=
  (f.exists_comp_eq_iff_mem_range_of_isIntegralHom t).mpr (f.surjective _)

/-- **Lifts of an algebraically closed point along an integral morphism do not change when they are
pulled back to a connected reduced scheme.** Let `f : X ⟶ Y` be integral, `s : Spec Ω ⟶ Y` with `Ω`
algebraically closed and `φ : T ⟶ Spec Ω` with `T` connected and reduced, for instance the spectrum
of a field or of a domain. Then `u ↦ φ ≫ u` is a bijection from the lifts of `s` to `X` onto the
lifts of `φ ≫ s`. The version for unramified morphisms, where `Ω` need only be separably closed and
`T` need not be reduced, is
`AlgebraicGeometry.Scheme.Hom.bijective_comp_of_connectedSpace_of_formallyUnramified`. -/
theorem bijective_comp_of_isIntegralHom [IsIntegralHom f] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {T : Scheme.{u}} [IsReduced T] [ConnectedSpace T] (φ : T ⟶ Spec (.of Ω))
    (s : Spec (.of Ω) ⟶ Y) :
    Function.Bijective fun u : {u : Spec (.of Ω) ⟶ X // u ≫ f = s} ↦
      (⟨φ ≫ u.val, by rw [Category.assoc, u.property]⟩ : {v : T ⟶ X // v ≫ f = φ ≫ s}) := by
  -- restrict to the residue field at a point of `T`
  let j : Spec (.of (T.residueField (Classical.arbitrary T))) ⟶ T := T.fromSpecResidueField _
  refine ⟨fun u v h ↦ Subtype.ext ((cancel_epi (j ≫ φ)).mp ?_), ?_⟩
  · simpa only [Category.assoc] using congr(j ≫ ($h).val)
  rintro ⟨v, hv⟩
  -- the fibre of `f` over `s` is the spectrum of an integral `Ω`-algebra `R`
  obtain ⟨R, ρ, i, hρ, h⟩ := f.exists_isPullback_specMap_of_isIntegralHom s
  obtain ⟨g, hg⟩ := Spec.map_surjective (j ≫ φ)
  let := ρ.hom.toAlgebra
  let := g.hom.toAlgebra
  have : Algebra.IsIntegral Ω R :=
    algebraMap_isIntegral_iff.mp (by rwa [RingHom.algebraMap_toAlgebra])
  -- the structure morphisms to `Spec Ω` for these algebras are `Spec.map ρ` and `Spec.map g`
  have hρΩ : Spec R ↘ Spec (.of Ω) = Spec.map ρ := by
    rw [specOverSpec_over, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  have hgΩ : Spec (.of (T.residueField (Classical.arbitrary T))) ↘ Spec (.of Ω) = Spec.map g := by
    rw [specOverSpec_over, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  -- points of `Spec R` with values in `Ω` and in the residue field are its underlying scheme points
  have hw : (j ≫ h.lift v φ hv).IsOver (Spec (.of Ω)) :=
    ⟨by rw [Category.assoc, hρΩ, h.lift_snd, hgΩ, hg]⟩
  obtain ⟨⟨u, hu⟩, huw⟩ := (specOverPointEquivPrimeSpectrum Ω R Ω).surjective
    (specOverPointEquivPrimeSpectrum Ω R (T.residueField _) ⟨_, hw⟩)
  have hgu : Spec.map g ≫ u = j ≫ h.lift v φ hv := by
    simpa only [AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId, RingHom.algebraMap_toAlgebra,
      CommRingCat.ofHom_hom] using
      congrArg Subtype.val <| (specOverPointEquivPrimeSpectrum Ω R (T.residueField _)).injective <|
        (specOverPointEquivPrimeSpectrum_specMap_comp (Algebra.ofId Ω (T.residueField _)) u).trans
          huw
  have huρ : u ≫ Spec.map ρ = 𝟙 _ := by
    rw [← hρΩ]
    refine hu.comp_over.trans ?_
    rw [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  -- so `φ ≫ u` and `v` agree at one point of `T`, hence everywhere
  have : IsIntegralHom (Spec.map ρ) := IsIntegralHom.SpecMap_iff.mpr hρ
  have hu' : φ ≫ u = h.lift v φ hv :=
    TauCeti.AlgebraicGeometry.ext_of_isReduced_of_isIntegralHom (Spec.map ρ)
      (by rw [Category.assoc, huρ, Category.comp_id, h.lift_snd]) (fun _ : Unit ↦ j)
      (fun x ↦ ⟨(), closedPoint _, by simp [PreconnectedSpace.connectedComponent_eq_univ]⟩)
      fun _ ↦ by rw [← hgu, hg, Category.assoc]
  exact ⟨⟨u ≫ i, by rw [Category.assoc, h.w, reassoc_of% huρ]⟩,
    Subtype.ext (by dsimp only; rw [reassoc_of% hu', h.lift_fst])⟩

end AlgebraicGeometry.Scheme.Hom
