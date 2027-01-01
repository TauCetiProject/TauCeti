/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.Morphisms.PAlteration
public import TauCeti.AlgebraicGeometry.Normalization.Basic
public import TauCeti.AlgebraicGeometry.Normalization.Nagata
public import TauCeti.AlgebraicGeometry.Normalization.Normal
public import TauCeti.RingTheory.UniversallyJapanese
import Mathlib.AlgebraicGeometry.SpreadingOut
import TauCeti.AlgebraicGeometry.Fibers.Algebraic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Mono
import TauCeti.Topology.Sober

/-!
# Normalization in the generic residue fields

For a scheme `X` such that `X.fromGenericPointScheme` is quasi-compact, we use Mathlib's relative
normalization along this morphism. The hypothesis holds when `X` has finitely many irreducible
components and when `X` is locally Noetherian. This normalizes the reduction of `X`:
the ambient fields are the residue fields of the component-generic points, not the possibly
nonreduced local rings there. The result is normal by `Scheme.Hom.isNormalScheme_normalization`.

The generic points of the normalization correspond to those of `X` and have unchanged residue
fields. Consequently, whenever the normalization is finite, it is an alteration of generic degree
one on every component. This holds in particular when the affine coordinate rings are Nagata, for
instance when `X` is locally of finite type over a field. No generic isomorphism with a nonreduced
base is asserted.

The normalization is trivial at the normal points of `X`: if the local ring at `x` is an integrally
closed domain, the base change of the normalization to `Spec 𝒪_{X,x}` is an isomorphism. Hence it is
an isomorphism over every open of `X` that is a normal scheme. If `X` is
locally Noetherian and the normalization is finite, it is then an isomorphism over a neighbourhood
of `x`. In that case the set of normal points of `X` is open, and it is the largest open over which
the normalization is an isomorphism. For reduced `X` it is dense, so that the normalization is a
modification.

## Main results

All in the namespace `AlgebraicGeometry`:

* `Scheme.isNormalScheme_normalization_fromGenericPointScheme`: the
  normalization is normal.
* `Scheme.fromNormalization_fromGenericPointScheme_mem_genericPoints_iff`: a point of the
  normalization is component-generic exactly when its image in `X` is.
* `Scheme.isFinite_fromNormalization_fromGenericPointScheme_of_isNagata` and
  `Scheme.isFinite_fromNormalization_fromGenericPointScheme_of_locallyOfFiniteType`:
  the normalization is finite over a scheme with Nagata affine coordinate rings, and over a scheme
  locally of finite type over a universally Japanese ring, such as a field.
* `Scheme.le_isoLocus_fromNormalization_fromGenericPointScheme` and
  `Scheme.isIso_fromNormalization_fromGenericPointScheme`: the normalization is an isomorphism over
  every open that is a normal scheme, so a normal scheme is its own normalization.
* `Scheme.Hom.existsUnique_pullback_snd_fromGenericPointScheme_comp_eq`: for `S` smooth over a
  normal scheme `Y` with `Y.fromGenericPointScheme` quasi-compact, morphisms from `S` over `P` to a
  scheme integral over `P` extend uniquely from the generic fibres.
* `Scheme.mem_isoLocus_fromNormalization_fromGenericPointScheme_iff`: a finite
  normalization is an isomorphism near `x` exactly when `X` is normal at `x`.
* `Scheme.isModification_fromNormalization_fromGenericPointScheme`: the finite
  normalization of a reduced locally Noetherian scheme is a modification.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, §4.1.2.
* Stacks Project, [Tag 035E](https://stacks.math.columbia.edu/tag/035E), Normalization.
-/

public section

open CategoryTheory Limits Set TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

section QuasiCompact

variable (X : Scheme.{u}) [QuasiCompact X.fromGenericPointScheme]

/-- The image of the generic-point scheme in the normalization consists precisely of the
component-generic points of the normalization. -/
@[simp]
theorem range_toNormalization_fromGenericPointScheme :
    range X.fromGenericPointScheme.toNormalization =
      genericPoints X.fromGenericPointScheme.normalization := by
  let f := X.fromGenericPointScheme
  -- Over an affine open `U`, the image of `f.toNormalization` is finite; this image is dense.
  have h : genericPoints f.normalization ⊆ range f.toNormalization := by
    refine f.toNormalization.denseRange.genericPoints_subset_of_locallyFinite fun y _ ↦ ?_
    obtain ⟨U, hU, hyU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := f.fromNormalization y) (U := ⊤) trivial
    refine ⟨_, (f.fromNormalization ⁻¹ᵁ U).isOpen.mem_nhds hyU, ?_⟩
    rw [← image_preimage_eq_inter_range]
    refine Set.Finite.image _ (IsCompact.finite_of_discrete ?_)
    have := f.isCompact_preimage hU.isCompact
    rwa [← f.toNormalization_fromNormalization] at this
  -- Conversely, any generic point above the same base point must be the given lift.
  refine Subset.antisymm ?_ h
  rintro _ ⟨x, rfl⟩
  have hx : f.fromNormalization (f.toNormalization x) ∈ genericPoints X := by
    rw [← Hom.comp_apply, Hom.toNormalization_fromNormalization, ← range_fromGenericPointScheme]
    exact mem_range_self x
  obtain ⟨y, hy, -, he⟩ :=
    f.fromNormalization.continuous.exists_mem_genericPoints_specializes_apply_eq hx
  obtain ⟨z, rfl⟩ := h hy
  rw [← Hom.comp_apply, ← Hom.comp_apply, Hom.toNormalization_fromNormalization] at he
  rwa [f.injective he] at hy

/-- Normalization in the generic residue fields is maximally dominating. -/
theorem isMaximallyDominating_fromNormalization_fromGenericPointScheme :
    X.fromGenericPointScheme.fromNormalization.IsMaximallyDominating := by
  rw [Hom.isMaximallyDominating_iff, ← X.range_toNormalization_fromGenericPointScheme]
  rintro _ ⟨x, rfl⟩
  rw [← Hom.comp_apply, Hom.toNormalization_fromNormalization, ← range_fromGenericPointScheme]
  exact mem_range_self x

/-- The normalization map has residue degree one at each component-generic point, even
without finiteness of the normalization. -/
theorem residueDegree_fromNormalization_fromGenericPointScheme
    {y : X.fromGenericPointScheme.normalization}
    (hy : y ∈ genericPoints X.fromGenericPointScheme.normalization) :
    X.fromGenericPointScheme.fromNormalization.residueDegree y = 1 := by
  rw [← X.range_toNormalization_fromGenericPointScheme] at hy
  obtain ⟨x, rfl⟩ := hy
  apply Nat.eq_one_of_mul_eq_one_right
    (n := X.fromGenericPointScheme.toNormalization.residueDegree x)
  rw [← Hom.residueDegree_comp, Hom.toNormalization_fromNormalization,
    Hom.residueDegree_eq_one_of_surjectiveOnStalks]

/-- A point of the normalization is the generic point of an irreducible component exactly when its
image in `X` is. No finiteness of the normalization is needed. -/
@[simp]
theorem fromNormalization_fromGenericPointScheme_mem_genericPoints_iff
    {y : X.fromGenericPointScheme.normalization} :
    X.fromGenericPointScheme.fromNormalization y ∈ genericPoints X ↔
      y ∈ genericPoints X.fromGenericPointScheme.normalization := by
  let f := X.fromGenericPointScheme
  refine ⟨fun hy ↦ ?_, (Hom.isMaximallyDominating_iff _).mp
    X.isMaximallyDominating_fromNormalization_fromGenericPointScheme y⟩
  -- A generic point `η` that specializes to `y` has the same image, and its residue field is
  -- algebraic over that of the image. So `η` is closed in its fibre.
  obtain ⟨η, hη, hηy, h⟩ :=
    f.fromNormalization.continuous.exists_mem_genericPoints_specializes_apply_eq hy
  let := (f.fromNormalization.residueFieldMap η).hom.toAlgebra
  have : Module.Finite (X.residueField (f.fromNormalization η)) (f.normalization.residueField η) :=
    (f.fromNormalization.residueDegree_pos_iff η).mp
      (X.residueDegree_fromNormalization_fromGenericPointScheme hη ▸ Nat.one_pos)
  have halg := Algebra.IsAlgebraic.of_finite (X.residueField (f.fromNormalization η))
    (f.normalization.residueField η)
  rwa [← f.fromNormalization.eq_of_specializes_of_isAlgebraic hηy h.symm halg]

/-- The normalization is injective on the generic points of irreducible components. -/
theorem injOn_fromNormalization_fromGenericPointScheme :
    InjOn X.fromGenericPointScheme.fromNormalization
      (genericPoints X.fromGenericPointScheme.normalization) := by
  rw [← X.range_toNormalization_fromGenericPointScheme]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
  rw [← Hom.comp_apply, ← Hom.comp_apply, Hom.toNormalization_fromNormalization] at h
  rw [X.fromGenericPointScheme.injective h]

/-- The normalization of a scheme in its generic residue fields can itself be normalized in this
way: its generic-point morphism is quasi-compact. -/
instance quasiCompact_fromGenericPointScheme_normalization :
    QuasiCompact X.fromGenericPointScheme.normalization.fromGenericPointScheme :=
  X.isMaximallyDominating_fromNormalization_fromGenericPointScheme
    |>.quasiCompact_fromGenericPointScheme X.injOn_fromNormalization_fromGenericPointScheme

/-- A finite normalization in the generic residue fields is a degree-one alteration. -/
theorem isPAlteration_empty_fromNormalization_fromGenericPointScheme
    [IsFinite X.fromGenericPointScheme.fromNormalization] :
    X.fromGenericPointScheme.fromNormalization.IsPAlteration ∅ := by
  rw [Hom.isPAlteration_empty_iff]
  exact ⟨Hom.isNoetherianAlteration_of_isFinite _
    X.isMaximallyDominating_fromNormalization_fromGenericPointScheme,
    fun _ ↦ X.residueDegree_fromNormalization_fromGenericPointScheme⟩

/-- Over a scheme with Nagata affine coordinate rings, normalization in the generic residue
fields is finite. -/
theorem isFinite_fromNormalization_fromGenericPointScheme_of_isNagata
    (hX : ∀ U : X.Opens, IsAffineOpen U → TauCeti.Ring.IsNagata Γ(X, U)) :
    IsFinite X.fromGenericPointScheme.fromNormalization := by
  refine X.fromGenericPointScheme.isFinite_fromNormalization_of_isNagata hX
    (fun U hU ↦ ?_) dense_univ fun x _ ↦ ?_
  · rw [univ_inter]
    exact (X.fromGenericPointScheme.isCompact_preimage hU.isCompact).finite_of_discrete
  · have h := ConcreteCategory.bijective_of_isIso (X.fromGenericPointScheme.residueFieldMap x)
    exact (RingHom.FiniteType.of_surjective _ h.surjective).essFiniteType

/-- **Normalization in the generic residue fields is normal.** -/
instance isNormalScheme_normalization_fromGenericPointScheme :
    IsNormalScheme X.fromGenericPointScheme.normalization :=
  have := X.isAffineHom_fromGenericPointScheme
  X.fromGenericPointScheme.isNormalScheme_normalization

/-- **Normalization changes nothing at a normal point.** If the local ring of `X` at `x` is an
integrally closed domain, the base change to `Spec 𝒪_{X,x}` of the normalization of `X` in the
generic residue fields is an isomorphism. -/
theorem isIso_pullbackSnd_fromNormalization_fromGenericPointScheme (x : X)
    [IsDomain (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)] :
    IsIso (pullback.snd X.fromGenericPointScheme.fromNormalization (X.fromSpecStalk x)) := by
  let f := X.fromGenericPointScheme
  let g := X.fromSpecStalk x
  let T := Spec (X.presheaf.stalk x)
  let ξ := genericPoint T
  let p := pullback.snd f g
  have hξ : g ξ ∈ genericPoints X := (Flat.generalizingMap g).mapsTo_genericPoints g.continuous
    (by rw [genericPoints_eq_singleton]; rfl)
  -- The generic point `ξ` of `T` lies over a generic point of `X`, and `Spec k(T) ⟶ X` lifts to the
  -- generic-point scheme. This gives a section `s` of `p` over `Spec k(T)`.
  obtain ⟨y, hy⟩ : g ξ ∈ range f := X.range_fromGenericPointScheme ▸ hξ
  obtain ⟨t, ht⟩ := f.exists_comp_eq_fromSpecResidueField hy
  have := isIso_residue_of_isField (Y := T) (y := ξ) (Field.toIsField T.functionField)
  have hs : (inv (Spec.map (T.residue ξ)) ≫ Spec.map (g.residueFieldMap ξ) ≫ t) ≫ f =
      T.fromSpecStalk ξ ≫ g := by
    rw [Category.assoc, Category.assoc, ht, Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      IsIso.inv_comp_eq, Scheme.fromSpecResidueField, Category.assoc]
  let s : Spec T.functionField ⟶ pullback f g := pullback.lift _ _ hs
  -- Every point of the fibre product lies over `ξ`, and `p` is injective, so `s` is surjective.
  have hp (q : ↥(pullback f g)) : p q = ξ := by
    refine g.injective (TauCeti.mem_genericPoints_iff.mp ?_ _
      ((genericPoint_specializes (p q)).map g.continuous)).symm
    rw [← Hom.comp_apply, ← pullback.condition, Hom.comp_apply, ← range_fromGenericPointScheme]
    exact mem_range_self _
  have : IsDominant s := by
    obtain ⟨a⟩ : Nonempty (Spec T.functionField) := inferInstance
    exact ⟨Function.Surjective.denseRange fun q ↦ ⟨a, p.injective ((hp _).trans (hp q).symm)⟩⟩
  -- The fibre product has the local rings of the generic-point scheme, so it is reduced.
  have : IsReduced (pullback f g) := isReduced_pullback_fromSpecStalk f x
  have : IsIso p.fromNormalization :=
    p.isIso_fromNormalization_of_isDominant_section s (pullback.lift_snd _ _ _)
  exact f.isIso_pullbackSnd_fromNormalization_of_isIso g

/-- **Normalization changes nothing over the normal locus.** The normalization in the generic
residue fields is an isomorphism over every open `V` that is a normal scheme. -/
theorem le_isoLocus_fromNormalization_fromGenericPointScheme (V : X.Opens) [IsNormalScheme V] :
    V ≤ X.fromGenericPointScheme.fromNormalization.isoLocus := by
  let ν := X.fromGenericPointScheme.fromNormalization
  refine ν.le_isoLocus_iff.mpr
    (Hom.isIso_of_isIso_pullback_fromSpecStalk _ (ν ∣_ V).isClosedMap fun x ↦ ?_)
  obtain ⟨_, _⟩ := (V.ι.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion x).mpr
    (isNormalScheme_iff_forall_stalk.mp ‹_› x)
  have := X.isIso_pullbackSnd_fromNormalization_fromGenericPointScheme (V.ι x)
  -- The base change of `ν ∣_ V` to `Spec 𝒪_{V,x}` is a base change of `ν` along
  -- `Spec 𝒪_{V,x} ≅ Spec 𝒪_{X,x} ⟶ X`.
  have h := (IsPullback.of_hasPullback (ν ∣_ V) (V.toScheme.fromSpecStalk x)).paste_horiz
    (isPullback_morphismRestrict ν V).flip
  rw [← SpecMap_stalkMap_fromSpecStalk] at h
  exact (h.of_right' (.of_hasPullback ν (X.fromSpecStalk (V.ι x)))).isIso_snd_of_isIso

/-- **A normal scheme is its own normalization** in the residue fields at its generic points. -/
instance isIso_fromNormalization_fromGenericPointScheme [IsNormalScheme X] :
    IsIso X.fromGenericPointScheme.fromNormalization := by
  rw [← Hom.isoLocus_eq_top_iff, eq_top_iff]
  exact X.le_isoLocus_fromNormalization_fromGenericPointScheme ⊤

end QuasiCompact

/-- **Morphisms to schemes integral over the base extend from the generic fibre.** Let `Y` be a
normal scheme such that `Y.fromGenericPointScheme` is quasi-compact, for instance with finitely many
irreducible components or locally Noetherian, and let `s : S ⟶ Y` be smooth. A morphism to a scheme
`T` integral over `P`, defined on the fibres of `S` over the generic points of `Y` and lying over a
morphism `q : S ⟶ P`, extends uniquely to a morphism `S ⟶ T` over `q`. Indeed `S` is its own
normalization in these fibres, since normalization commutes with smooth base change, so
`Scheme.Hom.existsUnique_comp_eq_of_isIso_fromNormalization` applies. -/
theorem Hom.existsUnique_pullback_snd_fromGenericPointScheme_comp_eq {Y S T P : Scheme.{u}}
    [IsNormalScheme Y] [QuasiCompact Y.fromGenericPointScheme] (s : S ⟶ Y) [Smooth s] (t : T ⟶ P)
    [IsIntegralHom t] (q : S ⟶ P) (τ : pullback Y.fromGenericPointScheme s ⟶ T)
    (hτ : τ ≫ t = pullback.snd _ _ ≫ q) :
    ∃! β : S ⟶ T, β ≫ t = q ∧ pullback.snd Y.fromGenericPointScheme s ≫ β = τ := by
  let r := pullback.snd Y.fromGenericPointScheme s
  have hr : IsIso r.fromNormalization := by
    rw [← Hom.normalizationPullback_snd]
    infer_instance
  exact r.existsUnique_comp_eq_of_isIso_fromNormalization t q τ hτ

section LocallyNoetherian

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

/-- If a locally Noetherian scheme is locally of finite type over a universally Japanese ring, such
as a field, its normalization in the generic residue fields is finite. There may be infinitely many
components. -/
theorem isFinite_fromNormalization_fromGenericPointScheme_of_locallyOfFiniteType {R : Type u}
    [CommRing R] [TauCeti.Ring.IsUniversallyJapanese R] (g : X ⟶ Spec (.of R))
    [LocallyOfFiniteType g] :
    IsFinite X.fromGenericPointScheme.fromNormalization := by
  refine X.isFinite_fromNormalization_fromGenericPointScheme_of_isNagata fun U hU ↦ ?_
  let : Algebra R Γ(X, U) := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType R Γ(X, U) := g.finiteType_ΓSpecIso_inv_comp_appLE hU
  have := TauCeti.Ring.IsUniversallyJapanese.of_finiteType R Γ(X, U)
  have := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact TauCeti.Ring.IsUniversallyJapanese.isNagata

/-- **The normal locus.** If the normalization of a locally Noetherian scheme `X` in its generic
residue fields is finite, it is an isomorphism over a neighbourhood of `x` exactly when `X` is
normal at `x`. In particular the set of normal points of `X` is open. -/
theorem mem_isoLocus_fromNormalization_fromGenericPointScheme_iff
    [IsFinite X.fromGenericPointScheme.fromNormalization] {x : X} :
    x ∈ X.fromGenericPointScheme.fromNormalization.isoLocus ↔
      IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  let ν := X.fromGenericPointScheme.fromNormalization
  refine ⟨fun hx ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := ν.surjective x
    have := ν.isIso_stalkMap_of_mem_isoLocus hx
    let e := (asIso (ν.stalkMap y)).commRingCatIsoToRingEquiv
    exact ⟨e.toMulEquiv.isDomain _, .of_equiv e.symm⟩
  have := X.isIso_pullbackSnd_fromNormalization_fromGenericPointScheme x
  -- The section of `ν` over `Spec 𝒪_{X,x}` spreads out to a section `s` over an open `U`.
  obtain ⟨U, hxU, s, -, hs⟩ := spread_out_of_isGermInjective' (𝟙 X) ν
    (inv (pullback.snd ν (X.fromSpecStalk x)) ≫ pullback.fst ν (X.fromSpecStalk x))
    (by rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.comp_id])
  obtain ⟨V, hxV, hV⟩ := exists_opens_forall_genericPoints_specializes x
  let W := U ⊓ V
  let H := (isPullback_morphismRestrict ν W).flip
  let t := H.lift (X.homOfLE (inf_le_left : W ≤ U) ≫ s) (𝟙 W.toScheme) (by simp [W, hs])
  have ht : t ≫ ν ∣_ W = 𝟙 _ := H.lift_snd _ _ _
  -- `ν` is injective over the points specializing to `x`.
  have hinj {a b : ↥X.fromGenericPointScheme.normalization} (hab : ν a = ν b) (ha : ν a ⤳ x) :
      a = b := by
    obtain ⟨z, hz⟩ : ν a ∈ range (X.fromSpecStalk x) := by rwa [range_fromSpecStalk]
    obtain ⟨a', rfl, ha'⟩ := Pullback.exists_preimage_pullback a z hz.symm
    obtain ⟨b', rfl, hb'⟩ := Pullback.exists_preimage_pullback b z (hz.trans hab).symm
    rw [(pullback.snd ν (X.fromSpecStalk x)).injective (ha'.trans hb'.symm)]
  -- So `s` passes through every generic point of `ν⁻¹(W)`.
  have : IsDominant t := by
    refine ⟨(dense_iff_closure_eq.mpr genericPoints.closure).mono fun ζ hζ ↦
      ⟨(ν ∣_ W) ζ, (ν ⁻¹ᵁ W).ι.injective ?_⟩⟩
    have hι (z : (ν ⁻¹ᵁ W).toScheme) : ν ((ν ⁻¹ᵁ W).ι z) = W.ι ((ν ∣_ W) z) := by
      rw [← Hom.comp_apply, ← Hom.comp_apply, morphismRestrict_ι]
    have hνt (w : W.toScheme) : (ν ∣_ W) (t w) = w := by
      rw [← Hom.comp_apply, ht]
      simp
    refine hinj ?_ ?_
    · rw [hι, hι, hνt]
    · rw [hι, hνt]
      refine hV _ ?_ ((ν ∣_ W) ζ).property.2
      have hζ' := ((ν ⁻¹ᵁ W).ι.isOpenEmbedding.mem_genericPoints_iff ζ).mpr hζ
      have := (Hom.isMaximallyDominating_iff _).mp
        X.isMaximallyDominating_fromNormalization_fromGenericPointScheme _ hζ'
      exact hι ζ ▸ this
  exact ν.le_isoLocus_iff.mpr (isIso_of_isDominant_of_comp_eq_id ht) ⟨hxU, hxV⟩

/-- **Normalization is a modification.** If the normalization of a reduced locally Noetherian scheme
in its generic residue fields is finite, it is a modification. By
`TauCeti.AlgebraicGeometry.IsModification.witness_isoLocus` its iso locus is then a witness. -/
instance isModification_fromNormalization_fromGenericPointScheme [IsReduced X]
    [IsFinite X.fromGenericPointScheme.fromNormalization] :
    IsModification X.fromGenericPointScheme.fromNormalization := by
  let ν := X.fromGenericPointScheme.fromNormalization
  -- The iso locus contains the generic points, where the local rings are fields.
  have hgen : genericPoints X ⊆ ν.isoLocus := fun x hx ↦ by
    let := (isField_stalk_of_closure_mem_irreducibleComponents X x hx).toField
    exact X.mem_isoLocus_fromNormalization_fromGenericPointScheme_iff.mpr
      ⟨inferInstance, inferInstance⟩
  refine .of_witness ν (U := ν.isoLocus)
    ⟨(dense_iff_closure_eq.mpr genericPoints.closure).mono hgen,
      (dense_iff_closure_eq.mpr genericPoints.closure).mono fun y hy ↦ ?_, inferInstance⟩
  exact hgen ((Hom.isMaximallyDominating_iff _).mp
    X.isMaximallyDominating_fromNormalization_fromGenericPointScheme _ hy)

end LocallyNoetherian

end AlgebraicGeometry.Scheme
