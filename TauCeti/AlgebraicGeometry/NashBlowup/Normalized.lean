/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Setting
public import TauCeti.AlgebraicGeometry.Normalization.GenericPoints
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# The normalized Nash blowup

Let `X` be a scheme locally of finite type over a Noetherian ring `R` and `d` a natural number. The
**normalized Nash blowup** `(X*)^ν` of `X` in dimension `d` is the normalization of the Nash blowup
`X*` of `X` in dimension `d`. The normalization is Mathlib's relative normalization
`AlgebraicGeometry.Scheme.Hom.normalization` in the residue fields of the generic points of the
irreducible components of `X*`. It comes with the normalization map `η : (X*)^ν ⟶ X*`, and with the
composite `η ≫ ν : (X*)^ν ⟶ X` of `η` and the projection `ν` of the Nash blowup.

The main case is a reduced scheme `X`, separated and of finite type over a field `k`, pure of
dimension `d` and with dense smooth locus. Then `(X*)^ν` is normal, separated and of finite type
over `k`, the map `η` is finite, and `η ≫ ν` is a modification which is an isomorphism over the
smooth locus of `X`. Moreover `(X*)^ν` is again pure of dimension `d` with dense smooth locus, so
the construction can be iterated. This last statement needs no hypothesis on `X` beyond being
locally of finite type over `k`.

The normalized Nash blowup is not the normalization of `X`. For the surface `y² = x²z` in
characteristic different from `2` the normalization of `X` is finite over `X`, while `(X*)^ν = X*`
has a projective line over the origin (Nobile, *Some properties of the Nash blowing-up*, Example 4).

## Main definitions

* `TauCeti.AlgebraicGeometry.normalizedNashBlowup R X d`: the normalized Nash blowup.
* `TauCeti.AlgebraicGeometry.normalizedNashBlowupToNashBlowup R X d`: the normalization map `η`.
* `TauCeti.AlgebraicGeometry.normalizedNashBlowupHom R X d`: the map `η ≫ ν` to `X`.

## Main results

* `TauCeti.AlgebraicGeometry.isFinite_normalizedNashBlowupToNashBlowup`: over a Noetherian
  universally Japanese ring, such as a field, `η` is finite.
* `preimage_smoothLocusOfDim_le_isoLocus_normalizedNashBlowupToNashBlowup`: over a normal
  Noetherian ring, `η` is an isomorphism over the preimage in `X*` of the locus where `X` is smooth
  of relative dimension `d`.
* `TauCeti.AlgebraicGeometry.isIso_morphismRestrict_normalizedNashBlowupHom`: over a normal
  Noetherian ring, `η ≫ ν` is an isomorphism over that locus.
* `TauCeti.AlgebraicGeometry.witness_normalizedNashBlowupToNashBlowup`: over a field, for `X` pure
  of dimension `d` with dense smooth locus `X_sm`, `η` is an isomorphism over the dense open
  `ν⁻¹(X_sm)`, whose preimage in `(X*)^ν` is dense.
* `TauCeti.AlgebraicGeometry.witness_normalizedNashBlowupHom` and
  `TauCeti.AlgebraicGeometry.isModification_normalizedNashBlowupHom`: if the smooth locus of
  dimension `d` of `X` is dense, `η ≫ ν` is a modification. Over a field, for `X` pure of dimension
  `d` with dense smooth locus, the smooth locus of `X` is a witness.
* `TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_normalizedNashBlowup`: over a normal Noetherian
  universally Japanese ring, the smooth locus of dimension `d` of `(X*)^ν` is dense.
* `TauCeti.AlgebraicGeometry.isPureDimensional_normalizedNashBlowup`: over a field, `(X*)^ν` is pure
  of dimension `d`.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_normalizedNashBlowup`: the normalized Nash
  blowup in dimension `d` of a smooth scheme is smooth of relative dimension `d`.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_one_normalizedNashBlowup`: over a perfect
  field, the normalized Nash blowup in dimension `1` is smooth.
* `TauCeti.AlgebraicGeometry.isIso_normalizedNashBlowupHom`: over a normal Noetherian ring, such
  as a field, a scheme smooth of relative dimension `d` is its own normalized Nash blowup.
* `TauCeti.AlgebraicGeometry.isEmpty_normalizedNashBlowup`: in any other dimension the normalized
  Nash blowup of a smooth scheme is empty.

The definitions are abbreviations, so the general results on normalization in the generic residue
fields apply to them. By instance search `(X*)^ν` is normal, `η` is surjective, and over a
Noetherian universally Japanese ring `η ≫ ν` is proper and `η` is a modification if `X*` is reduced.
Over such a ring `η` is an isomorphism exactly over the normal locus of `X*`, by
`AlgebraicGeometry.Scheme.mem_isoLocus_fromNormalization_fromGenericPointScheme_iff`.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305.
* G. González-Sprinberg, *Résolution de Nash des points doubles rationnels*, Ann. Inst. Fourier
  32 (1982), 111–178, Introduction.
* [Stacks Project, Definition 29.55.1](https://stacks.math.columbia.edu/tag/035N), for the
  normalization.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Noetherian

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [LocallyOfFiniteType (X ↘ Spec (.of R))] (d : ℕ)

/-- The **normalized Nash blowup** `(X*)^ν` in dimension `d` of a scheme `X` locally of finite type
over a Noetherian ring: the normalization of the Nash blowup `X*` in the residue fields of the
generic points of its irreducible components. -/
abbrev normalizedNashBlowup : Scheme.{u} :=
  (nashBlowup R X d).fromGenericPointScheme.normalization

/-- The normalization map `η : (X*)^ν ⟶ X*` from the normalized Nash blowup to the Nash blowup. -/
abbrev normalizedNashBlowupToNashBlowup : normalizedNashBlowup R X d ⟶ nashBlowup R X d :=
  (nashBlowup R X d).fromGenericPointScheme.fromNormalization

/-- The map `η ≫ ν : (X*)^ν ⟶ X` from the normalized Nash blowup to `X`: the normalization map `η`
followed by the projection of the Nash blowup. -/
abbrev normalizedNashBlowupHom : normalizedNashBlowup R X d ⟶ X :=
  normalizedNashBlowupToNashBlowup R X d ≫ nashBlowupHom R X d

/-- The normalized Nash blowup of a scheme separated over the base is separated over the base. -/
instance isSeparated_normalizedNashBlowup [IsSeparated (X ↘ Spec (.of R))] :
    IsSeparated (normalizedNashBlowup R X d ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := normalizedNashBlowupHom R X d) (S := Spec (.of R))]
  infer_instance

/-- The normalized Nash blowup of a scheme quasi-compact over the base is quasi-compact over the
base. -/
instance quasiCompact_normalizedNashBlowup [QuasiCompact (X ↘ Spec (.of R))] :
    QuasiCompact (normalizedNashBlowup R X d ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := normalizedNashBlowupHom R X d) (S := Spec (.of R))]
  infer_instance

/-- **The normalization map is an isomorphism over the smooth locus of dimension `d`**, over a
normal Noetherian ring such as a field. Over the locus `X_sm^{(d)}` where `X` is smooth of relative
dimension `d`, the Nash blowup is `X`, which is normal there. -/
theorem preimage_smoothLocusOfDim_le_isoLocus_normalizedNashBlowupToNashBlowup
    [IsNormalScheme (Spec (.of R))] :
    nashBlowupHom R X d ⁻¹ᵁ smoothLocusOfDim R X d ≤
      (normalizedNashBlowupToNashBlowup R X d).isoLocus := by
  let V := smoothLocusOfDim R X d
  have : IsNormalScheme V := .of_smooth (V.toScheme ↘ Spec (.of R))
  have : IsNormalScheme (nashBlowupHom R X d ⁻¹ᵁ V) :=
    .of_isOpenImmersion (nashBlowupHom R X d ∣_ V)
  exact (nashBlowup R X d).le_isoLocus_fromNormalization_fromGenericPointScheme _

/-- Over a normal Noetherian ring such as a field, the map `η ≫ ν` from the normalized Nash blowup
to `X` is an isomorphism over the locus where `X` is smooth of relative dimension `d`. -/
instance isIso_morphismRestrict_normalizedNashBlowupHom [IsNormalScheme (Spec (.of R))] :
    IsIso (normalizedNashBlowupHom R X d ∣_ smoothLocusOfDim R X d) := by
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' ((Scheme.Hom.le_isoLocus_iff _).mp
    (preimage_smoothLocusOfDim_le_isoLocus_normalizedNashBlowupToNashBlowup R X d)) inferInstance

/-- **The normalized Nash blowup of a smooth scheme.** If `X` is smooth of relative dimension `d`
over a normal Noetherian ring, such as a field, its normalized Nash blowup in dimension `d` is
`X`. -/
instance isIso_normalizedNashBlowupHom [IsNormalScheme (Spec (.of R))]
    [SmoothOfRelativeDimension d (X ↘ Spec (.of R))] : IsIso (normalizedNashBlowupHom R X d) := by
  have := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of R))
  have : IsNormalScheme X := .of_smooth (X ↘ Spec (.of R))
  have : IsNormalScheme (nashBlowup R X d) := .of_isOpenImmersion (nashBlowupHom R X d)
  infer_instance

/-- **The normalized Nash blowup in dimension `d` of a smooth scheme is smooth of relative dimension
`d`**, over a normal Noetherian ring such as a field. The scheme may have components of other
dimensions, which are discarded. -/
theorem smoothOfRelativeDimension_normalizedNashBlowup [IsNormalScheme (Spec (.of R))]
    [Smooth (X ↘ Spec (.of R))] :
    SmoothOfRelativeDimension d (normalizedNashBlowup R X d ↘ Spec (.of R)) := by
  have := smoothOfRelativeDimension_nashBlowup R X d
  have := SmoothOfRelativeDimension.smooth d (nashBlowup R X d ↘ Spec (.of R))
  have : IsNormalScheme (nashBlowup R X d) := .of_smooth (nashBlowup R X d ↘ Spec (.of R))
  rwa [← HomIsOver.comp_over (f := normalizedNashBlowupToNashBlowup R X d) (S := Spec (.of R)),
    MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension d)]

/-- If `X` is smooth of relative dimension `e ≠ d`, its normalized Nash blowup in dimension `d` is
empty. -/
theorem isEmpty_normalizedNashBlowup {e : ℕ} [SmoothOfRelativeDimension e (X ↘ Spec (.of R))]
    (h : d ≠ e) : IsEmpty (normalizedNashBlowup R X d) :=
  have := isEmpty_nashBlowup R X d h
  Function.isEmpty (normalizedNashBlowupToNashBlowup R X d)

section UniversallyJapanese

variable [Ring.IsUniversallyJapanese R]

/-- **The normalization map of the normalized Nash blowup is finite**, over a Noetherian universally
Japanese ring such as a field. -/
instance isFinite_normalizedNashBlowupToNashBlowup :
    IsFinite (normalizedNashBlowupToNashBlowup R X d) :=
  (nashBlowup R X d).isFinite_fromNormalization_fromGenericPointScheme_of_locallyOfFiniteType
    (nashBlowupHom R X d ≫ X ↘ Spec (.of R))

/-- The normalized Nash blowup is locally of finite type over the base. -/
instance locallyOfFiniteType_normalizedNashBlowup :
    LocallyOfFiniteType (normalizedNashBlowup R X d ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := normalizedNashBlowupHom R X d) (S := Spec (.of R))]
  infer_instance

variable {R X d} in
/-- **The normalized Nash blowup is a modification** of `X` when the smooth locus of dimension `d`
is dense in `X`. Over a field this means that `X` is pure of dimension `d` with dense smooth locus
(`TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_iff`). In particular the map then sends
irreducible components bijectively onto irreducible components
(`TauCeti.AlgebraicGeometry.IsModification.bijOn_image_irreducibleComponents`). -/
theorem isModification_normalizedNashBlowupHom [_root_.IsReduced R]
    (h : Dense (smoothLocusOfDim R X d : Set X)) : IsModification (normalizedNashBlowupHom R X d) :=
  have := isModification_nashBlowupHom h
  inferInstance

/-- **The normalized Nash blowup in dimension `d` has dense smooth locus of dimension `d`**, over a
normal Noetherian universally Japanese ring such as a field. Nothing is assumed on the smooth locus
of `X`: if it has no point of dimension `d`, then the normalized Nash blowup is empty. -/
theorem dense_smoothLocusOfDim_normalizedNashBlowup [IsNormalScheme (Spec (.of R))] :
    Dense (smoothLocusOfDim R (normalizedNashBlowup R X d) d :
      Set (normalizedNashBlowup R X d)) := by
  have : _root_.IsReduced R := (affine_isReduced_iff (.of R)).mp inferInstance
  have hη : IsModification (normalizedNashBlowupToNashBlowup R X d) := inferInstance
  -- The preimage of `X_sm^{(d)}` is dense in `X*`, hence in `(X*)^ν`.
  exact (hη.dense_preimage (Scheme.Modules.dense_preimage_nashModificationToBase _ _ _ _ _)).mono
    (preimage_le_smoothLocusOfDim (normalizedNashBlowupHom R X d) le_rfl)

/-- **The normalized Nash blowup has dense smooth locus.** -/
theorem dense_smoothLocus_normalizedNashBlowup [IsNormalScheme (Spec (.of R))] :
    Dense ((normalizedNashBlowup R X d ↘ Spec (.of R)).smoothLocus :
      Set (normalizedNashBlowup R X d)) :=
  (dense_smoothLocusOfDim_normalizedNashBlowup R X d).mono (smoothLocusOfDim_le_smoothLocus R _ d)

end UniversallyJapanese

end Noetherian

section Field

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ}

variable (X d) in
/-- **The normalized Nash blowup in dimension `d` is pure of dimension `d`**, whether or not `X` is:
the components of `X` of other dimensions are discarded. -/
theorem isPureDimensional_normalizedNashBlowup : IsPureDimensional d (normalizedNashBlowup k X d) :=
  isPureDimensional_of_dense_smoothLocusOfDim (dense_smoothLocusOfDim_normalizedNashBlowup k X d)

variable (X) in
/-- **The normalized Nash blowup in dimension `1` is smooth** over a perfect field: it is normal of
dimension at most `1`, hence regular. -/
theorem smoothOfRelativeDimension_one_normalizedNashBlowup [PerfectField k] :
    SmoothOfRelativeDimension 1 (normalizedNashBlowup k X 1 ↘ Spec (.of k)) := by
  have hd := isPureDimensional_normalizedNashBlowup k X 1
  have := LocallyOfFiniteType.isLocallyNoetherian (normalizedNashBlowup k X 1 ↘ Spec (.of k))
  have : IsRegular (normalizedNashBlowup k X 1) := by
    refine .of_isNormalScheme_of_topologicalKrullDim_le_one ?_
    rw [topologicalKrullDim_eq_iSup_irreducibleComponents]
    exact iSup_le fun Z ↦ by exact_mod_cast (isPureDimensional_iff.mp hd Z.val Z.property).le
  have := (normalizedNashBlowup k X 1 ↘ Spec (.of k)).smooth_of_isRegularLocalRing_stalk
  exact smoothOfRelativeDimension_of_isPureDimensional k hd

variable (hd : IsPureDimensional d X) (hX : Dense ((X ↘ Spec (.of k)).smoothLocus : Set X))

include hd hX

/-- **The normalization map is an isomorphism over the preimage of the smooth locus.** For `X` pure
of dimension `d` over a field with dense smooth locus `X_sm`, the open `ν⁻¹(X_sm)` of the Nash
blowup is dense, `η` is an isomorphism over it, and its preimage in the normalized Nash blowup is
dense. -/
theorem witness_normalizedNashBlowupToNashBlowup :
    IsModification.Witness (normalizedNashBlowupToNashBlowup k X d)
      (nashBlowupHom k X d ⁻¹ᵁ (X ↘ Spec (.of k)).smoothLocus) := by
  have : IsReduced (smoothLocusOfDim k X d) :=
    ((smoothLocusOfDim k X d).toScheme ↘ Spec (.of k)).isReduced_of_smooth
  have hη : IsModification (normalizedNashBlowupToNashBlowup k X d) := inferInstance
  have hd' := (witness_nashBlowupHom k hd hX).dense_preimage
  refine ⟨hd', hη.dense_preimage hd', (Scheme.Hom.le_isoLocus_iff _).mp ?_⟩
  rw [← smoothLocusOfDim_eq_smoothLocus hd]
  exact preimage_smoothLocusOfDim_le_isoLocus_normalizedNashBlowupToNashBlowup k X d

/-- **The normalized Nash blowup is an isomorphism over the smooth locus.** For `X` pure of
dimension `d` over a field with dense smooth locus `X_sm`, the map `η ≫ ν` is an isomorphism over
`X_sm`, and the preimage of `X_sm` is dense in the normalized Nash blowup. -/
theorem witness_normalizedNashBlowupHom :
    IsModification.Witness (normalizedNashBlowupHom k X d) (X ↘ Spec (.of k)).smoothLocus := by
  have hη := witness_normalizedNashBlowupToNashBlowup k hd hX
  refine ⟨hX, by simpa only [Scheme.Hom.comp_preimage] using hη.dense_preimage, ?_⟩
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' hη.isIso (witness_nashBlowupHom k hd hX).isIso

end Field

end

end TauCeti.AlgebraicGeometry
