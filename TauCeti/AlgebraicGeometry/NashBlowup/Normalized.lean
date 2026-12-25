/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Basic
public import TauCeti.AlgebraicGeometry.Normalization.GenericPoints
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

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
smooth locus of `X`.

The normalized Nash blowup is not the normalization of `X`. For the surface `y² = x²z` in
characteristic different from `2` the normalization of `X` is finite over `X`, while `(X*)^ν = X*`
has a projective line over the origin (Nobile, *Some properties of the Nash blowing-up*, Example 4).

## Main definitions

* `TauCeti.AlgebraicGeometry.normalizedNashBlowup R X d`: the normalized Nash blowup.
* `TauCeti.AlgebraicGeometry.normalizedNashBlowupToNashBlowup R X d`: the normalization map `η`.
* `TauCeti.AlgebraicGeometry.normalizedNashBlowupHom R X d`: the map `η ≫ ν` to `X`.

## Main results

* `TauCeti.AlgebraicGeometry.isNormalScheme_normalizedNashBlowup`: it is normal.
* `TauCeti.AlgebraicGeometry.isFinite_normalizedNashBlowupToNashBlowup`: over a Noetherian
  universally Japanese ring, such as a field, `η` is finite.
* `TauCeti.AlgebraicGeometry.mem_isoLocus_normalizedNashBlowupToNashBlowup_iff`: `η` is an
  isomorphism exactly over the normal locus of `X*`.
* `TauCeti.AlgebraicGeometry.isModification_normalizedNashBlowupToNashBlowup`: `η` is a
  modification.
* `TauCeti.AlgebraicGeometry.witness_normalizedNashBlowupHom` and
  `TauCeti.AlgebraicGeometry.isModification_normalizedNashBlowupHom`: over a field, for `X` pure of
  dimension `d` with dense smooth locus, `η ≫ ν` is a modification with witness the smooth locus of
  `X`.
* `TauCeti.AlgebraicGeometry.isIso_normalizedNashBlowupHom`: over a field, a scheme smooth of
  relative dimension `d` is its own normalized Nash blowup.
* `TauCeti.AlgebraicGeometry.isEmpty_normalizedNashBlowup`: in any other dimension the normalized
  Nash blowup of a smooth scheme is empty.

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

/-- The Nash blowup of a scheme locally of finite type over a Noetherian ring is locally
Noetherian. -/
instance isLocallyNoetherian_nashBlowup : IsLocallyNoetherian (nashBlowup R X d) :=
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  LocallyOfFiniteType.isLocallyNoetherian (nashBlowupHom R X d)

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

/-- The normalized Nash blowup is a normal scheme. -/
instance isNormalScheme_normalizedNashBlowup : IsNormalScheme (normalizedNashBlowup R X d) :=
  inferInstance

/-- The normalization map from the normalized Nash blowup to the Nash blowup is surjective. -/
instance surjective_normalizedNashBlowupToNashBlowup :
    Surjective (normalizedNashBlowupToNashBlowup R X d) :=
  inferInstance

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

/-- The map from the normalized Nash blowup to `X` is proper. -/
instance isProper_normalizedNashBlowupHom : IsProper (normalizedNashBlowupHom R X d) :=
  inferInstance

/-- The normalized Nash blowup is locally of finite type over the base. -/
instance locallyOfFiniteType_normalizedNashBlowup :
    LocallyOfFiniteType (normalizedNashBlowup R X d ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := normalizedNashBlowupHom R X d) (S := Spec (.of R))]
  infer_instance

variable {R X d} in
/-- **The normalization map is an isomorphism exactly over the normal locus of the Nash blowup.** -/
theorem mem_isoLocus_normalizedNashBlowupToNashBlowup_iff {x : nashBlowup R X d} :
    x ∈ (normalizedNashBlowupToNashBlowup R X d).isoLocus ↔
      IsDomain ((nashBlowup R X d).presheaf.stalk x) ∧
        IsIntegrallyClosed ((nashBlowup R X d).presheaf.stalk x) :=
  (nashBlowup R X d).mem_isoLocus_fromNormalization_fromGenericPointScheme_iff

/-- **The normalization map of the normalized Nash blowup is a modification.** In particular it maps
the irreducible components of the normalized Nash blowup bijectively onto those of the Nash blowup
(`TauCeti.AlgebraicGeometry.IsModification.bijOn_image_irreducibleComponents`). -/
instance isModification_normalizedNashBlowupToNashBlowup [IsReduced (nashBlowup R X d)] :
    IsModification (normalizedNashBlowupToNashBlowup R X d) :=
  inferInstance

end UniversallyJapanese

end Noetherian

section Field

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ}

/-- **The normalized Nash blowup of a smooth scheme.** If `X` is smooth of relative dimension `d`
over a field, its normalized Nash blowup in dimension `d` is `X`. -/
instance isIso_normalizedNashBlowupHom [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] :
    IsIso (normalizedNashBlowupHom k X d) := by
  have := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have := IsRegular.of_smooth (X ↘ Spec (.of k))
  have : IsNormalScheme (nashBlowup k X d) := .of_isOpenImmersion (nashBlowupHom k X d)
  infer_instance

variable (hd : IsPureDimensional d X) (hX : Dense ((X ↘ Spec (.of k)).smoothLocus : Set X))

include hd hX

/-- **The normalized Nash blowup is a modification** for `X` pure of dimension `d` over a field with
dense smooth locus. In particular it maps irreducible components bijectively onto irreducible
components (`TauCeti.AlgebraicGeometry.IsModification.bijOn_image_irreducibleComponents`). -/
theorem isModification_normalizedNashBlowupHom : IsModification (normalizedNashBlowupHom k X d) :=
  have := isModification_nashBlowupHom k hd hX
  have : IsReduced (smoothLocusOfDim k X d) :=
    ((smoothLocusOfDim k X d).toScheme ↘ Spec (.of k)).isReduced_of_smooth
  inferInstance

/-- **The normalized Nash blowup is an isomorphism over the smooth locus.** For `X` pure of
dimension `d` over a field with dense smooth locus `X_sm`, the map `η ≫ ν` is an isomorphism over
`X_sm`, and the preimage of `X_sm` is dense in the normalized Nash blowup. -/
theorem witness_normalizedNashBlowupHom :
    IsModification.Witness (normalizedNashBlowupHom k X d) (X ↘ Spec (.of k)).smoothLocus := by
  let V := (X ↘ Spec (.of k)).smoothLocus
  let W := nashBlowupHom k X d ⁻¹ᵁ V
  refine ⟨hX, (isModification_normalizedNashBlowupHom k hd hX).dense_preimage hX, ?_⟩
  have hν : IsIso (nashBlowupHom k X d ∣_ V) := (witness_nashBlowupHom k hd hX).isIso
  -- Over `X_sm` the Nash blowup is smooth, hence normal, so normalization does not change it.
  have := IsRegular.of_smooth (V.ι ≫ X ↘ Spec (.of k))
  have : IsNormalScheme W := .of_isOpenImmersion (nashBlowupHom k X d ∣_ V)
  have hη : IsIso (normalizedNashBlowupToNashBlowup k X d ∣_ W) :=
    (Scheme.Hom.le_isoLocus_iff _).mp
      ((nashBlowup k X d).le_isoLocus_fromNormalization_fromGenericPointScheme W)
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' hη hν

end Field

end

end TauCeti.AlgebraicGeometry
