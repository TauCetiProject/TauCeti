/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.Topology.NoetherianSpace.Decomposition

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.Topology.Sober

/-!
# The scheme of generic points

For an arbitrary scheme, its scheme of generic points is the disjoint union of the spectra of
the residue fields at its component-generic points. Its structural morphism is a dominant
monomorphism, and the pullback along a morphism has image the points mapping to component-generic
points. The generic-point scheme is normal and discrete, and for an irreducible scheme it is
integral with a single point. When the structural morphism is
quasi-compact, it is affine, so we can take the relative normalization in these residue fields.
This holds when the scheme has finitely many irreducible components, and when it is locally
Noetherian.

This construction follows M. Temkin, *Tame distillation and desingularization by
p-alterations* (2017), §4.1.1, using Mathlib's `genericPoints`, scheme coproducts, and canonical
morphisms from spectra of residue fields.

## Main results

* `AlgebraicGeometry.Scheme.genericPointScheme`: the disjoint union of the residue-field
  spectra at the component-generic points of an arbitrary scheme.
* `AlgebraicGeometry.Scheme.fromGenericPointScheme`: its dominant monomorphism to the scheme.
* `AlgebraicGeometry.Scheme.quasiCompact_fromGenericPointScheme`: quasi-compactness over a
  locally Noetherian scheme.
* `AlgebraicGeometry.Scheme.isAffineHom_fromGenericPointScheme`: the structural morphism is affine
  as soon as it is quasi-compact.
* `AlgebraicGeometry.Scheme.Hom.range_pullback_fst_fromGenericPointScheme`: the first projection
  from its pullback has image the points mapping to component-generic points.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set

namespace AlgebraicGeometry

universe u

namespace Scheme

/-- The disjoint union of the spectra of the residue fields at the component-generic points. -/
noncomputable abbrev genericPointScheme (X : Scheme.{u}) : Scheme.{u} :=
  ∐ fun x : genericPoints X ↦ Spec (X.residueField x)

/-- For an irreducible scheme, each generic-point summand is the whole generic-point scheme. -/
instance (X : Scheme.{u}) [IrreducibleSpace X] (x : genericPoints X) :
    IsIso (Sigma.ι (fun x : genericPoints X ↦ Spec (X.residueField x)) x) := by
  have : Subsingleton (genericPoints X) := by
    rw [genericPoints_eq_singleton]
    infer_instance
  let : Unique (genericPoints X) := uniqueOfSubsingleton x
  rw [Subsingleton.elim x default, ← coproductUniqueIso_inv]
  infer_instance

/-- The generic-point scheme of an irreducible scheme is integral, being the spectrum of a field. -/
instance (X : Scheme.{u}) [IrreducibleSpace X] : IsIntegral X.genericPointScheme :=
  let η : genericPoints X := ⟨genericPoint X, by simp [genericPoints_eq_singleton]⟩
  .of_isIso (Sigma.ι (fun x : genericPoints X ↦ Spec (X.residueField x)) η)

/-- The canonical morphism from the scheme of generic points to the original scheme. -/
noncomputable def fromGenericPointScheme (X : Scheme.{u}) : X.genericPointScheme ⟶ X :=
  Sigma.desc fun x ↦ X.fromSpecResidueField x

/-- On each component the structural morphism is the canonical residue-field morphism. -/
@[reassoc (attr := simp)]
theorem ι_fromGenericPointScheme (X : Scheme.{u}) (x : genericPoints X) :
    Sigma.ι (fun x : genericPoints X ↦ Spec (X.residueField x)) x ≫
      X.fromGenericPointScheme = X.fromSpecResidueField x := by
  unfold fromGenericPointScheme
  exact Sigma.ι_comp_desc _ x

/-- Every point of a residue-field component maps to its indexing generic point. -/
@[simp]
theorem fromGenericPointScheme_ι_apply (X : Scheme.{u})
    (x : genericPoints X) (t : Spec (X.residueField x)) :
    X.fromGenericPointScheme
      (Sigma.ι (fun x : genericPoints X ↦ Spec (X.residueField x)) x t) = x := by
  rw [← Hom.comp_apply, ι_fromGenericPointScheme, fromSpecResidueField_apply]

private theorem fromGenericPointScheme_comp_sigmaMk (X : Scheme.{u}) :
    ⇑X.fromGenericPointScheme ∘ sigmaMk _ =
      Subtype.val ∘ (Sigma.fst : (Σ x : genericPoints X, Spec (X.residueField x)) → _) := by
  funext ⟨x, t⟩
  simp

/-- The image of the scheme of generic points is precisely the set of component-generic points. -/
@[simp]
theorem range_fromGenericPointScheme (X : Scheme.{u}) :
    range X.fromGenericPointScheme = genericPoints X := by
  rw [← (sigmaMk _).surjective.range_comp (⇑X.fromGenericPointScheme),
    fromGenericPointScheme_comp_sigmaMk, Sigma.fst_surjective.range_comp, Subtype.range_val]

/-- On stalks the structural map is the quotient onto the residue field. -/
instance (X : Scheme.{u}) : SurjectiveOnStalks X.fromGenericPointScheme :=
  IsZariskiLocalAtSource.sigmaDesc (P := @SurjectiveOnStalks) fun _ ↦ inferInstance

/-- The structural morphism from the scheme of generic points is a monomorphism. -/
instance (X : Scheme.{u}) : Mono X.fromGenericPointScheme := by
  apply SurjectiveOnStalks.mono_of_injective
  apply Function.Injective.of_comp_right (g := sigmaMk _) _ (sigmaMk _).surjective
  rw [fromGenericPointScheme_comp_sigmaMk]
  exact Subtype.val_injective.comp Sigma.fst_injective

open TauCeti.AlgebraicGeometry in
/-- The scheme of generic points is normal, being a disjoint union of spectra of fields. -/
instance (X : Scheme.{u}) : IsNormalScheme X.genericPointScheme :=
  (isNormalScheme_iff_openCover (sigmaOpenCover fun x : genericPoints X ↦
    Spec (X.residueField x))).mpr fun (x : genericPoints X) ↦
      inferInstanceAs (IsNormalScheme (Spec (X.residueField x)))

/-- The generic-point scheme has the discrete topology, even with infinitely many components. -/
instance (X : Scheme.{u}) : DiscreteTopology X.genericPointScheme :=
  (sigmaMk _).discreteTopology

/-- The generic-point scheme of an irreducible scheme has a single point. -/
instance (X : Scheme.{u}) [IrreducibleSpace X] : Subsingleton X.genericPointScheme :=
  subsingleton_of_preconnected_totallyDisconnected

/-- A scheme with finitely many irreducible components has a finite generic-point scheme
as a space. -/
instance (X : Scheme.{u}) [Finite (irreducibleComponents X)] : Finite X.genericPointScheme := by
  have : Finite (genericPoints X) :=
    (genericPoints.finite (finite_coe_iff.mp inferInstance)).to_subtype
  exact Finite.of_surjective _ (sigmaMk _).surjective

/-- If the generic-point morphism is quasi-compact, it is affine: the preimage of an affine open is
quasi-compact and discrete, hence a finite discrete scheme. -/
theorem isAffineHom_fromGenericPointScheme (X : Scheme.{u})
    [QuasiCompact X.fromGenericPointScheme] : IsAffineHom X.fromGenericPointScheme where
  isAffine_preimage U hU := by
    let V := X.fromGenericPointScheme ⁻¹ᵁ U
    have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp
      (X.fromGenericPointScheme.isCompact_preimage hU.isCompact)
    have : DiscreteTopology V.toScheme := V.ι.isOpenEmbedding.discreteTopology
    have : Finite V.toScheme := finite_of_compact_of_discrete
    exact inferInstanceAs (IsAffine V.toScheme)

/-- With finitely many components the generic-point morphism is affine. -/
instance (X : Scheme.{u}) [Finite (irreducibleComponents X)] :
    IsAffineHom X.fromGenericPointScheme :=
  have : QuasiCompact X.fromGenericPointScheme := ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩
  X.isAffineHom_fromGenericPointScheme

/-- The scheme of generic points has dense image in the original scheme. -/
instance (X : Scheme.{u}) : IsDominant X.fromGenericPointScheme := by
  rw [isDominant_iff, DenseRange, range_fromGenericPointScheme, dense_iff_closure_eq]
  exact genericPoints.closure

/-- The map from the scheme of generic points of a locally Noetherian scheme is
quasi-compact: each affine open meets only finitely many generic points. -/
instance quasiCompact_fromGenericPointScheme (P : Scheme.{u}) [IsLocallyNoetherian P] :
    QuasiCompact P.fromGenericPointScheme := by
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro U hU
  have : IsNoetherianRing Γ(P, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  have hfinite : (genericPoints U).Finite := genericPoints.finite
    NoetherianSpace.finite_irreducibleComponents
  have hpre : (P.fromGenericPointScheme ⁻¹' (genericPoints P ∩ (U : Set P))) =
      (P.fromGenericPointScheme ⁻¹' (U : Set P)) := by
    rw [← Scheme.range_fromGenericPointScheme, Set.preimage_range_inter]
  have hf := (hfinite.image (Subtype.val : U → P))
  have hset : (Subtype.val : U → P) '' genericPoints U = genericPoints P ∩ (U : Set P) := by
    have hj : Topology.IsOpenEmbedding (Subtype.val : ↥(U : Set P) → P) :=
      U.isOpen.isOpenEmbedding_subtypeVal
    have hr : range (Subtype.val : ↥(U : Set P) → P) = (U : Set P) := Subtype.range_coe
    rw [← hr]
    exact hj.image_genericPoints
  rw [hset] at hf
  exact (hpre ▸ hf.preimage P.fromGenericPointScheme.injective.injOn).isCompact

/-- The generic-point morphism of a locally Noetherian scheme is affine, even with infinitely many
components. -/
instance isAffineHom_fromGenericPointScheme_of_isLocallyNoetherian (X : Scheme.{u})
    [IsLocallyNoetherian X] : IsAffineHom X.fromGenericPointScheme :=
  X.isAffineHom_fromGenericPointScheme

end Scheme

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}}

/-- The actual pullback of the target's generic-point scheme has as image the points lying
over component-generic points. -/
@[simp]
theorem range_pullback_fst_fromGenericPointScheme (f : X ⟶ Y) :
    range (pullback.fst f Y.fromGenericPointScheme) = f ⁻¹' genericPoints Y := by
  rw [Scheme.Pullback.range_fst, Scheme.range_fromGenericPointScheme]

end AlgebraicGeometry.Scheme.Hom
