/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RationalPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.FixedStalkMap
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Rational points over residue fields

A point `x` of a scheme `X` over a field `k` is a `κ(x)`-rational point of `X`: the canonical
morphism `Spec κ(x) ⟶ X` lies over `Spec k`. Equivalently, the base change `X ×_k κ(x)` has a
section over `Spec κ(x)`. This is how a point of `X` with finite separable residue field becomes a
rational point after a finite separable extension of `k`.

More generally, the field-valued points with image `x` over `Spec k` correspond to
`k`-algebra embeddings of `κ(x)` into the field of values.

## Main results

* `AlgebraicGeometry.Scheme.exists_section_pullback_residueField`: the base change of `X` to the
  residue field `κ(x)` of a point `x` has a section over `Spec κ(x)`.
* `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_and_isFinite_comp`: a point of a locally quasi-finite
  scheme over `k` with values in a field is defined over a finite extension of `k`.
* `AlgebraicGeometry.Scheme.residueFieldPointEquiv`: embeddings of `κ(x)` over `k` parameterize
  the points lying over `x`. Its inverse is characterized by
  `AlgebraicGeometry.Scheme.residueFieldPointEquiv_symm_eq_iff`.
* `AlgebraicGeometry.Scheme.algebraMap_residueField_bijective_of_section`: at a `k`-rational point,
  given by a section of the structure morphism, the residue field is `k`.
* `AlgebraicGeometry.Scheme.algebraMap_residueField_eq_residueFieldRingEquivOfSection_symm`: the
  algebra map `k → κ(x)` there is inverse to evaluation along the section.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

universe u

section Field

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- **A point is a rational point over its residue field.** For a point `x` of a scheme `X` over
`k`, the base change `X ×_k κ(x)` has a section over `Spec κ(x)`, induced by the canonical
morphism `Spec κ(x) ⟶ X`. -/
theorem exists_section_pullback_residueField (x : X) :
    ∃ s : Spec (.of (X.residueField x)) ⟶ pullback (X ↘ Spec (.of k))
        (Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField x)))),
      s ≫ pullback.snd _ _ = 𝟙 _ := by
  refine ⟨pullback.lift (X.fromSpecResidueField x) (𝟙 _) ?_, pullback.lift_snd _ _ _⟩
  rw [X.fromSpecResidueField_comp_over (k := k), Category.id_comp]

end Field

/-- **Field-valued points of locally quasi-finite schemes are defined over finite extensions.** A
morphism from the spectrum of a field `L` to a locally quasi-finite scheme over a field `k`, for
instance a finite one, factors through the spectrum of a finite extension of `k`: the residue field
of its image. -/
theorem Hom.exists_comp_eq_and_isFinite_comp {k L : Type u} [Field k] [Field L] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyQuasiFinite p] (σ : Spec (.of L) ⟶ X) :
    ∃ (F : Type u) (_ : Field F) (q : Spec (.of L) ⟶ Spec (.of F)) (j : Spec (.of F) ⟶ X),
      q ≫ j = σ ∧ IsFinite (j ≫ p) :=
  ⟨X.residueField (σ (IsLocalRing.closedPoint L)), inferInstance,
    Spec.map (X.descResidueField (stalkClosedPointTo σ)), X.fromSpecResidueField _,
    descResidueField_stalkClosedPointTo_fromSpecResidueField L X σ, .of_locallyQuasiFinite _⟩

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
  (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- The `k`-algebra embeddings of `κ(x)` into `L` correspond to the `L`-valued points over
`Spec k` with image `x`. This is the relative form of `Scheme.SpecToEquivOfField` at `x`. -/
noncomputable def residueFieldPointEquiv (x : X) :
    (X.residueField x →ₐ[k] L) ≃
      {p : {p : Spec (.of L) ⟶ X // p ≫ (X ↘ Spec (.of k)) = Spec.algebraMap k L} //
        p.val (IsLocalRing.closedPoint L) = x} := by
  have image (y : X) (p : Spec (.of L) ⟶ Spec (X.residueField y)) :
      (p ≫ X.fromSpecResidueField y) (IsLocalRing.closedPoint L) = y :=
    (Scheme.Hom.comp_apply p (X.fromSpecResidueField y) (IsLocalRing.closedPoint L)).trans
      (X.fromSpecResidueField_apply y (p (IsLocalRing.closedPoint L)))
  exact Spec.homEquivAlgHom.symm.trans <| Equiv.ofBijective
    (fun p ↦ ⟨⟨p.val ≫ X.fromSpecResidueField x, by
      rw [Category.assoc, X.fromSpecResidueField_comp_over (k := k)]
      exact p.property⟩, image x p.val⟩)
    ⟨fun p q h ↦ Subtype.ext <| (cancel_mono (X.fromSpecResidueField x)).mp
      (congrArg (fun z ↦ z.val.val) h), by
      rintro ⟨⟨p, hp⟩, hx⟩
      obtain ⟨⟨y, φ⟩, rfl⟩ := (X.SpecToEquivOfField L).symm.surjective p
      simp only [SpecToEquivOfField_symm_apply] at hp hx ⊢
      have hy := (image y (Spec.map φ)).symm.trans hx
      subst y
      refine ⟨⟨Spec.map φ, ?_⟩, rfl⟩
      rwa [Category.assoc, X.fromSpecResidueField_comp_over (k := k)] at hp⟩

/-- The point associated to an embedding of the residue field is obtained by precomposition
with its spectrum map. -/
@[simp]
theorem residueFieldPointEquiv_apply_val (x : X) (φ : X.residueField x →ₐ[k] L) :
    (X.residueFieldPointEquiv x φ).val.val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecResidueField x := by
  rw [residueFieldPointEquiv, Equiv.trans_apply]
  -- The forward function of `Equiv.ofBijective` composes with the residue-field map.
  -- The two subtype projections discard the proofs that the composite lies over the base and x.
  change (Spec.homEquivAlgHom.symm φ).val ≫ X.fromSpecResidueField x = _
  rw [Spec.homEquivAlgHom_symm_apply_val]

/-- The inverse sends a point over `x` to the embedding whose spectrum map induces that point. -/
@[simp]
theorem residueFieldPointEquiv_symm_eq_iff (x : X)
    (p : {p : {p : Spec (.of L) ⟶ X // p ≫ (X ↘ Spec (.of k)) = Spec.algebraMap k L} //
      p.val (IsLocalRing.closedPoint L) = x}) (φ : X.residueField x →ₐ[k] L) :
    (X.residueFieldPointEquiv x).symm p = φ ↔
      p.val.val = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecResidueField x := by
  rw [Equiv.symm_apply_eq, ← X.residueFieldPointEquiv_apply_val x φ]
  exact ⟨fun h ↦ congrArg (fun q ↦ q.val.val) h, fun h ↦ Subtype.ext (Subtype.ext h)⟩

section Section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {s : Spec (.of k) ⟶ X}

/-- At a rational point of a scheme over a field `k`, given by a section `s` of the structure
morphism, the algebra map from `k` to the residue field is inverse to evaluation along `s`. -/
theorem algebraMap_residueField_eq_residueFieldRingEquivOfSection_symm
    (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) (c : k) :
    algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk (s (IsLocalRing.closedPoint k)))) c =
      (TauCeti.AlgebraicGeometry.residueFieldRingEquivOfSection hs).symm c := by
  rw [RingEquiv.eq_symm_apply, TauCeti.AlgebraicGeometry.residueFieldRingEquivOfSection_apply,
    IsScalarTower.algebraMap_apply k (X.presheaf.stalk (s (IsLocalRing.closedPoint k)))]
  have h := congr($(residue_descResidueField (stalkClosedPointTo s))
    (algebraMap k (X.presheaf.stalk (s (IsLocalRing.closedPoint k))) c))
  rw [CommRingCat.comp_apply] at h
  -- `X.residue` is by definition the residue map of the stalk, which is its algebra map.
  exact h.trans (stalkClosedPointTo_algebraMap_of_section hs c)

/-- At a rational point `x` of a scheme over a field `k`, given by a section `s` of the structure
morphism, the residue field is `k`. -/
theorem algebraMap_residueField_bijective_of_section (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) {x : X}
    (hx : s (IsLocalRing.closedPoint k) = x) :
    Function.Bijective (algebraMap k (X.residueField x)) := by
  subst hx
  refine ⟨(algebraMap k _).injective, (X.algebraMap_residueField_surjective_iff k _).mpr ?_⟩
  rw [funext (algebraMap_residueField_eq_residueFieldRingEquivOfSection_symm hs)]
  exact (TauCeti.AlgebraicGeometry.residueFieldRingEquivOfSection hs).symm.surjective

end Section

end AlgebraicGeometry.Scheme
