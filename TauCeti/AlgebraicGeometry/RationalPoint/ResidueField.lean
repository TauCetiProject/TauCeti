/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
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
* `AlgebraicGeometry.Scheme.residueFieldPointEquiv`: embeddings of `κ(x)` over `k` parameterize
  the points lying over `x`. Its inverse is characterized by
  `AlgebraicGeometry.Scheme.residueFieldPointEquiv_symm_eq_iff`.
* `AlgebraicGeometry.Scheme.algebraMap_residueField_surjective_of_section`: at a `k`-rational point,
  the residue field is `k`.
* `AlgHom.algebraMap_residueField_kernelPoint_surjective`: the residue field of `Spec A` at the
  rational point given by an augmentation `A →ₐ[k] k` is `k`.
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

/-- At a rational point of a scheme over a field `k`, given by a section `p` of the structure
morphism, the residue field is `k`. -/
theorem algebraMap_residueField_surjective_of_section {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {p : Spec (.of k) ⟶ X} (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 _) {x : X}
    (hx : p (IsLocalRing.closedPoint k) = x) :
    Function.Surjective (algebraMap k (X.residueField x)) := by
  let φ := (X.residueFieldPointEquiv x).symm ⟨⟨p, hp.trans (Spec.map_id _).symm⟩, hx⟩
  exact fun a ↦ ⟨φ a, φ.toRingHom.injective (φ.commutes (φ a))⟩

/-- The residue field of `Spec A` at the rational point `ρ` is `k`. -/
theorem _root_.AlgHom.algebraMap_residueField_kernelPoint_surjective {k A : Type u} [Field k]
    [CommRing A] [Algebra k A] (ρ : A →ₐ[k] k) :
    Function.Surjective (algebraMap k ((Spec (.of A)).residueField ρ.kernelPoint)) := by
  refine algebraMap_residueField_surjective_of_section
    (p := Spec.map (CommRingCat.ofHom (ρ : A →+* k))) ?_ ?_
  · rw [specOverSpec_over]
    exact ρ.specSplitEpi_section ▸ ρ.specSplitEpi.id
  · refine PrimeSpectrum.ext ?_
    rw [AlgHom.kernelPoint_asIdeal, RingHom.ker, ← IsLocalRing.maximalIdeal_eq_bot]
    -- `Spec.map` of a ring homomorphism is contraction of prime ideals, by definition.
    rfl

end AlgebraicGeometry.Scheme
