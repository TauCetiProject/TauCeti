/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Affine invariant quotients

For a monoid acting on a commutative ring `A`, the affine invariant quotient is `Spec (Aᴳ)`,
with projection induced by the inclusion of the fixed subring.
This file proves its universal property for affine target schemes. For group actions,
the contravariant spectrum maps are isomorphisms and act on prime ideals by the inverse element.

The universal property for affine targets requires only a monoid action. This file does not
construct the fppf sheaf quotient or prove the universal property for non-affine targets.
The finite-group properties of the projection are developed in
`TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Affine`.

## Main definitions

* `quotient`: the spectrum of the fixed subring.
* `projection`: the invariant-spectrum projection.
* `specComap`: the contravariant spectrum map of an action element.
* `CategoryTheory.IsPullback.baseChangeSpecComap`: the endomorphism `id × specComap A G g` of a
  base change `X ×_R Spec A`.
* `specAction`: for a group action, the induced action on `Spec A` by automorphisms.
* `actionMap`: the action graphs mapped into the kernel pair of the quotient projection.
* `desc`: descent of an invariant morphism to an affine target.

## Main results

* `existsUnique_desc` and `hom_ext`: the affine-target universal property.
* `projection_specAlgebraMap`: the projection lies over every invariant base ring.
* `specComap_specAlgebraMap`: so do the contravariant spectrum maps of the action.
* `specComap_algEquiv`: for the action of the automorphisms of an algebra, `specComap` is `Spec`.
* `specComap_base_apply`: the point map of a group element is the inverse spectrum action.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé V, §1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped Pointwise

namespace TauCeti.AffineInvariantQuotient

universe u v

section Monoid

variable (A : Type u) (G : Type v) [CommRing A] [Monoid G] [MulSemiringAction G A]

/-- The spectrum of the fixed subring, the affine invariant quotient of `Spec A`. -/
noncomputable abbrev quotient : Scheme.{u} :=
  Spec (CommRingCat.of (FixedPoints.subring A G))

/-- The quotient projection, induced by the inclusion of invariant functions. -/
noncomputable def projection : Spec (CommRingCat.of A) ⟶ quotient A G :=
  Spec.algebraMap (FixedPoints.subring A G) A

/-- The defining equation for the quotient projection. -/
theorem projection_def : projection A G = Spec.algebraMap (FixedPoints.subring A G) A := (rfl)

/-- The projection contracts prime ideals to the fixed subring. -/
@[simp]
theorem projection_base_apply (x : PrimeSpectrum A) :
    (projection A G).base x = PrimeSpectrum.comap (algebraMap (FixedPoints.subring A G) A) x := by
  rw [projection_def]
  exact Spec.map_apply (CommRingCat.ofHom (algebraMap (FixedPoints.subring A G) A)) x

/-- The quotient projection lies over every invariant base ring. -/
@[simp, reassoc]
theorem projection_specAlgebraMap (R : Type u) [CommRing R] [Algebra R A]
    [SMulCommClass G R A] :
    projection A G ≫ Spec.algebraMap R (FixedPoints.subalgebra R A G) =
      Spec.algebraMap R A := by
  rw [projection_def]
  exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R (FixedPoints.subalgebra R A G)))
    (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra R A G) A))).symm.trans (by
      rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])

/-- The contravariant spectrum map induced by an element of the acting monoid. -/
noncomputable def specComap (g : G) : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G A g))

/-- The defining equation for the contravariant spectrum map. -/
theorem specComap_def (g : G) :
    specComap A G g = Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G A g)) := (rfl)

/-- For the tautological action of the automorphisms of an `R`-algebra `A`, the contravariant
spectrum map of `g` is `Spec g`. -/
theorem specComap_algEquiv (R : Type*) [CommSemiring R] [Algebra R A] (g : A ≃ₐ[R] A) :
    specComap A (A ≃ₐ[R] A) g = Spec.map (CommRingCat.ofHom (g : A →+* A)) := by
  rw [specComap_def]
  -- The tautological action of `g` on `A` is evaluation of `g`, by definition.
  exact congrArg Spec.map (by ext a; exact AlgEquiv.smul_def g a)

/-- Pullback on global sections recovers the ring homomorphism of the action element. -/
@[simp]
theorem preimage_specComap (g : G) :
    Spec.preimage (specComap A G g) =
      CommRingCat.ofHom (MulSemiringAction.toRingHom G A g) := by
  rw [specComap_def, Spec.preimage_map]

/-- The identity element pulls back to the identity morphism of the spectrum. -/
@[simp]
theorem specComap_one : specComap A G 1 = 𝟙 _ := by
  rw [specComap_def, ← Spec.map_id]
  exact congrArg Spec.map (by ext a; exact one_smul G a)

/-- Pullback reverses composition: these morphisms form a right action on the spectrum. -/
@[simp]
theorem specComap_mul (g h : G) :
    specComap A G (g * h) = specComap A G g ≫ specComap A G h := by
  rw [specComap_def, specComap_def, specComap_def, ← Spec.map_comp]
  exact congrArg Spec.map (by ext a; exact mul_smul g h a)

/-- The quotient projection is invariant under every element of the acting monoid. -/
@[reassoc (attr := simp)]
theorem specComap_projection (g : G) :
    specComap A G g ≫ projection A G = projection A G := by
  rw [specComap_def, projection_def, ← Spec.map_comp]
  exact congrArg Spec.map (by ext a; exact a.property g)

/-- The contravariant spectrum maps lie over every invariant base ring. -/
@[reassoc (attr := simp)]
theorem specComap_specAlgebraMap (R : Type u) [CommRing R] [Algebra R A] [SMulCommClass G R A]
    (g : G) : specComap A G g ≫ Spec.algebraMap R A = Spec.algebraMap R A := by
  rw [specComap_def, ← Spec.map_comp]
  exact congrArg Spec.map (by ext r; exact smul_algebraMap g r)

section ActionMap

variable [Small.{u} G]

/-- The action graphs over the invariant quotient. On the component indexed by `g`, the two
projections are the identity and `specComap A G g`, respectively. The latter is the right action
on spectra, induced contravariantly by `a ↦ g • a`. The assumption `Small.{u} G` ensures that
the coproduct exists in `Scheme.{u}`; it is automatic for finite `G`. -/
noncomputable def actionMap : (∐ fun _ : G ↦ Spec (CommRingCat.of A)) ⟶
    pullback (projection A G) (projection A G) :=
  Sigma.desc fun g ↦ pullback.lift (𝟙 _) (specComap A G g) (by simp)

/-- The restriction of the action map to one component is the graph of its action element. -/
@[reassoc (attr := simp)]
theorem ι_actionMap (g : G) :
    Sigma.ι (fun _ : G ↦ Spec (CommRingCat.of A)) g ≫ actionMap A G =
      pullback.lift (𝟙 _) (specComap A G g) (by simp) := by
  simp [actionMap]

/-- The first projection of the action relation forgets the group element. -/
@[reassoc (attr := simp)]
theorem actionMap_fst : actionMap A G ≫ pullback.fst _ _ =
    Sigma.desc (fun _ : G ↦ 𝟙 (Spec (CommRingCat.of A))) := by
  ext g
  simp

/-- The second projection of the action relation applies the action element. -/
@[reassoc (attr := simp)]
theorem actionMap_snd : actionMap A G ≫ pullback.snd _ _ =
    Sigma.desc (fun g : G ↦ specComap A G g) := by
  ext g
  simp

end ActionMap

variable {A G}

/-- An invariant morphism to an affine scheme pulls back functions to invariant functions. -/
private theorem preimage_mem_fixed {Y : Scheme.{u}} [IsAffine Y]
    (f : Spec (CommRingCat.of A) ⟶ Y)
    (hf : ∀ g : G, specComap A G g ≫ f = f) (a : Γ(Y, ⊤)) :
    (Spec.preimage (f ≫ Y.isoSpec.hom)).hom a ∈ FixedPoints.subring A G := by
  intro g
  have h := congrArg Spec.preimage (congrArg (fun k => k ≫ Y.isoSpec.hom) (hf g))
  simpa only [Category.assoc, Spec.preimage_comp, preimage_specComap, CommRingCat.hom_comp,
    CommRingCat.hom_ofHom, RingHom.comp_apply, MulSemiringAction.toRingHom_apply] using
    congrArg (fun k => k.hom a) h

/-- Descend an invariant morphism to an affine target through the fixed-subring spectrum. -/
noncomputable def desc {Y : Scheme.{u}} [IsAffine Y]
    (f : Spec (CommRingCat.of A) ⟶ Y)
    (hf : ∀ g : G, specComap A G g ≫ f = f) : quotient A G ⟶ Y :=
  Spec.map (CommRingCat.ofHom
    ((Spec.preimage (f ≫ Y.isoSpec.hom)).hom.codRestrict
      (FixedPoints.subring A G) (preimage_mem_fixed f hf))) ≫ Y.isoSpec.inv

/-- The descended morphism factors the given invariant morphism. -/
@[reassoc (attr := simp)]
theorem projection_desc {Y : Scheme.{u}} [IsAffine Y]
    (f : Spec (CommRingCat.of A) ⟶ Y)
    (hf : ∀ g : G, specComap A G g ≫ f = f) :
    projection A G ≫ desc f hf = f := by
  rw [desc, projection_def, ← Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom
      ((Spec.preimage (f ≫ Y.isoSpec.hom)).hom.codRestrict
        (FixedPoints.subring A G) (preimage_mem_fixed f hf)) ≫
      CommRingCat.ofHom (algebraMap (FixedPoints.subring A G) A) =
      Spec.preimage (f ≫ Y.isoSpec.hom) := by
    ext a
    rfl
  rw [h, Spec.map_preimage]
  simp

/-- Morphisms from the invariant quotient to an affine target are determined by their
composition with the projection. -/
@[ext]
theorem hom_ext {Y : Scheme.{u}} [IsAffine Y] {f h : quotient A G ⟶ Y}
    (hfh : projection A G ≫ f = projection A G ≫ h) : f = h := by
  apply eq_of_SpecMap_comp_eq_of_isAffineOpen
    (CommRingCat.ofHom (FixedPoints.subring A G).subtype)
    Subtype.val_injective ⊤ (isAffineOpen_top Y) (by simp) (by simp)
  exact hfh

/-- The affine-target universal property: every invariant morphism factors uniquely through
the invariant quotient. -/
theorem existsUnique_desc {Y : Scheme.{u}} [IsAffine Y]
    (f : Spec (CommRingCat.of A) ⟶ Y)
    (hf : ∀ g : G, specComap A G g ≫ f = f) :
    ∃! h : quotient A G ⟶ Y, projection A G ≫ h = f :=
  ⟨desc f hf, projection_desc f hf, fun _ hh ↦ hom_ext (hh.trans (projection_desc f hf).symm)⟩

/-- Descending the pullback of an affine-target morphism recovers that morphism. -/
@[simp]
theorem desc_projection {Y : Scheme.{u}} [IsAffine Y] (f : quotient A G ⟶ Y) :
    desc (projection A G ≫ f) (fun g => by simp) = f :=
  hom_ext (projection_desc _ _)

end Monoid

section Group

variable (A : Type u) (G : Type v) [CommRing A] [Group G] [MulSemiringAction G A]

/-- Every contravariant spectrum map of a group element is an isomorphism. -/
instance (g : G) : IsIso (specComap A G g) := by
  rw [specComap_def]
  exact isIso_SpecMap_iff.mpr (MulSemiringAction.toRingEquiv G A g).bijective

/-- The contravariant spectrum map of `g` is the standard spectrum action by `g⁻¹`. -/
@[simp]
theorem specComap_base_apply (g : G) (x : PrimeSpectrum A) :
    (specComap A G g).base x = g⁻¹ • x := by
  rw [specComap_def]
  refine (Spec.map_apply (CommRingCat.ofHom (MulSemiringAction.toRingHom G A g)) x).trans ?_
  apply PrimeSpectrum.ext
  ext a
  simp [Ideal.mem_inv_pointwise_smul_iff]

/-- A group acting on `A` acts on `Spec A` by automorphisms: `g` acts by the spectrum map of
`g⁻¹`, so that it sends a prime ideal `𝔭` to `g • 𝔭` (`specAction_apply`). -/
noncomputable def specAction : G →* Aut (Spec (CommRingCat.of A)) where
  toFun g := .of (asIso (specComap A G g⁻¹))
  map_one' := by ext1; ext1; simp
  map_mul' g h := by ext1; ext1; simp

@[simp]
theorem specAction_asIso_hom (g : G) : (specAction A G g).asIso.hom = specComap A G g⁻¹ :=
  (rfl)

/-- The automorphism `specAction A G g` sends a prime ideal `𝔭` to `g • 𝔭`. -/
theorem specAction_apply (g : G) (x : PrimeSpectrum A) :
    (specAction A G g).asIso.hom x = g • x := by
  rw [specAction_asIso_hom, specComap_base_apply, inv_inv]

end Group

end TauCeti.AffineInvariantQuotient

namespace CategoryTheory.IsPullback

open TauCeti.AffineInvariantQuotient

universe u v

variable {A : Type u} {G : Type v} [CommRing A] {R : Type u} [CommRing R] [Algebra R A]
  {X P : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {π : P ⟶ X}
  {s : P ⟶ Spec (CommRingCat.of A)}

section Monoid

variable [Monoid G] [MulSemiringAction G A] [SMulCommClass G R A]
  (hP : IsPullback π s f (Spec.algebraMap R A))

/-- Let `P = X ×_R Spec A` be the base change to `A` of a scheme `X` over an invariant base ring
`R`. The endomorphism `id × specComap A G g` of `P`. -/
noncomputable def baseChangeSpecComap (g : G) : P ⟶ P :=
  hP.lift π (s ≫ specComap A G g) (by rw [Category.assoc, specComap_specAlgebraMap, hP.w])

/-- The endomorphism `id × specComap A G g` lies over `X`. -/
@[reassoc (attr := simp)]
theorem baseChangeSpecComap_fst (g : G) : hP.baseChangeSpecComap g ≫ π = π :=
  hP.lift_fst _ _ _

/-- The endomorphism `id × specComap A G g` lies over `specComap A G g`. -/
@[reassoc (attr := simp)]
theorem baseChangeSpecComap_snd (g : G) :
    hP.baseChangeSpecComap g ≫ s = s ≫ specComap A G g :=
  hP.lift_snd _ _ _

/-- The identity element induces the identity of the base change. -/
@[simp]
theorem baseChangeSpecComap_one : hP.baseChangeSpecComap (1 : G) = 𝟙 P :=
  hP.hom_ext (by simp) (by simp)

/-- The endomorphisms `id × specComap A G g` form a right action on the base change. -/
theorem baseChangeSpecComap_mul (g h : G) :
    hP.baseChangeSpecComap (g * h) = hP.baseChangeSpecComap g ≫ hP.baseChangeSpecComap h :=
  hP.hom_ext (by simp) (by simp)

end Monoid

/-- A group acts on a base change `X ×_R Spec A` by automorphisms. -/
instance isIso_baseChangeSpecComap [Group G] [MulSemiringAction G A] [SMulCommClass G R A]
    (hP : IsPullback π s f (Spec.algebraMap R A)) (g : G) : IsIso (hP.baseChangeSpecComap g) :=
  ⟨hP.baseChangeSpecComap g⁻¹, by simp [← baseChangeSpecComap_mul],
    by simp [← baseChangeSpecComap_mul]⟩

end CategoryTheory.IsPullback
