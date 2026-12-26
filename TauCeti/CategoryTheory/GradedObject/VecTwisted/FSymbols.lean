/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Free
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Cocycle
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.Monoidal

/-!
# F-symbols of `Vec^ω_G`

Let `G` be a monoid with decidable equality, `R` a commutative ring in the same universe, and `ω` a
normalized `3`-cocycle on `G` with values in `Rˣ`, for the trivial action. The category `Vec^ω_G`
of `G`-graded `R`-modules (`TauCeti.VecTwisted`) has the lines `δ_g`, and its associator acts on
`(δ_g ⊗ δ_h) ⊗ δ_l` by `ω(g, h, l)` (`TauCeti.VecTwisted.deltaTensorIso_hom_whiskerRight_comp`).

The lines `δ_g` are a split simple family in the full subcategory of free objects. Multiplication
in `R` gives a morphism `δ_g ⊗ δ_h ⟶ δ_{gh}`, and these morphisms are a normalized fusion basis for
the group fusion rules `N_{gh}^l = [g * h = l]` (`TauCeti.VecTwisted.fusionBasis`). For finite `G`,
the F-symbols extracted from this basis are `F^{ghl}_{ghl} = ω(g, h, l)⁻¹`
(`TauCeti.VecTwisted.fusionBasis_fSymbols`). The reconstruction theorem then gives an `R`-linear
monoidal equivalence between the model of these F-symbols and the category of free objects of
`Vec^ω_G` (`TauCeti.VecTwisted.modelEquivalence`). Over a local ring, in particular over
a field, every object of `Vec^ω_G` is free (`TauCeti.VecTwisted.free_eq_top`).

## Main definitions

* `TauCeti.VecTwisted.fusionHom`: the multiplication `δ_g ⊗ δ_h ⟶ δ_l`, for `g * h = l`.
* `TauCeti.VecTwisted.fusionBasis`: the normalized fusion basis of the lines `δ_g`.
* `TauCeti.VecTwisted.modelEquivalence`: the comparison of the model with `Vec^ω_G`.

## Main results

* `TauCeti.VecTwisted.fusionBasis_fSymbols`: the F-symbols of `Vec^ω_G` are `ω⁻¹`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS (2015), Example 2.3.8 and Proposition 2.6.1.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

variable {R G : Type u} [CommRing R] [Monoid G] [DecidableEq G]
  {c : GradedObject.TwistingCocycle (Additive G) R}

/-- The morphism `δ_g ⊗ δ_h ⟶ δ_l` given by multiplication in `R`, for `l = g * h`. -/
def fusionHom {g h l : G} (e : g * h = l) :
    freeDelta (c := c) g ⊗ freeDelta h ⟶ freeDelta l :=
  ObjectProperty.homMk ((deltaTensorIso g h).hom ≫ eqToHom (congrArg delta e))

@[simp]
theorem fusionHom_hom {g h l : G} (e : g * h = l) :
    (fusionHom (c := c) e).hom =
      (deltaTensorIso g h).hom ≫ eqToHom (congrArg delta e) := (rfl)

/-- Every morphism `δ_g ⊗ δ_h ⟶ δ_{gh}` is a unique multiple of `VecTwisted.fusionHom`. -/
private theorem bijective_smul_fusionHom {g h l : G} (e : g * h = l) :
    Function.Bijective fun r : R ↦ r • fusionHom (c := c) e := by
  -- `fusionHom e` is invertible, so composing with it identifies these morphisms with the
  -- endomorphisms of `δ_l`.
  let i : freeDelta (c := c) g ⊗ freeDelta h ≅ freeDelta l :=
    ObjectProperty.isoMk _ (deltaTensorIso g h ≪≫ eqToIso (congrArg delta e))
  have hi : i.hom = fusionHom e := by
    ext : 1
    simp [i]
  let E := (End.linearEquiv (R := R) (X := freeDelta (c := c) l)).trans
    (Linear.homCongr R i.symm (Iso.refl _))
  have h : (fun r : R ↦ r • fusionHom (c := c) e) = E ∘ algebraMap R (End (freeDelta l)) := by
    funext r
    simp [E, Linear.homCongr_apply, End.algebraMap_asHom, hi]
  rw [h]
  exact E.bijective.comp (isSplitSimpleFamily_freeDelta.bijective_algebraMap l)

/-- There are no nonzero morphisms `δ_g ⊗ δ_h ⟶ δ_l` for `l ≠ g * h`. -/
private theorem hom_tensor_freeDelta_eq_zero {g h l : G} (e : g * h ≠ l)
    (f : freeDelta (c := c) g ⊗ freeDelta h ⟶ freeDelta l) : f = 0 :=
  -- The tensor product of the subcategory of free objects is by definition that of `Vec^ω_G`.
  ObjectProperty.hom_ext _ <| (cancel_epi (deltaTensorIso g h).inv).mp <|
    (delta_hom_eq_zero e _).trans (delta_hom_eq_zero e _).symm

/-- The basis of `δ_g ⊗ δ_h ⟶ δ_l`: it is multiplication in `R` for `l = g * h`, and empty
otherwise. -/
private def fusionSpaceBasis (g h l : G) : Module.Basis (Fin ((FusionRules.ofMul G).N g h l)) R
    (freeDelta (c := c) g ⊗ freeDelta h ⟶ freeDelta l) :=
  .mk (v := fun i ↦ fusionHom (FusionRules.mul_eq_of_ofMul i))
    (Fintype.linearIndependent_iff.mpr fun r hr i ↦ by
      rw [Fintype.sum_subsingleton _ i] at hr
      exact (bijective_smul_fusionHom (FusionRules.mul_eq_of_ofMul i)).1
        (hr.trans (zero_smul R _).symm))
    fun f _ ↦ by
      by_cases e : g * h = l
      · obtain ⟨r, rfl⟩ := (bijective_smul_fusionHom e).2 f
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by simp [e]⟩, rfl⟩)
      · rw [hom_tensor_freeDelta_eq_zero e f]
        exact zero_mem _

private theorem fusionSpaceBasis_apply (g h l : G) (i : Fin ((FusionRules.ofMul G).N g h l)) :
    fusionSpaceBasis (c := c) g h l i = fusionHom (FusionRules.mul_eq_of_ofMul i) :=
  Module.Basis.mk_apply _ _ i

/-- The left unit law of the fusion basis, for a name `u` of the unit of `G`. -/
private theorem fusionHom_unitLeft {u : G} (hu : u = 1) {g : G} (e : u * g = g) :
    (fusionHom (c := c) e).hom =
      (tensorUnitIsoDelta ≪≫ eqToIso (congrArg delta hu.symm)).inv ▷ delta g ≫
        (λ_ (delta g)).hom := by
  subst hu
  simpa using (tensorUnitIsoDelta_inv_whiskerRight_comp_leftUnitor g).symm

/-- The right unit law of the fusion basis, for a name `u` of the unit of `G`. -/
private theorem fusionHom_unitRight {u : G} (hu : u = 1) {g : G} (e : g * u = g) :
    (fusionHom (c := c) e).hom =
      delta g ◁ (tensorUnitIsoDelta ≪≫ eqToIso (congrArg delta hu.symm)).inv ≫
        (ρ_ (delta g)).hom := by
  subst hu
  simpa using (whiskerLeft_tensorUnitIsoDelta_inv_comp_rightUnitor g).symm

/-- The normalized fusion basis of the lines `δ_g`: the basis of `δ_g ⊗ δ_h ⟶ δ_{gh}` is
multiplication in `R`. -/
def fusionBasis : FusionBasis R (freeDelta (c := c)) (FusionRules.ofMul G) where
  unitIso := ObjectProperty.isoMk _
    (tensorUnitIsoDelta ≪≫ eqToIso (congrArg delta (FusionRules.ofMul_unit).symm))
  basis := fusionSpaceBasis
  -- In both unit laws, whiskerings and unitors of the subcategory of free objects are by definition
  -- those of `Vec^ω_G`, for which `fusionHom_unitLeft` and `fusionHom_unitRight` are stated.
  basis_unitLeft g := by
    rw [fusionSpaceBasis_apply]
    exact ObjectProperty.hom_ext _
      (fusionHom_unitLeft FusionRules.ofMul_unit _)
  basis_unitRight g := by
    rw [fusionSpaceBasis_apply]
    exact ObjectProperty.hom_ext _
      (fusionHom_unitRight FusionRules.ofMul_unit _)

@[simp]
theorem fusionBasis_basis (g h l : G) (i : Fin ((FusionRules.ofMul G).N g h l)) :
    (fusionBasis (c := c)).basis g h l i = fusionHom (FusionRules.mul_eq_of_ofMul i) :=
  fusionSpaceBasis_apply g h l i

/-- The unit isomorphism of the fusion basis is `VecTwisted.tensorUnitIsoDelta`. -/
@[simp]
theorem fusionBasis_unitIso :
    (fusionBasis (c := c)).unitIso = ObjectProperty.isoMk _
      (tensorUnitIsoDelta ≪≫ eqToIso (congrArg delta (FusionRules.ofMul_unit).symm)) := (rfl)

variable [Fintype G]

/-- **The F-symbols of `Vec^ω_G`**: in the fusion basis of the lines `δ_g` given by multiplication
in `R`, the extracted F-symbols are those of the cocycle, `F^{ghl}_{ghl} = ω(g, h, l)⁻¹`. -/
theorem fusionBasis_fSymbols :
    (fusionBasis (c := c)).fSymbols isSplitSimpleFamily_freeDelta =
      FSymbols.ofTwistingCocycle c := by
  refine (fusionBasis.eq_fSymbols_of_left_eq _ fun g h l t x ↦ ?_).symm
  obtain ⟨e, i, j⟩ := x
  obtain rfl := FusionRules.mul_eq_of_ofMul i
  obtain rfl := FusionRules.mul_eq_of_ofMul j
  rw [Fintype.sum_subsingleton _ ⟨h * l, ⟨0, by simp⟩, ⟨0, by simp [mul_assoc]⟩⟩,
    FusionBasis.left_mk, FusionBasis.right_mk, FSymbols.ofTwistingCocycle_F]
  simp only [fusionBasis_basis]
  refine ObjectProperty.hom_ext _ ?_
  simpa using deltaTensorIso_hom_whiskerRight_comp (c := c) g h l

/-- **Comparison with `Vec^ω_G`**: the model of the F-symbols `F^{ghl}_{ghl} = ω(g, h, l)⁻¹` of a
normalized 3-cocycle on a finite monoid is `R`-linearly equivalent to the full subcategory of free
objects of `Vec^ω_G`. The equivalence realizes the simple object `g` of the model as `δ_g`. -/
abbrev modelEquivalence :
    FSymbols.Model (FSymbols.ofTwistingCocycle c).toPreFSymbols ≌ (free c).FullSubcategory :=
  FSymbols.Reconstruction.equivalence _ freeDelta isSplitSimpleFamily_freeDelta

/-- The equivalence `VecTwisted.modelEquivalence` is monoidal: its tensorator is given on simple
objects by the multiplication morphisms `VecTwisted.fusionHom`. -/
@[instance_reducible]
instance modelEquivalenceMonoidal : (modelEquivalence (c := c)).functor.Monoidal :=
  FSymbols.Reconstruction.monoidalOfEq _ _ _ fusionBasis_fSymbols

open FSymbols.Reconstruction in
/-- The unit map of `VecTwisted.modelEquivalence` is the unit comparison of the fusion basis. -/
@[simp]
theorem modelEquivalence_ε :
    Functor.LaxMonoidal.ε (modelEquivalence (c := c)).functor =
      (unitComparisonIso _ freeDelta fusionBasis).hom :=
  monoidalOfEq_ε _ _ _ fusionBasis_fSymbols

open FSymbols.Reconstruction in
/-- The tensor map of `VecTwisted.modelEquivalence` is the tensorator of the fusion basis. -/
@[simp]
theorem modelEquivalence_μ (X Y : FSymbols.Model (FSymbols.ofTwistingCocycle c).toPreFSymbols) :
    Functor.LaxMonoidal.μ (modelEquivalence (c := c)).functor X Y =
      tensorator _ freeDelta fusionBasis X Y :=
  monoidalOfEq_μ _ _ _ fusionBasis_fSymbols X Y

open FSymbols FSymbols.Reconstruction in
/-- On simple objects, `VecTwisted.modelEquivalence` carries the fusion channel of `g, h, l` in the
model to the multiplication `δ_g ⊗ δ_h ⟶ δ_l`. -/
theorem modelEquivalence_μ_comp_map_simpleTensorBasis (g h l : G)
    (i : Fin ((FusionRules.ofMul G).N g h l)) :
    Functor.LaxMonoidal.μ (modelEquivalence (c := c)).functor (Model.simple _ g)
        (Model.simple _ h) ≫
      (modelEquivalence (c := c)).functor.map (Model.simpleTensorBasis g h l i) ≫
        (simpleIso _ freeDelta l).hom =
    ((simpleIso _ freeDelta g).hom ⊗ₘ (simpleIso _ freeDelta h).hom) ≫
      fusionHom (FusionRules.mul_eq_of_ofMul i) := by
  rw [modelEquivalence_μ, ← fusionBasis_basis]
  exact tensorator_comp_simpleTensorBasis _ freeDelta fusionBasis g h l i

end TauCeti.VecTwisted
