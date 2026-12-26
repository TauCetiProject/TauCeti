/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Free
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Cocycle
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.Monoidal
import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous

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
`Vec^ω_G` (`TauCeti.VecTwisted.modelEquivalence`). Over a field every object of `Vec^ω_G` is free
(`TauCeti.VecTwisted.free_eq_top`).

## Main definitions

* `TauCeti.VecTwisted.tensorUnitIsoDelta`: the isomorphism of the tensor unit with `δ_1`.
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

/-- The element of `δ_g` corresponding to `1`, in a degree `n` equal to `g`. -/
private def gen (g : G) {n : Additive G} (hn : n = Additive.ofMul g) :
    (delta (c := c) g).obj n :=
  (deltaObjIso g n hn).inv.hom 1

private theorem eqToHom_hom_gen {g h : G} (e : g = h) {n : Additive G}
    (hn : n = Additive.ofMul g) :
    ((eqToHom (congrArg (delta (c := c)) e)).hom n).hom (gen g hn) =
      gen h (hn.trans (congrArg _ e)) := by
  subst e
  simp

/-- `VecTwisted.deltaHom X g x` sends `1` to `x`. -/
private theorem deltaHom_hom_gen {X : VecTwisted R G c} {g : G} (x : X.obj (Additive.ofMul g)) :
    ((deltaHom X g x).hom (Additive.ofMul g)).hom (gen g rfl) = x := by
  simp [gen, deltaHom_hom]

/-- The identification `δ_g ⊗ δ_h ≅ δ_{gh}` sends `1 ⊗ 1` to `1`. -/
private theorem deltaTensorIso_hom_hom_tmul_gen {g h : G} {i j n : Additive G}
    (hi : i = Additive.ofMul g) (hj : j = Additive.ofMul h) (hn : i + j = n) :
    ((deltaTensorIso (c := c) g h).hom.hom n).hom (tmul _ _ hn (gen g hi) (gen h hj)) =
      gen (g * h) (by rw [← hn, hi, hj, ofMul_mul]) := by
  subst i j n
  rw [tmul_def]
  refine congr(($(ι_deltaTensorIso_hom_hom (c := c) g h)).hom
    (gen g rfl ⊗ₜ[R] gen h rfl)).trans ?_
  simp only [gen, ofMul_mul, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, Iso.inv_hom_id_apply]
  -- What is left is the unitor `R ⊗ R ⟶ R` of `ModuleCat R` at `1 ⊗ 1`, that is `1 • 1`.
  exact congrArg _ (one_smul R (1 : R))

/-- Two morphisms out of an object isomorphic to `δ_g` agree as soon as they agree on the element
corresponding to `1`. -/
private theorem hom_ext_of_iso_delta {X Z : VecTwisted R G c} {g : G} (e : Z ≅ delta g)
    {n : Additive G} (hn : n = Additive.ofMul g) {z : Z.obj n}
    (hz : (e.hom.hom n).hom z = gen g hn) {f f' : Z ⟶ X}
    (h : (f.hom n).hom z = (f'.hom n).hom z) : f = f' := by
  subst n
  have he : (e.inv.hom _).hom (gen g rfl) = z := by
    rw [← hz]
    exact congr((($(e.hom_inv_id)).hom _).hom z)
  refine (cancel_epi e.inv).mp (hom_ext_delta ?_)
  refine (congrArg (f.hom _).hom he).trans (h.trans (congrArg (f'.hom _).hom he).symm)

/-- The associator on the lines `δ_g`, `δ_h`, `δ_l` is multiplication by `ω(g, h, l)`, after both
triple tensor products are identified with `δ_{ghl}`. -/
theorem deltaTensorIso_hom_whiskerRight_comp (g h l : G) :
    (deltaTensorIso (c := c) g h).hom ▷ delta l ≫ (deltaTensorIso (g * h) l).hom =
      (((c.ω (.ofMul g) (.ofMul h) (.ofMul l))⁻¹ : Rˣ) : R) •
        (α_ (delta g) (delta h) (delta l)).hom ≫ delta g ◁ (deltaTensorIso h l).hom ≫
          (deltaTensorIso g (h * l)).hom ≫ eqToHom (congrArg delta (mul_assoc g h l).symm) := by
  obtain ⟨n, hn⟩ : ∃ n, Additive.ofMul g + Additive.ofMul h + Additive.ofMul l = n := ⟨_, rfl⟩
  have hn' : n = Additive.ofMul (g * h * l) := hn.symm
  have hz : (((deltaTensorIso (c := c) g h).hom ▷ delta l ≫ (deltaTensorIso (g * h) l).hom).hom
      n).hom (tmul _ _ hn (tmul _ _ rfl (gen g rfl) (gen h rfl)) (gen l rfl)) =
        gen (g * h * l) hn' := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [whiskerRight_hom_tmul, deltaTensorIso_hom_hom_tmul_gen, deltaTensorIso_hom_hom_tmul_gen]
  refine hom_ext_of_iso_delta (whiskerRightIso (deltaTensorIso g h) _ ≪≫ deltaTensorIso _ _)
    hn' hz (hz.trans ?_)
  simp only [ObjectProperty.smul_hom, TwistedGradedObject.smul_apply, ModuleCat.hom_smul,
    LinearMap.smul_apply, ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [associator_hom_hom_tmul _ _ _ rfl hn rfl ((add_assoc _ _ _).symm.trans hn)]
  simp only [map_smul]
  rw [whiskerLeft_hom_tmul, deltaTensorIso_hom_hom_tmul_gen, deltaTensorIso_hom_hom_tmul_gen,
    eqToHom_hom_gen (mul_assoc g h l).symm, smul_smul, Units.inv_mul, one_smul]

/-- The unit of `Vec^ω_G` is the line in degree `1`. -/
def tensorUnitIsoDelta : 𝟙_ (VecTwisted R G c) ≅ delta 1 where
  hom := toDelta _ 1 unitCoeff.toLinearMap
  inv := deltaHom _ 1 (unitCoeff.symm 1)
  hom_inv_id := by
    refine hom_ext_deltaHom fun g x ↦ ?_
    obtain rfl | hg := eq_or_ne g 1
    · rw [deltaHom_comp_toDelta_assoc, Linear.smul_comp, Category.id_comp, Category.comp_id,
        ← deltaHomEquiv_symm_apply, ← deltaHomEquiv_symm_apply, ← map_smul]
      congr 1
      exact unitCoeff.injective (by simp)
    · have := ModuleCat.isZero_iff_subsingleton.mp
        (isZero_tensorUnit_obj (R := R) (c := c) (n := Additive.ofMul g) hg)
      rw [Subsingleton.elim x 0, ← deltaHomEquiv_symm_apply, map_zero, Limits.zero_comp,
        Limits.zero_comp]
  inv_hom_id := by
    rw [deltaHom_comp_toDelta]
    simp

/-- The inverse of `VecTwisted.tensorUnitIsoDelta` sends `1` to the unit element. -/
private theorem tensorUnitIsoDelta_inv_hom_gen :
    ((tensorUnitIsoDelta (R := R) (c := c)).inv.hom 0).hom (gen 1 ofMul_one.symm) =
      unitCoeff.symm 1 :=
  deltaHom_hom_gen _

/-- Multiplication `δ_1 ⊗ δ_g ⟶ δ_g` is the left unitor. -/
theorem tensorUnitIsoDelta_inv_whiskerRight_comp_leftUnitor (g : G) :
    tensorUnitIsoDelta.inv ▷ delta (c := c) g ≫ (λ_ (delta g)).hom =
      (deltaTensorIso 1 g).hom ≫ eqToHom (congrArg delta (one_mul g)) := by
  have hz : (((deltaTensorIso (c := c) 1 g).hom ≫ eqToHom (congrArg delta (one_mul g))).hom
      (.ofMul g)).hom (tmul _ _ (zero_add _) (gen 1 ofMul_one.symm) (gen g rfl)) = gen g rfl := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [deltaTensorIso_hom_hom_tmul_gen, eqToHom_hom_gen (one_mul g)]
  refine hom_ext_of_iso_delta (deltaTensorIso 1 g ≪≫ eqToIso (congrArg delta (one_mul g))) rfl
    hz (Eq.trans ?_ hz.symm)
  simp only [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [whiskerRight_hom_tmul, tensorUnitIsoDelta_inv_hom_gen, leftUnitor_hom_hom_tmul,
    LinearEquiv.apply_symm_apply, one_smul]

/-- Multiplication `δ_g ⊗ δ_1 ⟶ δ_g` is the right unitor. -/
theorem whiskerLeft_tensorUnitIsoDelta_inv_comp_rightUnitor (g : G) :
    delta (c := c) g ◁ tensorUnitIsoDelta.inv ≫ (ρ_ (delta g)).hom =
      (deltaTensorIso g 1).hom ≫ eqToHom (congrArg delta (mul_one g)) := by
  have hz : (((deltaTensorIso (c := c) g 1).hom ≫ eqToHom (congrArg delta (mul_one g))).hom
      (.ofMul g)).hom (tmul _ _ (add_zero _) (gen g rfl) (gen 1 ofMul_one.symm)) = gen g rfl := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [deltaTensorIso_hom_hom_tmul_gen, eqToHom_hom_gen (mul_one g)]
  refine hom_ext_of_iso_delta (deltaTensorIso g 1 ≪≫ eqToIso (congrArg delta (mul_one g))) rfl
    hz (Eq.trans ?_ hz.symm)
  simp only [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [whiskerLeft_hom_tmul, tensorUnitIsoDelta_inv_hom_gen, rightUnitor_hom_hom_tmul,
    LinearEquiv.apply_symm_apply, one_smul]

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
  subst e
  obtain ⟨hi, hs⟩ := bijective_algebraMap_delta (c := c) (g * h)
  refine ⟨fun r s hrs ↦ hi (End.ext ?_), fun f ↦ ?_⟩
  · have := congr((deltaTensorIso g h).inv ≫ ($hrs).hom)
    simpa [Algebra.algebraMap_eq_smul_one] using this
  · obtain ⟨r, hr⟩ := hs (End.of ((deltaTensorIso g h).inv ≫ f.hom))
    refine ⟨r, ObjectProperty.hom_ext _ ((cancel_epi (deltaTensorIso g h).inv).mp ?_)⟩
    simpa [Algebra.algebraMap_eq_smul_one] using congr(($hr).asHom)

/-- There are no nonzero morphisms `δ_g ⊗ δ_h ⟶ δ_l` for `l ≠ g * h`. -/
private theorem hom_tensor_freeDelta_eq_zero {g h l : G} (e : g * h ≠ l)
    (f : freeDelta (c := c) g ⊗ freeDelta h ⟶ freeDelta l) : f = 0 :=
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
