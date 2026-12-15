/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Separable
import Mathlib.AlgebraicGeometry.AffineSpace
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SeparablePoint
import TauCeti.RingTheory.Etale.FieldPoint

/-!
# Étale quasi-sections of smooth morphisms

A smooth surjective morphism `f : X ⟶ S` has sections étale locally on `S`: there is an étale
surjective morphism `g : S' ⟶ S` together with a morphism `σ : S' ⟶ X` with `σ ≫ f = g`. Such a
`σ` is a section of the base change of `f` along `g`. This is what makes a smooth surjection a
covering for the étale topology, and is used to identify the quotient of a smooth equivalence
relation as an étale sheaf with its fppf sheafification.

The local statement passes through points with finite separable residue fields. Let `P` be a
point of `X` with values in a finite separable extension `K` of the residue field `κ(s)` of a
point `s` of `S`. Choose étale coordinates `e : V ⟶ 𝔸ⁿ_S` of `f` around `P`
(`AlgebraicGeometry.Smooth.exists_etale_affineSpace`), and an affine open `U = Spec A` around `s`.
The image of `A` generates `κ(s)` as a field, so `K` with the coordinates of the point `P ≫ e`
receives a map from an étale `A`-algebra `B` (`RingHom.exists_etale_forall_mem_range`). The
coordinates lifted to `B` define a section `τ : Spec B ⟶ 𝔸ⁿ_S`, and the pullback of `e` along `τ`
is an étale `S`-scheme mapping to `X` through which `P` factors.

Globally, every fibre of a smooth surjective morphism is a nonempty smooth scheme over a field, so
it has a point with values in a finite separable extension of the base field
(`AlgebraicGeometry.Scheme.Hom.exists_finite_isSeparable_comp_eq`). The local construction at
these points covers `S`, and the disjoint union of the resulting étale `S`-schemes is the
required étale surjection.

## Main results

* `AlgebraicGeometry.IsAffineOpen.SpecMap_evaluation_fromSpec`: the point
  `Spec κ(x) ⟶ X` factors through an affine open around `x` by evaluation at `x`.
* `AlgebraicGeometry.IsAffineOpen.closure_range_evaluation`: the functions on an affine open around
  `x` generate the residue field `κ(x)` as a field.
* `AlgebraicGeometry.Smooth.exists_etale_comp_eq_of_isSeparable`: a point of a smooth `S`-scheme
  with values in a finite separable extension of a residue field of `S` lies on a section over an
  étale `S`-scheme.
* `AlgebraicGeometry.Smooth.exists_etale_isIso_residueFieldMap`: a point with finite separable
  residue field extension lies on an étale-local section, at a point with the same residue field.
* `AlgebraicGeometry.Smooth.exists_etale_surjective_comp_eq`,
  `AlgebraicGeometry.Smooth.exists_etale_surjective_pullback_section`: a smooth surjective
  morphism has a section after base change along an étale surjective morphism.

## References

* The Stacks Project, More on Morphisms, Lemmas 37.38.5 and 37.38.6,
  [Tag 057G](https://stacks.math.columbia.edu/tag/057G) and
  [Tag 055U](https://stacks.math.columbia.edu/tag/055U).
* A. Grothendieck, *Éléments de géométrie algébrique IV*, Corollaire 17.16.3.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- On an affine open `U` around `x`, the canonical point `Spec κ(x) ⟶ X` is induced by the
evaluation `Γ(X, U) ⟶ κ(x)` at `x`. -/
@[reassoc]
theorem IsAffineOpen.SpecMap_evaluation_fromSpec {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) : Spec.map (X.evaluation U x hx) ≫ hU.fromSpec = X.fromSpecResidueField x := by
  rw [Scheme.fromSpecResidueField, ← hU.fromSpecStalk_eq_fromSpecStalk hx,
    IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc, Scheme.germ_residue]

/-- The functions on an affine open `U` around `x` generate the residue field `κ(x)` as a field:
every element of `κ(x)` is a quotient of values at `x` of functions on `U`. This holds because the
stalk at `x` is a localization of `Γ(X, U)`. -/
theorem IsAffineOpen.closure_range_evaluation {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) : Subfield.closure (Set.range (X.evaluation U x hx).hom) = ⊤ := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨t, rfl⟩ := X.residue_surjective x z
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl t
  have hb := IsLocalization.map_units (X.presheaf.stalk x) b
  replace hab : t * (X.presheaf.germ U x hx).hom b = (X.presheaf.germ U x hx).hom a := hab
  replace hb : IsUnit ((X.presheaf.germ U x hx).hom b) := hb
  have hab' := congr((X.residue x).hom $hab)
  rw [map_mul] at hab'
  simp only [← CommRingCat.comp_apply, Scheme.germ_residue] at hab'
  have hb' : (X.evaluation U x hx).hom b ≠ 0 := by
    rw [← Scheme.germ_residue, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (hb.map (X.residue x).hom).ne_zero
  rw [eq_div_of_mul_eq hb' hab']
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨b, rfl⟩)

/-- **Points with separable residue fields lie on étale-local sections.** Let `f : X ⟶ S` be
smooth, let `s` be a point of `S`, and let `P : Spec K ⟶ X` be a point of `X` over `s` with values
in a finite separable extension `K` of the residue field `κ(s)`. Then there are an étale morphism
`g : W ⟶ S` and a morphism `σ : W ⟶ X` over `S`, that is, a section of the base change of `f`
along `g`, such that `P` factors through `σ`.

Taking for `P` the canonical point `Spec κ(x) ⟶ X` of a point `x` with `κ(x)` finite separable over
`κ(f x)` gives `AlgebraicGeometry.Smooth.exists_etale_isIso_residueFieldMap`. -/
theorem Smooth.exists_etale_comp_eq_of_isSeparable (f : X ⟶ S) [Smooth f] (s : S)
    {K : Type u} [Field K] [Algebra (S.residueField s) K] [FiniteDimensional (S.residueField s) K]
    [Algebra.IsSeparable (S.residueField s) K] (P : Spec (.of K) ⟶ X)
    (hP : P ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) K)) ≫
      S.fromSpecResidueField s) :
    ∃ (W : Scheme.{u}) (g : W ⟶ S) (σ : W ⟶ X) (Q : Spec (.of K) ⟶ W),
      Etale g ∧ σ ≫ f = g ∧ Q ≫ σ = P := by
  -- Étale coordinates `e : V ⟶ 𝔸ⁿ_S` around the point `P`, through which `P` factors.
  obtain ⟨V, -, hxV, n, e, he, hef⟩ := Smooth.exists_etale_affineSpace f (P default)
  let P' : Spec (.of K) ⟶ V.toScheme := IsOpenImmersion.lift V.ι P (by
    rintro _ ⟨z, rfl⟩
    rwa [Scheme.Opens.range_ι, Subsingleton.elim z default])
  have hP' : P' ≫ V.ι = P := IsOpenImmersion.lift_fac _ _ _
  -- An affine open `U = Spec A` around `s`, and an étale `A`-algebra `B` with a `K`-point at which
  -- the coordinates of `P' ≫ e` are values of functions on `Spec B`.
  obtain ⟨_, ⟨U, hU, rfl⟩, hsU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  replace hU : IsAffineOpen U := hU
  obtain ⟨B, _, θ, φ, hθ, hφθ, hc⟩ :=
    (S.evaluation U s hsU).hom.exists_etale_forall_mem_range (hU.closure_range_evaluation hsU)
      fun i : ULift.{u} (Fin n) ↦
        (Scheme.ΓSpecIso (.of K)).hom ((P' ≫ e).appTop (AffineSpace.coord S i))
  choose b hb using hc
  have : Etale (Spec.map (CommRingCat.ofHom θ)) := by
    rwa [HasRingHomProperty.Spec_iff (P := @Etale)]
  let gB : Spec (.of B) ⟶ S := Spec.map (CommRingCat.ofHom θ) ≫ hU.fromSpec
  let τ : Spec (.of B) ⟶ 𝔸(ULift.{u} (Fin n); S) :=
    AffineSpace.homOfVector gB fun i ↦ (Scheme.ΓSpecIso (.of B)).inv (b i)
  have : Etale gB := by dsimp only [gB]; infer_instance
  let Q₀ : Spec (.of K) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom φ)
  have hQ₀ : Q₀ ≫ gB = P ≫ f := by
    rw [hP, ← hU.SpecMap_evaluation_fromSpec hsU, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, hφθ]
    rfl
  -- The section `τ` passes through the point `P' ≫ e` of affine space.
  have hτ : Q₀ ≫ τ = P' ≫ e := by
    refine AffineSpace.hom_ext ?_ fun i ↦ ?_
    · rw [Category.assoc, AffineSpace.homOfVector_over, hQ₀, Category.assoc, hef, ← hP',
        Category.assoc]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
        ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply,
        ConcreteCategory.hom_ofHom, hb, Iso.hom_inv_id_apply]
  refine ⟨pullback e τ, pullback.snd e τ ≫ gB, pullback.fst e τ ≫ V.ι,
    pullback.lift P' Q₀ hτ.symm, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hef, pullback.condition_assoc, AffineSpace.homOfVector_over]
  · rw [pullback.lift_fst_assoc, hP']

/-- **Étale-local sections through points with separable residue fields.** Let `f : X ⟶ S` be
smooth, and let `x` be a point of `X` whose residue field `κ(x)` is finite and separable over
`κ(f x)`, for instance a closed point of its fibre with separable residue field. Then there are an
étale morphism `g : W ⟶ S`, a morphism `σ : W ⟶ X` over `S`, that is, a section of the base change
of `f` along `g`, and a point `w` of `W` with `σ w = x` such that `σ` induces an isomorphism
`κ(x) ≅ κ(w)` of residue fields. In particular `g w = f x`, and `κ(w) ≅ κ(x)` over `κ(f x)`.
This is Stacks Tag 057G. -/
theorem Smooth.exists_etale_isIso_residueFieldMap (f : X ⟶ S) [Smooth f] (x : X)
    (hfin : (f.residueFieldMap x).hom.Finite)
    (hsep : letI := (f.residueFieldMap x).hom.toAlgebra
      Algebra.IsSeparable (S.residueField (f x)) (X.residueField x)) :
    ∃ (W : Scheme.{u}) (g : W ⟶ S) (σ : W ⟶ X) (w : W),
      Etale g ∧ σ ≫ f = g ∧ σ w = x ∧ IsIso (σ.residueFieldMap w) := by
  let := (f.residueFieldMap x).hom.toAlgebra
  have : FiniteDimensional (S.residueField (f x)) (X.residueField x) := hfin
  obtain ⟨W, g, σ, Q, hg, hσ, hQ⟩ := exists_etale_comp_eq_of_isSeparable f (f x)
    (K := X.residueField x) (X.fromSpecResidueField x)
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x).symm
  let w := Q (IsLocalRing.closedPoint (X.residueField x))
  have hw : σ w = x := by
    change (Q ≫ σ) _ = x
    rw [hQ]
    exact Scheme.fromSpecResidueField_apply x _
  refine ⟨W, g, σ, w, hg, hσ, hw, ?_⟩
  -- The point `Q` is a map `r : κ(w) ⟶ κ(x)`. Its composite with `κ(σ w) ⟶ κ(w)` corresponds to
  -- `Q ≫ σ`, the canonical point of `x`, so it is bijective.
  let E := Scheme.SpecToEquivOfField (X.residueField x) X
  let r := W.descResidueField (Scheme.stalkClosedPointTo Q)
  have hE : E (Q ≫ σ) = ⟨x, 𝟙 _⟩ := by
    have h₁ : E.symm ⟨x, 𝟙 _⟩ = X.fromSpecResidueField x := by
      rw [Scheme.SpecToEquivOfField_symm_apply, Spec.map_id]
      exact Category.id_comp _
    rw [hQ, ← h₁, Equiv.apply_symm_apply]
  obtain ⟨e, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp hE
  have h : Function.Bijective (σ.residueFieldMap w ≫ r) := by
    have hb : Function.Bijective (E (Q ≫ σ)).2 := by
      rw [he]
      exact ConcreteCategory.bijective_of_isIso _
    rwa [show (E (Q ≫ σ)).2 = σ.residueFieldMap w ≫ r from
      Scheme.descResidueField_stalkClosedPointTo_comp σ Q] at hb
  change Function.Bijective (r ∘ σ.residueFieldMap w) at h
  have hr : Function.Bijective r := ⟨r.hom.injective, h.2.of_comp⟩
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ((hr.of_comp_iff' _).mp h)

/-- **Étale quasi-sections of smooth surjections.** A smooth surjective morphism `f : X ⟶ S` has a
section étale locally on `S`: there are an étale surjective morphism `g : S' ⟶ S` and a morphism
`σ : S' ⟶ X` with `σ ≫ f = g`, that is, a section of the base change of `f` along `g`
(see `AlgebraicGeometry.Smooth.exists_etale_surjective_pullback_section`). This is Stacks Tag 055U
and EGA IV, Corollaire 17.16.3 (ii). -/
theorem Smooth.exists_etale_surjective_comp_eq (f : X ⟶ S) [Smooth f] [Surjective f] :
    ∃ (S' : Scheme.{u}) (g : S' ⟶ S) (σ : S' ⟶ X), Etale g ∧ Surjective g ∧ σ ≫ f = g := by
  have H (s : S) : ∃ (W : Scheme.{u}) (g : W ⟶ S) (σ : W ⟶ X),
      Etale g ∧ σ ≫ f = g ∧ s ∈ Set.range g := by
    -- The fibre over `s` is a nonempty smooth scheme over `κ(s)`, so it has a point with values
    -- in a finite separable extension of `κ(s)`.
    obtain ⟨x, rfl⟩ := f.surjective s
    have : Nonempty (f.fiber (f x)) := ⟨f.asFiber x⟩
    have hsm : Smooth (f.fiberToSpecResidueField (f x)) := by
      dsimp only [Scheme.Hom.fiberToSpecResidueField, Scheme.Hom.fiber]
      infer_instance
    obtain ⟨K, _, _, _, _, P₀, hP₀⟩ :=
      @Scheme.Hom.exists_finite_isSeparable_comp_eq (S.residueField (f x)) _ _
        (f.fiberToSpecResidueField (f x)) hsm _
    obtain ⟨W, g, σ, Q, hg, hσ, hQ⟩ := exists_etale_comp_eq_of_isSeparable f (f x)
      (P₀ ≫ f.fiberι (f x)) (by rw [Category.assoc, f.fiber_fac, reassoc_of% hP₀])
    refine ⟨W, g, σ, hg, hσ, Q default, ?_⟩
    rw [← hσ, ← Scheme.Hom.comp_apply, reassoc_of% hQ, f.fiber_fac,
      reassoc_of% hP₀, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  choose W g σ hg hσ hs using H
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine ⟨∐ W, Sigma.desc g, Sigma.desc σ, IsZariskiLocalAtSource.sigmaDesc hg,
    ⟨fun s ↦ ?_⟩, Sigma.hom_ext _ _ fun s ↦ by simp [hσ]⟩
  obtain ⟨w, hw⟩ := hs s
  exact ⟨Sigma.ι W s w, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hw]⟩

/-- **Smooth surjections have sections étale locally.** For a smooth surjective morphism
`f : X ⟶ S` there is an étale surjective morphism `g : S' ⟶ S` such that the base change
`X ×_S S' ⟶ S'` of `f` along `g` has a section. -/
theorem Smooth.exists_etale_surjective_pullback_section (f : X ⟶ S) [Smooth f] [Surjective f] :
    ∃ (S' : Scheme.{u}) (g : S' ⟶ S) (σ : S' ⟶ pullback f g),
      Etale g ∧ Surjective g ∧ σ ≫ pullback.snd f g = 𝟙 S' := by
  obtain ⟨S', g, σ, hg, hgs, hσ⟩ := exists_etale_surjective_comp_eq f
  exact ⟨S', g, pullback.lift σ (𝟙 S') (by rw [hσ, Category.id_comp]), hg, hgs,
    pullback.lift_snd _ _ _⟩

end AlgebraicGeometry
