/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Separable
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.EqualizerCarrier
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SeparablePoint
import TauCeti.AlgebraicGeometry.ResidueField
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
The image of `A` generates `κ(s)` as a field
(`AlgebraicGeometry.IsAffineOpen.closure_range_evaluation`), so `K` with the coordinates of the
point `P ≫ e` receives a map from an étale `A`-algebra `B`
(`RingHom.exists_etale_forall_mem_range`). The coordinates lifted to `B` define a section
`τ : Spec B ⟶ 𝔸ⁿ_S`, and the pullback of `e` along `τ` is an étale `S`-scheme mapping to `X`
through which `P` factors. If `K` is an infinite separable algebraic extension of `κ(s)`, such as a
separable closure, `P` factors through `Spec κ(x)` for its image `x`, and `κ(x)` is finite over
`κ(s)`, being finitely generated as a field and algebraic.

Globally, every fibre of a smooth surjective morphism is a nonempty smooth scheme over a field, so
it has a point with values in a finite separable extension of the base field
(`AlgebraicGeometry.Scheme.Hom.exists_finite_isSeparable_comp_eq`). The local construction at
these points covers `S`, and the disjoint union of the resulting étale `S`-schemes is the
required étale surjection.

## Main results

* `AlgebraicGeometry.Smooth.exists_etale_comp_eq_of_isSeparable`: a point of a smooth `S`-scheme
  with values in a separable algebraic extension of a residue field of `S` lies on a section over an
  étale `S`-scheme.
* `AlgebraicGeometry.Smooth.exists_etale_isIso_residueFieldMap`: a point with separable algebraic
  residue field extension lies on an étale-local section, at a point with the same residue field.
* `AlgebraicGeometry.Smooth.exists_etale_forall_exists_comp_eq`: finitely many points over the same
  point of `S`, with values in a separable algebraic extension of its residue field, lie on sections
  over one étale `S`-scheme.
* `AlgebraicGeometry.Smooth.exists_etale_surjective_comp_eq`,
  `AlgebraicGeometry.Smooth.exists_etale_surjective_pullback_section`: a smooth surjective
  morphism has a section after base change along an étale surjective morphism.
* `AlgebraicGeometry.Smooth.exists_etale_surjective_pullback_map_comp_eq`: for a closed subscheme
  `Z` of `S`, a smooth surjective `S`-scheme `X` and a surjective morphism `q : X ×_S Z ⟶ P` to an
  unramified `Z`-scheme, every morphism `T ×_S Z ⟶ P` lifts along `q` to a morphism `T ⟶ X` étale
  locally on `T`.

## References

* The Stacks Project, More on Morphisms, Lemmas 37.38.5 and 37.38.6,
  [Tag 057G](https://stacks.math.columbia.edu/tag/057G) and
  [Tag 055U](https://stacks.math.columbia.edu/tag/055U).
* A. Grothendieck, *Éléments de géométrie algébrique IV*, Corollaire 17.16.3.
-/

public section

open CategoryTheory Limits

universe u v

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- The case of a finite extension in
`AlgebraicGeometry.Smooth.exists_etale_comp_eq_of_isSeparable`: a point of a smooth `S`-scheme over
`s` with values in a finite separable extension `K` of `κ(s)` factors through a morphism over `S`
from an étale `S`-scheme. -/
private theorem Smooth.exists_etale_comp_eq_of_finiteDimensional (f : X ⟶ S) [Smooth f] (s : S)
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
  -- Membership in `S.affineOpens` is `IsAffineOpen` by definition.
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
    rw [hP, ← hU.SpecMap_evaluation_fromSpec hsU]
    simp only [Q₀, gB, ← Spec.map_comp_assoc]
    congr 2
    ext r
    exact congr($hφθ r)
  -- The section `τ` passes through the point `P' ≫ e` of affine space.
  have hτ : Q₀ ≫ τ = P' ≫ e := by
    refine AffineSpace.hom_ext ?_ fun i ↦ ?_
    · rw [Category.assoc, AffineSpace.homOfVector_over, hQ₀, Category.assoc, hef, ← hP',
        Category.assoc]
    · -- `τ` sends the coordinate `i` to `b i`, which `φ` sends to the coordinate of `P' ≫ e`.
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
        ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply,
        ConcreteCategory.hom_ofHom, hb, Iso.hom_inv_id_apply]
  refine ⟨pullback e τ, pullback.snd e τ ≫ gB, pullback.fst e τ ≫ V.ι,
    pullback.lift P' Q₀ hτ.symm, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hef, pullback.condition_assoc, AffineSpace.homOfVector_over]
  · rw [pullback.lift_fst_assoc, hP']

/-- **Points with separable residue fields lie on étale-local sections.** Let `f : X ⟶ S` be
smooth, let `s` be a point of `S`, and let `P : Spec K ⟶ X` be a point of `X` over `s` with values
in a separable algebraic extension `K` of the residue field `κ(s)`, possibly infinite, such as a
separable closure. Then there are an étale morphism `g : W ⟶ S` and a morphism `σ : W ⟶ X` over
`S`, that is, a section of the base change of `f` along `g`, such that `P` factors through `σ`.

Taking for `P` the canonical point `Spec κ(x) ⟶ X` of a point `x` with `κ(x)` separable algebraic
over `κ(f x)` gives `AlgebraicGeometry.Smooth.exists_etale_isIso_residueFieldMap`. -/
theorem Smooth.exists_etale_comp_eq_of_isSeparable (f : X ⟶ S) [Smooth f] (s : S)
    {K : Type u} [Field K] [Algebra (S.residueField s) K]
    [Algebra.IsSeparable (S.residueField s) K] (P : Spec (.of K) ⟶ X)
    (hP : P ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) K)) ≫
      S.fromSpecResidueField s) :
    ∃ (W : Scheme.{u}) (g : W ⟶ S) (σ : W ⟶ X) (Q : Spec (.of K) ⟶ W),
      Etale g ∧ σ ≫ f = g ∧ Q ≫ σ = P := by
  let x := P (IsLocalRing.closedPoint K)
  obtain rfl : f x = s := (Scheme.Hom.comp_apply P f _).symm.trans (by
    rw [hP]
    exact (Scheme.Hom.comp_apply _ _ _).trans (S.fromSpecResidueField_apply s _))
  -- `P` factors through `Spec κ(x)`, and `κ(f x) ⟶ K` factors through `κ(x)`.
  let φ : X.residueField x ⟶ .of K := X.descResidueField (Scheme.stalkClosedPointTo P)
  have hφ : Spec.map φ ≫ X.fromSpecResidueField x = P :=
    X.descResidueField_stalkClosedPointTo_fromSpecResidueField K P
  have hcomp : f.residueFieldMap x ≫ φ =
      CommRingCat.ofHom (algebraMap (S.residueField (f x)) K) :=
    Scheme.eq_of_SpecMap_comp_fromSpecResidueField (by simp [reassoc_of% hφ, hP])
  let := (f.residueFieldMap x).hom.toAlgebra
  let := φ.hom.toAlgebra
  have : IsScalarTower (S.residueField (f x)) (X.residueField x) K :=
    .of_algebraMap_eq' (by
      rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp,
        hcomp, CommRingCat.hom_ofHom])
  have : Algebra.IsSeparable (S.residueField (f x)) (X.residueField x) :=
    Algebra.isSeparable_tower_bot_of_isSeparable _ _ K
  -- `κ(x)` is finitely generated as a field over `κ(f x)`, and it is algebraic, so it is finite.
  have : Algebra.EssFiniteType (S.residueField (f x)) (X.residueField x) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact f.essFiniteType_residueFieldMap x
  have : FiniteDimensional (S.residueField (f x)) (X.residueField x) :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨W, g, σ, Q, hg, hσ, hQ⟩ := exists_etale_comp_eq_of_finiteDimensional f (f x)
    (K := X.residueField x) (X.fromSpecResidueField x)
    (by simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom] using
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x).symm)
  exact ⟨W, g, σ, Spec.map φ ≫ Q, hg, hσ, by rw [Category.assoc, hQ, hφ]⟩

/-- **Étale-local sections through points with separable residue fields.** Let `f : X ⟶ S` be
smooth, and let `x` be a point of `X` whose residue field `κ(x)` is separable algebraic over
`κ(f x)`, for instance a closed point of its fibre with separable residue field. Then there are an
étale morphism `g : W ⟶ S`, a morphism `σ : W ⟶ X` over `S`, that is, a section of the base change
of `f` along `g`, and a point `w` of `W` with `σ w = x` such that `σ` induces an isomorphism
`κ(x) ≅ κ(w)` of residue fields. In particular `g w = f x`, and `κ(w) ≅ κ(x)` over `κ(f x)`.
This is a weak form of Stacks Tag 057G, which moreover makes `σ` an immersion and `w` the only point
of `W` over `f x`. -/
theorem Smooth.exists_etale_isIso_residueFieldMap (f : X ⟶ S) [Smooth f] (x : X)
    (hsep : letI := (f.residueFieldMap x).hom.toAlgebra
      Algebra.IsSeparable (S.residueField (f x)) (X.residueField x)) :
    ∃ (W : Scheme.{u}) (g : W ⟶ S) (σ : W ⟶ X) (w : W),
      Etale g ∧ σ ≫ f = g ∧ σ w = x ∧ IsIso (σ.residueFieldMap w) := by
  let := (f.residueFieldMap x).hom.toAlgebra
  obtain ⟨W, g, σ, Q, hg, hσ, hQ⟩ := exists_etale_comp_eq_of_isSeparable f (f x)
    (K := X.residueField x) (X.fromSpecResidueField x)
    (by simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom] using
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x).symm)
  let w := Q (IsLocalRing.closedPoint (X.residueField x))
  have hw : σ w = x := (Scheme.Hom.comp_apply Q σ _).symm.trans (by
    rw [hQ]
    exact Scheme.fromSpecResidueField_apply x _)
  exact ⟨W, g, σ, w, hg, hσ, hw,
    σ.isIso_residueFieldMap_of_comp_eq_fromSpecResidueField Q hQ⟩

/-- **Étale-local sections through finitely many points.** Let `fᵢ : Xᵢ ⟶ S` be finitely many smooth
morphisms, for instance the same one several times. Let `s` be a point of `S`, let `K` be a
separable algebraic extension of the residue field `κ(s)`, possibly infinite, such as a separable
closure, and let `Pᵢ : Spec K ⟶ Xᵢ` be points over `s`. Then there are one étale morphism
`g : W ⟶ S`, a point `Q : Spec K ⟶ W` over `s`, and for every `i` a morphism `σᵢ : W ⟶ Xᵢ` over `S`
which sends `Q` to `Pᵢ`. -/
theorem Smooth.exists_etale_forall_exists_comp_eq {ι : Type v} [Finite ι] {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) [∀ i, Smooth (f i)] (s : S) {K : Type u} [Field K]
    [Algebra (S.residueField s) K] [Algebra.IsSeparable (S.residueField s) K]
    (P : ∀ i, Spec (.of K) ⟶ X i)
    (hP : ∀ i, P i ≫ f i = Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) K)) ≫
      S.fromSpecResidueField s) :
    ∃ (W : Scheme.{u}) (g : W ⟶ S) (Q : Spec (.of K) ⟶ W),
      Etale g ∧ Q ≫ g = Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) K)) ≫
        S.fromSpecResidueField s ∧ ∀ i, ∃ σ : W ⟶ X i, σ ≫ f i = g ∧ Q ≫ σ = P i := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨W, g, Q, hg, hQ, h⟩ := ih (fun i ↦ f (e i)) (fun i ↦ P (e i)) fun i ↦ hP (e i)
    exact ⟨W, g, Q, hg, hQ, e.forall_congr_right.mp h⟩
  | h_empty => exact ⟨S, 𝟙 S, _, inferInstance, Category.comp_id _, fun i ↦ i.elim⟩
  | h_option ih =>
    -- Take the fibre product of the étale `S`-schemes for the old points and for the new one.
    obtain ⟨W, g, Q, hg, hQ, h⟩ := ih (fun i ↦ f (some i)) (fun i ↦ P (some i))
      fun i ↦ hP (some i)
    obtain ⟨W', g', σ', Q', hg', hσ', hQ'⟩ :=
      exists_etale_comp_eq_of_isSeparable (f none) s (P none) (hP none)
    refine ⟨pullback g g', pullback.fst g g' ≫ g,
      pullback.lift Q Q' (by rw [hQ, ← hσ', reassoc_of% hQ', hP]), inferInstance, ?_, ?_⟩
    · rw [pullback.lift_fst_assoc, hQ]
    · rintro (_ | i)
      · exact ⟨pullback.snd g g' ≫ σ', by rw [Category.assoc, hσ', pullback.condition],
          by rw [pullback.lift_snd_assoc, hQ']⟩
      · obtain ⟨σ, hσ, hQσ⟩ := h i
        exact ⟨pullback.fst g g' ≫ σ, by rw [Category.assoc, hσ],
          by rw [pullback.lift_fst_assoc, hQσ]⟩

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
    -- `f.fiberToSpecResidueField (f x)` is by definition `pullback.snd`, a base change of `f`.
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

section ClosedImmersion

open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry

variable {S Z : Scheme.{u}} (i : Z ⟶ S) {P : Over Z}

/-- Two morphisms `a` and `b` from `W ×_S Z` to an unramified `Z`-scheme agree over an open
subscheme `U` of `W` containing the complement of `Z`: the points of `W ×_S Z` in `U` are those of
the equalizer of `a` and `b`. -/
private theorem exists_opens_forall_mem_iff_mem_range_equalizer [IsClosedImmersion i] {W : Over S}
    [FormallyUnramified P.hom] [LocallyOfFiniteType P.hom] (a b : (Over.pullback i).obj W ⟶ P) :
    ∃ U : W.left.Opens, (∀ w ∉ Set.range (pullback.fst W.hom i), w ∈ U) ∧
      ∀ z, pullback.fst W.hom i z ∈ U ↔ z ∈ Set.range (equalizer.ι a b).left := by
  -- The equalizer is open in the closed subscheme `W ×_S Z`, so its complement is closed in `W`.
  let r := pullback.fst W.hom i
  have hE : IsOpen (Set.range (equalizer.ι a b).left) :=
    (equalizer.ι a b).left.isOpenEmbedding.isOpen_range
  refine ⟨⟨(r '' (Set.range (equalizer.ι a b).left)ᶜ)ᶜ,
    (r.isClosedEmbedding.isClosedMap _ hE.isClosed_compl).isOpen_compl⟩, ?_, fun z ↦ ?_⟩
  · rintro w hw ⟨z, -, rfl⟩
    exact hw ⟨z, rfl⟩
  · rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_mk, Set.mem_compl_iff,
      r.isClosedEmbedding.injective.mem_set_image, Set.notMem_compl_iff]

/-- Let `q : X ×_S Z ⟶ P` be surjective and `ξ : T ×_S Z ⟶ P` arbitrary, where `X ⟶ S` is
surjective. Every point of `T` is the image of a point of the open subscheme of `X ×_S T` over which
`q` and `ξ` agree. -/
private theorem exists_mem_snd_left_eq {X T : Over S} [Surjective X.hom]
    (q : (Over.pullback i).obj X ⟶ P) [Surjective q.left] (ξ : (Over.pullback i).obj T ⟶ P)
    {U : (X ⊗ T).left.Opens} (hU₁ : ∀ w ∉ Set.range (pullback.fst (X ⊗ T).hom i), w ∈ U)
    (hU₂ : ∀ z, pullback.fst (X ⊗ T).hom i z ∈ U ↔
      z ∈ Set.range (equalizer.ι ((Over.pullback i).map (fst X T) ≫ q)
        ((Over.pullback i).map (snd X T) ≫ ξ)).left) (t : T.left) :
    ∃ w ∈ U, (snd X T).left w = t := by
  let F := Over.pullback i
  have hsnd : (snd X T).left = pullback.snd X.hom T.hom := Over.snd_left
  by_cases ht : t ∈ Set.range (pullback.fst T.hom i)
  · -- Over a point `z` of `T ×_S Z`, choose a point of the fibre product `V` of `q` and `ξ`.
    obtain ⟨z, rfl⟩ := ht
    obtain ⟨y, hy⟩ := q.left.surjective (ξ.left z)
    obtain ⟨e, -, he⟩ := Scheme.Pullback.exists_preimage_pullback y z hy
    let V : Over Z := Over.mk (pullback.fst q.left ξ.left ≫ (F.obj X).hom)
    let v₁ : V ⟶ F.obj X := Over.homMk (pullback.fst q.left ξ.left)
    let v₂ : V ⟶ F.obj T := Over.homMk (pullback.snd q.left ξ.left) (by
      have h := pullback.condition (f := q.left) (g := ξ.left)
      simp only [V, Over.mk_hom]
      rw [← Over.w q, ← Over.w ξ, reassoc_of% h])
    let m : V ⟶ F.obj (X ⊗ T) := lift v₁ v₂ ≫ Functor.LaxMonoidal.μ F X T
    have hm₁ : m ≫ F.map (fst X T) = v₁ := by simp [m]
    have hm₂ : m ≫ F.map (snd X T) = v₂ := by simp [m]
    have hm : m ≫ F.map (fst X T) ≫ q = m ≫ F.map (snd X T) ≫ ξ := by
      rw [reassoc_of% hm₁, reassoc_of% hm₂]
      exact Over.OverMorphism.ext pullback.condition
    refine ⟨pullback.fst (X ⊗ T).hom i (m.left e), (hU₂ _).2 ?_, ?_⟩
    · exact ⟨(equalizer.lift m hm).left e, by
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, equalizer.lift_ι]⟩
    · have h : m.left ≫ pullback.fst (X ⊗ T).hom i ≫ (snd X T).left =
          pullback.snd q.left ξ.left ≫ pullback.fst T.hom i := by
        rw [← (Over.isPullback_pullback_map_left i (snd X T)).w, ← Category.assoc,
          ← Over.comp_left, hm₂]
        simp only [v₂, Over.homMk_left]
      rw [← he, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]
  · -- Away from `Z`, any point of `X ×_S T` over `t` will do.
    obtain ⟨x, hx⟩ := X.hom.surjective (T.hom t)
    obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x t hx
    refine ⟨w, hU₁ w ?_, by rw [hsnd]; exact hw⟩
    rintro ⟨w', rfl⟩
    refine ht ⟨(F.map (snd X T)).left w', ?_⟩
    rw [← Scheme.Hom.comp_apply, (Over.isPullback_pullback_map_left i (snd X T)).w,
      Scheme.Hom.comp_apply, hsnd]
    exact hw

/-- **Lifting points along a map from the restriction of a smooth scheme to a closed subscheme.**
Let `i : Z ⟶ S` be a closed immersion, `X` a smooth surjective `S`-scheme, `P` an unramified
`Z`-scheme and `q : X ×_S Z ⟶ P` a surjective morphism over `Z`. For every `S`-scheme `T`, a
morphism `ξ : T ×_S Z ⟶ P` over `Z` is, étale locally on `T`, the composite with `q` of the
restriction of a morphism `σ : T ⟶ X` over `S`.

The condition that `x : X` and `t : T` satisfy `q(x) = ξ(t)` whenever they lie over `Z` cuts out an
open subscheme of `X ×_S T` which is smooth and surjective over `T`, so it has sections étale
locally on `T`. -/
theorem Smooth.exists_etale_surjective_pullback_map_comp_eq [IsClosedImmersion i] {X T : Over S}
    [Smooth X.hom] [Surjective X.hom] [FormallyUnramified P.hom] [LocallyOfFiniteType P.hom]
    (q : (Over.pullback i).obj X ⟶ P) [Surjective q.left] (ξ : (Over.pullback i).obj T ⟶ P) :
    ∃ (T' : Over S) (g : T' ⟶ T) (σ : T' ⟶ X), Etale g.left ∧ Surjective g.left ∧
      (Over.pullback i).map σ ≫ q = (Over.pullback i).map g ≫ ξ := by
  let a := (Over.pullback i).map (fst X T) ≫ q
  let b := (Over.pullback i).map (snd X T) ≫ ξ
  obtain ⟨U, hU₁, hU₂⟩ := exists_opens_forall_mem_iff_mem_range_equalizer i a b
  have hsm : Smooth (snd X T).left := by
    rw [Over.snd_left]
    infer_instance
  have hsurj : Surjective (U.ι ≫ (snd X T).left) := by
    refine ⟨fun t ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := exists_mem_snd_left_eq i q ξ hU₁ hU₂ t
    exact ⟨⟨w, hw⟩, rfl⟩
  obtain ⟨T', g, σ, hg, hgs, hσ⟩ := Smooth.exists_etale_surjective_comp_eq (U.ι ≫ (snd X T).left)
  let s : Over.mk (g ≫ T.hom) ⟶ X ⊗ T := Over.homMk (σ ≫ U.ι) (by
    simp only [Over.mk_hom, ← hσ, Category.assoc, Over.w])
  have hs : (s ≫ snd X T).left = g := by
    simpa only [s, Over.comp_left, Over.homMk_left, Category.assoc] using hσ
  refine ⟨_, s ≫ snd X T, s ≫ fst X T, by rwa [hs], by rwa [hs], ?_⟩
  simp only [Functor.map_comp, Category.assoc]
  refine Over.OverMorphism.ext ((comp_left_eq_iff_range_subset_equalizer a b
    ((Over.pullback i).map s).left).2 ?_)
  rintro _ ⟨y, rfl⟩
  refine (hU₂ _).1 ?_
  rw [← Scheme.Hom.comp_apply, (Over.isPullback_pullback_map_left i s).w, Scheme.Hom.comp_apply]
  exact (σ (pullback.fst _ i y)).property

end ClosedImmersion

end AlgebraicGeometry
