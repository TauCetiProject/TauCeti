/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Dress.SpectralSequence

/-!
# Naturality of Dress's cohomological Serre spectral sequence

Dress's spectral sequence `TopCat.Hom.dressSpectralSequence` of a continuous map `p : E ⟶ B` is that
of the double complex of singular cochains of the simplicial space of lifts along `p` of singular
simplices of `B`. It is functorial in two ways.

* A commutative square from `p` to `p' : E' ⟶ B'`, with top map `f : E ⟶ E'` and bottom map
  `g : B ⟶ B'`, induces a map of simplicial spaces of lifts, and so a map of spectral sequences.
* A morphism `ψ : M ⟶ M'` of value modules induces postcomposition of cochains with `ψ`, and so a
  map of spectral sequences.

This file constructs both maps and computes them on the first two pages and on the abutment. For
Serre fibrations the result is that, under the identifications of the Serre spectral sequence

`E₂^{s,q} = H^s(B; H^q(F; M)) ⇒ H^{s+q}(E; M)`,

a commutative square acts on the second page by the pullback of local-system cohomology along `g`,
followed by the map of local systems given on the fibre over `b` by the restriction along
`p⁻¹(b) → p'⁻¹(g b)`, and on the abutment by `f^* : H^n(E'; M) → H^n(E; M)`; a morphism of values
acts by the maps it induces on the cohomology of the fibres and of `E`.

As the spectral sequence lives in the opposite of the category of modules, the map induced by a
square goes from the spectral sequence of `p` to that of `p'`, and the map induced by `ψ : M ⟶ M'`
from the one with values in `M'` to the one with values in `M`.

## Main definitions

* `CategoryTheory.CommSq.dressSpectralSequenceMap`: the map of spectral sequences induced by a
  commutative square, with `CategoryTheory.CommSq.dressSpectralObjectMap` on spectral objects.
* `TopCat.Hom.dressSpectralSequenceValueMap`: the map of spectral sequences induced by a morphism of
  value modules, with `TopCat.Hom.dressSpectralObjectValueMap` on spectral objects.

## Main results

* `CategoryTheory.CommSq.dressSpectralSequenceSecondPageXIsoCohomology_hom_naturality`: the map
  induced by a map of Serre fibrations on the second page.
* `CategoryTheory.CommSq.dressSpectralSequenceAbutmentIso_hom_naturality`: the map induced by a
  commutative square on the abutment.
* `TauCeti.TopCat.dressSpectralSequenceSecondPageXIsoCohomology_hom_naturality_coeff` and
  `TopCat.Hom.dressSpectralSequenceAbutmentIso_hom_naturality_coeff`: the same for a morphism of
  value modules.
* `CategoryTheory.CommSq.dressSpectralSequenceValueMap_comp_dressSpectralSequenceMap`: the maps
  induced by a commutative square and by a morphism of values commute.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti TauCeti.LocalCoefficientSystem

open scoped Simplicial

universe w w' v u

namespace TopCat.Hom

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  {R : C} {k : Type*} [Ring k] [Linear k C] {M M' : C}
  {E B E' B' : TopCat.{w}} {p : E ⟶ B} {p' : E' ⟶ B'}

/-- If a map `φ` of Dress's double complexes and a map `a` of opposite singular cochain complexes of
the total spaces commute in every degree with the maps of cochains induced by
`TopCat.Hom.constLift`, then they commute with the maps `TopCat.Hom.simplexLiftsTotalι`. -/
private lemma simplexLiftsTotalι_comp_total_map
    (φ : p.simplexLiftsDoubleComplex R k M ⟶ p'.simplexLiftsDoubleComplex R k M')
    (a : (E.singularCochainComplex R k M).op ⟶ (E'.singularCochainComplex R k M').op)
    (h : ∀ n : ℕ, (cochainsOp R k M).map (↾(p.constLift (s := .op ⦋n⦌))) ≫ (φ.f n).f 0 =
      a.f n ≫ (cochainsOp R k M').map (↾(p'.constLift (s := .op ⦋n⦌)))) :
    p.simplexLiftsTotalι R k M ≫ HomologicalComplex₂.total.map φ (ComplexShape.down ℕ) =
      a ≫ p'.simplexLiftsTotalι R k M' := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, simplexLiftsTotalι_f,
    simplexLiftsTotalι_f]
  -- the entries of the double complex are cochain modules only after unfolding it, so the
  -- composites are reassociated as terms
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (HomologicalComplex₂.ιTotal_map _ _ φ (ComplexShape.down ℕ) n 0 n (add_zero n))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (h n)).trans (Category.assoc _ _ _))))

/-- If a map `φ` of Dress's double complexes and a map `a` of singular cochain complexes of the
total spaces commute with the quasi-isomorphisms `TopCat.Hom.simplexLiftsTotalι`, then `φ` and `a`
induce the same map on cohomology. -/
private lemma simplexLiftsTotalHomologyIso_hom_comp_op
    (φ : p.simplexLiftsDoubleComplex R k M ⟶ p'.simplexLiftsDoubleComplex R k M')
    (a : E'.singularCochainComplex R k M' ⟶ E.singularCochainComplex R k M)
    (h : p.simplexLiftsTotalι R k M ≫ HomologicalComplex₂.total.map φ (ComplexShape.down ℕ) =
      (HomologicalComplex.opFunctor _ (ComplexShape.up ℕ)).map a.op ≫ p'.simplexLiftsTotalι R k M')
    (n : ℕ) :
    HomologicalComplex.homologyMap (HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)) n ≫
        (p'.simplexLiftsTotalHomologyIso R k M' n).hom =
      (p.simplexLiftsTotalHomologyIso R k M n).hom ≫ (HomologicalComplex.homologyMap a n).op := by
  rw [← cancel_epi (HomologicalComplex.homologyMap (p.simplexLiftsTotalι R k M) n),
    homologyMap_simplexLiftsTotalι_comp_simplexLiftsTotalHomologyIso_hom_assoc,
    ← HomologicalComplex.homologyMap_comp_assoc, h, HomologicalComplex.homologyMap_comp,
    Category.assoc, homologyMap_simplexLiftsTotalι_comp_simplexLiftsTotalHomologyIso_hom]
  exact HomologicalComplex.homologyOp_hom_naturality a n

/-- If a map `φ` of Dress's double complexes acts on the homology of the column in degree `s` by
the opposite of a map `c` of cohomology of spaces of lifts, then the map of spectral sequences it
induces acts by `c` on the first page in that column. -/
private lemma dressSpectralSequenceFirstPageXIso_hom_comp_op
    (φ : p.simplexLiftsDoubleComplex R k M ⟶ p'.simplexLiftsDoubleComplex R k M') (s q : ℕ)
    (c : (p'.simplexLifts _⦋s⦌).singularCohomology R k M' q ⟶
      (p.simplexLifts _⦋s⦌).singularCohomology R k M q)
    (h : HomologicalComplex.homologyMap (φ.f s) q ≫
        (((p'.simplexLifts _⦋s⦌).singularCochainComplex R k M').homologyOp q).hom =
      (((p.simplexLifts _⦋s⦌).singularCochainComplex R k M).homologyOp q).hom ≫ c.op) :
    ((HomologicalComplex₂.columnFiltrationSpectralSequenceMap φ).hom 2).f
          (-(q : ℤ) - 2 * s, s) ≫
        (p'.dressSpectralSequenceFirstPageXIso R k M' s q).hom =
      (p.dressSpectralSequenceFirstPageXIso R k M s q).hom ≫ c.op := by
  rw [dressSpectralSequenceFirstPageXIso_hom, dressSpectralSequenceFirstPageXIso_hom]
  -- The columns are opposite singular cochain complexes by definition
  -- (`simplexLiftsDoubleComplex_X`), and the composites are typed by the columns, so `rw` finds no
  -- type-correct motive, and the squares are composed as terms.
  exact (HomologicalComplex₂.columnFiltrationSpectralSequenceFirstPageXIso_hom_naturality_assoc
    φ s q _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

/-- If a map `φ` of Dress's double complexes acts on the homology of each column by the opposite of
the component of a map `χ` of cosimplicial modules of cohomology of spaces of lifts, then the
identification of the homology of the columns carries `φ` to the map induced by `χ`. -/
private lemma simplexLiftsDoubleComplexColumnHomologyIso_hom_comp_op
    (φ : p.simplexLiftsDoubleComplex R k M ⟶ p'.simplexLiftsDoubleComplex R k M') (q : ℕ)
    (χ : p'.simplexLiftsCohomology R k M' q ⟶ p.simplexLiftsCohomology R k M q)
    (h : ∀ s : ℕ, HomologicalComplex.homologyMap (φ.f s) q ≫
        (((p'.simplexLifts _⦋s⦌).singularCochainComplex R k M').homologyOp q).hom =
      (((p.simplexLifts _⦋s⦌).singularCochainComplex R k M).homologyOp q).hom ≫ (χ.app ⦋s⦌).op) :
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).map φ ≫
        (p'.simplexLiftsDoubleComplexColumnHomologyIso R k M' q).hom =
      (p.simplexLiftsDoubleComplexColumnHomologyIso R k M q).hom ≫
        (alternatingFaceMapComplex _).map (NatTrans.op χ) := by
  ext s : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    simplexLiftsDoubleComplexColumnHomologyIso_hom_f,
    simplexLiftsDoubleComplexColumnHomologyIso_hom_f]
  -- the composites are typed by the columns, which are opposite singular cochain complexes by
  -- definition, so the square `h s` is applied as a term
  exact h s

/-- Under the hypothesis of `simplexLiftsDoubleComplexColumnHomologyIso_hom_comp_op`, the map of
spectral sequences induced by `φ` acts on the second page by the map induced by `χ`. -/
private lemma dressSpectralSequenceSecondPageXIso_hom_comp_op
    (φ : p.simplexLiftsDoubleComplex R k M ⟶ p'.simplexLiftsDoubleComplex R k M') (s q : ℕ)
    (χ : p'.simplexLiftsCohomology R k M' q ⟶ p.simplexLiftsCohomology R k M q)
    (h : ∀ s : ℕ, HomologicalComplex.homologyMap (φ.f s) q ≫
        (((p'.simplexLifts _⦋s⦌).singularCochainComplex R k M').homologyOp q).hom =
      (((p.simplexLifts _⦋s⦌).singularCochainComplex R k M).homologyOp q).hom ≫ (χ.app ⦋s⦌).op) :
    ((HomologicalComplex₂.columnFiltrationSpectralSequenceMap φ).hom 3).f
          (-(q : ℤ) - 2 * s, s) ≫
        (p'.dressSpectralSequenceSecondPageXIso R k M' s q).hom =
      (p.dressSpectralSequenceSecondPageXIso R k M s q).hom ≫
        (HomologicalComplex.homologyMap ((alternatingCofaceMapComplex _).map χ) s).op := by
  rw [dressSpectralSequenceSecondPageXIso_hom, dressSpectralSequenceSecondPageXIso_hom,
    Category.assoc, Category.assoc,
    HomologicalComplex₂.columnFiltrationSpectralSequenceSecondPageXIso_hom_naturality_assoc,
    ← HomologicalComplex.homologyMap_comp_assoc,
    simplexLiftsDoubleComplexColumnHomologyIso_hom_comp_op φ q χ h,
    HomologicalComplex.homologyMap_comp_assoc,
    alternatingFaceMapComplexOpHomologyIso_hom_naturality]

end TopCat.Hom

/-! ### Maps induced by commutative squares -/

namespace CategoryTheory.CommSq

section General

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
  {E B E' B' E'' B'' : TopCat.{w}} {p : E ⟶ B} {p' : E' ⟶ B'} {p'' : E'' ⟶ B''}
  {f : E ⟶ E'} {g : B ⟶ B'} {f' : E' ⟶ E''} {g' : B' ⟶ B''}

/-- The map of Dress's double complexes induced by a commutative square: the map of opposite
singular cochain complexes induced by the map of simplicial spaces of lifts. -/
def simplexLiftsDoubleComplexMap (sq : CommSq f p p' g) :
    p.simplexLiftsDoubleComplex R k M ⟶ p'.simplexLiftsDoubleComplex R k M :=
  (alternatingFaceMapComplex _).map
    (Functor.whiskerRight sq.simplexLiftsMap (singularCochainComplexOpFunctor R k M))

/-- On the column in degree `s`, the map of Dress's double complexes is induced by the map of spaces
of lifts of singular `s`-simplices. -/
@[simp]
lemma simplexLiftsDoubleComplexMap_f (sq : CommSq f p p' g) (s : ℕ) :
    (sq.simplexLiftsDoubleComplexMap R k M).f s =
      (singularCochainComplexOpFunctor R k M).map (sq.simplexLiftsMap.app (.op ⦋s⦌)) :=
  (rfl)

/-- The identity square induces the identity of Dress's double complex. -/
@[simp]
lemma simplexLiftsDoubleComplexMap_id (sq : CommSq (𝟙 E) p p (𝟙 B)) :
    sq.simplexLiftsDoubleComplexMap R k M = 𝟙 _ := by
  rw [simplexLiftsDoubleComplexMap, simplexLiftsMap_id, Functor.whiskerRight_id']
  exact (alternatingFaceMapComplex _).map_id _

/-- The maps of Dress's double complexes induced by two squares compose to the map induced by their
horizontal composite. -/
@[reassoc (attr := simp)]
lemma simplexLiftsDoubleComplexMap_comp_simplexLiftsDoubleComplexMap (sq : CommSq f p p' g)
    (sq' : CommSq f' p' p'' g') :
    sq.simplexLiftsDoubleComplexMap R k M ≫ sq'.simplexLiftsDoubleComplexMap R k M =
      (sq.horiz_comp sq').simplexLiftsDoubleComplexMap R k M := by
  rw [simplexLiftsDoubleComplexMap, simplexLiftsDoubleComplexMap, simplexLiftsDoubleComplexMap,
    ← simplexLiftsMap_comp_simplexLiftsMap, Functor.whiskerRight_comp]
  exact ((alternatingFaceMapComplex _).map_comp _ _).symm

/-- The quasi-isomorphism from the opposite singular cochain complex of the total space to the total
complex of Dress's double complex is natural in commutative squares. -/
@[reassoc]
lemma simplexLiftsTotalι_naturality (sq : CommSq f p p' g) :
    p.simplexLiftsTotalι R k M ≫
        HomologicalComplex₂.total.map (sq.simplexLiftsDoubleComplexMap R k M)
          (ComplexShape.down ℕ) =
      (HomologicalComplex.opFunctor _ (ComplexShape.up ℕ)).map
          (TopCat.singularCochainComplexMap f).op ≫ p'.simplexLiftsTotalι R k M := by
  refine TopCat.Hom.simplexLiftsTotalι_comp_total_map _ _ fun n ↦ ?_
  have h : (↾(p.constLift (s := .op ⦋n⦌))) ≫
      (TopCat.toSSet.map (sq.simplexLiftsMap.app (.op ⦋n⦌))).app (.op ⦋0⦌) =
        (TopCat.toSSet.map f).app (.op ⦋n⦌) ≫ ↾(p'.constLift) := by
    ext σ
    exact sq.toSSet_map_simplexLiftsMap_app_constLift σ
  have h' := congrArg (cochainsOp R k M).map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  rwa [simplexLiftsDoubleComplexMap_f, singularCochainComplexOpFunctor_map_f,
    ← singularCochainComplexOpFunctor_map, singularCochainComplexOpFunctor_map_f]

/-- The identification of the homology of the total complex of Dress's double complex with the
cohomology of the total space carries the map induced by a commutative square to the restriction
along its top map. -/
@[reassoc]
lemma simplexLiftsTotalHomologyIso_hom_naturality (sq : CommSq f p p' g) (n : ℕ) :
    HomologicalComplex.homologyMap (HomologicalComplex₂.total.map
        (sq.simplexLiftsDoubleComplexMap R k M) (ComplexShape.down ℕ)) n ≫
        (p'.simplexLiftsTotalHomologyIso R k M n).hom =
      (p.simplexLiftsTotalHomologyIso R k M n).hom ≫
        (TopCat.singularCohomologyMap f n).op :=
  TopCat.Hom.simplexLiftsTotalHomologyIso_hom_comp_op _ (TopCat.singularCochainComplexMap f)
    (sq.simplexLiftsTotalι_naturality R k M) n

/-- The map of the spectral objects of Dress's double complexes induced by a commutative square. -/
abbrev dressSpectralObjectMap (sq : CommSq f p p' g) :
    p.dressSpectralObject R k M ⟶ p'.dressSpectralObject R k M :=
  HomologicalComplex₂.columnFiltrationSpectralObjectMap (sq.simplexLiftsDoubleComplexMap R k M)

/-- The identity square induces the identity of the spectral object of Dress's double complex. -/
@[simp]
lemma dressSpectralObjectMap_id (sq : CommSq (𝟙 E) p p (𝟙 B)) :
    sq.dressSpectralObjectMap R k M = 𝟙 _ :=
  (congrArg _ (sq.simplexLiftsDoubleComplexMap_id R k M)).trans
    HomologicalComplex₂.columnFiltrationSpectralObjectMap_id

/-- The maps of the spectral objects of Dress's double complexes induced by two squares compose to
the map induced by their horizontal composite. -/
@[reassoc (attr := simp)]
lemma dressSpectralObjectMap_comp_dressSpectralObjectMap (sq : CommSq f p p' g)
    (sq' : CommSq f' p' p'' g') :
    sq.dressSpectralObjectMap R k M ≫ sq'.dressSpectralObjectMap R k M =
      (sq.horiz_comp sq').dressSpectralObjectMap R k M :=
  (HomologicalComplex₂.columnFiltrationSpectralObjectMap_comp _ _).symm.trans
    (congrArg _ (sq.simplexLiftsDoubleComplexMap_comp_simplexLiftsDoubleComplexMap R k M sq'))

/-- **Functoriality of Dress's spectral sequence.** A commutative square from `p` to `p'` induces a
map from the spectral sequence of `p` to that of `p'`, in the opposite of the category of modules.
-/
abbrev dressSpectralSequenceMap (sq : CommSq f p p' g) :
    p.dressSpectralSequence R k M ⟶ p'.dressSpectralSequence R k M :=
  HomologicalComplex₂.columnFiltrationSpectralSequenceMap (sq.simplexLiftsDoubleComplexMap R k M)

/-- The identity square induces the identity of Dress's spectral sequence. -/
@[simp]
lemma dressSpectralSequenceMap_id (sq : CommSq (𝟙 E) p p (𝟙 B)) :
    sq.dressSpectralSequenceMap R k M = 𝟙 _ :=
  (congrArg _ (sq.simplexLiftsDoubleComplexMap_id R k M)).trans
    HomologicalComplex₂.columnFiltrationSpectralSequenceMap_id

/-- The maps of Dress's spectral sequences induced by two squares compose to the map induced by
their horizontal composite. -/
@[reassoc (attr := simp)]
lemma dressSpectralSequenceMap_comp_dressSpectralSequenceMap (sq : CommSq f p p' g)
    (sq' : CommSq f' p' p'' g') :
    sq.dressSpectralSequenceMap R k M ≫ sq'.dressSpectralSequenceMap R k M =
      (sq.horiz_comp sq').dressSpectralSequenceMap R k M :=
  (HomologicalComplex₂.columnFiltrationSpectralSequenceMap_comp _ _).symm.trans
    (congrArg _ (sq.simplexLiftsDoubleComplexMap_comp_simplexLiftsDoubleComplexMap R k M sq'))

/-- **The abutment of Dress's spectral sequence is natural in commutative squares.** On the abutment
`H^n(E; M)`, a commutative square with top map `f : E ⟶ E'` acts by `f^*`. -/
@[reassoc]
lemma dressSpectralSequenceAbutmentIso_hom_naturality (sq : CommSq f p p' g) (n : ℕ) :
    ((sq.dressSpectralObjectMap R k M).hom (-n)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (p'.dressSpectralSequenceAbutmentIso R k M n).hom =
      (p.dressSpectralSequenceAbutmentIso R k M n).hom ≫
        (TopCat.singularCohomologyMap f n).op := by
  rw [TopCat.Hom.dressSpectralSequenceAbutmentIso_hom,
    TopCat.Hom.dressSpectralSequenceAbutmentIso_hom, Category.assoc,
    ← simplexLiftsTotalHomologyIso_hom_naturality]
  exact HomologicalComplex₂.columnFiltrationSpectralObjectMap_abutment_naturality_assoc
    (sq.simplexLiftsDoubleComplexMap R k M) n _

/-- On the homology of the column in degree `s`, the map of Dress's double complexes induced by a
commutative square is the opposite of the restriction along the map of spaces of lifts. -/
private lemma homologyMap_simplexLiftsDoubleComplexMap_f_comp_homologyOp_hom
    (sq : CommSq f p p' g) (q s : ℕ) :
    HomologicalComplex.homologyMap ((sq.simplexLiftsDoubleComplexMap R k M).f s) q ≫
        (((p'.simplexLifts _⦋s⦌).singularCochainComplex R k M).homologyOp q).hom =
      (((p.simplexLifts _⦋s⦌).singularCochainComplex R k M).homologyOp q).hom ≫
        ((sq.simplexLiftsCohomologyMap R k M q).app ⦋s⦌).op := by
  rw [simplexLiftsDoubleComplexMap_f, singularCochainComplexOpFunctor_map,
    simplexLiftsCohomologyMap_app]
  exact HomologicalComplex.homologyOp_hom_naturality _ q

/-- **The first page of Dress's spectral sequence is natural in commutative squares.** On
`H^q(simplexLifts p s; M)`, a commutative square acts by the restriction along the map of spaces of
lifts of singular `s`-simplices. -/
@[reassoc]
lemma dressSpectralSequenceFirstPageXIso_hom_naturality (sq : CommSq f p p' g) (s q : ℕ) :
    ((sq.dressSpectralSequenceMap R k M).hom 2).f (-(q : ℤ) - 2 * s, s) ≫
        (p'.dressSpectralSequenceFirstPageXIso R k M s q).hom =
      (p.dressSpectralSequenceFirstPageXIso R k M s q).hom ≫
        (TopCat.singularCohomologyMap (sq.simplexLiftsMap.app (.op ⦋s⦌)) q).op := by
  rw [← simplexLiftsCohomologyMap_app]
  exact TopCat.Hom.dressSpectralSequenceFirstPageXIso_hom_comp_op _ s q _
    (sq.homologyMap_simplexLiftsDoubleComplexMap_f_comp_homologyOp_hom R k M q s)

/-- The identification of the homology of the columns of Dress's double complex is natural in
commutative squares. -/
@[reassoc]
lemma simplexLiftsDoubleComplexColumnHomologyIso_hom_naturality (sq : CommSq f p p' g) (q : ℕ) :
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (sq.simplexLiftsDoubleComplexMap R k M) ≫
        (p'.simplexLiftsDoubleComplexColumnHomologyIso R k M q).hom =
      (p.simplexLiftsDoubleComplexColumnHomologyIso R k M q).hom ≫
        (alternatingFaceMapComplex _).map (NatTrans.op (sq.simplexLiftsCohomologyMap R k M q)) :=
  TopCat.Hom.simplexLiftsDoubleComplexColumnHomologyIso_hom_comp_op _ q _
    (sq.homologyMap_simplexLiftsDoubleComplexMap_f_comp_homologyOp_hom R k M q)

/-- **The second page of Dress's spectral sequence is natural in commutative squares.** On the
cohomology of the cosimplicial module `s ↦ H^q(simplexLifts p s; M)`, a commutative square acts by
the map induced by the map of simplicial spaces of lifts. -/
@[reassoc]
lemma dressSpectralSequenceSecondPageXIso_hom_naturality (sq : CommSq f p p' g) (s q : ℕ) :
    ((sq.dressSpectralSequenceMap R k M).hom 3).f (-(q : ℤ) - 2 * s, s) ≫
        (p'.dressSpectralSequenceSecondPageXIso R k M s q).hom =
      (p.dressSpectralSequenceSecondPageXIso R k M s q).hom ≫
        (HomologicalComplex.homologyMap ((alternatingCofaceMapComplex _).map
          (sq.simplexLiftsCohomologyMap R k M q)) s).op :=
  TopCat.Hom.dressSpectralSequenceSecondPageXIso_hom_comp_op _ s q _
    (sq.homologyMap_simplexLiftsDoubleComplexMap_f_comp_homologyOp_hom R k M q)

end General

open TauCeti.TopCat

variable {E B E' B' : TopCat.{u}} {f : E ⟶ E'} {p : E ⟶ B} {p' : E' ⟶ B'} {g : B ⟶ B'}
  (sq : CommSq f p p' g) (hp : serreFibrations p) (hp' : serreFibrations p')
  {A : Type w} [Ring A] (R : ModuleCat.{u} A) (k : Type w') [Ring k]
  [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A)

/-- **The second page of the cohomological Serre spectral sequence is natural in maps of Serre
fibrations.** On `E₂^{s,q} = H^s(B; H^q(F; M))`, a map of Serre fibrations over `g : B ⟶ B'` acts by
the pullback of local-system cohomology along `g`, followed by the map induced by the morphism of
local systems of fibre cohomology. -/
@[reassoc]
theorem dressSpectralSequenceSecondPageXIsoCohomology_hom_naturality (s q : ℕ) :
    ((sq.dressSpectralSequenceMap R k M).hom 3).f (-(q : ℤ) - 2 * s, s) ≫
        (dressSpectralSequenceSecondPageXIsoCohomology hp' R k M s q).hom =
      (dressSpectralSequenceSecondPageXIsoCohomology hp R k M s q).hom ≫
        (cohomologyPullback g (serreFiberCohomologyLocalSystem hp' R k M q) s ≫
          cohomologyCoefficientMap
            (sq.serreFiberCohomologyLocalSystemMap hp hp' R k M q) s).op := by
  rw [dressSpectralSequenceSecondPageXIsoCohomology_hom,
    dressSpectralSequenceSecondPageXIsoCohomology_hom,
    dressSpectralSequenceSecondPageXIso_hom_naturality_assoc, Category.assoc, ← op_comp, ← op_comp,
    cohomologyIsoSimplexLifts_hom_naturality]

end CategoryTheory.CommSq

/-! ### Maps induced by morphisms of values -/

namespace TopCat.Hom

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  {E B : TopCat.{w}} (p : E ⟶ B) (R : C) (k : Type*) [Ring k] [Linear k C] {M M' M'' : C}

/-- The map of Dress's double complexes induced by a morphism `ψ : M ⟶ M'` of values of cochains, in
the opposite of the category of modules: the opposite of postcomposition of cochains with `ψ`. -/
def simplexLiftsDoubleComplexValueMap (ψ : M ⟶ M') :
    p.simplexLiftsDoubleComplex R k M' ⟶ p.simplexLiftsDoubleComplex R k M :=
  (alternatingFaceMapComplex _).map
    (Functor.whiskerLeft p.simplexLifts (singularCochainComplexOpFunctorValueMap R k ψ))

/-- On the column in degree `s`, the map of Dress's double complexes induced by a morphism of values
is the change of values of the cochains of the space of lifts of singular `s`-simplices. -/
@[simp]
lemma simplexLiftsDoubleComplexValueMap_f (ψ : M ⟶ M') (s : ℕ) :
    (p.simplexLiftsDoubleComplexValueMap R k ψ).f s =
      (singularCochainComplexOpFunctorValueMap R k ψ).app (p.simplexLifts _⦋s⦌) :=
  (rfl)

/-- The identity of the values induces the identity of Dress's double complex. -/
@[simp]
lemma simplexLiftsDoubleComplexValueMap_id :
    p.simplexLiftsDoubleComplexValueMap R k (𝟙 M) = 𝟙 _ := by
  rw [simplexLiftsDoubleComplexValueMap, singularCochainComplexOpFunctorValueMap_id,
    Functor.whiskerLeft_id']
  exact (alternatingFaceMapComplex _).map_id _

/-- The maps of Dress's double complexes induced by morphisms of values compose, contravariantly. -/
@[reassoc]
lemma simplexLiftsDoubleComplexValueMap_comp (ψ : M ⟶ M') (ψ' : M' ⟶ M'') :
    p.simplexLiftsDoubleComplexValueMap R k (ψ ≫ ψ') =
      p.simplexLiftsDoubleComplexValueMap R k ψ' ≫ p.simplexLiftsDoubleComplexValueMap R k ψ := by
  rw [simplexLiftsDoubleComplexValueMap, simplexLiftsDoubleComplexValueMap,
    simplexLiftsDoubleComplexValueMap, singularCochainComplexOpFunctorValueMap_comp,
    Functor.whiskerLeft_comp]
  exact (alternatingFaceMapComplex _).map_comp _ _

/-- The quasi-isomorphism from the opposite singular cochain complex of `E` to the total complex of
Dress's double complex is natural in the values. -/
@[reassoc]
lemma simplexLiftsTotalι_naturality_coeff (ψ : M ⟶ M') :
    p.simplexLiftsTotalι R k M' ≫
        HomologicalComplex₂.total.map (p.simplexLiftsDoubleComplexValueMap R k ψ)
          (ComplexShape.down ℕ) =
      (HomologicalComplex.opFunctor _ (ComplexShape.up ℕ)).map
          (((TopCat.toSSet.obj E).chainComplex R).linearYonedaObjMap k ψ).op ≫
        p.simplexLiftsTotalι R k M := by
  refine simplexLiftsTotalι_comp_total_map _ _ fun n ↦ ?_
  have hE := singularCochainComplexOpFunctorValueMap_app_f R k ψ E n
  rw [singularCochainComplexOpFunctorValueMap_app] at hE
  rw [simplexLiftsDoubleComplexValueMap_f, singularCochainComplexOpFunctorValueMap_app_f, hE]
  exact (cochainsOpValueMap R k ψ).naturality (↾(p.constLift (s := .op ⦋n⦌)))

/-- The identification of the homology of the total complex of Dress's double complex with the
cohomology of `E` is natural in the values. -/
@[reassoc]
lemma simplexLiftsTotalHomologyIso_hom_naturality_coeff (ψ : M ⟶ M') (n : ℕ) :
    HomologicalComplex.homologyMap (HomologicalComplex₂.total.map
        (p.simplexLiftsDoubleComplexValueMap R k ψ) (ComplexShape.down ℕ)) n ≫
        (p.simplexLiftsTotalHomologyIso R k M n).hom =
      (p.simplexLiftsTotalHomologyIso R k M' n).hom ≫
        (E.singularCohomologyValueMap (R := R) k ψ n).op :=
  simplexLiftsTotalHomologyIso_hom_comp_op _
    (((TopCat.toSSet.obj E).chainComplex R).linearYonedaObjMap k ψ)
    (p.simplexLiftsTotalι_naturality_coeff R k ψ) n

/-- The map of the spectral objects of Dress's double complexes induced by a morphism of values. -/
abbrev dressSpectralObjectValueMap (ψ : M ⟶ M') :
    p.dressSpectralObject R k M' ⟶ p.dressSpectralObject R k M :=
  HomologicalComplex₂.columnFiltrationSpectralObjectMap (p.simplexLiftsDoubleComplexValueMap R k ψ)

/-- The identity of the values induces the identity of the spectral object of Dress's double
complex. -/
@[simp]
lemma dressSpectralObjectValueMap_id :
    p.dressSpectralObjectValueMap R k (𝟙 M) = 𝟙 _ :=
  (congrArg _ (p.simplexLiftsDoubleComplexValueMap_id R k)).trans
    HomologicalComplex₂.columnFiltrationSpectralObjectMap_id

/-- The maps of the spectral objects of Dress's double complexes induced by morphisms of values
compose, contravariantly. -/
@[reassoc]
lemma dressSpectralObjectValueMap_comp (ψ : M ⟶ M') (ψ' : M' ⟶ M'') :
    p.dressSpectralObjectValueMap R k (ψ ≫ ψ') =
      p.dressSpectralObjectValueMap R k ψ' ≫ p.dressSpectralObjectValueMap R k ψ :=
  (congrArg _ (p.simplexLiftsDoubleComplexValueMap_comp R k ψ ψ')).trans
    (HomologicalComplex₂.columnFiltrationSpectralObjectMap_comp _ _)

/-- **Functoriality of Dress's spectral sequence in the values.** A morphism `ψ : M ⟶ M'` induces a
map from the spectral sequence with values in `M'` to the one with values in `M`, in the opposite of
the category of modules. -/
abbrev dressSpectralSequenceValueMap (ψ : M ⟶ M') :
    p.dressSpectralSequence R k M' ⟶ p.dressSpectralSequence R k M :=
  HomologicalComplex₂.columnFiltrationSpectralSequenceMap
    (p.simplexLiftsDoubleComplexValueMap R k ψ)

/-- The identity of the values induces the identity of Dress's spectral sequence. -/
@[simp]
lemma dressSpectralSequenceValueMap_id :
    p.dressSpectralSequenceValueMap R k (𝟙 M) = 𝟙 _ :=
  (congrArg _ (p.simplexLiftsDoubleComplexValueMap_id R k)).trans
    HomologicalComplex₂.columnFiltrationSpectralSequenceMap_id

/-- The maps of Dress's spectral sequences induced by morphisms of values compose, contravariantly.
-/
@[reassoc]
lemma dressSpectralSequenceValueMap_comp (ψ : M ⟶ M') (ψ' : M' ⟶ M'') :
    p.dressSpectralSequenceValueMap R k (ψ ≫ ψ') =
      p.dressSpectralSequenceValueMap R k ψ' ≫ p.dressSpectralSequenceValueMap R k ψ :=
  (congrArg _ (p.simplexLiftsDoubleComplexValueMap_comp R k ψ ψ')).trans
    (HomologicalComplex₂.columnFiltrationSpectralSequenceMap_comp _ _)

/-- **The abutment of Dress's spectral sequence is natural in the values.** On the abutment
`H^n(E; M)`, a morphism of values acts by the map it induces on the cohomology of `E`. -/
@[reassoc]
lemma dressSpectralSequenceAbutmentIso_hom_naturality_coeff (ψ : M ⟶ M') (n : ℕ) :
    ((p.dressSpectralObjectValueMap R k ψ).hom (-n)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (p.dressSpectralSequenceAbutmentIso R k M n).hom =
      (p.dressSpectralSequenceAbutmentIso R k M' n).hom ≫
        (E.singularCohomologyValueMap (R := R) k ψ n).op := by
  rw [dressSpectralSequenceAbutmentIso_hom, dressSpectralSequenceAbutmentIso_hom, Category.assoc,
    ← simplexLiftsTotalHomologyIso_hom_naturality_coeff]
  exact HomologicalComplex₂.columnFiltrationSpectralObjectMap_abutment_naturality_assoc
    (p.simplexLiftsDoubleComplexValueMap R k ψ) n _

/-- On the homology of the column in degree `s`, the map of Dress's double complexes induced by a
morphism of values is the opposite of the change of values on the cohomology of the space of lifts.
-/
private lemma homologyMap_simplexLiftsDoubleComplexValueMap_f_comp_homologyOp_hom (ψ : M ⟶ M')
    (q s : ℕ) :
    HomologicalComplex.homologyMap ((p.simplexLiftsDoubleComplexValueMap R k ψ).f s) q ≫
        (((p.simplexLifts _⦋s⦌).singularCochainComplex R k M).homologyOp q).hom =
      (((p.simplexLifts _⦋s⦌).singularCochainComplex R k M').homologyOp q).hom ≫
        ((p.simplexLiftsCohomologyValueMap R k q ψ).app ⦋s⦌).op := by
  rw [simplexLiftsDoubleComplexValueMap_f, simplexLiftsCohomologyValueMap_app]
  exact homologyMap_singularCochainComplexOpFunctorValueMap_app_comp_homologyOp_hom R k ψ _ q

/-- **The first page of Dress's spectral sequence is natural in the values.** On
`H^q(simplexLifts p s; M)`, a morphism of values acts by the map it induces on cohomology. -/
@[reassoc]
lemma dressSpectralSequenceFirstPageXIso_hom_naturality_coeff (ψ : M ⟶ M') (s q : ℕ) :
    ((p.dressSpectralSequenceValueMap R k ψ).hom 2).f (-(q : ℤ) - 2 * s, s) ≫
        (p.dressSpectralSequenceFirstPageXIso R k M s q).hom =
      (p.dressSpectralSequenceFirstPageXIso R k M' s q).hom ≫
        ((p.simplexLifts _⦋s⦌).singularCohomologyValueMap (R := R) k ψ q).op := by
  rw [← simplexLiftsCohomologyValueMap_app]
  exact dressSpectralSequenceFirstPageXIso_hom_comp_op _ s q _
    (p.homologyMap_simplexLiftsDoubleComplexValueMap_f_comp_homologyOp_hom R k ψ q s)

/-- The identification of the homology of the columns of Dress's double complex is natural in the
values. -/
@[reassoc]
lemma simplexLiftsDoubleComplexColumnHomologyIso_hom_naturality_coeff (ψ : M ⟶ M') (q : ℕ) :
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (p.simplexLiftsDoubleComplexValueMap R k ψ) ≫
        (p.simplexLiftsDoubleComplexColumnHomologyIso R k M q).hom =
      (p.simplexLiftsDoubleComplexColumnHomologyIso R k M' q).hom ≫
        (alternatingFaceMapComplex _).map
          (NatTrans.op (p.simplexLiftsCohomologyValueMap R k q ψ)) :=
  simplexLiftsDoubleComplexColumnHomologyIso_hom_comp_op _ q _
    (p.homologyMap_simplexLiftsDoubleComplexValueMap_f_comp_homologyOp_hom R k ψ q)

/-- **The second page of Dress's spectral sequence is natural in the values.** On the cohomology of
the cosimplicial module `s ↦ H^q(simplexLifts p s; M)`, a morphism of values acts by the map it
induces on this cosimplicial module. -/
@[reassoc]
lemma dressSpectralSequenceSecondPageXIso_hom_naturality_coeff (ψ : M ⟶ M') (s q : ℕ) :
    ((p.dressSpectralSequenceValueMap R k ψ).hom 3).f (-(q : ℤ) - 2 * s, s) ≫
        (p.dressSpectralSequenceSecondPageXIso R k M s q).hom =
      (p.dressSpectralSequenceSecondPageXIso R k M' s q).hom ≫
        (HomologicalComplex.homologyMap ((alternatingCofaceMapComplex _).map
          (p.simplexLiftsCohomologyValueMap R k q ψ)) s).op :=
  dressSpectralSequenceSecondPageXIso_hom_comp_op _ s q _
    (p.homologyMap_simplexLiftsDoubleComplexValueMap_f_comp_homologyOp_hom R k ψ q)

end TopCat.Hom

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) {A : Type w} [Ring A]
  (R : ModuleCat.{u} A) (k : Type w') [Ring k] [Linear k (ModuleCat.{u} A)] {M M' : ModuleCat.{u} A}

/-- **The second page of the cohomological Serre spectral sequence is natural in the values.** On
`E₂^{s,q} = H^s(B; H^q(F; M))`, a morphism of value modules acts by the map induced by the morphism
of local systems of fibre cohomology. -/
@[reassoc]
theorem dressSpectralSequenceSecondPageXIsoCohomology_hom_naturality_coeff (ψ : M ⟶ M')
    (s q : ℕ) :
    ((p.dressSpectralSequenceValueMap R k ψ).hom 3).f (-(q : ℤ) - 2 * s, s) ≫
        (dressSpectralSequenceSecondPageXIsoCohomology hp R k M s q).hom =
      (dressSpectralSequenceSecondPageXIsoCohomology hp R k M' s q).hom ≫
        (cohomologyCoefficientMap
          (serreFiberCohomologyLocalSystemMapCoeff hp R k M q ψ) s).op := by
  rw [dressSpectralSequenceSecondPageXIsoCohomology_hom,
    dressSpectralSequenceSecondPageXIsoCohomology_hom,
    _root_.TopCat.Hom.dressSpectralSequenceSecondPageXIso_hom_naturality_coeff_assoc,
    Category.assoc, ← op_comp, ← op_comp, cohomologyIsoSimplexLifts_hom_naturality_coeff]

end TauCeti.TopCat

/-! ### Compatibility of the two maps -/

namespace CategoryTheory.CommSq

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] {M M' : C}
  {E B E' B' : TopCat.{w}} {p : E ⟶ B} {p' : E' ⟶ B'} {f : E ⟶ E'} {g : B ⟶ B'}

/-- The maps of Dress's double complexes induced by a commutative square and by a morphism of values
commute. -/
@[reassoc]
lemma simplexLiftsDoubleComplexValueMap_comp_simplexLiftsDoubleComplexMap (sq : CommSq f p p' g)
    (ψ : M ⟶ M') :
    p.simplexLiftsDoubleComplexValueMap R k ψ ≫ sq.simplexLiftsDoubleComplexMap R k M =
      sq.simplexLiftsDoubleComplexMap R k M' ≫ p'.simplexLiftsDoubleComplexValueMap R k ψ := by
  rw [TopCat.Hom.simplexLiftsDoubleComplexValueMap, TopCat.Hom.simplexLiftsDoubleComplexValueMap,
    simplexLiftsDoubleComplexMap, simplexLiftsDoubleComplexMap]
  -- the composites are typed by the double complexes, which are the alternating face map complexes
  -- only by definition, so `Functor.map_comp` is applied as a term
  exact ((alternatingFaceMapComplex _).map_comp _ _).symm.trans
    ((congrArg _ (Functor.whiskerLeft_comp_whiskerRight _ _)).trans
      ((alternatingFaceMapComplex _).map_comp _ _))

/-- The maps of the spectral objects of Dress's double complexes induced by a commutative square and
by a morphism of values commute. -/
@[reassoc]
lemma dressSpectralObjectValueMap_comp_dressSpectralObjectMap (sq : CommSq f p p' g)
    (ψ : M ⟶ M') :
    p.dressSpectralObjectValueMap R k ψ ≫ sq.dressSpectralObjectMap R k M =
      sq.dressSpectralObjectMap R k M' ≫ p'.dressSpectralObjectValueMap R k ψ :=
  (HomologicalComplex₂.columnFiltrationSpectralObjectMap_comp _ _).symm.trans
    ((congrArg _
      (sq.simplexLiftsDoubleComplexValueMap_comp_simplexLiftsDoubleComplexMap R k ψ)).trans
      (HomologicalComplex₂.columnFiltrationSpectralObjectMap_comp _ _))

/-- The maps of Dress's spectral sequences induced by a commutative square and by a morphism of
values commute. -/
@[reassoc]
lemma dressSpectralSequenceValueMap_comp_dressSpectralSequenceMap (sq : CommSq f p p' g)
    (ψ : M ⟶ M') :
    p.dressSpectralSequenceValueMap R k ψ ≫ sq.dressSpectralSequenceMap R k M =
      sq.dressSpectralSequenceMap R k M' ≫ p'.dressSpectralSequenceValueMap R k ψ :=
  (HomologicalComplex₂.columnFiltrationSpectralSequenceMap_comp _ _).symm.trans
    ((congrArg _
      (sq.simplexLiftsDoubleComplexValueMap_comp_simplexLiftsDoubleComplexMap R k ψ)).trans
      (HomologicalComplex₂.columnFiltrationSpectralSequenceMap_comp _ _))

end CategoryTheory.CommSq
