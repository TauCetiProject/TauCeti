/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Augment
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Terminal
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# The augmented chain complex and reduced homology of a simplicial set

Let `X` be a simplicial set and `R` an object of a preadditive category with coproducts. The
augmentation `C₀(X; R) ⟶ R`, which is `SSet.constCochain` with value `𝟙 R`, sends every vertex to
one. Putting it below the chain complex of `X` gives the *augmented chain complex*, whose homology
is the reduced homology of `X`.

Chain complexes are indexed here by `ℕ`, so that the grading is shifted by one: the augmented
chain complex is `R` in degree `0` and `Cₙ(X; R)` in degree `n + 1`, and its homology in degree
`n + 1` is the reduced homology of `X` in degree `n`. The homology in degree `0` is the reduced
homology in degree `-1`, which vanishes unless `X` is empty, and is `R` when `X` is empty.

## Main declarations

* `SSet.augmentedChainComplexFunctor`, `SSet.augmentedChainComplex`: the augmented chain complex,
  functorial in the coefficients and in the simplicial set, and additive in the coefficients.
* `SSet.augmentedChainComplexIsoAugment`: the augmented chain complex is the chain complex of `X`
  augmented by `SSet.constCochain` in the sense of `ChainComplex.augment`.
* `SSet.ιAugmentedChainComplex`, `SSet.descAugmentedChainComplex`: the inclusion of the summand of a
  simplex, and the morphism with prescribed values on the simplices.
* `SSet.augmentedChainComplexEvalZeroIso`, `SSet.augmentedChainComplexEvalSuccIso`: the terms of the
  augmented chain complex, as functors of the simplicial set.
* `SSet.augmentedHomologyι`: the map from reduced homology to homology. It is a monomorphism, an
  isomorphism in positive degrees, and the kernel of the map to the homology of a point
  (`SSet.augmentedHomologyιIsKernel`).
* `SSet.augmentedHomologyιZeroIsKernel`: in degree zero, reduced homology is the kernel of the
  augmentation `SSet.homology₀ε`.
* `SSet.augmentedChainComplex_exactAt_succ_iff`: reduced homology vanishes exactly when the map to a
  point is a monomorphism on homology.
* `SSet.augmentedChainComplex_exactAt_zero`, `SSet.isIso_augmentedHomologyZeroπ`: the homology in
  degree `0`, for a nonempty and for an empty simplicial set.
* `SSet.augmentedChainComplex_exactAt_succ_of_not_nonempty`: the reduced homology of the empty
  simplicial set vanishes in degrees `≥ 0`.

The reduced singular homology of a topological space, `TauCeti.reducedSingularHomologyFunctor`, is
defined as the kernel of the augmentation in degree zero and as singular homology in positive
degrees. It is the reduced homology of the singular simplicial set in the sense of this file
(`TauCeti.reducedSingularHomologyFunctorIso`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]

/-! ### The augmented chain complex -/

variable (C) in
/-- The augmented chain complex of a simplicial set, as a functor of the coefficients and of the
simplicial set: it is `R` in degree `0`, the `R`-valued chains `Cₙ(X; R)` in degree `n + 1`, and its
differential from degree `1` to degree `0` is the augmentation, the constant cochain
`SSet.constCochain` with value `𝟙 R`. -/
def augmentedChainComplexFunctor : C ⥤ SSet.{w} ⥤ ChainComplex C ℕ where
  obj R :=
    { obj X := (X.chainComplex R).augment (X.constCochain (𝟙 R)) (X.d_comp_constCochain (𝟙 R))
      map {X Y} f := ChainComplex.augmentMap (X.d_comp_constCochain (𝟙 R))
        (Y.d_comp_constCochain (𝟙 R)) (chainComplexMap f R) (𝟙 R) (by simp)
      map_id X := by simp only [CategoryTheory.Functor.map_id, ChainComplex.augmentMap_id]
      map_comp f g := by
        simp only [CategoryTheory.Functor.map_comp, ChainComplex.augmentMap_comp,
          Category.comp_id] }
  map φ :=
    { app X := ChainComplex.augmentMap (X.d_comp_constCochain (𝟙 _)) (X.d_comp_constCochain (𝟙 _))
        (((chainComplexFunctor C).map φ).app X) φ (by simp [constCochain_comp])
      naturality X Y f := by
        simp only [ChainComplex.augmentMap_comp, NatTrans.naturality, Category.comp_id,
          Category.id_comp] }
  map_id R := by
    ext X : 2
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, ChainComplex.augmentMap_id]
  map_comp φ ψ := by
    ext X : 2
    simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app, ChainComplex.augmentMap_comp]

/-- The augmented chain complex of a simplicial set `X` with coefficients in `R`. Its homology in
degree `n + 1` is the reduced homology of `X` in degree `n`. -/
abbrev augmentedChainComplex (X : SSet.{w}) (R : C) : ChainComplex C ℕ :=
  ((augmentedChainComplexFunctor C).obj R).obj X

/-- The map of augmented chain complexes induced by a map of simplicial sets. -/
abbrev augmentedChainComplexMap {X Y : SSet.{w}} (f : X ⟶ Y) (R : C) :
    X.augmentedChainComplex R ⟶ Y.augmentedChainComplex R :=
  ((augmentedChainComplexFunctor C).obj R).map f

/-! ### Chains of the augmented complex -/

/-- The term of the augmented chain complex in degree `0` is the coefficient object. -/
def augmentedChainComplexXZeroIso (X : SSet.{w}) (R : C) :
    (X.augmentedChainComplex R).X 0 ≅ R := .refl _

/-- The term of the augmented chain complex in degree `n + 1` is the term of the chain complex in
degree `n`. -/
def augmentedChainComplexXSuccIso (X : SSet.{w}) (R : C) (n : ℕ) :
    (X.augmentedChainComplex R).X (n + 1) ≅ (X.chainComplex R).X n :=
  HomologicalComplex.Hom.isoApp
    (ChainComplex.truncateAugment _ _ (X.d_comp_constCochain (𝟙 R))) n

/-- The augmented chain complex of a simplicial set is its chain complex, augmented by the constant
cochain with value `𝟙 R`. -/
def augmentedChainComplexIsoAugment (X : SSet.{w}) (R : C) :
    X.augmentedChainComplex R ≅
      (X.chainComplex R).augment (X.constCochain (𝟙 R)) (X.d_comp_constCochain (𝟙 R)) := .refl _

@[simp]
lemma augmentedChainComplexIsoAugment_hom_f_zero (X : SSet.{w}) (R : C) :
    (X.augmentedChainComplexIsoAugment R).hom.f 0 = (X.augmentedChainComplexXZeroIso R).hom := (rfl)

@[simp]
lemma augmentedChainComplexIsoAugment_hom_f_succ (X : SSet.{w}) (R : C) (n : ℕ) :
    (X.augmentedChainComplexIsoAugment R).hom.f (n + 1) =
      (X.augmentedChainComplexXSuccIso R n).hom := (rfl)

/-- The map of augmented chain complexes induced by `f` is the augmentation of the map of chain
complexes. -/
@[reassoc]
lemma augmentedChainComplexIsoAugment_hom_naturality {X Y : SSet.{w}} (f : X ⟶ Y) (R : C) :
    augmentedChainComplexMap f R ≫ (Y.augmentedChainComplexIsoAugment R).hom =
      (X.augmentedChainComplexIsoAugment R).hom ≫
        ChainComplex.augmentMap (X.d_comp_constCochain (𝟙 R)) (Y.d_comp_constCochain (𝟙 R))
          (chainComplexMap f R) (𝟙 R) (by simp) :=
  -- both isomorphisms are identities by definition
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The map of augmented chain complexes induced by a morphism of coefficients `φ` is the
augmentation of the map of chain complexes, with `φ` in degree `0`. -/
@[reassoc]
lemma augmentedChainComplexIsoAugment_hom_coefficient_naturality (X : SSet.{w}) {R R' : C}
    (φ : R ⟶ R') :
    ((augmentedChainComplexFunctor C).map φ).app X ≫ (X.augmentedChainComplexIsoAugment R').hom =
      (X.augmentedChainComplexIsoAugment R).hom ≫
        ChainComplex.augmentMap (X.d_comp_constCochain (𝟙 R)) (X.d_comp_constCochain (𝟙 R'))
          (((chainComplexFunctor C).map φ).app X) φ (by simp [constCochain_comp]) :=
  -- both isomorphisms are identities by definition
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The inclusion `R ⟶ Cₙ(X; R)` of the summand of an `n`-simplex, as a map to the term of the
augmented chain complex in degree `n + 1`. -/
def ιAugmentedChainComplex {X : SSet.{w}} {R : C} {n : ℕ} (x : X _⦋n⦌) :
    R ⟶ (X.augmentedChainComplex R).X (n + 1) :=
  X.ιChainComplex x ≫ (X.augmentedChainComplexXSuccIso R n).inv

/-- The differential of the augmented chain complex between positive degrees is that of the chain
complex. -/
@[reassoc]
lemma augmentedChainComplexXSuccIso_inv_d (X : SSet.{w}) (R : C) (n : ℕ) :
    (X.augmentedChainComplexXSuccIso R (n + 1)).inv ≫
        (X.augmentedChainComplex R).d (n + 2) (n + 1) =
      (X.chainComplex R).d (n + 1) n ≫ (X.augmentedChainComplexXSuccIso R n).inv :=
  -- the components of `ChainComplex.truncateAugment` are the isomorphisms in question by definition
  (ChainComplex.truncateAugment _ _ (X.d_comp_constCochain (𝟙 R))).inv.comm (n + 1) n

/-- The differential of the chain complex is that of the augmented chain complex between positive
degrees. -/
@[reassoc]
lemma augmentedChainComplexXSuccIso_hom_d (X : SSet.{w}) (R : C) (n : ℕ) :
    (X.augmentedChainComplexXSuccIso R (n + 1)).hom ≫ (X.chainComplex R).d (n + 1) n =
      (X.augmentedChainComplex R).d (n + 2) (n + 1) ≫
        (X.augmentedChainComplexXSuccIso R n).hom := by
  rw [← Iso.eq_inv_comp, augmentedChainComplexXSuccIso_inv_d_assoc, Iso.inv_hom_id,
    Category.comp_id]

@[reassoc (attr := simp)]
lemma ιAugmentedChainComplex_augmentedChainComplexXSuccIso_hom {X : SSet.{w}} {R : C} {n : ℕ}
    (x : X _⦋n⦌) :
    ιAugmentedChainComplex x ≫ (X.augmentedChainComplexXSuccIso R n).hom = X.ιChainComplex x := by
  simp [ιAugmentedChainComplex]

@[reassoc (attr := simp)]
lemma ιChainComplex_augmentedChainComplexXSuccIso_inv {X : SSet.{w}} {R : C} {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (X.augmentedChainComplexXSuccIso R n).inv = ιAugmentedChainComplex x :=
  (rfl)

/-- Morphisms out of the augmented chain complex in a positive degree agree when they agree on
every simplex. -/
@[ext]
lemma augmentedChainComplex_hom_ext {X : SSet.{w}} {R : C} {n : ℕ} {T : C}
    {f g : (X.augmentedChainComplex R).X (n + 1) ⟶ T}
    (h : ∀ x : X _⦋n⦌, ιAugmentedChainComplex x ≫ f = ιAugmentedChainComplex x ≫ g) : f = g := by
  rw [← cancel_epi (X.augmentedChainComplexXSuccIso R n).inv]
  ext x
  simpa using h x

/-- The morphism out of the augmented chain complex in degree `n + 1` with prescribed values on the
`n`-simplices. -/
def descAugmentedChainComplex {X : SSet.{w}} {R : C} {n : ℕ} {T : C} (φ : X _⦋n⦌ → (R ⟶ T)) :
    (X.augmentedChainComplex R).X (n + 1) ⟶ T :=
  (X.augmentedChainComplexXSuccIso R n).hom ≫
    Cofan.IsColimit.desc (X.isColimitChainComplexXCofan R n) φ

@[reassoc (attr := simp)]
lemma ιAugmentedChainComplex_descAugmentedChainComplex {X : SSet.{w}} {R : C} {n : ℕ} {T : C}
    (φ : X _⦋n⦌ → (R ⟶ T)) (x : X _⦋n⦌) :
    ιAugmentedChainComplex x ≫ descAugmentedChainComplex φ = φ x :=
  (ιAugmentedChainComplex_augmentedChainComplexXSuccIso_hom_assoc x _).trans
    (Cofan.IsColimit.fac (X.isColimitChainComplexXCofan R n) φ x)

/-- The differential of a vertex is the augmentation. -/
@[reassoc (attr := simp)]
lemma ιAugmentedChainComplex_d_zero {X : SSet.{w}} {R : C} (x : X _⦋0⦌) :
    ιAugmentedChainComplex x ≫ (X.augmentedChainComplex R).d 1 0 =
      (X.augmentedChainComplexXZeroIso R).inv := by
  simp [ιAugmentedChainComplex, augmentedChainComplexXSuccIso, augmentedChainComplexXZeroIso,
    augmentedChainComplex, augmentedChainComplexFunctor]

/-- The differential of a simplex of positive dimension is the alternating sum of its faces. -/
@[reassoc (attr := simp)]
lemma ιAugmentedChainComplex_d_succ {X : SSet.{w}} {R : C} {n : ℕ} (x : X _⦋n + 1⦌) :
    ιAugmentedChainComplex x ≫ (X.augmentedChainComplex R).d (n + 2) (n + 1) =
      ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) • ιAugmentedChainComplex (X.δ i x) := by
  rw [← ιChainComplex_augmentedChainComplexXSuccIso_inv, Category.assoc,
    augmentedChainComplexXSuccIso_inv_d, ιChainComplex_d_assoc, Preadditive.sum_comp]
  simp

@[reassoc (attr := simp)]
lemma ιAugmentedChainComplex_augmentedChainComplexMap_f {X Y : SSet.{w}} (f : X ⟶ Y) {R : C}
    {n : ℕ} (x : X _⦋n⦌) :
    ιAugmentedChainComplex x ≫ (augmentedChainComplexMap f R).f (n + 1) =
      ιAugmentedChainComplex (f.app _ x) := by
  simp [ιAugmentedChainComplex, augmentedChainComplexXSuccIso, augmentedChainComplex,
    augmentedChainComplexMap, augmentedChainComplexFunctor]

@[reassoc (attr := simp)]
lemma augmentedChainComplexXZeroIso_inv_augmentedChainComplexMap_f {X Y : SSet.{w}} (f : X ⟶ Y)
    (R : C) :
    (X.augmentedChainComplexXZeroIso R).inv ≫ (augmentedChainComplexMap f R).f 0 =
      (Y.augmentedChainComplexXZeroIso R).inv := by
  simp [augmentedChainComplexXZeroIso, augmentedChainComplex, augmentedChainComplexMap,
    augmentedChainComplexFunctor]

/-- The degree `0` part of the augmented chain complex is constant, as a functor of the simplicial
set. -/
def augmentedChainComplexEvalZeroIso (R : C) :
    (Functor.const SSet.{w}).obj R ≅
      (augmentedChainComplexFunctor.{w} C).obj R ⋙ HomologicalComplex.eval C _ 0 :=
  NatIso.ofComponents (fun X ↦ (X.augmentedChainComplexXZeroIso R).symm) fun f ↦ by simp

@[simp]
lemma augmentedChainComplexEvalZeroIso_hom_app (R : C) (X : SSet.{w}) :
    (augmentedChainComplexEvalZeroIso R).hom.app X = (X.augmentedChainComplexXZeroIso R).inv :=
  (rfl)

@[simp]
lemma augmentedChainComplexEvalZeroIso_inv_app (R : C) (X : SSet.{w}) :
    (augmentedChainComplexEvalZeroIso R).inv.app X = (X.augmentedChainComplexXZeroIso R).hom :=
  (rfl)

/-- The degree `n + 1` part of the augmented chain complex is that of `n`-chains, as a functor of
the simplicial set. -/
def augmentedChainComplexEvalSuccIso (R : C) (n : ℕ) :
    (chainComplexFunctor.{w} C).obj R ⋙ HomologicalComplex.eval C _ n ≅
      (augmentedChainComplexFunctor.{w} C).obj R ⋙ HomologicalComplex.eval C _ (n + 1) :=
  NatIso.ofComponents (fun X : SSet.{w} ↦ (X.augmentedChainComplexXSuccIso R n).symm)
    fun {X Y : SSet.{w}} f ↦ chainComplex_hom_ext (X := X) fun x ↦ by simp

@[simp]
lemma augmentedChainComplexEvalSuccIso_hom_app (R : C) (n : ℕ) (X : SSet.{w}) :
    (augmentedChainComplexEvalSuccIso R n).hom.app X = (X.augmentedChainComplexXSuccIso R n).inv :=
  (rfl)

@[simp]
lemma augmentedChainComplexEvalSuccIso_inv_app (R : C) (n : ℕ) (X : SSet.{w}) :
    (augmentedChainComplexEvalSuccIso R n).inv.app X = (X.augmentedChainComplexXSuccIso R n).hom :=
  (rfl)

/-- A change of coefficients on the chains of the augmented complex is applied before the inclusion
of the summand of a simplex. -/
@[reassoc (attr := simp)]
lemma ιAugmentedChainComplex_augmentedChainComplexFunctor_map_app_f {X : SSet.{w}} {R R' : C}
    (φ : R ⟶ R') {n : ℕ} (x : X _⦋n⦌) :
    ιAugmentedChainComplex x ≫ (((augmentedChainComplexFunctor C).map φ).app X).f (n + 1) =
      φ ≫ ιAugmentedChainComplex x := by
  simp [ιAugmentedChainComplex, augmentedChainComplexXSuccIso, augmentedChainComplex,
    augmentedChainComplexFunctor]

/-- In degree `0` a change of coefficients on the augmented complex is the given morphism. -/
@[reassoc (attr := simp)]
lemma augmentedChainComplexXZeroIso_inv_augmentedChainComplexFunctor_map_app_f (X : SSet.{w})
    {R R' : C} (φ : R ⟶ R') :
    (X.augmentedChainComplexXZeroIso R).inv ≫
        (((augmentedChainComplexFunctor C).map φ).app X).f 0 =
      φ ≫ (X.augmentedChainComplexXZeroIso R').inv := by
  simp [augmentedChainComplexXZeroIso, augmentedChainComplex, augmentedChainComplexFunctor]

/-- The augmented chain complex is additive in the coefficients. -/
instance : (augmentedChainComplexFunctor.{w} C).Additive where
  map_add {R R' φ ψ} := by
    ext X n : 3
    obtain _ | n := n
    · rw [← cancel_epi (X.augmentedChainComplexXZeroIso R).inv]
      simp
    · ext x
      simp

/-! ### Homology of the augmented complex -/

variable [CategoryWithHomology C]

/-- The canonical map from the homology of the augmented chain complex in degree `n + 1` to the
homology in degree `n`. It identifies the former with the kernel of the map to the homology of a
point (`SSet.augmentedHomologyιIsKernel`), that is, with the reduced homology in degree `n`. -/
def augmentedHomologyι (X : SSet.{w}) (R : C) (n : ℕ) :
    (X.augmentedChainComplex R).homology (n + 1) ⟶ X.homology R n :=
  ChainComplex.augmentHomologyι _ _ (X.d_comp_constCochain (𝟙 R)) n

/-- The map from reduced homology to homology is the comparison map of an augmented complex. -/
@[reassoc]
lemma homologyMap_augmentedChainComplexIsoAugment_hom_augmentHomologyι (X : SSet.{w}) (R : C)
    (n : ℕ) :
    HomologicalComplex.homologyMap (X.augmentedChainComplexIsoAugment R).hom (n + 1) ≫
        ChainComplex.augmentHomologyι _ _ (X.d_comp_constCochain (𝟙 R)) n =
      X.augmentedHomologyι R n :=
  -- the isomorphism is the identity by definition
  (congrArg (· ≫ _) (HomologicalComplex.homologyMap_id _ _)).trans (Category.id_comp _)

instance (X : SSet.{w}) (R : C) (n : ℕ) : Mono (X.augmentedHomologyι R n) := by
  rw [← homologyMap_augmentedChainComplexIsoAugment_hom_augmentHomologyι]
  infer_instance

/-- In positive degrees reduced homology is homology. -/
instance (X : SSet.{w}) (R : C) (n : ℕ) : IsIso (X.augmentedHomologyι R (n + 1)) := by
  rw [← homologyMap_augmentedChainComplexIsoAugment_hom_augmentHomologyι]
  infer_instance

/-- The map from reduced homology to homology sends the class of a cycle to the class of the same
cycle in the chain complex. -/
@[reassoc]
lemma liftCycles_homologyπ_augmentedHomologyι (X : SSet.{w}) (R : C) {n : ℕ} {T : C}
    (k : T ⟶ (X.augmentedChainComplex R).X (n + 1)) {j j' : ℕ}
    (hj : (ComplexShape.down ℕ).next (n + 1) = j) (hj' : (ComplexShape.down ℕ).next n = j')
    (hk : k ≫ (X.augmentedChainComplex R).d (n + 1) j = 0)
    (hk' : (k ≫ (X.augmentedChainComplexXSuccIso R n).hom) ≫ (X.chainComplex R).d n j' = 0) :
    (X.augmentedChainComplex R).liftCycles k j hj hk ≫
        (X.augmentedChainComplex R).homologyπ (n + 1) ≫ X.augmentedHomologyι R n =
      (X.chainComplex R).liftCycles (k ≫ (X.augmentedChainComplexXSuccIso R n).hom) j' hj' hk' ≫
        (X.chainComplex R).homologyπ n :=
  -- `augmentedHomologyι` and `augmentedChainComplexXSuccIso` are the comparison maps of
  -- `ChainComplex.augmentHomologyι` and `ChainComplex.truncateAugment` by definition
  ChainComplex.liftCycles_homologyπ_augmentHomologyι _ _ _ k hj hj' hk hk'

@[reassoc (attr := simp)]
lemma augmentedHomologyι_naturality {X Y : SSet.{w}} (f : X ⟶ Y) (R : C) (n : ℕ) :
    HomologicalComplex.homologyMap (augmentedChainComplexMap f R) (n + 1) ≫
        Y.augmentedHomologyι R n = X.augmentedHomologyι R n ≫ SSet.homologyMap f R n := by
  rw [← homologyMap_augmentedChainComplexIsoAugment_hom_augmentHomologyι,
    ← homologyMap_augmentedChainComplexIsoAugment_hom_augmentHomologyι,
    ← HomologicalComplex.homologyMap_comp_assoc, augmentedChainComplexIsoAugment_hom_naturality,
    HomologicalComplex.homologyMap_comp_assoc, ChainComplex.augmentHomologyι_naturality,
    Category.assoc]

/-- The map from reduced homology to homology is natural in the coefficients. -/
@[reassoc (attr := simp)]
lemma augmentedHomologyι_coefficient_naturality (X : SSet.{w}) {R R' : C} (φ : R ⟶ R') (n : ℕ) :
    HomologicalComplex.homologyMap (((augmentedChainComplexFunctor C).map φ).app X) (n + 1) ≫
        X.augmentedHomologyι R' n =
      X.augmentedHomologyι R n ≫
        HomologicalComplex.homologyMap (((chainComplexFunctor C).map φ).app X) n := by
  rw [← homologyMap_augmentedChainComplexIsoAugment_hom_augmentHomologyι,
    ← homologyMap_augmentedChainComplexIsoAugment_hom_augmentHomologyι,
    ← HomologicalComplex.homologyMap_comp_assoc,
    augmentedChainComplexIsoAugment_hom_coefficient_naturality,
    HomologicalComplex.homologyMap_comp_assoc, ChainComplex.augmentHomologyι_naturality,
    Category.assoc]

/-- The augmentation vanishes on reduced homology. -/
@[reassoc (attr := simp)]
lemma augmentedHomologyι_zero_homology₀ε (X : SSet.{w}) (R : C) :
    X.augmentedHomologyι R 0 ≫ X.homology₀ε R = 0 := by
  rw [← homologyMap_augmentedChainComplexIsoAugment_hom_augmentHomologyι, Category.assoc,
    ChainComplex.augmentHomologyι_zero_comp _ (X.homologyπ_homology₀ε R), comp_zero]

/-- The homology of the augmented chain complex in degree `1` is the kernel of the augmentation of
zeroth homology. -/
def augmentedHomologyιZeroIsKernel (X : SSet.{w}) (R : C) :
    IsLimit (KernelFork.ofι (X.augmentedHomologyι R 0) (X.augmentedHomologyι_zero_homology₀ε R)) :=
  IsLimit.ofIsoLimit
    (ChainComplex.augmentHomologyιIsKernel (X.d_comp_constCochain (𝟙 R)) (X.homologyπ_homology₀ε R))
    (Fork.ext (HomologicalComplex.homologyMapIso (X.augmentedChainComplexIsoAugment R) 1).symm
      (by simp [← homologyMap_augmentedChainComplexIsoAugment_hom_augmentHomologyι,
        ← HomologicalComplex.homologyMap_comp_assoc]))

@[reassoc (attr := simp)]
lemma augmentedHomologyι_homologyMap_terminal (X : SSet.{w}) (R : C) (n : ℕ) :
    X.augmentedHomologyι R n ≫ SSet.homologyMap (terminal.from X) R n = 0 := by
  obtain _ | n := n
  · rw [← cancel_mono ((⊤_ SSet.{w}).homology₀ε R), Category.assoc, homologyMap_homology₀ε,
      zero_comp, augmentedHomologyι_zero_homology₀ε]
  · exact (isZero_homology_terminal R n.succ_ne_zero).eq_of_tgt _ _

/-- The homology of the augmented chain complex in degree `n + 1` is the kernel of the map from
the homology of `X` in degree `n` to that of a point: it is the reduced homology of `X` in
degree `n`. -/
def augmentedHomologyιIsKernel (X : SSet.{w}) (R : C) :
    ∀ n, IsLimit (KernelFork.ofι (X.augmentedHomologyι R n)
      (X.augmentedHomologyι_homologyMap_terminal R n))
  | 0 => KernelFork.IsLimit.ofι' _ _ fun k hk ↦
      KernelFork.IsLimit.lift' (X.augmentedHomologyιZeroIsKernel R) k
        (by rw [← homologyMap_homology₀ε R (terminal.from X), reassoc_of% hk, zero_comp])
  | n + 1 => KernelFork.IsLimit.ofι' _ _ fun k _ ↦
      ⟨k ≫ inv (X.augmentedHomologyι R (n + 1)), by simp⟩

/-- The augmented chain complex is exact in degree `n + 1` exactly when the map from `X` to a
point is a monomorphism on homology in degree `n`. -/
lemma augmentedChainComplex_exactAt_succ_iff (X : SSet.{w}) (R : C) (n : ℕ) :
    (X.augmentedChainComplex R).ExactAt (n + 1) ↔
      Mono (SSet.homologyMap (terminal.from X) R n) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (Preadditive.mono_iff_isZero_kernel' _ (X.augmentedHomologyιIsKernel R n)).symm

/-- The projection from the coefficient object, which is the term of the augmented chain complex in
degree `0`, to the homology of the augmented chain complex in degree `0`. -/
def augmentedHomologyZeroπ (X : SSet.{w}) (R : C) : R ⟶ (X.augmentedChainComplex R).homology 0 :=
  (X.augmentedChainComplexXZeroIso R).inv ≫ (X.augmentedChainComplex R).cycles₀Iso.inv ≫
    (X.augmentedChainComplex R).homologyπ 0

lemma augmentedHomologyZeroπ_def (X : SSet.{w}) (R : C) :
    X.augmentedHomologyZeroπ R = (X.augmentedChainComplexXZeroIso R).inv ≫
      (X.augmentedChainComplex R).cycles₀Iso.inv ≫ (X.augmentedChainComplex R).homologyπ 0 := (rfl)

instance (X : SSet.{w}) (R : C) : Epi (X.augmentedHomologyZeroπ R) := by
  rw [augmentedHomologyZeroπ]
  infer_instance

@[reassoc (attr := simp)]
lemma augmentedHomologyZeroπ_naturality {X Y : SSet.{w}} (f : X ⟶ Y) (R : C) :
    X.augmentedHomologyZeroπ R ≫
        HomologicalComplex.homologyMap (augmentedChainComplexMap f R) 0 =
      Y.augmentedHomologyZeroπ R := by
  rw [augmentedHomologyZeroπ, augmentedHomologyZeroπ,
    ← augmentedChainComplexXZeroIso_inv_augmentedChainComplexMap_f f R]
  simp only [Category.assoc, HomologicalComplex.homologyπ_naturality]
  rw [ChainComplex.cycles₀Iso_inv_naturality_assoc]

/-- The projection from the coefficient object to the homology of the augmented chain complex in
degree `0` is natural in the coefficients. -/
@[reassoc (attr := simp)]
lemma augmentedHomologyZeroπ_coefficient_naturality (X : SSet.{w}) {R R' : C} (φ : R ⟶ R') :
    X.augmentedHomologyZeroπ R ≫
        HomologicalComplex.homologyMap (((augmentedChainComplexFunctor C).map φ).app X) 0 =
      φ ≫ X.augmentedHomologyZeroπ R' := by
  rw [augmentedHomologyZeroπ, augmentedHomologyZeroπ,
    ← augmentedChainComplexXZeroIso_inv_augmentedChainComplexFunctor_map_app_f_assoc X φ]
  simp only [Category.assoc, HomologicalComplex.homologyπ_naturality]
  rw [ChainComplex.cycles₀Iso_inv_naturality_assoc]

omit [CategoryWithHomology C] in
/-- The augmented chain complex of a nonempty simplicial set is exact in degree `0`. -/
lemma augmentedChainComplex_exactAt_zero (X : SSet.{w}) [hX : X.Nonempty] (R : C) :
    (X.augmentedChainComplex R).ExactAt 0 := by
  obtain ⟨x⟩ := hX
  have := Preadditive.hasZeroObject_of_hasCoproduct.{w} C
  -- a vertex splits the augmentation
  have : Epi (X.constCochain (𝟙 R)) := epi_of_epi_fac (X.ιChainComplex_constCochain (𝟙 R) x)
  exact .of_iso ((ChainComplex.augment_exactAt_zero_iff _ _ (X.d_comp_constCochain (𝟙 R))).2 this)
    (X.augmentedChainComplexIsoAugment R).symm

omit [CategoryWithHomology C] in
/-- The reduced homology of the empty simplicial set vanishes in all degrees except `-1`. -/
lemma augmentedChainComplex_exactAt_succ_of_not_nonempty (X : SSet.{w}) (hX : ¬ X.Nonempty) (R : C)
    (n : ℕ) : (X.augmentedChainComplex R).ExactAt (n + 1) :=
  ShortComplex.exact_of_isZero_X₂ _ <| (IsZero.iff_id_eq_zero _).2 <|
    augmentedChainComplex_hom_ext fun x ↦
      (hX ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x⟩).elim

/-- The reduced homology of the empty simplicial set in degree `-1` is the coefficient object. -/
lemma isIso_augmentedHomologyZeroπ (X : SSet.{w}) (hX : ¬ X.Nonempty) (R : C) :
    IsIso (X.augmentedHomologyZeroπ R) := by
  have : IsIso ((X.augmentedChainComplex R).homologyπ 0) := by
    refine HomologicalComplex.isIso_homologyπ _ 1 0 (by simp) ?_
    ext x
    exact (hX ⟨x⟩).elim
  rw [augmentedHomologyZeroπ]
  infer_instance

end SSet
