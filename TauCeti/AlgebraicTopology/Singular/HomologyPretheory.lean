/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergSteenrod
public import TauCeti.AlgebraicTopology.EilenbergSteenrod.Reduced
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# Singular homology as a homology pretheory

This file packages relative singular homology with coefficients in an object `R` of an abelian
category as a `TopPair.HomologyPretheory` indexed by `ComplexShape.down ℕ`: the relative homology
functors are `TopPair.singularHomologyFunctor R n`, the absolute ones are Mathlib's singular
homology functors, the two are compared on pairs `(X, ∅)` by `TopPair.singularHomologyInclIso`,
and the boundary morphisms are the connecting morphisms `Hₙ(X, A) ⟶ Hₘ(A)` (for `m + 1 = n`) of
the long exact sequence of a pair, which are natural in the pair.

The pretheory satisfies the homotopy axiom `HomologyPretheory.IsHomotopyInvariant`, because
homotopic maps of pairs induce chain-homotopic maps of relative singular chains; the exactness
axiom `HomologyPretheory.HasPairSequence`, by the long exact sequence of a pair; and the dimension
axiom `HomologyPretheory.HasDimensionAxiom`, because the singular homology of a point vanishes in
positive degrees.  When coproducts are exact in the coefficient category (axiom AB4, as for
modules over a ring), it also satisfies the additivity axiom `HomologyPretheory.IsAdditive`,
because singular homology of a disjoint union is the coproduct of the singular homologies of the
summands.

The splittings of the homology sequence of a pair for general pretheories therefore apply. The
sequence `0 ⟶ Hₙ(A) ⟶ Hₙ(X) ⟶ Hₙ(X, A) ⟶ 0` is split exact if `A` is a retract of `X`
(`TopPair.singularHomologySplittingOfRetraction`), or if `Hₙ(X) ⟶ Hₙ(X, A)` has a section and
`Hₙ₊₁(X) ⟶ Hₙ₊₁(X, A)` is an epimorphism (`TopPair.singularHomologySplittingOfSection`). They are
stated for the maps `TopPair.singularHomologyπ`, and transported along the identification
`TopPair.singularHomologyPretheoryHₚIso` of the relative groups. For the pair `A × (X, x₀)` and the
projection to `A`, the first splitting identifies the homology of the pair with the classes of
`A × X` which vanish in the homology of `A`
(`ContinuousMap.bijOn_singularHomologyπ_ker_singularHomologyMap_fst`).

The source is Eilenberg--Steenrod, *Foundations of Algebraic Topology*, Chapters I--III.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TopPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The connecting morphism `Hₙ(X, A) ⟶ Hₘ(A)` of the long exact sequence of a topological pair,
for `m + 1 = n`, as a natural transformation from relative singular homology to the singular
homology of the subspace. -/
@[no_expose]
noncomputable def singularHomologyδNatTrans (n m : ℕ) (h : m + 1 = n := by lia) :
    singularHomologyFunctor.{w} R n ⟶
      proj₂ ⋙ (AlgebraicTopology.singularHomologyFunctor A m).obj R :=
  eqToHom (singularHomologyFunctor_eq_toSSetPair_comp R n) ≫
    Functor.whiskerLeft toSSetPair (SSetPair.homologyδNatTrans R n m h) ≫
      eqToHom (proj₂_comp_singularHomologyFunctor_obj_eq_toSSetPair_comp R m).symm

@[simp]
lemma singularHomologyδNatTrans_app (n m : ℕ) (h : m + 1 = n) (P : TopPair.{w}) :
    (singularHomologyδNatTrans R n m h).app P =
      eqToHom (singularHomologyFunctor_obj P R n) ≫ P.singularHomologyδ R n m h ≫
        eqToHom (Functor.congr_obj
          (proj₂_comp_singularHomologyFunctor_obj_eq_toSSetPair_comp R m).symm P) := by
  rw [singularHomologyδNatTrans, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
    Functor.whiskerLeft_app, SSetPair.homologyδNatTrans_app R n m h]
  -- `TopPair.singularHomologyδ` is an abbreviation for the connecting morphism of the pair.
  rfl

/-- Relative singular homology with coefficients in `R` as a homology pretheory: relative singular
homology of pairs, singular homology of spaces, their comparison on pairs `(X, ∅)`, and the
connecting morphisms `Hₙ(X, A) ⟶ Hₘ(A)` for `m + 1 = n`. -/
@[simps Hₚ H iso]
noncomputable def singularHomologyPretheory :
    HomologyPretheory.{w} A (ComplexShape.down ℕ) where
  Hₚ n := singularHomologyFunctor R n
  H n := (AlgebraicTopology.singularHomologyFunctor A n).obj R
  iso n := singularHomologyInclIso A R n
  δ n m := if h : m + 1 = n then singularHomologyδNatTrans R n m h else 0
  shape_δ n m h := by simp_all

@[simp]
lemma singularHomologyPretheory_δ (n m : ℕ) (h : m + 1 = n) :
    (singularHomologyPretheory.{w} R).δ n m = singularHomologyδNatTrans R n m h :=
  dite_eq_left h

open HomologyPretheory

/-- The map from the singular homology of the ambient space of a pair to the relative singular
homology of the pair is the map induced by the quotient from ambient to relative chains. -/
lemma singularHomologyPretheory_hFstToHₚ (n : ℕ) (P : TopPair.{w}) :
    (singularHomologyPretheory.{w} R).hFstToHₚ n P =
      P.singularHomologyπ R n ≫ eqToHom (singularHomologyFunctor_obj P R n).symm := by
  rw [HomologyPretheory.hFstToHₚ]
  dsimp only [singularHomologyPretheory]
  rw [singularHomologyInclIso_hom_app, singularHomologyFunctor_map]
  -- The transports come from the comparison of `(X, ∅)` with `X`; the ones between definitionally
  -- equal homology objects have to be matched up to definitional equality.
  erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
    ← SSetPair.homologyπ_naturality]
  -- The pair map `(X, ∅) ⟶ (X, A)` is the identity on the ambient space by definition.
  have hj : Hom.fst P.j = 𝟙 P.fst := rfl
  rw [toSSetPair_map_right, hj]
  erw [CategoryTheory.Functor.map_id, SSet.homologyMap_id, Category.id_comp]
  -- `P.singularHomologyπ` abbreviates the quotient map, and both transports have the same type.
  rfl

/-- Singular homology satisfies the homotopy axiom: homotopic maps of topological pairs induce the
same map on relative singular homology. -/
instance : (singularHomologyPretheory.{w} R).IsHomotopyInvariant where
  map_eq_of_homotopy H n := by
    rw [singularHomologyPretheory_Hₚ, singularHomologyFunctor_map, singularHomologyFunctor_map,
      H.congr_singularHomologyMap R n]

/-- Singular homology satisfies the additivity axiom when coproducts are exact in the coefficient
category: the singular homology of a disjoint union is the coproduct of the singular homologies
of the summands. -/
instance [AB4OfSize.{w} A] : (singularHomologyPretheory.{w} R).IsAdditive where
  preserves_coproducts J n := by
    rw [singularHomologyPretheory_H]
    infer_instance

/-- Singular homology satisfies the exactness axiom: the long exact sequence of every
topological pair. -/
instance : (singularHomologyPretheory.{w} R).HasPairSequence where
  exact_pair P n m hnm := by
    have hnm : m + 1 = n := hnm
    rw [singularHomologyPretheory_hFstToHₚ, singularHomologyPretheory_δ R n m hnm,
      singularHomologyδNatTrans_app]
    -- The transport out of the subspace homology is between definitionally equal objects.
    erw [eqToHom_refl, Category.comp_id]
    -- The remaining transport identifies `P.singularHomology R n` with
    -- `(singularHomologyFunctor R n).obj P` only propositionally, so its target is generalized
    -- and the equation eliminated.
    have key : ∀ {Y : A} (e : P.singularHomology R n = Y),
        (ComposableArrows.mk₂ (P.singularHomologyπ R n ≫ eqToHom e)
          (eqToHom e.symm ≫ P.singularHomologyδ R n m hnm)).Exact := by
      rintro _ rfl
      rw [eqToHom_refl, Category.comp_id, Category.id_comp]
      exact (P.singularHomology_exact_relative R n m hnm).exact_toComposableArrows
    exact key _
  exact_snd P n m hnm := by
    have hnm : m + 1 = n := hnm
    rw [singularHomologyPretheory_δ R n m hnm, singularHomologyδNatTrans_app]
    -- The transport out of the subspace homology is between definitionally equal objects.
    erw [eqToHom_refl, Category.comp_id]
    have key : ∀ {Y : A} (e : Y = P.singularHomology R n),
        (ComposableArrows.mk₂ (eqToHom e ≫ P.singularHomologyδ R n m hnm)
          (SSet.homologyMap (TopCat.toSSet.map P.map) R m)).Exact := by
      rintro _ rfl
      rw [eqToHom_refl, Category.id_comp]
      exact (P.singularHomology_exact_subspace R n m hnm).exact_toComposableArrows
    exact key _
  exact_fst P n := by
    rw [singularHomologyPretheory_hFstToHₚ]
    have key : ∀ {Y : A} (e : P.singularHomology R n = Y),
        (ComposableArrows.mk₂ (SSet.homologyMap (toSSetPair.obj P).hom R n)
          (P.singularHomologyπ R n ≫ eqToHom e)).Exact := by
      rintro _ rfl
      rw [eqToHom_refl, Category.comp_id]
      exact (P.singularHomology_exact_space R n).exact_toComposableArrows
    exact key _
  epi_map_of_not_rel P n hn := by
    obtain rfl : n = 0 := by
      cases n with
      | zero => rfl
      | succ k => exact absurd (by simp) (hn k)
    have : Epi ((singularHomologyPretheory.{w} R).hFstToHₚ 0 P) := by
      rw [singularHomologyPretheory_hFstToHₚ]
      have key : ∀ {Y : A} (e : P.singularHomology R 0 = Y),
          Epi (P.singularHomologyπ R 0 ≫ eqToHom e) := by
        rintro _ rfl
        rw [eqToHom_refl, Category.comp_id]
        infer_instance
      exact key _
    rw [HomologyPretheory.hFstToHₚ] at this
    exact epi_of_epi (((singularHomologyPretheory.{w} R).iso 0).hom.app P.fst) _

/-- Singular homology satisfies the dimension axiom: the singular homology of a point vanishes in
positive degrees. -/
instance : (singularHomologyPretheory.{w} R).HasDimensionAxiom where
  isZero_pUnit_of_gt_zero n hn :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace A n R _ hn

/-! ### Splitting the homology sequence of a pair -/

section Splitting

variable (P : TopPair.{w})

/-- The relative homology of the pretheory of singular homology is relative singular homology. -/
@[no_expose]
def singularHomologyPretheoryHₚIso (n : ℕ) :
    ((singularHomologyPretheory.{w} R).Hₚ n).obj P ≅ P.singularHomology R n :=
  eqToIso (singularHomologyFunctor_obj P R n)

/-- The map `Hₙ(X) ⟶ Hₙ(X, A)` of the pretheory of singular homology is
`TopPair.singularHomologyπ`. -/
@[reassoc]
theorem hFstToHₚ_comp_singularHomologyPretheoryHₚIso_hom (n : ℕ) :
    (singularHomologyPretheory.{w} R).hFstToHₚ n P ≫ (singularHomologyPretheoryHₚIso R P n).hom =
      P.singularHomologyπ R n := by
  rw [singularHomologyPretheory_hFstToHₚ]
  -- The two transports are along the same equation of objects, in opposite directions.
  have key : ∀ {Y : A} (e : P.singularHomology R n = Y),
      (P.singularHomologyπ R n ≫ eqToHom e) ≫ eqToHom e.symm = P.singularHomologyπ R n := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id, Category.comp_id]
  exact key _

variable {P} in
/-- The identification of the relative homology of the pretheory of singular homology with relative
singular homology is natural. -/
@[reassoc]
theorem singularHomologyPretheoryHₚIso_hom_naturality {P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    ((singularHomologyPretheory.{w} R).Hₚ n).map f ≫ (singularHomologyPretheoryHₚIso R P' n).hom =
      (singularHomologyPretheoryHₚIso R P n).hom ≫ TopPair.singularHomologyMap f R n := by
  have h := singularHomologyFunctor_map P P' f R n
  rw [← Category.assoc] at h
  -- `h` is the goal with the transports along `singularHomologyFunctor_obj` written out: they are
  -- the two directions of `singularHomologyPretheoryHₚIso` by definition.
  exact (Iso.eq_comp_inv (singularHomologyPretheoryHₚIso R P' n)).1 h

/-- The sequence `Hₙ(A) ⟶ Hₙ(X) ⟶ Hₙ(X, A)` of a pair for the pretheory of singular homology is
`TopPair.singularHomologyShortComplex`: the isomorphism is the identity on `Hₙ(A)` and `Hₙ(X)`, and
`TopPair.singularHomologyPretheoryHₚIso` on `Hₙ(X, A)`. -/
@[simps! hom_τ₁ hom_τ₂ hom_τ₃ inv_τ₁ inv_τ₂ inv_τ₃]
def singularHomologyPretheoryPairShortComplexIso (n : ℕ) :
    (singularHomologyPretheory.{w} R).pairShortComplex n P ≅ P.singularHomologyShortComplex R n :=
  -- The groups `Hₙ(A)` and `Hₙ(X)` of the pretheory, and the map between them, are those of
  -- singular homology only by unfolding the pretheory, so the identity laws are applied as terms.
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (singularHomologyPretheoryHₚIso R P n)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (hFstToHₚ_comp_singularHomologyPretheoryHₚIso_hom R P n).symm)

variable {R}

/-- If `Hₙ(X) ⟶ Hₙ(X, A)` is an epimorphism, then so is the corresponding map of the pretheory of
singular homology. -/
theorem epi_singularHomologyPretheory_hFstToHₚ (n : ℕ) [h : Epi (P.singularHomologyπ R n)] :
    Epi ((singularHomologyPretheory.{w} R).hFstToHₚ n P) := by
  rw [← hFstToHₚ_comp_singularHomologyPretheoryHₚIso_hom] at h
  exact (epi_comp_iff_of_isIso _ _).1 h

/-- **The splitting of the homology of a pair by a section.** If `Hₙ(X) ⟶ Hₙ(X, A)` has a section
and `Hₙ₊₁(X) ⟶ Hₙ₊₁(X, A)` is an epimorphism, then `Hₙ(A) ⟶ Hₙ(X) ⟶ Hₙ(X, A)` is a split short
exact sequence. -/
@[no_expose]
def singularHomologySplittingOfSection (n : ℕ)
    (s : P.singularHomology R n ⟶
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj P.fst)
    (hs : s ≫ P.singularHomologyπ R n = 𝟙 _)
    [Epi (P.singularHomologyπ R (n + 1))] :
    (P.singularHomologyShortComplex R n).Splitting :=
  have := epi_singularHomologyPretheory_hFstToHₚ (R := R) P (n + 1)
  -- The group `Hₙ(X)` of the pretheory is that of singular homology only by unfolding the
  -- pretheory, so associativity is applied as a term.
  have hs' : s ≫ (singularHomologyPretheory.{w} R).hFstToHₚ n P =
      (singularHomologyPretheoryHₚIso R P n).inv :=
    (Iso.comp_hom_eq_id _).1 ((Category.assoc _ _ _).trans
      ((congrArg (s ≫ ·) (hFstToHₚ_comp_singularHomologyPretheoryHₚIso_hom R P n)).trans hs))
  ((singularHomologyPretheory.{w} R).pairSplittingOfSection (i := n + 1) (j := n) rfl P
    ((singularHomologyPretheoryHₚIso R P n).hom ≫ s) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hs').trans (Iso.hom_inv_id _)))).ofIso
    (singularHomologyPretheoryPairShortComplexIso R P n)

@[simp]
theorem singularHomologySplittingOfSection_s (n : ℕ)
    (s : P.singularHomology R n ⟶
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj P.fst)
    (hs : s ≫ P.singularHomologyπ R n = 𝟙 _)
    [Epi (P.singularHomologyπ R (n + 1))] :
    (P.singularHomologySplittingOfSection n s hs).s = s := by
  rw [singularHomologySplittingOfSection, ShortComplex.Splitting.ofIso_s,
    singularHomologyPretheoryPairShortComplexIso_inv_τ₃,
    singularHomologyPretheoryPairShortComplexIso_hom_τ₂, pairSplittingOfSection_s]
  -- The groups of the pretheory are those of singular homology only by unfolding the pretheory, so
  -- the identity laws are applied as terms.
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Iso.inv_hom_id_assoc _ s)

variable (R) {P} (r : P.fst ⟶ P.snd) (hr : P.map ≫ r = 𝟙 P.snd)

/-- **The splitting of the homology of a pair by a retraction** `r : X ⟶ A` of the inclusion: the
sequence `Hₙ(A) ⟶ Hₙ(X) ⟶ Hₙ(X, A)` is split short exact, with retraction `Hₙ(X) ⟶ Hₙ(A)` induced
by `r`. The section `Hₙ(X, A) ⟶ Hₙ(X)` identifies `Hₙ(X, A)` with the kernel of that map. -/
@[no_expose]
def singularHomologySplittingOfRetraction (n : ℕ) :
    (P.singularHomologyShortComplex R n).Splitting :=
  ((singularHomologyPretheory.{w} R).pairSplittingOfRetraction r hr n).ofIso
    (singularHomologyPretheoryPairShortComplexIso R P n)

@[simp]
theorem singularHomologySplittingOfRetraction_r (n : ℕ) :
    (singularHomologySplittingOfRetraction R r hr n).r =
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map r := by
  rw [singularHomologySplittingOfRetraction, ShortComplex.Splitting.ofIso_r,
    singularHomologyPretheoryPairShortComplexIso_inv_τ₂,
    singularHomologyPretheoryPairShortComplexIso_hom_τ₁, pairSplittingOfRetraction_r]
  -- The groups of the pretheory are those of singular homology only by unfolding the pretheory, so
  -- the identity laws are applied as terms.
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The section given by a retraction is that of the pretheory of singular homology. -/
theorem singularHomologySplittingOfRetraction_s (n : ℕ) :
    (singularHomologySplittingOfRetraction R r hr n).s =
      (singularHomologyPretheoryHₚIso R P n).inv ≫
        ((singularHomologyPretheory.{w} R).pairSplittingOfRetraction r hr n).s := by
  rw [singularHomologySplittingOfRetraction, ShortComplex.Splitting.ofIso_s,
    singularHomologyPretheoryPairShortComplexIso_inv_τ₃,
    singularHomologyPretheoryPairShortComplexIso_hom_τ₂]
  -- The groups of the pretheory are those of singular homology only by unfolding the pretheory, so
  -- the identity laws are applied as terms.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- The sections `Hₙ(X, A) ⟶ Hₙ(X)` given by retractions are natural in maps of pairs that commute
with the retractions. -/
@[reassoc]
theorem singularHomologySplittingOfRetraction_s_naturality {P' : TopPair.{w}}
    (r' : P'.fst ⟶ P'.snd) (hr' : P'.map ≫ r' = 𝟙 P'.snd) (f : P ⟶ P')
    (hf : r ≫ Hom.snd f = Hom.fst f ≫ r') (n : ℕ) :
    (singularHomologySplittingOfRetraction R r hr n).s ≫
        ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map (Hom.fst f) =
      TopPair.singularHomologyMap f R n ≫
        (singularHomologySplittingOfRetraction R r' hr' n).s := by
  have h := (singularHomologyPretheory.{w} R).pairSplittingOfRetraction_s_naturality r hr r' hr'
    f hf n
  have h' := singularHomologyPretheoryHₚIso_hom_naturality R f n
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h'
  rw [singularHomologySplittingOfRetraction_s, singularHomologySplittingOfRetraction_s]
  -- The groups of the pretheory are those of singular homology only by unfolding the pretheory, so
  -- associativity is applied as a term.
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
    ((reassoc_of% h') _))

end Splitting

end TopPair

namespace ContinuousMap

open TauCeti

variable (k : Type u) [Ring k] (A : Type u) [TopologicalSpace A] {X : Type u} [TopologicalSpace X]

/-- The homology of `A × X` splits off that of `A`: for a point `x₀` of `X`, the map
`Hₙ(A × X) ⟶ Hₙ(A × (X, x₀))` restricts to a bijection from the classes which vanish in `Hₙ(A)`. -/
theorem bijOn_singularHomologyπ_ker_singularHomologyMap_fst (x₀ : X) (n : ℕ) :
    Set.BijOn (α := ((singularChains k).obj (.of (A × X))).homology n)
      (((TopPair.ofSubset (X := .of X) {x₀}).prodLeft (.of A)).singularHomologyπ
        (ModuleCat.of k k) n)
      (singularHomologyMap k n (.fst : C(A × X, A))).ker Set.univ := by
  let Q := (TopPair.ofSubset (X := .of X) {x₀}).prodLeft (.of A)
  -- the retraction of `A × X` onto `A × {x₀}` is the projection to `A` followed by the inverse of
  -- the projection `A × {x₀} → A`. The spaces `Q.fst` and `Q.snd` of the pair are by definition
  -- `A × X` and `A × {x₀}`, so its homology maps are maps `singularHomologyMap` of these products.
  let s : C(A, A × ({x₀} : Set X)) := .prodMk (.id A) (.const A ⟨x₀, rfl⟩)
  let r : Q.fst ⟶ Q.snd := TopCat.ofHom (s.comp .fst)
  have hr : Q.map ≫ r = 𝟙 _ :=
    TopCat.ext fun p ↦ Prod.ext rfl (Subsingleton.elim (α := ({x₀} : Set X)) _ _)
  let σ := TopPair.singularHomologySplittingOfRetraction (ModuleCat.of k k) r hr n
  have hσr (c) : σ.r c = singularHomologyMap k n (s.comp .fst) c :=
    ConcreteCategory.congr_hom
      (TopPair.singularHomologySplittingOfRetraction_r (ModuleCat.of k k) r hr n) c
  have hs : (ContinuousMap.fst : C(A × ({x₀} : Set X), A)).comp (s.comp .fst) =
      (.fst : C(A × X, A)) := by
    ext1 p
    rfl
  -- a class `c` which vanishes in `Hₙ(A)` has `σ.r c = 0`, so it is its other component
  have hσ (c) (hc : singularHomologyMap k n (.fst : C(A × X, A)) c = 0) :
      σ.s (Q.singularHomologyπ (ModuleCat.of k k) n c) = c := by
    have h₀ : σ.r c = 0 := (hσr c).trans
      ((singularHomologyMap_comp s .fst c).trans ((congrArg _ hc).trans (map_zero _)))
    have h : ((AlgebraicTopology.singularHomologyFunctor _ n).obj (ModuleCat.of k k)).map Q.map
        (σ.r c) + σ.s (Q.singularHomologyπ (ModuleCat.of k k) n c) = c :=
      ConcreteCategory.congr_hom σ.id c
    rwa [h₀, map_zero, zero_add] at h
  have hσ' (c) : singularHomologyMap k n (.fst : C(A × X, A)) c =
      singularHomologyMap k n .fst (σ.r c) := by
    refine Eq.trans ?_ (congrArg _ (hσr c).symm)
    rw [← singularHomologyMap_comp, hs]
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun c hc c' hc' h ↦ ?_, fun e _ ↦
    ⟨σ.s e, ?_, ConcreteCategory.congr_hom σ.s_g e⟩⟩
  · exact (hσ c hc).symm.trans ((congrArg σ.s h).trans (hσ c' hc'))
  · exact (hσ' _).trans ((congrArg _ (ConcreteCategory.congr_hom σ.s_r e)).trans (map_zero _))

end ContinuousMap
