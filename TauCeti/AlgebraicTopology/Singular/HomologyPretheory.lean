/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergSteenrod
import TauCeti.AlgebraicTopology.EilenbergSteenrod.Reduced
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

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

If the subspace of a pair is a retract, or the map `Hₙ(X) ⟶ Hₙ(X, A)` has a section, the homology
sequence splits: `0 ⟶ Hₙ(A) ⟶ Hₙ(X) ⟶ Hₙ(X, A) ⟶ 0` is split exact
(`TopPair.singularHomologySplittingOfRetraction`, `TopPair.singularHomologySplittingOfSection`).
Here `Hₙ(X) ⟶ Hₙ(X, A)` is `TopPair.singularHomologyToRelative`, the map `TopPair.singularHomologyπ`
with source the value of Mathlib's singular homology functor.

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

variable {R} (P : TopPair.{w})

variable (R) in
/-- The map `Hₙ(X) ⟶ Hₙ(X, A)` from the singular homology of the ambient space of a pair to the
relative singular homology. It is `TopPair.singularHomologyπ`, with its source written as a value of
the singular homology functor instead of as the homology of the singular simplicial set. -/
def singularHomologyToRelative (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj P.fst ⟶ P.singularHomology R n :=
  P.singularHomologyπ R n

theorem singularHomologyToRelative_eq_singularHomologyπ (n : ℕ) :
    P.singularHomologyToRelative R n = P.singularHomologyπ R n :=
  rfl

variable (R) {P} in
/-- The map `Hₙ(X) ⟶ Hₙ(X, A)` is natural in maps of pairs. -/
@[reassoc]
theorem singularHomologyFunctor_map_comp_singularHomologyToRelative {P' : TopPair.{w}} (f : P ⟶ P')
    (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map (Hom.fst f) ≫
        P'.singularHomologyToRelative R n =
      P.singularHomologyToRelative R n ≫ TopPair.singularHomologyMap f R n :=
  singularHomologyπ_naturality f R n

@[reassoc (attr := simp)]
theorem singularHomologyFunctor_map_map_comp_singularHomologyToRelative (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map P.map ≫
      P.singularHomologyToRelative R n = 0 :=
  P.homologyMap_comp_singularHomologyπ R n

variable (R) in
/-- The sequence `Hₙ(A) ⟶ Hₙ(X) ⟶ Hₙ(X, A)` of a pair. -/
abbrev singularHomologyShortComplex (n : ℕ) : ShortComplex A :=
  .mk _ _ (P.singularHomologyFunctor_map_map_comp_singularHomologyToRelative (R := R) n)

variable (R) in
/-- The sequence `Hₙ(A) ⟶ Hₙ(X) ⟶ Hₙ(X, A)` of a pair is exact. -/
theorem singularHomologyShortComplex_exact (n : ℕ) :
    (P.singularHomologyShortComplex R n).Exact :=
  P.singularHomology_exact_space R n

/-- If `Hₙ₊₁(X) ⟶ Hₙ₊₁(X, A)` is an epimorphism, then `Hₙ(A) ⟶ Hₙ(X)` is a monomorphism. -/
theorem mono_singularHomologyFunctor_map_of_epi (n : ℕ)
    [Epi (P.singularHomologyToRelative R (n + 1))] :
    Mono (((AlgebraicTopology.singularHomologyFunctor A n).obj R).map P.map) := by
  have : Epi (P.singularHomologyπ R (n + 1)) :=
    inferInstanceAs (Epi (P.singularHomologyToRelative R (n + 1)))
  refine (P.singularHomology_exact_subspace R (n + 1) n).mono_g ?_
  rw [← cancel_epi (P.singularHomologyπ R (n + 1)), comp_zero]
  exact P.singularHomologyπ_comp_singularHomologyδ R (n + 1) n

/-- **The splitting of the homology of a pair by a section.** If `Hₙ(X) ⟶ Hₙ(X, A)` has a section
and `Hₙ₊₁(X) ⟶ Hₙ₊₁(X, A)` is an epimorphism, then `Hₙ(A) ⟶ Hₙ(X) ⟶ Hₙ(X, A)` is a split short
exact sequence. -/
@[no_expose]
def singularHomologySplittingOfSection (n : ℕ)
    (s : P.singularHomology R n ⟶
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj P.fst)
    (hs : s ≫ P.singularHomologyToRelative R n = 𝟙 _)
    [Epi (P.singularHomologyToRelative R (n + 1))] :
    (P.singularHomologyShortComplex R n).Splitting :=
  .ofExactOfSection _ (P.singularHomologyShortComplex_exact R n) s hs
    (P.mono_singularHomologyFunctor_map_of_epi n)

@[simp]
theorem singularHomologySplittingOfSection_s (n : ℕ)
    (s : P.singularHomology R n ⟶
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj P.fst)
    (hs : s ≫ P.singularHomologyToRelative R n = 𝟙 _)
    [Epi (P.singularHomologyToRelative R (n + 1))] :
    (P.singularHomologySplittingOfSection n s hs).s = s :=
  (rfl)

variable (R) {P} (r : P.fst ⟶ P.snd) (hr : P.map ≫ r = 𝟙 P.snd)

include hr in
/-- If the inclusion `A ⟶ X` of a pair has a retraction, then `Hₙ(X) ⟶ Hₙ(X, A)` is an
epimorphism. -/
theorem epi_singularHomologyToRelative_of_retraction (n : ℕ) :
    Epi (P.singularHomologyToRelative R n) := by
  have h := (singularHomologyPretheory R).epi_hFstToHₚ_of_retraction r hr n
  rw [singularHomologyPretheory_hFstToHₚ] at h
  -- The target of `eqToHom` is the relative homology of the pretheory, which is the relative
  -- singular homology only up to unfolding, so the comparison is made for a general target.
  have key : ∀ {Y : A} (e : P.singularHomology R n = Y),
      Epi (P.singularHomologyπ R n ≫ eqToHom e) → Epi (P.singularHomologyπ R n) :=
    fun _ h ↦ (epi_comp_iff_of_isIso _ _).1 h
  exact key _ h

/-- **The splitting of the homology of a pair by a retraction** `r : X ⟶ A` of the inclusion: the
sequence `Hₙ(A) ⟶ Hₙ(X) ⟶ Hₙ(X, A)` is split short exact, with retraction `Hₙ(X) ⟶ Hₙ(A)` induced
by `r`. The section `Hₙ(X, A) ⟶ Hₙ(X)` identifies `Hₙ(X, A)` with the kernel of that map. -/
@[no_expose]
def singularHomologySplittingOfRetraction (n : ℕ) :
    (P.singularHomologyShortComplex R n).Splitting :=
  .ofExactOfRetraction _ (P.singularHomologyShortComplex_exact R n)
    (((AlgebraicTopology.singularHomologyFunctor A n).obj R).map r)
    (by rw [← Functor.map_comp, hr, CategoryTheory.Functor.map_id])
    (epi_singularHomologyToRelative_of_retraction R r hr n)

@[simp]
theorem singularHomologySplittingOfRetraction_r (n : ℕ) :
    (singularHomologySplittingOfRetraction R r hr n).r =
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map r :=
  (rfl)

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
  have := epi_singularHomologyToRelative_of_retraction R r hr n
  have h := (singularHomologySplittingOfRetraction R r hr n).g_s
  have h' := (singularHomologySplittingOfRetraction R r' hr' n).g_s
  -- The endomorphism `r ≫ P.map` of `X` commutes with the maps of pairs.
  have hc : r ≫ P.map ≫ Hom.fst f = Hom.fst f ≫ r' ≫ P'.map := by rw [← Hom.w, reassoc_of% hf]
  rw [← cancel_epi (P.singularHomologyToRelative R n), reassoc_of% h,
    ← singularHomologyFunctor_map_comp_singularHomologyToRelative_assoc, h']
  simp [Preadditive.sub_comp, Preadditive.comp_sub, ← Functor.map_comp, hc]

end Splitting

end TopPair
