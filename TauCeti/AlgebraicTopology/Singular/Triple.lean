/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
public import TauCeti.Topology.Category.TopTriple
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The long exact sequence of a triple in relative singular homology

For a triple `B ⊆ A ⊆ X` of topological spaces the relative singular chain complexes of the
three pairs it determines form a short exact sequence

`0 ⟶ C(A, B) ⟶ C(X, B) ⟶ C(X, A) ⟶ 0`,

because each of them is the quotient of the singular chains of the ambient space by those of the
subspace.  The associated long homology sequence is the long exact sequence of the triple

`⋯ ⟶ Hₙ(A, B) ⟶ Hₙ(X, B) ⟶ Hₙ(X, A) ⟶ Hₙ₋₁(A, B) ⟶ ⋯`.

Each of the three pairs is a functor of the triple, so the three relative homology groups are
functorial as well, and the connecting morphism is natural for morphisms of triples and in the
coefficients (`TopTriple.singularHomologyδ_coefficient_naturality`).

The short exact sequence and its connecting morphism use an abelian coefficient category.  The
zero composite and the degree-zero epimorphism also hold for preadditive coefficients with
coproducts and homology.  Exactness at `Hₙ(X, B)` propagates vanishing from `(A, B)` and `(X, A)`
to `(X, B)` (`TopTriple.isZero_singularHomology_totalPair`), as it does membership in any Serre
class (`TopTriple.prop_singularHomology_totalPair`), and when the connecting morphism
`H_{d+1}(X, A) ⟶ H_d(A, B)` vanishes (for instance when `H_{d+1}(X, A) = 0`) it propagates
projectivity, provided the cokernel of `H_d(X, B) ⟶ H_d(X, A)` has projective dimension at most
one, for instance over hereditary coefficient categories
(`TopTriple.projective_singularHomology_totalPair`). When morphisms into `Hₙ(X, B)` and
`Hₙ₊₁(X, B)` split `H_*(X, B) ⟶ H_*(X, A)` up to isomorphism, the triple sequence splits as a
binary biproduct (`TopTriple.isIso_biprod_desc_singularHomology`). For nested subspaces
`s ⊆ s' ⊆ t ⊆ r`, the connecting morphisms of the triples `(r, t, s)` and `(r, t, s')` differ by the
map `H(t, s) ⟶ H(t, s')`
(`TopTriple.singularHomologyδ_comp_singularHomologyMap_totalToOuter`).

The source is Eilenberg--Steenrod, *Foundations of Algebraic Topology*, Chapters I--III.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti

namespace TopTriple

section

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  (T : TopTriple.{w}) (R : C)

@[reassoc]
lemma singularChainComplexπ_comp_innerToTotal :
    (innerPair.obj T).singularChainComplexπ R ≫
        TopPair.singularChainComplexMap (innerToTotal.app T) R =
      SSet.chainComplexMap (TopCat.toSSet.map T.outerMap) R ≫
        (totalPair.obj T).singularChainComplexπ R := by
  rw [← innerToTotal_app_fst]
  exact (TopPair.singularChainComplexπ_pair_naturality (innerToTotal.app T) R).symm

@[reassoc]
lemma singularChainComplexπ_comp_totalToOuter :
    (totalPair.obj T).singularChainComplexπ R ≫
        TopPair.singularChainComplexMap (totalToOuter.app T) R =
      (outerPair.obj T).singularChainComplexπ R :=
  TopPair.singularChainComplexπ_comp_singularChainComplexMap_of_fst_eq_id R (totalToOuter.app T)
    totalToOuter_app_fst

lemma singularChainComplexMap_innerToTotal_comp_totalToOuter :
    TopPair.singularChainComplexMap (innerToTotal.app T) R ≫
      TopPair.singularChainComplexMap (totalToOuter.app T) R = 0 :=
  -- The epimorphism and, below, the monomorphism are supplied explicitly rather than by
  -- instance search: the surrounding composites present these maps in definitionally equal
  -- but syntactically different forms.
  comp_eq_zero_of_epi (inferInstanceAs (Epi ((innerPair.obj T).singularChainComplexπ R)))
    (TopPair.chainComplexMap_comp_singularChainComplexπ (outerPair.obj T) R)
    (T.singularChainComplexπ_comp_innerToTotal R)
    (T.singularChainComplexπ_comp_totalToOuter R)

/-- The chain complex sequence of a triple `(X, A, B)`: the relative singular chains of `(A, B)`,
of `(X, B)` and of `(X, A)`. -/
noncomputable abbrev singularChainComplexShortComplex : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk _ _ (T.singularChainComplexMap_innerToTotal_comp_totalToOuter R)

/-- The morphism from the relative singular chain sequence of the pair `(X, A)` to that of the
triple `(X, A, B)` given by the quotient maps modulo the chains of `B`. -/
@[simps]
noncomputable def outerPairToShortComplexMap :
    (outerPair.obj T).singularChainComplexShortComplex R ⟶
      T.singularChainComplexShortComplex R where
  τ₁ := (innerPair.obj T).singularChainComplexπ R
  τ₂ := (totalPair.obj T).singularChainComplexπ R
  τ₃ := 𝟙 _
  comm₁₂ := T.singularChainComplexπ_comp_innerToTotal R
  comm₂₃ := (T.singularChainComplexπ_comp_totalToOuter R).trans (Category.comp_id _).symm

/-- The morphism of relative singular chain sequences induced by a morphism of triples, used to
prove the naturality of the connecting morphisms in homology and cohomology. -/
@[simps]
noncomputable def singularChainComplexShortComplexMap {T T' : TopTriple.{w}} (φ : T ⟶ T')
    (R : C) : T.singularChainComplexShortComplex R ⟶ T'.singularChainComplexShortComplex R where
  τ₁ := TopPair.singularChainComplexMap (innerPair.map φ) R
  τ₂ := TopPair.singularChainComplexMap (totalPair.map φ) R
  τ₃ := TopPair.singularChainComplexMap (outerPair.map φ) R
  comm₁₂ := (Functor.whiskerRight innerToTotal
    (TopPair.toSSetPair ⋙ (SSetPair.chainComplexFunctor C).obj R)).naturality φ
  comm₂₃ := (Functor.whiskerRight totalToOuter
    (TopPair.toSSetPair ⋙ (SSetPair.chainComplexFunctor C).obj R)).naturality φ

/-- The identity morphism of triples induces the identity morphism of relative singular chain
sequences. -/
@[simp]
lemma singularChainComplexShortComplexMap_id :
    singularChainComplexShortComplexMap (𝟙 T) R = 𝟙 _ := by
  ext : 1 <;> exact (congrArg (TopPair.singularChainComplexMap · R)
    (CategoryTheory.Functor.map_id _ T)).trans (TopPair.singularChainComplexMap_id _ R)

/-- A composite of morphisms of triples induces the composite of the morphisms of relative
singular chain sequences. -/
@[simp, reassoc]
lemma singularChainComplexShortComplexMap_comp {T T' T'' : TopTriple.{w}} (φ : T ⟶ T')
    (ψ : T' ⟶ T'') :
    singularChainComplexShortComplexMap (φ ≫ ψ) R =
      singularChainComplexShortComplexMap φ R ≫ singularChainComplexShortComplexMap ψ R := by
  ext : 1 <;> exact (congrArg (TopPair.singularChainComplexMap · R) (Functor.map_comp _ φ ψ)).trans
    (TopPair.singularChainComplexMap_comp _ R _)

/-- The maps `Hₙ(A, B) ⟶ Hₙ(X, B) ⟶ Hₙ(X, A)` of a triple compose to zero. -/
@[reassoc (attr := simp)]
lemma singularHomologyMap_innerToTotal_comp_totalToOuter [CategoryWithHomology C] (n : ℕ) :
    TopPair.singularHomologyMap (innerToTotal.app T) R n ≫
      TopPair.singularHomologyMap (totalToOuter.app T) R n = 0 := by
  simp [← HomologicalComplex.homologyMap_comp,
    T.singularChainComplexMap_innerToTotal_comp_totalToOuter R]

/-- For a triple `(X, A, B)`, the map `Hₙ(X) ⟶ Hₙ(X, A)` factors through `Hₙ(X, B)`. -/
@[reassoc (attr := simp)]
lemma singularHomologyπ_comp_singularHomologyMap_totalToOuter [CategoryWithHomology C] (n : ℕ) :
    (totalPair.obj T).singularHomologyπ R n ≫
        TopPair.singularHomologyMap (totalToOuter.app T) R n =
      (outerPair.obj T).singularHomologyπ R n :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (HomologicalComplex.homologyMap · n) (T.singularChainComplexπ_comp_totalToOuter R))

/-- For a triple `(X, A, B)`, the map `Hₙ(X, B) ⟶ Hₙ(X, A)` is an epimorphism when
`Hₙ(X) ⟶ Hₙ(X, A)` is. -/
lemma epi_singularHomologyMap_totalToOuter_of_epi [CategoryWithHomology C] (n : ℕ)
    (h : Epi ((outerPair.obj T).singularHomologyπ R n)) :
    Epi (TopPair.singularHomologyMap (totalToOuter.app T) R n) :=
  -- The epimorphism is supplied explicitly: instance search does not identify the two
  -- forms of the ambient homology.
  @epi_of_epi_fac _ _ _ _ _ _ _ _ h (T.singularHomologyπ_comp_singularHomologyMap_totalToOuter R n)

/-- The map on relative homology from the total pair to the outer pair is epi in degree zero. -/
instance [CategoryWithHomology C] :
    Epi (TopPair.singularHomologyMap (totalToOuter.app T) R 0) :=
  T.epi_singularHomologyMap_totalToOuter_of_epi R 0 inferInstance

/-- In each degree, the map `Cₙ(A, B) ⟶ Cₙ(X, B)` of relative singular chains of a triple
`(X, A, B)` is a split monomorphism: a retraction of `Cₙ(A) ⟶ Cₙ(X)` is the identity on the chains
of `B`, so it descends to the quotients by them. -/
instance isSplitMono_singularChainComplexMap_innerToTotal_f (n : ℕ) :
    IsSplitMono ((TopPair.singularChainComplexMap (innerToTotal.app T) R).f n) := by
  -- The singular simplicial pair of `(X, A)` has `TopCat.toSSet.map T.outerMap` as its map only
  -- up to unfolding `TopPair.toSSetPair` and `outerPair`, so its degreewise splitting is
  -- supplied explicitly. For the same reason, the sources of the quotient maps below agree with
  -- the singular chains of `X` and `A` only definitionally, so `rw` cannot match the composites
  -- with them and the equations are composed with `exact` instead.
  have : IsSplitMono ((SSet.chainComplexMap (TopCat.toSSet.map T.outerMap) R).f n) :=
    inferInstanceAs (IsSplitMono
      ((SSet.chainComplexMap (TopPair.toSSetPair.obj (outerPair.obj T)).hom R).f n))
  let r := retraction ((SSet.chainComplexMap (TopCat.toSSet.map T.outerMap) R).f n)
  have hr {Z : C} (h : ((TopCat.toSSet.obj T.snd).chainComplex R).X n ⟶ Z) :
      (SSet.chainComplexMap (TopCat.toSSet.map T.outerMap) R).f n ≫ r ≫ h = h :=
    IsSplitMono.id_assoc _ h
  -- The chains of `B` map to the chains of `X` through those of `A`, on which `r` is the
  -- identity; so `r` followed by the quotient map vanishes on them.
  have e : (SSet.chainComplexMap (TopCat.toSSet.map T.innerMap) R ≫
      SSet.chainComplexMap (TopCat.toSSet.map T.outerMap) R).f n =
      (SSet.chainComplexMap (TopCat.toSSet.map T.totalMap) R).f n := by
    rw [← Functor.map_comp, ← TopCat.toSSet.map_comp, T.innerMap_comp_outerMap]
  have hB : (SSet.chainComplexMap (TopCat.toSSet.map T.totalMap) R).f n ≫ r ≫
      ((innerPair.obj T).singularChainComplexπ R).f n = 0 :=
    (congrArg (· ≫ r ≫ _) e).symm.trans <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (hr _)).trans
        ((TopPair.toSSetPair.obj (innerPair.obj T)).chainComplex_condition_f R n)
  let ρ : ((totalPair.obj T).singularChainComplex R).X n ⟶
      ((innerPair.obj T).singularChainComplex R).X n :=
    ((TopPair.toSSetPair.obj (totalPair.obj T)).isColimitCokernelCoforkChainComplexX R n).desc
      (CokernelCofork.ofπ _ hB)
  have hρ : ((totalPair.obj T).singularChainComplexπ R).f n ≫ ρ =
      r ≫ ((innerPair.obj T).singularChainComplexπ R).f n :=
    ((TopPair.toSSetPair.obj (totalPair.obj T)).isColimitCokernelCoforkChainComplexX R n).fac _
      WalkingParallelPair.one
  have hπ := congrArg (fun φ ↦ φ.f n) (T.singularChainComplexπ_comp_innerToTotal R)
  exact ⟨⟨ρ, (cancel_epi (((innerPair.obj T).singularChainComplexπ R).f n)).1 <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ ρ) hπ).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hρ).trans <|
        (hr _).trans (Category.comp_id _).symm⟩⟩

end

section

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  (T : TopTriple.{w}) (R : A)

/-- The relative singular chain sequence of a triple is short exact. -/
lemma shortExact_singularChainComplexShortComplex :
    (T.singularChainComplexShortComplex R).ShortExact := by
  refine shortExact_of_isColimit_cokernelCofork ?_
    (inferInstanceAs (Mono (SSet.chainComplexMap
      (TopPair.toSSetPair.obj (outerPair.obj T)).hom R)))
    ((innerPair.obj T).isColimitCokernelCoforkSingularChainComplex R)
    ((totalPair.obj T).isColimitCokernelCoforkSingularChainComplex R)
    ((outerPair.obj T).isColimitCokernelCoforkSingularChainComplex R)
    (T.singularChainComplexπ_comp_innerToTotal R)
    (T.singularChainComplexπ_comp_totalToOuter R)
  -- It remains to see that the chains of `B ⟶ A ⟶ X` compose to the chains of `B ⟶ X`.
  have h : TopCat.toSSet.map T.innerMap ≫ TopCat.toSSet.map T.outerMap =
      TopCat.toSSet.map T.totalMap := by
    rw [← Functor.map_comp, T.innerMap_comp_outerMap]
  exact (((SSet.chainComplexFunctor A).obj R).map_comp _ _).symm.trans (congrArg _ h)

/-- The connecting morphism `Hₙ(X, A) ⟶ Hₘ(A, B)` in the long exact sequence of a triple, for
`m + 1 = n`. -/
@[no_expose]
noncomputable def singularHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    (outerPair.obj T).singularHomology R n ⟶ (innerPair.obj T).singularHomology R m :=
  (T.shortExact_singularChainComplexShortComplex R).δ n m (by simpa)

/-- The connecting morphism of a triple is the connecting morphism of the short exact sequence of
relative singular chain complexes of the triple. -/
lemma singularHomologyδ_def (n m : ℕ) (h : m + 1 = n := by lia) :
    T.singularHomologyδ R n m h =
      (T.shortExact_singularChainComplexShortComplex R).δ n m (by simpa) :=
  (rfl)

@[reassoc (attr := simp)]
lemma singularHomologyδ_comp (n m : ℕ) (h : m + 1 = n := by lia) :
    T.singularHomologyδ R n m h ≫ TopPair.singularHomologyMap (innerToTotal.app T) R m = 0 :=
  (T.shortExact_singularChainComplexShortComplex R).δ_comp n m (by simpa)

@[reassoc (attr := simp)]
lemma comp_singularHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    TopPair.singularHomologyMap (totalToOuter.app T) R n ≫ T.singularHomologyδ R n m h = 0 :=
  (T.shortExact_singularChainComplexShortComplex R).comp_δ n m (by simpa)

/-- Exactness at `Hₘ(A, B)` in the long exact sequence of a triple. -/
lemma singularHomology_exact_inner (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (T.singularHomologyδ_comp R n m h)).Exact :=
  (T.shortExact_singularChainComplexShortComplex R).homology_exact₁ n m (by simpa)

/-- Exactness at `Hₙ(X, B)` in the long exact sequence of a triple. -/
lemma singularHomology_exact_total (n : ℕ) :
    (ShortComplex.mk _ _ (T.singularHomologyMap_innerToTotal_comp_totalToOuter R n)).Exact :=
  (T.shortExact_singularChainComplexShortComplex R).homology_exact₂ n

/-- Exactness at `Hₙ(X, A)` in the long exact sequence of a triple. -/
lemma singularHomology_exact_outer (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (T.comp_singularHomologyδ R n m h)).Exact :=
  (T.shortExact_singularChainComplexShortComplex R).homology_exact₃ n m (by simpa)

/-- **The connecting morphism of a triple is an isomorphism when `(X, B)` is acyclic in the
adjacent degrees**: if `Hₙ(X, B)` and `Hₘ(X, B)` vanish, then `Hₙ(X, A) ⟶ Hₘ(A, B)` is an
isomorphism. -/
theorem isIso_singularHomologyδ_of_isZero (n m : ℕ)
    (hn : IsZero ((totalPair.obj T).singularHomology R n))
    (hm : IsZero ((totalPair.obj T).singularHomology R m)) (h : m + 1 = n := by lia) :
    IsIso (T.singularHomologyδ R n m h) :=
  (T.shortExact_singularChainComplexShortComplex R).isIso_δ n m (by simpa) hn hm

/-- **Serre classes pass from the inner and outer pairs to the total pair**: if `Hₙ(A, B)` and
`Hₙ(X, A)` lie in a Serre class `Q`, so does `Hₙ(X, B)`: it has a subobject which is a quotient of
the first, and the quotient by it is a subobject of the second. -/
theorem prop_singularHomology_totalPair (Q : ObjectProperty A) [Q.IsSerreClass] (n : ℕ)
    (hinner : Q ((innerPair.obj T).singularHomology R n))
    (houter : Q ((outerPair.obj T).singularHomology R n)) :
    Q ((totalPair.obj T).singularHomology R n) :=
  Q.prop_X₂_of_exact (T.singularHomology_exact_total R n) hinner houter

/-- **Vanishing passes from the inner and outer pairs to the total pair**: if `Hₙ(A, B)` and
`Hₙ(X, A)` vanish, so does `Hₙ(X, B)`. This is `TopTriple.prop_singularHomology_totalPair` for the
Serre class of zero objects. -/
theorem isZero_singularHomology_totalPair (n : ℕ)
    (hinner : IsZero ((innerPair.obj T).singularHomology R n))
    (houter : IsZero ((outerPair.obj T).singularHomology R n)) :
    IsZero ((totalPair.obj T).singularHomology R n) :=
  T.prop_singularHomology_totalPair R IsZero n hinner houter

/-- **Enlarging the subspace by an acyclic pair**: if `Hₙ(A, B)` vanishes, and so does `Hₘ(A, B)`
for `m + 1 = n`, then `Hₙ(X, B) ⟶ Hₙ(X, A)` is an isomorphism. -/
theorem isIso_singularHomologyMap_totalToOuter_of_isZero (n : ℕ)
    (hn : IsZero ((innerPair.obj T).singularHomology R n))
    (hm : ∀ m, m + 1 = n → IsZero ((innerPair.obj T).singularHomology R m)) :
    IsIso (TopPair.singularHomologyMap (totalToOuter.app T) R n) := by
  have : Mono (TopPair.singularHomologyMap (totalToOuter.app T) R n) :=
    (T.singularHomology_exact_total R n).mono_g (hn.eq_of_src _ _)
  have : Epi (TopPair.singularHomologyMap (totalToOuter.app T) R n) := by
    cases n with
    | zero => infer_instance
    | succ m => exact (T.singularHomology_exact_outer R (m + 1) m).epi_f ((hm m rfl).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- **Removing an acyclic outer pair**: if `Hₙ(X, A)` and `Hₙ₊₁(X, A)` vanish, then
`Hₙ(A, B) ⟶ Hₙ(X, B)` is an isomorphism. -/
theorem isIso_singularHomologyMap_innerToTotal_of_isZero (n : ℕ)
    (hn : IsZero ((outerPair.obj T).singularHomology R n))
    (hn' : IsZero ((outerPair.obj T).singularHomology R (n + 1))) :
    IsIso (TopPair.singularHomologyMap (innerToTotal.app T) R n) := by
  have : Epi (TopPair.singularHomologyMap (innerToTotal.app T) R n) :=
    (T.singularHomology_exact_total R n).epi_f (hn.eq_of_tgt _ _)
  have : Mono (TopPair.singularHomologyMap (innerToTotal.app T) R n) :=
    (T.singularHomology_exact_inner R (n + 1) n).mono_g (hn'.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- The connecting morphism of a triple `(X, A, B)` is the connecting morphism of the pair
`(X, A)` followed by the map `Hₘ(A) ⟶ Hₘ(A, B)`.  This factorization is what makes two consecutive
connecting morphisms of a filtration compose to zero. -/
@[reassoc]
lemma singularHomologyδ_eq_comp_singularHomologyπ (n m : ℕ) (h : m + 1 = n := by lia) :
    T.singularHomologyδ R n m h =
      (outerPair.obj T).singularHomologyδ R n m h ≫
        (innerPair.obj T).singularHomologyπ R m := by
  have key := HomologicalComplex.HomologySequence.δ_naturality
    (outerPairToShortComplexMap T R)
    ((outerPair.obj T).shortExact_singularChainComplexShortComplex R)
    (T.shortExact_singularChainComplexShortComplex R) n m (by simpa)
  simp only [outerPairToShortComplexMap_τ₁, outerPairToShortComplexMap_τ₃,
    HomologicalComplex.homologyMap_id, Category.id_comp] at key
  exact key.symm

/-- The connecting morphism of the long exact sequence of a triple is natural: for a morphism of
triples `φ : (X, A, B) ⟶ (X', A', B')`, following `Hₙ(X, A) ⟶ Hₘ(A, B)` by the map induced by `φ`
on `Hₘ(A, B)` agrees with following the map induced by `φ` on `Hₙ(X, A)` by
`Hₙ(X', A') ⟶ Hₘ(A', B')`. -/
@[reassoc]
lemma singularHomologyδ_naturality {T T' : TopTriple.{w}} (φ : T ⟶ T') (R : A) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    T.singularHomologyδ R n m h ≫ TopPair.singularHomologyMap (innerPair.map φ) R m =
      TopPair.singularHomologyMap (outerPair.map φ) R n ≫ T'.singularHomologyδ R n m h :=
  HomologicalComplex.HomologySequence.δ_naturality
    (singularChainComplexShortComplexMap φ R)
    (T.shortExact_singularChainComplexShortComplex R)
    (T'.shortExact_singularChainComplexShortComplex R) n m (by simpa)

/-- **The connecting morphism `Hₙ(X, A) ⟶ Hₘ(A, B)` of a triple is natural in the
coefficients.** -/
@[reassoc]
lemma singularHomologyδ_coefficient_naturality {R R' : A} (φ : R ⟶ R') (T : TopTriple.{w})
    (n m : ℕ) (h : m + 1 = n := by lia) :
    T.singularHomologyδ R n m h ≫ (innerPair.obj T).singularHomologyCoefficientMap φ m =
      (outerPair.obj T).singularHomologyCoefficientMap φ n ≫ T.singularHomologyδ R' n m h := by
  have hδ := (outerPair.obj T).singularHomologyδ_coefficient_naturality φ n m h
  have hπ := (TopPair.toSSetPair.obj (innerPair.obj T)).homologyπ_coefficient_naturality φ m
  rw [singularHomologyδ_eq_comp_singularHomologyπ _ _ n m h,
    singularHomologyδ_eq_comp_singularHomologyπ _ _ n m h]
  -- The homology of `A` is the target of `δ` and the source of `π` only up to unfolding, so the
  -- two naturality squares are composed as terms.
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hπ.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hδ).trans (Category.assoc _ _ _))))

/-- **Enlarging the smallest subspace of a triple.** For nested subspaces `s ⊆ s' ⊆ t ⊆ r`, the
connecting morphism `Hₙ(r, t) ⟶ Hₘ(t, s)` of the triple `(r, t, s)`, followed by the map
`Hₘ(t, s) ⟶ Hₘ(t, s')` induced by the identity of `t`, is the connecting morphism of the triple
`(r, t, s')`. Both are the connecting morphism of the pair `(r, t)` followed by the map from the
homology of `t`. -/
@[reassoc]
lemma singularHomologyδ_comp_singularHomologyMap_totalToOuter {X : TopCat.{w}}
    {s s' t r : Set X} (hss' : s ⊆ s') (hs't : s' ⊆ t) (htr : t ⊆ r) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    (ofInclusions (hss'.trans hs't) htr).singularHomologyδ R n m h ≫
        TopPair.singularHomologyMap (totalToOuter.app (ofInclusions hss' hs't)) R m =
      (ofInclusions hs't htr).singularHomologyδ R n m h := by
  rw [singularHomologyδ_eq_comp_singularHomologyπ _ _ n m h,
    singularHomologyδ_eq_comp_singularHomologyπ _ _ n m h]
  -- The homology of `t` is the target of `δ` and the source of `π` only up to unfolding, so the
  -- composite is reassociated as a term.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((ofInclusions hss' hs't).singularHomologyπ_comp_singularHomologyMap_totalToOuter R m))

/-- The connecting morphisms of two triples of nested subsets of a space agree, up to the
transports along the equalities of the pairs, when the subsets do. -/
@[reassoc]
lemma singularHomologyδ_ofInclusions_congr {Y : TopCat.{w}} {s t x s' t' x' : Set Y}
    (hst : s ⊆ t) (htx : t ⊆ x) (hst' : s' ⊆ t') (htx' : t' ⊆ x') (hs : s = s') (ht : t = t')
    (hx : x = x') (n : ℕ) {Z : A}
    (h : (innerPair.obj (ofInclusions hst htx)).singularHomology R n = Z)
    (h' : (innerPair.obj (ofInclusions hst' htx')).singularHomology R n = Z) :
    (ofInclusions hst htx).singularHomologyδ R (n + 1) n ≫ eqToHom h =
      eqToHom (by subst hs ht hx; rfl) ≫
        (ofInclusions hst' htx').singularHomologyδ R (n + 1) n ≫ eqToHom h' := by
  subst hs ht hx h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp]

/-- **Projectivity of relative homology glues across a triple**: in degree `d`, if the
connecting morphism `H_{d+1}(X, A) ⟶ H_d(A, B)` vanishes (for instance when `H_{d+1}(X, A) = 0`),
both `H_d(A, B)` and `H_d(X, A)` are projective, and the cokernel of `H_d(X, B) ⟶ H_d(X, A)` has
projective dimension at most one (for instance in a hereditary abelian category), then
`H_d(X, B)` is projective. -/
theorem projective_singularHomology_totalPair (d : ℕ)
    [HasProjectiveDimensionLE (cokernel (TopPair.singularHomologyMap (totalToOuter.app T) R d)) 1]
    (hδ : T.singularHomologyδ R (d + 1) d rfl = 0)
    [Projective ((innerPair.obj T).singularHomology R d)]
    [Projective ((outerPair.obj T).singularHomology R d)] :
    Projective ((totalPair.obj T).singularHomology R d) := by
  -- The sequence `0 ⟶ H_d(A, B) ⟶ H_d(X, B) ⟶ H_d(X, A)` is exact, so `H_d(A, B)` is the kernel
  -- of `H_d(X, B) ⟶ H_d(X, A)`, whose image is projective by the cokernel bound; `H_d(X, B)` is
  -- then an extension of projectives.
  have : Mono (TopPair.singularHomologyMap (innerToTotal.app T) R d) :=
    (T.singularHomology_exact_inner R (d + 1) d rfl).mono_g hδ
  have : Projective (kernel (TopPair.singularHomologyMap (totalToOuter.app T) R d)) :=
    Projective.of_iso ((T.singularHomology_exact_total R d).fIsKernel.conePointUniqueUpToIso
      (limit.isLimit _)) ‹Projective ((innerPair.obj T).singularHomology R d)›
  exact Quiver.Hom.projective_of_projective_kernel_of_hasProjectiveDimensionLE_one
    (TopPair.singularHomologyMap (totalToOuter.app T) R d)

/-- **Splitting the homology sequence of a triple.** In a triple `T = (X, A, B)`, if morphisms
into `Hₙ(X, B)` and `Hₙ₊₁(X, B)` compose with `H_*(X, B) ⟶ H_*(X, A)` to isomorphisms, then
`B₀ ⊞ Hₙ(A, B) ⟶ Hₙ(X, B)` is an isomorphism. -/
theorem isIso_biprod_desc_singularHomology (n : ℕ) {B₀ B₁ : A}
    (s₀ : B₀ ⟶ (totalPair.obj T).singularHomology R n)
    (s₁ : B₁ ⟶ (totalPair.obj T).singularHomology R (n + 1))
    (hs₀ : IsIso (s₀ ≫ TopPair.singularHomologyMap (totalToOuter.app T) R n))
    (hs₁ : IsIso (s₁ ≫ TopPair.singularHomologyMap (totalToOuter.app T) R (n + 1))) :
    IsIso (biprod.desc s₀ (TopPair.singularHomologyMap (innerToTotal.app T) R n)) := by
  let i₀ := TopPair.singularHomologyMap (innerToTotal.app T) R n
  let q₀ := TopPair.singularHomologyMap (totalToOuter.app T) R n
  let q₁ := TopPair.singularHomologyMap (totalToOuter.app T) R (n + 1)
  have hδ : T.singularHomologyδ R (n + 1) n rfl = 0 := by
    rw [← Category.id_comp (T.singularHomologyδ R (n + 1) n rfl), ← IsIso.inv_hom_id (s₁ ≫ q₁),
      Category.assoc, Category.assoc, T.comp_singularHomologyδ R (n + 1) n rfl,
      comp_zero, comp_zero]
  have hmono : Mono i₀ := (T.singularHomology_exact_inner R (n + 1) n rfl).mono_g hδ
  let S := ShortComplex.mk i₀ q₀ (T.singularHomologyMap_innerToTotal_comp_totalToOuter R n)
  let s' : S.X₃ ⟶ S.X₂ := inv (s₀ ≫ q₀) ≫ s₀
  have hs' : s' ≫ S.g = 𝟙 _ := by
    dsimp only [S, s']
    rw [Category.assoc]
    exact IsIso.inv_hom_id _
  let spl := ShortComplex.Splitting.ofExactOfSection S (T.singularHomology_exact_total R n)
    s' hs' hmono
  have hspl : IsIso (biprod.desc i₀ s') := spl.isoBinaryBiproduct.isIso_inv
  have hfac : (biprod.braiding' B₀ S.X₁).hom ≫
      (biprod.mapIso (Iso.refl _) (asIso (s₀ ≫ q₀))).hom ≫ biprod.desc i₀ s' =
      biprod.desc s₀ i₀ :=
    biprod.hom_ext' _ _ (by simp [s']) (by simp)
  rw [← hfac]
  infer_instance

end

end TopTriple

end TauCeti
