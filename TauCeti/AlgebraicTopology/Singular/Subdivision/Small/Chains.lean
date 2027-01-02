/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Subcomplex
public import TauCeti.AlgebraicTopology.Singular.Subspace
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import TauCeti.Algebra.Category.ModuleCat.Colimits

/-!
# Singular chains subordinate to an open cover

A singular simplex is *small* for a family of subsets when its image is contained in one member
of the family. Small simplices form a subcomplex of the singular simplicial set: every face and
degeneracy of a small simplex is still small. Applying Mathlib's simplicial chain-complex functor
therefore gives the complex of chains subordinate to the family, together with its canonical
inclusion into singular chains.

For an open cover, sufficiently fine barycentric subdivision of each singular simplex factors
through this inclusion. This is the chain-level smallness statement used to construct the
small-chain equivalence and prove excision.

For a nesting, smallness tests the image of each face against the open assigned to the
barycenters of a chain of faces. The test is closed under faces, so the span of the small
simplices forms a chain complex. The usual singular cochains restrict to cochains on this
complex, surjectively in each degree. Refinement and pullback respect these restrictions.

## Main definitions and results

* `TopCat.smallSingularSubcomplex`: the subcomplex of singular simplices whose image lies in one
  member of a family of subsets.
* `TopCat.smallSingularSubcomplexMap`: a covered map restricts to the small subcomplexes.
* `TopCat.preimage_smallSingularSubcomplex`: the preimage of a small subcomplex along a map is
  the small subcomplex of the preimage family.
* `TopCat.toSmallSingularSubcomplex`: the singular simplicial set of a subset of a member of the
  family maps into the small subcomplex.
* `TopCat.chainComplexMap_f_toSmallSingularSubcomplex_ι`: the inclusion law for subordinate chains.
* `TopCat.chainComplexMap_smallSingularSubcomplex_ι_comp_eq_zero`: a chain map vanishing on the
  singular chains of each member of the family vanishes on the small chains.
* `TopCat.smallSingularSubcomplex` is affinely stable (`SSet.Subcomplex.IsAffineStable`), so
  barycentric subdivision and its prism operator restrict to it
  (`TauCeti.subcomplexSubdivisionHomotopy`).
* `TauCeti.AffineChain.exists_singularChain_small_factor`: a pushed-forward affine chain supported
  on small simplices factors through the small-chain complex.
* `TauCeti.exists_iterate_singularSubdivision_factor_small`: a sufficiently fine subdivision of
  any singular simplex factors through the small-chain inclusion.

* `TopCat.SingularNesting` and `TopCat.SingularNesting.IsSmall`: neighborhood nestings
  and the test on chains of faces.
* `TopCat.SingularNesting.smallChainComplex`: the chain complex spanned by small simplices.
* `TopCat.SingularNesting.coverChainMap`: comparison from chains subordinate to an open cover.
* `TopCat.SingularNesting.cochainRestriction` and `surjective_cochainRestriction_f`:
  restriction from ordinary singular cochains and its degreewise surjectivity.
* `TopCat.SingularNesting.Refines.cochainRestriction_comp` and
  `cochainRestriction_comp_pullbackCochainMap`: compatibility of the restrictions.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, proof of Proposition 2.21, step (4).
* [Yehonatan Sella, Comparison of sheaf cohomology and singular cohomology](https://arxiv.org/pdf/1602.06674),
  pp. 5–6, for nestings, the face test and restriction of cochains.
* [HodgeConjecture, SingularComparison.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cohomology/SingularComparison.lean),
  for the motivating comparison on complex-point spaces.
-/

public section

noncomputable section

open CategoryTheory Limits Convexity Simplicial AlgebraicTopology Finsupp

universe w v u

namespace TopCat

variable (X : TopCat.{w}) {ι : Type*}

/-- The subcomplex of the singular simplicial set consisting of the simplices whose image is
contained in one member of the family `U`. No covering or openness hypothesis is needed for the
definition. -/
def smallSingularSubcomplex (U : ι → Set X) : (toSSet.obj X).Subcomplex where
  obj n := {σ | ∃ i, Set.range (X.toSSetObjEquiv n σ) ⊆ U i}
  map f σ := by
    rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨StdSimplex.map f.unop z,
      (toSSetObjEquiv_naturality_apply f.unop σ z).symm⟩

@[simp]
lemma mem_smallSingularSubcomplex_iff (U : ι → Set X) {n : SimplexCategoryᵒᵖ}
    (σ : (toSSet.obj X).obj n) :
    σ ∈ (X.smallSingularSubcomplex U).obj n ↔
      ∃ i, Set.range (X.toSSetObjEquiv n σ) ⊆ U i :=
  Iff.rfl

/-- Every affine subsimplex of a small singular simplex lies in a member of the same family. -/
lemma exists_range_comp_affineMapMk_subset_of_mem_smallSingularSubcomplex
    (U : ι → Set X) {m k : ℕ} {σ : (toSSet.obj X) _⦋m⦌}
    (hσ : σ ∈ (X.smallSingularSubcomplex U).obj _)
    (a : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    ∃ i, Set.range ((X.toSSetObjEquiv _ σ).comp (StdSimplex.continuousAffineMapMk a)) ⊆ U i := by
  obtain ⟨i, hi⟩ := (mem_smallSingularSubcomplex_iff X U σ).1 hσ
  refine ⟨i, ?_⟩
  rw [ContinuousMap.coe_comp]
  exact (Set.range_comp_subset_range _ _).trans hi

/-- The small singular subcomplex is affinely stable, so barycentric subdivision and its prism
operator restrict to chains subordinate to a family of subsets. -/
instance (U : ι → Set X) : (X.smallSingularSubcomplex U).IsAffineStable where
  comp_affineMapMk_mem hσ v := by
    rw [mem_smallSingularSubcomplex_iff, Equiv.apply_symm_apply]
    exact X.exists_range_comp_affineMapMk_subset_of_mem_smallSingularSubcomplex U hσ v

/-- Shrinking the members of the family shrinks the small singular subcomplex. -/
lemma smallSingularSubcomplex_mono {U U' : ι → Set X} (h : ∀ i, U i ⊆ U' i) :
    X.smallSingularSubcomplex U ≤ X.smallSingularSubcomplex U' := by
  rintro n σ ⟨i, hi⟩
  exact ⟨i, hi.trans (h i)⟩

variable {X} {κ : Type*} {Y : TopCat.{w}} (U : ι → Set X) (V : κ → Set Y)

/-- A map carrying each member of one family into a member of another restricts to a map of the
corresponding small singular subcomplexes. -/
def smallSingularSubcomplexMap (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    (X.smallSingularSubcomplex U : SSet) ⟶ (Y.smallSingularSubcomplex V : SSet) :=
  SSet.Subcomplex.lift
    ((X.smallSingularSubcomplex U).ι ≫ toSSet.map f) (by
      rintro n _ ⟨σ, rfl⟩
      rw [mem_smallSingularSubcomplex_iff]
      obtain ⟨i, hi⟩ := σ.property
      refine ⟨r i, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact hf i (hi ⟨z, rfl⟩))

@[reassoc (attr := simp)]
lemma smallSingularSubcomplexMap_ι (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, Set.MapsTo f (U i) (V (r i))) :
    X.smallSingularSubcomplexMap U V f r hf ≫ (Y.smallSingularSubcomplex V).ι =
      (X.smallSingularSubcomplex U).ι ≫ toSSet.map f :=
  SSet.Subcomplex.lift_ι _ _

@[simp]
lemma smallSingularSubcomplexMap_id :
    X.smallSingularSubcomplexMap U U (𝟙 X) id (fun i ↦ Set.mapsTo_id (U i)) = 𝟙 _ := by
  ext n σ
  rfl

/-- The preimage of the small singular subcomplex of a family along a continuous map is the small
singular subcomplex of the preimage family. -/
@[simp]
lemma preimage_smallSingularSubcomplex (f : Y ⟶ X) :
    (X.smallSingularSubcomplex U).preimage (toSSet.map f) =
      Y.smallSingularSubcomplex (fun i ↦ f ⁻¹' U i) := by
  ext n σ
  simp [Set.range_comp, Set.image_subset_iff]

/-- The singular simplicial set of a subset `S` contained in a member `U i` of the family maps into
the small singular subcomplex of the family: every singular simplex of `S` is small. -/
def toSmallSingularSubcomplex {S : Set X} {i : ι} (h : S ⊆ U i) :
    toSSet.obj (of S) ⟶ (X.smallSingularSubcomplex U : SSet) :=
  SSet.Subcomplex.lift (toSSet.map (ofHom (ContinuousMap.subtypeVal S))) (by
    rintro n _ ⟨σ, rfl⟩
    rw [mem_smallSingularSubcomplex_iff, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
      ContinuousMap.coe_comp, Set.range_comp]
    exact ⟨i, (Set.image_subset_range _ _).trans fun _ ⟨x, hx⟩ ↦ hx ▸ h x.property⟩)

@[reassoc (attr := simp)]
lemma toSmallSingularSubcomplex_ι {S : Set X} {i : ι} (h : S ⊆ U i) :
    toSmallSingularSubcomplex U h ≫ (X.smallSingularSubcomplex U).ι =
      toSSet.map (ofHom (ContinuousMap.subtypeVal S)) :=
  SSet.Subcomplex.lift_ι _ _

@[simp]
lemma toSmallSingularSubcomplex_app_coe {S : Set X} {i : ι} (h : S ⊆ U i) {n : SimplexCategoryᵒᵖ}
    (σ : (toSSet.obj (of S)).obj n) :
    dsimp% ((toSmallSingularSubcomplex U h).app n σ).val =
      (toSSet.map (ofHom (ContinuousMap.subtypeVal S))).app n σ :=
  SSet.Subcomplex.lift_app_coe _ _ _

variable {μ : Type*} {Z : TopCat.{w}} (W : μ → Set Z)

/-- Restriction of covered maps to small singular subcomplexes respects composition. -/
lemma smallSingularSubcomplexMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (r : ι → κ) (s : κ → μ)
    (hf : ∀ i, Set.MapsTo f (U i) (V (r i)))
    (hg : ∀ j, Set.MapsTo g (V j) (W (s j))) :
    X.smallSingularSubcomplexMap U W (f ≫ g) (s ∘ r) (fun i ↦ (hg (r i)).comp (hf i)) =
      X.smallSingularSubcomplexMap U V f r hf ≫
        Y.smallSingularSubcomplexMap V W g s hg := by
  ext n σ
  rfl

/-- A singular cochain vanishing on every member of a family vanishes on all chains
subordinate to that family. No covering or openness hypothesis is needed. -/
lemma chainComplexMap_smallSingularSubcomplex_ι_f_comp_eq_zero {C : Type u} [Category.{v} C]
    [Preadditive C] [HasCoproducts.{w} C] {T M : C} {n : ℕ}
    (φ : ((toSSet.obj X).chainComplex T).X n ⟶ M)
    (hφ : ∀ i, (SSet.chainComplexMap
      (toSSet.map (ofHom (ContinuousMap.subtypeVal (U i)))) T).f n ≫ φ = 0) :
    (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι T).f n ≫ φ = 0 := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  obtain ⟨i, hi⟩ := (mem_smallSingularSubcomplex_iff X U σ.val).1 σ.property
  -- `σ` is the image of a singular simplex of `U i`
  obtain ⟨τ, hτ⟩ := (mem_range_toSSet_subtypeVal_iff (U i) _ σ.val).2 hi
  have h : (toSSet.obj (of (U i))).ιChainComplex (R := T) τ ≫
      (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal (U i))))
        T).f n ≫ φ = 0 := by
    rw [hφ, comp_zero]
  rw [SSet.ι_chainComplexMap_f_assoc, hτ] at h
  simp only [comp_zero, SSet.ι_chainComplexMap_f_assoc]
  exact h

/-- A chain map out of the singular chains of `X` vanishes on the chains of the singular simplices
lying in some member of the family `U` as soon as it vanishes on the singular chains of each
member. -/
lemma chainComplexMap_smallSingularSubcomplex_ι_comp_eq_zero {C : Type u} [Category.{v} C]
    [Preadditive C] [HasCoproducts.{w} C] {T : C} {K : ChainComplex C ℕ}
    (F : (toSSet.obj X).chainComplex T ⟶ K)
    (hF : ∀ i, SSet.chainComplexMap
      (toSSet.map (ofHom (ContinuousMap.subtypeVal (U i)))) T ≫ F = 0) :
    SSet.chainComplexMap (X.smallSingularSubcomplex U).ι T ≫ F = 0 := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  exact chainComplexMap_smallSingularSubcomplex_ι_f_comp_eq_zero U (F.f n) fun i ↦ by
    rw [← HomologicalComplex.comp_f, hF, HomologicalComplex.zero_f]

end TopCat

namespace TopCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {R : C} {X : TopCat.{w}}

/-- Inclusion of subordinate chains after restricting to a subset is its singular inclusion. -/
lemma chainComplexMap_f_toSmallSingularSubcomplex_ι {ι : Type*} (U : ι → Set X)
    {S' : Set X} {i : ι} (hS' : S' ⊆ U i) (n : ℕ) :
    (SSet.chainComplexMap (toSmallSingularSubcomplex U hS') R).f n ≫
        (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f n =
      (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal S'))) R).f n := by
  rw [← HomologicalComplex.comp_f, ← Functor.map_comp, toSmallSingularSubcomplex_ι]

end TopCat

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} {ι : Type*} (U : ι → Set X)

namespace AffineChain

/-- Pushing forward an affine chain supported on simplices subordinate to `U` factors through
the chain complex of the small singular subcomplex. -/
theorem exists_singularChain_small_factor {m k : ℕ}
    (σ : C(StdSimplex ℝ (Fin (m + 1)), X))
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ)
    (hc : ∀ v ∈ c.support, ∃ i,
      Set.range (σ.comp (StdSimplex.continuousAffineMapMk v)) ⊆ U i) :
    ∃ f : R ⟶ ((X.smallSingularSubcomplex U : SSet).chainComplex R).X k,
      f ≫ (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f k =
        singularChain R σ k c := by
  classical
  have hsing : singularChain R σ k c =
      ∑ v : {v // v ∈ c.support}, c v • (TopCat.toSSet.obj X).ιChainComplex
        ((X.toSSetObjEquiv _).symm (σ.comp (StdSimplex.continuousAffineMapMk v))) := by
    calc
      _ = singularChain R σ k (c.sum fun v a ↦ single v a) := by rw [c.sum_single]
      _ = c.sum fun v a ↦ a • (TopCat.toSSet.obj X).ιChainComplex
          ((X.toSSetObjEquiv _).symm (σ.comp (StdSimplex.continuousAffineMapMk v))) := by
        rw [map_finsuppSum]
        simp only [singularChain_single]
      _ = _ := by
        rw [Finsupp.sum, ← Finset.sum_attach, Finset.attach_eq_univ]
  let smallSimplex (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) (hv : v ∈ c.support) :
      (X.smallSingularSubcomplex U : SSet) _⦋k⦌ :=
    ⟨(X.toSSetObjEquiv _).symm (σ.comp (StdSimplex.continuousAffineMapMk v)), by
      rw [TopCat.mem_smallSingularSubcomplex_iff]
      exact hc v hv⟩
  let f : R ⟶ ((X.smallSingularSubcomplex U : SSet).chainComplex R).X k :=
    ∑ v : {v // v ∈ c.support}, c v •
      (X.smallSingularSubcomplex U : SSet).ιChainComplex (smallSimplex v v.property)
  refine ⟨f, ?_⟩
  rw [hsing]
  simp only [f, Preadditive.sum_comp, Preadditive.zsmul_comp,
    SSet.ι_chainComplexMap_f]
  rfl

end AffineChain

open AffineChain

/-- For an open cover, a sufficiently fine iterated barycentric subdivision of every singular
simplex factors through the inclusion of the complex of chains subordinate to the cover. -/
theorem exists_iterate_singularSubdivision_factor_small (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) {k : ℕ} (σ : TopCat.toSSet.obj X _⦋k⦌) :
    ∃ n₀, ∀ n ≥ n₀,
      ∃ f : R ⟶ ((X.smallSingularSubcomplex U : SSet).chainComplex R).X k,
        f ≫ (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R).f k =
          (TopCat.toSSet.obj X).ιChainComplex σ ≫
            ((CategoryTheory.End.of (singularSubdivisionChainMap R X)) ^ n).asHom.f k := by
  obtain ⟨n₀, hn₀⟩ := ContinuousMap.exists_forall_mem_support_subdivision_iterate_range_subset
    (X.toSSetObjEquiv _ σ) hU hcov k
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_singularChain_small_factor R U (X.toSSetObjEquiv _ σ)
    ((subdivision _ k)^[n] (simplex k)) (hn₀ n hn (simplex k))
  refine ⟨f, hf.trans ?_⟩
  rw [singularChain_subdivision_iterate, singularChain_simplex]

end TauCeti

/-! ### Nestings of neighborhoods

The face test allows chains ending at a proper face. Appending the whole simplex
and then dropping its barycenter by monotone reindexing gives this version from the
test on chains ending at the whole simplex. The argument needs only closure under
ordered faces.
-/

open CategoryTheory Opposite Convexity TopologicalSpace

namespace TopCat

/-- A nesting in the sense of Sella assigns an open set to each finite sequence of points.
The assigned open is contained in the open for every nondecreasing reindexing,
including repetitions. -/
structure SingularNesting (X : TopCat.{u}) where
  /-- The open set assigned to a sequence. -/
  sets : (n : ℕ) → (Fin n → X) → Opens X
  empty : ∀ x : Fin 0 → X, sets 0 x = ⊤
  mem : ∀ {n : ℕ} (x : Fin (n + 1) → X), x 0 ∈ sets n (x ∘ Fin.succ) →
    x 0 ∈ sets (n + 1) x
  reindex : ∀ {m n : ℕ} (f : Fin m → Fin n), Monotone f → ∀ x : Fin n → X,
    sets n x ≤ sets m (x ∘ f)

namespace SingularNesting

open TauCeti.TopCat (singularBarycenter singularBarycenter_def singularBarycenter_toSSet_map_app
  toSSetObjEquiv_toSSet_map_app)

variable {X Y : TopCat.{u}}

/-- Nestings are equal when they assign the same opens to every sequence. -/
@[ext]
theorem ext {η θ : SingularNesting X}
    (h : ∀ n x, η.sets n x = θ.sets n x) : η = θ := by
  cases η
  cases θ
  congr
  funext n x
  exact h n x

/-- A refinement assigns a smaller open to every sequence. -/
def Refines (η θ : SingularNesting X) : Prop :=
  ∀ n x, η.sets n x ≤ θ.sets n x

@[refl, simp]
lemma refines_refl (η : SingularNesting X) : η.Refines η :=
  fun _ _ ↦ le_rfl

@[trans]
lemma Refines.trans {η θ κ : SingularNesting X} (h : η.Refines θ) (h' : θ.Refines κ) :
    η.Refines κ :=
  fun n x ↦ (h n x).trans (h' n x)

theorem refines_iff {η θ : SingularNesting X} :
    η.Refines θ ↔ ∀ n x, η.sets n x ≤ θ.sets n x := Iff.rfl

/-- The pointwise intersection of two nestings is a common refinement. -/
def inter (η θ : SingularNesting X) : SingularNesting X where
  sets n x := η.sets n x ⊓ θ.sets n x
  empty x := by simp [η.empty, θ.empty]
  mem x hx := ⟨η.mem x hx.1, θ.mem x hx.2⟩
  reindex f hf x := inf_le_inf (η.reindex f hf x) (θ.reindex f hf x)

@[simp]
theorem mem_inter (η θ : SingularNesting X) (n : ℕ) (x : Fin n → X) (z : X) :
    z ∈ (η.inter θ).sets n x ↔ z ∈ η.sets n x ∧ z ∈ θ.sets n x := Iff.rfl

/-- A nesting refines the intersection exactly when it refines both factors. -/
theorem refines_inter_iff (η θ ξ : SingularNesting X) :
    η.Refines (θ.inter ξ) ↔ η.Refines θ ∧ η.Refines ξ := by
  constructor
  · intro h
    exact ⟨fun n x ↦ (h n x).trans inf_le_left, fun n x ↦ (h n x).trans inf_le_right⟩
  · rintro ⟨h, h'⟩ n x
    exact le_inf (h n x) (h' n x)

/-- The common refinement refines the first nesting. -/
lemma inter_refines_left (η θ : SingularNesting X) : (η.inter θ).Refines η :=
  fun _ _ ↦ inf_le_left

/-- The common refinement refines the second nesting. -/
lemma inter_refines_right (η θ : SingularNesting X) : (η.inter θ).Refines θ :=
  fun _ _ ↦ inf_le_right

/-- Pull a nesting back along a continuous map. -/
def pullback (η : SingularNesting Y) (f : X ⟶ Y) : SingularNesting X where
  sets n x := ⟨f ⁻¹' (η.sets n (f ∘ x) : Set Y),
    (η.sets n (f ∘ x)).isOpen.preimage f.hom.continuous⟩
  empty x := by
    ext z
    simp [η.empty]
  mem x hx := η.mem (f ∘ x) hx
  reindex g hg x := fun _ hx ↦ η.reindex g hg (f ∘ x) hx

@[simp]
theorem mem_pullback {X Y : TopCat.{u}} (η : SingularNesting Y) (f : X ⟶ Y)
    (n : ℕ) (x : Fin n → X) (z : X) :
    z ∈ (η.pullback f).sets n x ↔ f z ∈ η.sets n (f ∘ x) := Iff.rfl

@[simp]
theorem pullback_id (η : SingularNesting X) : η.pullback (𝟙 X) = η := by
  apply SingularNesting.ext
  intro n x
  ext z
  rfl

theorem pullback_comp {Z : TopCat.{u}} (η : SingularNesting Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) : (η.pullback g).pullback f = η.pullback (f ≫ g) := by
  apply SingularNesting.ext
  intro n x
  ext z
  rfl

/-- Pullback respects refinement. -/
lemma pullback_refines {η θ : SingularNesting Y} (h : η.Refines θ) (f : X ⟶ Y) :
    (η.pullback f).Refines (θ.pullback f) :=
  fun n x _ hx ↦ h n (f ∘ x) hx

/-- A simplex is nesting-small when every ordered chain of faces has its smallest face
in the open assigned to the barycenters of the chain. We allow repeated faces. -/
def IsSmall (η : SingularNesting X) {n : SimplexCategory}
    (σ : (toSSet.obj X).obj (op n)) : Prop :=
  ∀ (m : ℕ) (k : Fin (m + 1) → SimplexCategory) (e : ∀ i, k i ⟶ n),
    (∀ i, Mono (e i)) →
    (∀ i j, i ≤ j → ∃ g : k i ⟶ k j, g ≫ e j = e i) →
    Set.range (X.toSSetObjEquiv _ ((toSSet.obj X).map (e 0).op σ)) ⊆
      η.sets (m + 1) (fun i ↦ singularBarycenter ((toSSet.obj X).map (e i).op σ))

/-- The face test for smallness. -/
theorem isSmall_iff (η : SingularNesting X) {n : SimplexCategory}
    (σ : (toSSet.obj X).obj (op n)) :
    η.IsSmall σ ↔
      ∀ (m : ℕ) (k : Fin (m + 1) → SimplexCategory) (e : ∀ i, k i ⟶ n),
        (∀ i, Mono (e i)) →
        (∀ i j, i ≤ j → ∃ g : k i ⟶ k j, g ≫ e j = e i) →
        Set.range (X.toSSetObjEquiv _ ((toSSet.obj X).map (e 0).op σ)) ⊆
          η.sets (m + 1) (fun i ↦ singularBarycenter ((toSSet.obj X).map (e i).op σ)) := Iff.rfl

/-- A simplex small for the finer nesting is small for the coarser one. -/
lemma IsSmall.mono {η θ : SingularNesting X} (h : η.Refines θ)
    {n : SimplexCategory} {σ : (toSSet.obj X).obj (op n)} (hσ : η.IsSmall σ) :
    θ.IsSmall σ :=
  fun m k e he hc ↦ (hσ m k e he hc).trans (h _ _)

/-- Every ordered face of a nesting-small simplex is nesting-small. -/
lemma IsSmall.map_face {η : SingularNesting X} {n l : SimplexCategory}
    {σ : (toSSet.obj X).obj (op n)} (hσ : η.IsSmall σ) (d : l ⟶ n) [Mono d] :
    η.IsSmall ((toSSet.obj X).map d.op σ) := by
  intro m k e he hc
  have he' (i : Fin (m + 1)) : Mono (e i ≫ d) := by
    let := he i
    infer_instance
  have hc' (i j : Fin (m + 1)) (hij : i ≤ j) :
      ∃ g : k i ⟶ k j, g ≫ (e j ≫ d) = e i ≫ d := by
    obtain ⟨g, hg⟩ := hc i j hij
    exact ⟨g, by rw [← Category.assoc, hg]⟩
  simpa only [op_comp, Functor.map_comp_apply] using
    (hσ m k (fun i ↦ e i ≫ d) he' hc')

/-- Restriction to an open subset uses the nesting pulled back along its inclusion. -/
def restrict (η : SingularNesting X) (U : Opens X) :
    SingularNesting ((Opens.toTopCat X).obj U) :=
  η.pullback (Opens.inclusion' U)

/-- Membership in the restricted nesting is tested in the ambient space. -/
@[simp]
theorem mem_restrict (η : SingularNesting X) (U : Opens X) (l : ℕ)
    (x : Fin l → U) (y : U) :
    y ∈ (η.restrict U).sets l x ↔ y.val ∈ η.sets l (fun i ↦ (x i).val) := Iff.rfl

/-- A continuous map carries small simplices for the pulled-back nesting to small
simplices for the original nesting. -/
lemma IsSmall.map (η : SingularNesting Y) (f : X ⟶ Y) {n : SimplexCategory}
    {σ : (toSSet.obj X).obj (op n)} (hσ : (η.pullback f).IsSmall σ) :
    η.IsSmall ((toSSet.map f).app (op n) σ) := by
  intro m k e he hc
  have heq (i : Fin (m + 1)) :
      (toSSet.obj Y).map (e i).op ((toSSet.map f).app (op n) σ) =
        (toSSet.map f).app (op (k i)) ((toSSet.obj X).map (e i).op σ) :=
    (NatTrans.naturality_apply (toSSet.map f) (e i).op σ).symm
  intro y hy
  obtain ⟨z, rfl⟩ := hy
  have hz := hσ m k e he hc
    (show X.toSSetObjEquiv _ ((toSSet.obj X).map (e 0).op σ) z ∈
      Set.range (X.toSSetObjEquiv _ ((toSSet.obj X).map (e 0).op σ)) from ⟨z, rfl⟩)
  change f (X.toSSetObjEquiv _ ((toSSet.obj X).map (e 0).op σ) z) ∈
    (η.sets (m + 1) (f ∘ fun i ↦ singularBarycenter ((toSSet.obj X).map (e i).op σ)) : Set Y) at hz
  simpa only [heq, singularBarycenter_toSSet_map_app,
    toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply, Function.comp_def] using hz

/-- Smallness for the pulled-back nesting is precisely smallness of the image simplex. -/
theorem isSmall_pullback_iff {X Y : TopCat.{u}} (η : SingularNesting Y)
    (f : X ⟶ Y) {n : SimplexCategory} (σ : (toSSet.obj X).obj (op n)) :
    (η.pullback f).IsSmall σ ↔ η.IsSmall ((toSSet.map f).app _ σ) := by
  constructor
  · exact IsSmall.map η f
  · intro h m k e he hc
    have heq (i : Fin (m + 1)) :
        (toSSet.obj Y).map (e i).op ((toSSet.map f).app _ σ) =
          (toSSet.map f).app _ ((toSSet.obj X).map (e i).op σ) :=
      (NatTrans.naturality_apply (toSSet.map f) (e i).op σ).symm
    rintro _ ⟨z, rfl⟩
    have hz := h m k e he hc
      (show Y.toSSetObjEquiv _ ((toSSet.obj Y).map (e 0).op ((toSSet.map f).app _ σ)) z ∈
        Set.range (Y.toSSetObjEquiv _ ((toSSet.obj Y).map (e 0).op ((toSSet.map f).app _ σ))) from
        ⟨z, rfl⟩)
    change f (X.toSSetObjEquiv _ ((toSSet.obj X).map (e 0).op σ) z) ∈
      (η.sets (m + 1) (f ∘ fun i ↦ singularBarycenter ((toSSet.obj X).map (e i).op σ)) : Set Y)
    simpa only [heq, singularBarycenter_toSSet_map_app,
      toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply, Function.comp_def] using hz

/-- A simplex in an open set is nesting-small if that open set lies in the
nesting at every sequence of its points. -/
lemma isSmall_of_range_subset (η : SingularNesting X) {n : SimplexCategory}
    {σ : (toSSet.obj X).obj (op n)} {U : Set X}
    (hσ : Set.range (X.toSSetObjEquiv _ σ) ⊆ U)
    (hU : ∀ (l : ℕ) (x : Fin l → X), (∀ i, x i ∈ U) → U ⊆ η.sets l x) :
    η.IsSmall σ := by
  intro m k e _ _
  have hr (i : Fin (m + 1)) :
      Set.range (X.toSSetObjEquiv _ ((toSSet.obj X).map (e i).op σ)) ⊆ U :=
    TopCat.range_toSSetObjEquiv_map_subset U σ hσ (e i)
  exact (hr 0).trans (hU _ _ fun i ↦
    hr i ⟨_, (singularBarycenter_def _).symm⟩)

/-- A simplex subordinate to a cover is small for any nesting whose assigned opens
contain each cover member whenever the sequence lies in that member. -/
lemma isSmall_of_cover (η : SingularNesting X) {ι : Type*} (U : ι → Set X)
    {n : SimplexCategory} {σ : (toSSet.obj X).obj (op n)}
    (hσ : σ ∈ (X.smallSingularSubcomplex U).obj (op n))
    (hU : ∀ i (l : ℕ) (x : Fin l → X), (∀ j, x j ∈ U i) → U i ⊆ η.sets l x) :
    η.IsSmall σ := by
  obtain ⟨i, hi⟩ := hσ
  exact isSmall_of_range_subset η hi (hU i)

end SingularNesting
end TopCat

namespace TopCat.SingularNesting

open TauCeti

variable {X Y : TopCat.{w}} (η : SingularNesting X) (k : Type w) [Ring k]

/-- The chains generated by simplices small for a fixed nesting, with coefficients in `k`. -/
@[expose] def smallChains (n : ℕ) : Submodule k (((singularChains k).obj X).X n) :=
  Submodule.span k {c | ∃ σ : (toSSet.obj X) _⦋n⦌, η.IsSmall σ ∧ c = simplexChain σ 1}

/-- Small chains are the span of the small simplex generators. -/
theorem smallChains_eq_span (n : ℕ) :
    η.smallChains k n =
      Submodule.span k {c | ∃ σ : (toSSet.obj X) _⦋n⦌, η.IsSmall σ ∧ c = simplexChain σ 1} := rfl

/-- A small simplex with any coefficient gives a small chain. -/
theorem simplexChain_mem {n : ℕ} {σ : (toSSet.obj X) _⦋n⦌}
    (h : η.IsSmall σ) (a : k) : simplexChain σ a ∈ η.smallChains k n := by
  rw [simplexChain_eq_smul]
  exact Submodule.smul_mem _ a (Submodule.subset_span ⟨σ, h, rfl⟩)

/-- Linear maps out of small chains are determined by their values on small simplices. -/
theorem smallChains_linearMap_ext {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
    {f g : η.smallChains k n →ₗ[k] V}
    (h : ∀ (σ : (toSSet.obj X) _⦋n⦌) (hσ : η.IsSmall σ),
      f ⟨simplexChain σ 1, η.simplexChain_mem k hσ 1⟩ =
        g ⟨simplexChain σ 1, η.simplexChain_mem k hσ 1⟩) : f = g := by
  apply LinearMap.ext
  rintro ⟨c, hc⟩
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨σ, hσ, rfl⟩ := hc
    exact h σ hσ
  | zero => exact (map_zero f).trans (map_zero g).symm
  | add x y hx hy ihx ihy =>
    change f (⟨x, hx⟩ + ⟨y, hy⟩) = g (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | smul r x hx ih =>
    change f (r • ⟨x, hx⟩) = g (r • ⟨x, hx⟩)
    rw [map_smul, map_smul, ih]

/-- The boundary of a small chain is small because its faces are small. -/
theorem d_mem_smallChains {n m : ℕ} {c : ((singularChains k).obj X).X n}
    (hc : c ∈ η.smallChains k n) :
    ((singularChains k).obj X).d n m c ∈ η.smallChains k m := by
  by_cases h : (ComplexShape.down ℕ).Rel n m
  · have hn : n = m + 1 := h.symm
    subst n
    let d := ((singularChains k).obj X).d (m + 1) m
    have hle : η.smallChains k (m + 1) ≤ (η.smallChains k m).comap d.hom := by
      apply Submodule.span_le.mpr
      rintro _ ⟨σ, hσ, rfl⟩
      change ((singularChains k).obj X).d (m + 1) m (simplexChain σ 1) ∈ η.smallChains k m
      rw [singularChains_d_simplexChain]
      exact Submodule.sum_mem _ fun i _ ↦ zsmul_mem
        (η.simplexChain_mem k (hσ.map_face (SimplexCategory.δ i)) 1) _
    exact hle hc
  · rw [((singularChains k).obj X).shape n m h]
    exact Submodule.zero_mem _

/-- The nesting-small singular chain complex. Only closure under faces is used. -/
@[expose] def smallChainComplex : ChainComplex (ModuleCat.{w} k) ℕ where
  X n := ModuleCat.of k (η.smallChains k n)
  d n m := ModuleCat.ofHom ((((singularChains k).obj X).d n m).hom.restrict
    (fun _ hc ↦ η.d_mem_smallChains k hc))
  shape n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change ((singularChains k).obj X).d n m c.val = 0
    rw [((singularChains k).obj X).shape n m h]
    rfl
  d_comp_d' n m l _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change ((singularChains k).obj X).d m l (((singularChains k).obj X).d n m c.val) = 0
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
    rfl

/-- The canonical inclusion into all singular chains. -/
def smallChainInclusion : η.smallChainComplex k ⟶ (singularChains k).obj X where
  f n := ModuleCat.ofHom (η.smallChains k n).subtype
  comm' _ _ _ := rfl

/-- The inclusion on a fixed degree is the submodule inclusion. -/
@[simp]
theorem smallChainInclusion_f_apply (n : ℕ) (c : η.smallChains k n) :
    (η.smallChainInclusion k).f n c = c.val := by rfl

/-- A cochain on the small simplices extends to the whole chain group in each degree. -/
theorem exists_extend_cochain {n : ℕ} {V : Type w} [AddCommGroup V] [Module k V]
    (a : η.smallChains k n →ₗ[k] V) :
    ∃ b : ((singularChains k).obj X).X n →ₗ[k] V, b.comp (η.smallChains k n).subtype = a := by
  classical
  let f (σ : (toSSet.obj X) _⦋n⦌) : V :=
    if h : η.IsSmall σ then a ⟨_, η.simplexChain_mem k h 1⟩ else 0
  refine ⟨chainsDesc f, ?_⟩
  let t : Set (((singularChains k).obj X).X n) :=
    {c | ∃ σ : (toSSet.obj X) _⦋n⦌, η.IsSmall σ ∧ c = simplexChain σ 1}
  have hs : Submodule.span k (((↑) : η.smallChains k n → _) ⁻¹' t) = ⊤ :=
    Submodule.span_span_coe_preimage
  refine LinearMap.ext_on (f := (chainsDesc f).comp (η.smallChains k n).subtype)
    (g := a) hs ?_
  rintro c ⟨σ, hσ, hc⟩
  change chainsDesc f c.val = a c
  rw [hc, chainsDesc_simplexChain_one]
  dsimp [f]
  rw [dite_eq_left hσ]
  exact congrArg a (Subtype.ext hc.symm)

/-- A continuous map taking small simplices to small simplices takes their spans into
one another. -/
theorem map_mem_smallChains (θ : SingularNesting Y) (f : X ⟶ Y) {n : ℕ}
    (hf : ∀ {σ : (toSSet.obj X) _⦋n⦌}, η.IsSmall σ →
      θ.IsSmall ((toSSet.map f).app _ σ)) {c : ((singularChains k).obj X).X n}
    (hc : c ∈ η.smallChains k n) :
    ((singularChains k).map f).f n c ∈ θ.smallChains k n := by
  have hle : η.smallChains k n ≤
      (θ.smallChains k n).comap (((singularChains k).map f).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change ((singularChains k).map f).f n (simplexChain σ 1) ∈ θ.smallChains k n
    rw [singularChains_map_f_simplexChain]
    exact θ.simplexChain_mem k (hf hσ) 1
  exact hle hc

/-- The induced map on the small chains, formed by restriction. -/
def smallChainMap (θ : SingularNesting Y) (f : X ⟶ Y)
    (hf : ∀ {n : ℕ} {σ : (toSSet.obj X) _⦋n⦌}, η.IsSmall σ →
      θ.IsSmall ((toSSet.map f).app _ σ)) :
    η.smallChainComplex k ⟶ θ.smallChainComplex k where
  f n := ModuleCat.ofHom ((((singularChains k).map f).f n).hom.restrict
    (fun _ hc ↦ η.map_mem_smallChains k θ f hf hc))
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change ((singularChains k).obj Y).d n m (((singularChains k).map f).f n c.val) =
      ((singularChains k).map f).f m (((singularChains k).obj X).d n m c.val)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.Hom.comm]

/-- The induced map has the same underlying chain as the unrestricted map. -/
@[simp]
theorem smallChainMap_f_apply (θ : SingularNesting Y) (f : X ⟶ Y)
    (hf : ∀ {n : ℕ} {σ : (toSSet.obj X) _⦋n⦌}, η.IsSmall σ →
      θ.IsSmall ((toSSet.map f).app _ σ)) (n : ℕ) (c : η.smallChains k n) :
    ((η.smallChainMap k θ f hf).f n c).val = ((singularChains k).map f).f n c.val := by
  rfl

/-- Inclusion intertwines the small and unrestricted maps. -/
@[reassoc (attr := simp)]
theorem smallChainMap_comp_inclusion (θ : SingularNesting Y) (f : X ⟶ Y)
    (hf : ∀ {n : ℕ} {σ : (toSSet.obj X) _⦋n⦌}, η.IsSmall σ →
      θ.IsSmall ((toSSet.map f).app _ σ)) :
    η.smallChainMap k θ f hf ≫ θ.smallChainInclusion k =
      η.smallChainInclusion k ≫ (singularChains k).map f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact (θ.smallChainInclusion_f_apply k n _).trans
    (η.smallChainMap_f_apply k θ f hf n c)

/-- The inclusion of small chains is a monomorphism of complexes. -/
instance : Mono (η.smallChainInclusion k) :=
  HomologicalComplex.mono_of_mono_f _ fun _ ↦
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective

/-- The map for the identity is the identity. -/
@[simp]
theorem smallChainMap_id :
    η.smallChainMap k η (𝟙 X) (by
      intro n σ h
      rw [toSSet.map_id, NatTrans.id_app]
      exact h) = 𝟙 _ := by
  apply (cancel_mono (η.smallChainInclusion k)).1
  rw [smallChainMap_comp_inclusion, (singularChains k).map_id, Category.comp_id, Category.id_comp]
  intro n σ h
  rw [toSSet.map_id, NatTrans.id_app]
  exact h

/-- Composition of maps on small chains is induced by composition of the underlying maps. -/
theorem smallChainMap_comp {Z : TopCat.{w}} (θ : SingularNesting Y) (ξ : SingularNesting Z)
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ {n : ℕ} {σ : (toSSet.obj X) _⦋n⦌}, η.IsSmall σ →
      θ.IsSmall ((toSSet.map f).app _ σ))
    (hg : ∀ {n : ℕ} {σ : (toSSet.obj Y) _⦋n⦌}, θ.IsSmall σ →
      ξ.IsSmall ((toSSet.map g).app _ σ)) :
    η.smallChainMap k ξ (f ≫ g) (by
      intro n σ h
      rw [toSSet.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
      exact hg (hf h)) = η.smallChainMap k θ f hf ≫ θ.smallChainMap k ξ g hg := by
  apply (cancel_mono (ξ.smallChainInclusion k)).1
  have hfg : ∀ {n : ℕ} {σ : (toSSet.obj X) _⦋n⦌}, η.IsSmall σ →
      ξ.IsSmall ((toSSet.map (f ≫ g)).app _ σ) := by
    intro n σ h
    rw [toSSet.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact hg (hf h)
  rw [η.smallChainMap_comp_inclusion k ξ (f ≫ g) hfg]
  simp only [Category.assoc, smallChainMap_comp_inclusion, smallChainMap_comp_inclusion_assoc,
    Functor.map_comp]

end TopCat.SingularNesting

namespace TopCat.SingularNesting

variable {X : TopCat.{w}} {ι : Type*}

/-- An open cover defines a nesting by taking the union of the members containing
all points in the sequence. -/
def ofCover (U : ι → Opens X) (hU : ∀ x : X, ∃ i, x ∈ U i) : SingularNesting X where
  sets n x := ⟨{z | ∃ i, (∀ j, x j ∈ U i) ∧ z ∈ U i}, by
    apply isOpen_iff_forall_mem_open.2
    rintro z ⟨i, hi, hz⟩
    exact ⟨U i, fun _ hy ↦ ⟨i, hi, hy⟩, (U i).isOpen, hz⟩⟩
  empty x := by
    apply SetLike.ext
    intro z
    obtain ⟨i, hi⟩ := hU z
    exact iff_of_true ⟨i, fun j ↦ Fin.elim0 j, hi⟩ (by simp)
  mem x hx := by
    obtain ⟨i, hi, h₀⟩ := hx
    exact ⟨i, Fin.cases h₀ hi, h₀⟩
  reindex f _ _ := by
    rintro z ⟨i, hi, hz⟩
    exact ⟨i, fun j ↦ hi (f j), hz⟩

@[simp]
theorem mem_ofCover (U : ι → Opens X) (hU : ∀ x : X, ∃ i, x ∈ U i)
    (n : ℕ) (x : Fin n → X) (z : X) :
    z ∈ (ofCover U hU).sets n x ↔ ∃ i, (∀ j, x j ∈ U i) ∧ z ∈ U i := Iff.rfl

/-- The assigned open contains each cover member containing the sequence. -/
theorem subset_ofCover (U : ι → Opens X) (hU : ∀ x : X, ∃ i, x ∈ U i)
    (i : ι) (l : ℕ) (x : Fin l → X) (hx : ∀ j, x j ∈ U i) :
    (U i : Set X) ⊆ (ofCover U hU).sets l x :=
  fun _ hz ↦ ⟨i, hx, hz⟩

/-- For a cover nesting, every cover-small simplex is nesting-small. -/
theorem isSmall_ofCover (U : ι → Opens X) (hU : ∀ x : X, ∃ i, x ∈ U i)
    {n : SimplexCategory} {σ : (toSSet.obj X).obj (op n)}
    (hσ : σ ∈ (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).obj (op n)) :
    (ofCover U hU).IsSmall σ :=
  (ofCover U hU).isSmall_of_cover _ hσ (subset_ofCover U hU)

open TauCeti

variable (k : Type w) [Ring k]

/-- A refinement induces a map from the smaller chain complex to the larger one. -/
def Refines.chainMap {η θ : SingularNesting X} (h : η.Refines θ) :
    η.smallChainComplex k ⟶ θ.smallChainComplex k :=
  η.smallChainMap k θ (𝟙 X) fun hσ ↦ by
    rw [toSSet.map_id, NatTrans.id_app]
    exact hσ.mono h

/-- Refinement does not change the underlying chain. -/
@[reassoc (attr := simp)]
theorem Refines.chainMap_comp_inclusion {η θ : SingularNesting X} (h : η.Refines θ) :
    h.chainMap k ≫ θ.smallChainInclusion k = η.smallChainInclusion k := by
  refine (η.smallChainMap_comp_inclusion k θ (𝟙 X) ?_).trans ?_
  · intro n σ hσ
    rw [toSSet.map_id, NatTrans.id_app]
    exact hσ.mono h
  · rw [(singularChains k).map_id, Category.comp_id]

/-- Reflexive refinement acts as the identity on chains. -/
@[simp]
theorem Refines.chainMap_refl (η : SingularNesting X) :
    (refines_refl η).chainMap k = 𝟙 _ := by
  apply (cancel_mono (η.smallChainInclusion k)).1
  simp only [chainMap_comp_inclusion, Category.id_comp]

/-- Restricting along two refinements agrees with restricting along their composite. -/
theorem Refines.chainMap_trans {η θ ξ : SingularNesting X} (h : η.Refines θ)
    (h' : θ.Refines ξ) :
    (h.trans h').chainMap k = h.chainMap k ≫ h'.chainMap k := by
  apply (cancel_mono (ξ.smallChainInclusion k)).1
  rw [chainMap_comp_inclusion, Category.assoc, chainMap_comp_inclusion, chainMap_comp_inclusion]

/-- Pullback of a nesting makes the underlying continuous map act on small chains. -/
def pullbackChainMap {Y : TopCat.{w}} (η : SingularNesting Y) (f : X ⟶ Y) :
    (η.pullback f).smallChainComplex k ⟶ η.smallChainComplex k :=
  (η.pullback f).smallChainMap k η f fun hσ ↦ IsSmall.map η f hσ

/-- Pullback on small chains commutes with the unrestricted inclusion. -/
@[reassoc (attr := simp)]
theorem pullbackChainMap_comp_inclusion {Y : TopCat.{w}} (η : SingularNesting Y)
    (f : X ⟶ Y) :
    η.pullbackChainMap k f ≫ η.smallChainInclusion k =
      (η.pullback f).smallChainInclusion k ≫ (singularChains k).map f :=
  (η.pullback f).smallChainMap_comp_inclusion k η f (fun hσ ↦ IsSmall.map η f hσ)

/-- Pullback on small chains is the restriction of the ordinary chain map. -/
@[simp]
theorem pullbackChainMap_f_apply {Y : TopCat.{w}} (η : SingularNesting Y)
    (f : X ⟶ Y) (n : ℕ) (c : (η.pullback f).smallChains k n) :
    ((η.pullbackChainMap k f).f n c).val = ((singularChains k).map f).f n c.val :=
  (η.pullback f).smallChainMap_f_apply k η f (fun hσ ↦ IsSmall.map η f hσ) n c

/-- The small differential is the restriction of the singular differential. -/
@[simp]
theorem smallChainComplex_d_apply (η : SingularNesting X) (n m : ℕ)
    (c : η.smallChains k n) :
    (((η.smallChainComplex k).d n m) c).val = (((singularChains k).obj X).d n m) c.val := rfl

/-- Equal nestings have the same inclusion into singular chains. -/
@[reassoc (attr := simp)]
theorem smallChainInclusion_eqToHom {η θ : SingularNesting X} (h : η = θ) :
    eqToHom (congrArg (fun ξ ↦ ξ.smallChainComplex k) h) ≫ θ.smallChainInclusion k =
      η.smallChainInclusion k := by
  cases h
  simp

/-- A nesting map induced by the identity agrees with transport along the nesting identity. -/
theorem pullbackChainMap_id (η : SingularNesting X) :
    η.pullbackChainMap k (𝟙 X) =
      eqToHom (congrArg (fun ξ ↦ ξ.smallChainComplex k) (pullback_id η)) := by
  apply (cancel_mono (η.smallChainInclusion k)).1
  rw [pullbackChainMap_comp_inclusion, (singularChains k).map_id, Category.comp_id,
    smallChainInclusion_eqToHom k (pullback_id η)]

/-- Successive pullbacks on chains agree with pullback along the composite. -/
theorem pullbackChainMap_comp {Y Z : TopCat.{w}} (η : SingularNesting Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (η.pullback g).pullbackChainMap k f ≫ η.pullbackChainMap k g =
      eqToHom (congrArg (fun ξ ↦ ξ.smallChainComplex k) (pullback_comp η f g)) ≫
        η.pullbackChainMap k (f ≫ g) := by
  apply (cancel_mono (η.smallChainInclusion k)).1
  calc
    _ = ((η.pullback g).pullback f).smallChainInclusion k ≫
          ((singularChains k).map f ≫ (singularChains k).map g) := by
      rw [Category.assoc, pullbackChainMap_comp_inclusion, ← Category.assoc,
        pullbackChainMap_comp_inclusion, Category.assoc]
    _ = _ := by
      rw [Category.assoc, pullbackChainMap_comp_inclusion,
        smallChainInclusion_eqToHom_assoc k (pullback_comp η f g), Functor.map_comp]

/-- Pullback respects the maps of chains induced by refinement. -/
theorem Refines.chainMap_pullback {Y : TopCat.{w}} {η θ : SingularNesting Y}
    (h : η.Refines θ) (f : X ⟶ Y) :
    (pullback_refines h f).chainMap k ≫ θ.pullbackChainMap k f =
      η.pullbackChainMap k f ≫ h.chainMap k := by
  apply (cancel_mono (θ.smallChainInclusion k)).1
  simp only [Category.assoc, pullbackChainMap_comp_inclusion, chainMap_comp_inclusion,
    chainMap_comp_inclusion_assoc]


/-- The chains of a compatible family lie in the chains of the nesting. -/
theorem compatibleChain_mem (η : SingularNesting X) (U : ι → Set X)
    (hU : ∀ i (l : ℕ) (x : Fin l → X), (∀ j, x j ∈ U i) → U i ⊆ η.sets l x)
    (n : ℕ)
    (c : ((X.smallSingularSubcomplex U : SSet).chainComplex (ModuleCat.of k k)).X n) :
    (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι (ModuleCat.of k k)).f n c ∈
      η.smallChains k n := by
  let S := X.smallSingularSubcomplex U
  let A := SSet.chainComplexMap S.ι (ModuleCat.of k k)
  let P : Submodule k (((toSSet.obj X).chainComplex (ModuleCat.of k k)).X n) :=
    η.smallChains k n
  have hle : (⊤ : Submodule k (((S : SSet).chainComplex (ModuleCat.of k k)).X n)) ≤
      P.comap (A.f n).hom := by
    refine (TauCeti.ModuleCat.iSup_range_eq_top_of_isColimit
      ((S : SSet).isColimitChainComplexXCofan (ModuleCat.of k k) n)).ge.trans ?_
    apply iSup_le
    intro σ
    rintro _ ⟨a, rfl⟩
    change (A.f n).hom (((S : SSet).ιChainComplex (R := ModuleCat.of k k) σ.as).hom a) ∈
      P
    rw [show A = SSet.chainComplexMap S.ι (ModuleCat.of k k) from rfl,
      chainComplexMap_ι_f_ιChainComplex]
    exact η.simplexChain_mem k (η.isSmall_of_cover U σ.as.property hU) a
  exact hle Submodule.mem_top

/-- The chains of a compatible family map to the chains of the nesting. -/
def compatibleChainMap (η : SingularNesting X) (U : ι → Set X)
    (hU : ∀ i (l : ℕ) (x : Fin l → X), (∀ j, x j ∈ U i) → U i ⊆ η.sets l x) :
    (X.smallSingularSubcomplex U : SSet).chainComplex (ModuleCat.of k k) ⟶
      η.smallChainComplex k where
  f n := ModuleCat.ofHom (LinearMap.codRestrict (η.smallChains k n)
    ((SSet.chainComplexMap (X.smallSingularSubcomplex U).ι (ModuleCat.of k k)).f n).hom
    (η.compatibleChain_mem k U hU n))
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun g ↦ g.hom c)
      ((SSet.chainComplexMap (X.smallSingularSubcomplex U).ι (ModuleCat.of k k)).comm n m)

/-- The comparison factors the original inclusion of family-small chains. -/
@[reassoc]
theorem compatibleChainMap_comp_inclusion (η : SingularNesting X) (U : ι → Set X)
    (hU : ∀ i (l : ℕ) (x : Fin l → X), (∀ j, x j ∈ U i) → U i ⊆ η.sets l x) :
    η.compatibleChainMap k U hU ≫ η.smallChainInclusion k =
      SSet.chainComplexMap (X.smallSingularSubcomplex U).ι (ModuleCat.of k k) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact η.smallChainInclusion_f_apply k n _

/-- The cover-small chain complex maps to the chains of the associated nesting. -/
def coverChainMap (U : ι → Opens X) (hU : ∀ x : X, ∃ i, x ∈ U i) :
    (X.smallSingularSubcomplex (fun i ↦ (U i : Set X)) : SSet).chainComplex
      (ModuleCat.of k k) ⟶ (ofCover U hU).smallChainComplex k :=
  (ofCover U hU).compatibleChainMap k _ (subset_ofCover U hU)

/-- The comparison factors the original inclusion of cover-small chains. -/
@[reassoc (attr := simp)]
theorem coverChainMap_comp_inclusion (U : ι → Opens X) (hU : ∀ x : X, ∃ i, x ∈ U i) :
    coverChainMap k U hU ≫ (ofCover U hU).smallChainInclusion k =
      SSet.chainComplexMap (X.smallSingularSubcomplex (fun i ↦ (U i : Set X))).ι
        (ModuleCat.of k k) :=
  (ofCover U hU).compatibleChainMap_comp_inclusion k _ (subset_ofCover U hU)

end TopCat.SingularNesting

namespace TopCat.SingularNesting

variable {X : TopCat.{w}} (η : SingularNesting X)

/-- The set assigned to a constant sequence contains the repeated point. -/
@[simp]
theorem mem_constant (x : X) (n : ℕ) : x ∈ η.sets n (fun _ ↦ x) := by
  induction n with
  | zero => rw [η.empty]; exact Set.mem_univ _
  | succ n ih => exact η.mem (fun _ ↦ x) ih

/-- Constant singular simplices are small for every nesting. -/
theorem isSmall_of_constant {n : SimplexCategory}
    {σ : (toSSet.obj X).obj (op n)} (x : X)
    (h : ∀ z, X.toSSetObjEquiv _ σ z = x) : η.IsSmall σ := by
  apply η.isSmall_of_range_subset (U := {x})
  · exact Set.range_subset_singleton.mpr (funext h)
  · intro l y hy z hz
    have hy' : y = fun _ ↦ x := funext fun i ↦ Set.mem_singleton_iff.mp (hy i)
    have hz' : z = x := Set.mem_singleton_iff.mp hz
    subst z
    rw [hy']
    exact η.mem_constant x l

/-- All singular vertices are nesting-small. -/
@[simp]
theorem isSmall_zero (σ : (toSSet.obj X) _⦋0⦌) : η.IsSmall σ :=
  η.isSmall_of_constant (X.toSSetObjEquiv _ σ default)
    fun z ↦ congrArg (X.toSSetObjEquiv _ σ) (Subsingleton.elim z default)

open TauCeti

variable (k : Type w) [Ring k]

/-- The degree-zero small chains contain the full singular chain group. -/
@[simp]
theorem smallChains_zero : η.smallChains k 0 = ⊤ := by
  let P := η.smallChains k 0
  have h : P.mkQ = 0 := singularChains_linearMap_ext fun σ ↦ by
    rw [Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact η.simplexChain_mem k (η.isSmall_zero σ) 1
  apply top_unique
  intro c _
  apply (Submodule.Quotient.mk_eq_zero P).mp
  exact LinearMap.congr_fun h c

/-- The degree-zero inclusion is an isomorphism, so the usual singular augmentation
has the same degree-zero source for every nesting. -/
instance : IsIso ((η.smallChainInclusion k).f 0) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · exact Subtype.val_injective
  · intro c
    exact ⟨⟨c, by rw [η.smallChains_zero k]; exact Submodule.mem_top⟩, rfl⟩

end TopCat.SingularNesting

namespace TopCat.SingularNesting

open TauCeti

variable {X Y : TopCat.{w}} (η : SingularNesting X) (k : Type w) [CommRing k]
  (M : ModuleCat.{w} k)

/-- Cochains with values in `M` on chains small for the fixed nesting. -/
abbrev smallCochainComplex : CochainComplex (ModuleCat.{w} k) ℕ :=
  (η.smallChainComplex k).linearYonedaObj k M

/-- The restriction of ordinary singular cochains to a fixed nesting. -/
def cochainRestriction : X.singularCochainComplex (ModuleCat.of k k) k M ⟶
    η.smallCochainComplex k M :=
  (TauCeti.ChainComplex.linearYonedaFunctor k M).map (η.smallChainInclusion k).op

/-- Restriction is precomposition with the inclusion of the small chains. -/
@[simp]
theorem cochainRestriction_f_apply (n : ℕ)
    (a : (X.singularCochainComplex (ModuleCat.of k k) k M).X n) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier,
      TopCat.singularCochainComplex, smallCochainComplex]
    (η.cochainRestriction k M).f n a = (η.smallChainInclusion k).f n ≫ a := by
  exact TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply k M
    (η.smallChainInclusion k).op n a

/-- Every small cochain is the restriction of an ordinary singular cochain in the same degree. -/
theorem surjective_cochainRestriction_f (n : ℕ) :
    Function.Surjective ((η.cochainRestriction k M).f n) := by
  intro a
  change (η.smallChainComplex k).X n ⟶ M at a
  obtain ⟨b, hb⟩ := η.exists_extend_cochain k (n := n) a.hom
  refine ⟨ModuleCat.ofHom b, ?_⟩
  rw [cochainRestriction_f_apply]
  exact ModuleCat.hom_ext hb

/-- Restriction is an epimorphism in each degree. -/
instance cochainRestriction_epi (n : ℕ) : Epi ((η.cochainRestriction k M).f n) :=
  (ModuleCat.epi_iff_surjective _).2 (η.surjective_cochainRestriction_f k M n)

/-- Restriction to small cochains is an epimorphism of complexes. -/
instance : Epi (η.cochainRestriction k M) :=
  HomologicalComplex.epi_of_epi_f _ fun _ ↦ inferInstance

/-- A refinement restricts cochains, in the direction opposite to its map on chains. -/
def Refines.cochainMap {θ ξ : SingularNesting X} (h : θ.Refines ξ) :
    ξ.smallCochainComplex k M ⟶ θ.smallCochainComplex k M :=
  (TauCeti.ChainComplex.linearYonedaFunctor k M).map (h.chainMap k).op

/-- The cochain map induced by refinement is precomposition with the chain map. -/
@[simp]
theorem Refines.cochainMap_f_apply {θ ξ : SingularNesting X} (h : θ.Refines ξ) (n : ℕ)
    (a : (ξ.smallCochainComplex k M).X n) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier,
      smallCochainComplex]
    (h.cochainMap k M).f n a = (h.chainMap k).f n ≫ a := by
  exact TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply k M (h.chainMap k).op n a

/-- Refinement by the same nesting acts as the identity on cochains. -/
@[simp]
theorem Refines.cochainMap_refl (θ : SingularNesting X) :
    (refines_refl θ).cochainMap k M = 𝟙 _ := by
  change (TauCeti.ChainComplex.linearYonedaFunctor k M).map
    ((refines_refl θ).chainMap k).op = _
  rw [chainMap_refl]
  exact (TauCeti.ChainComplex.linearYonedaFunctor k M).map_id _

private lemma map_op_eq {A B : ChainComplex (ModuleCat.{w} k) ℕ} {f g : A ⟶ B}
    (h : f = g) :
    (TauCeti.ChainComplex.linearYonedaFunctor k M).map f.op =
      (TauCeti.ChainComplex.linearYonedaFunctor k M).map g.op := by
  rw [h]

/-- Restricting to the refined nesting directly or in two steps gives the same cochain. -/
@[reassoc]
theorem Refines.cochainRestriction_comp {θ ξ : SingularNesting X} (h : θ.Refines ξ) :
    ξ.cochainRestriction k M ≫ h.cochainMap k M = θ.cochainRestriction k M := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) k M
  refine (F.map_comp (ξ.smallChainInclusion k).op (h.chainMap k).op).symm.trans ?_
  exact map_op_eq k M (h.chainMap_comp_inclusion k)

/-- Successive refinements compose on cochains. -/
theorem Refines.cochainMap_trans {θ ξ ζ : SingularNesting X} (h : θ.Refines ξ)
    (h' : ξ.Refines ζ) :
    (h.trans h').cochainMap k M = h'.cochainMap k M ≫ h.cochainMap k M := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) k M
  refine (map_op_eq k M (h.chainMap_trans k h')).trans ?_
  exact F.map_comp (h'.chainMap k).op (h.chainMap k).op

/-- A continuous map pulls cochains back to the induced nesting. -/
def pullbackCochainMap (f : Y ⟶ X) :
    η.smallCochainComplex k M ⟶ (η.pullback f).smallCochainComplex k M :=
  (TauCeti.ChainComplex.linearYonedaFunctor k M).map (η.pullbackChainMap k f).op

/-- Pullback of a small cochain is precomposition with the map on small chains. -/
@[simp]
theorem pullbackCochainMap_f_apply (f : Y ⟶ X) (n : ℕ)
    (a : (η.smallCochainComplex k M).X n) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier,
      smallCochainComplex]
    (η.pullbackCochainMap k M f).f n a = (η.pullbackChainMap k f).f n ≫ a := by
  exact TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply k M
    (η.pullbackChainMap k f).op n a

/-- Pullback commutes with restriction of ordinary singular cochains. -/
@[reassoc]
theorem cochainRestriction_comp_pullbackCochainMap (f : Y ⟶ X) :
    η.cochainRestriction k M ≫ η.pullbackCochainMap k M f =
      TopCat.singularCochainComplexMap f ≫ (η.pullback f).cochainRestriction k M := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) k M
  refine (F.map_comp (η.smallChainInclusion k).op (η.pullbackChainMap k f).op).symm.trans ?_
  refine (map_op_eq k M
    ((η.pullback f).smallChainMap_comp_inclusion k η f (fun hσ ↦ IsSmall.map η f hσ))).trans ?_
  exact F.map_comp ((singularChains k).map f).op ((η.pullback f).smallChainInclusion k).op

/-- The identity pulls back cochains by transport along the nesting identity. -/
theorem pullbackCochainMap_id :
    η.pullbackCochainMap k M (𝟙 X) =
      eqToHom (congrArg (fun ξ ↦ ξ.smallCochainComplex k M) (pullback_id η).symm) := by
  refine (map_op_eq k M (η.pullbackChainMap_id k)).trans ?_
  generalize pullback_id η = h
  cases h
  exact (TauCeti.ChainComplex.linearYonedaFunctor k M).map_id _

/-- Pullbacks of small cochains compose up to transport of the nesting. -/
theorem pullbackCochainMap_comp {Z : TopCat.{w}} (ξ : SingularNesting Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ξ.pullbackCochainMap k M g ≫ (ξ.pullback g).pullbackCochainMap k M f =
      ξ.pullbackCochainMap k M (f ≫ g) ≫
        eqToHom (congrArg (fun θ ↦ θ.smallCochainComplex k M) (pullback_comp ξ f g).symm) := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) k M
  refine (F.map_comp (ξ.pullbackChainMap k g).op
    ((ξ.pullback g).pullbackChainMap k f).op).symm.trans ?_
  refine (map_op_eq k M (ξ.pullbackChainMap_comp k f g)).trans ?_
  rw [op_comp, F.map_comp]
  congr 1

/-- Restriction along a refinement commutes with pullback of small cochains. -/
theorem Refines.cochainMap_pullback {θ ξ : SingularNesting X} (h : θ.Refines ξ)
    (f : Y ⟶ X) :
    ξ.pullbackCochainMap k M f ≫ (pullback_refines h f).cochainMap k M =
      h.cochainMap k M ≫ θ.pullbackCochainMap k M f := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) k M
  refine (F.map_comp (ξ.pullbackChainMap k f).op
    ((pullback_refines h f).chainMap k).op).symm.trans ?_
  refine (map_op_eq k M (h.chainMap_pullback k f)).trans ?_
  exact F.map_comp (h.chainMap k).op (θ.pullbackChainMap k f).op

end TopCat.SingularNesting
