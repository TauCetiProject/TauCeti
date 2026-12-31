/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.ChartTransport
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import TauCeti.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Algebra.Group.ULift
import TauCeti.Geometry.Manifold.ModelTransport.Finrank
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall

/-!
# The local homology system of a manifold

Let `M` be a Hausdorff space modelled on a finite-dimensional real normed space `E`, that is,
a topological manifold without boundary. This file assembles the local homology groups
`Hₖ(M, M ∖ {x})` into a functor out of the fundamental groupoid of `M`,
`TauCeti.localHomologySystem R M E k`. For `k = dim E` and integer coefficients this is the
orientation local system of `M`: a local orientation at `x` is a generator of
`Hₙ(M, M ∖ {x}; ℤ)`, and the functor transports local orientations along paths. With
`A = ModuleCat S` for a ring `S` it is a `TauCeti.LocalCoefficientSystem`.

The transport is determined by compact convex sets in charts. Let `φ : M → E` be an open
partial homeomorphism and let `K ⊆ φ.target` be compact and convex. For every `x ∈ φ.source` with
`φ x ∈ K`, the restriction `Hₖ(M, M ∖ φ.symm '' K) ⟶ Hₖ(M, M ∖ {x})` is an isomorphism
(`TauCeti.isIso_localHomologyRestriction_symm_image`). The transport along a path inside
`φ.symm '' K` is the unique map compatible with these restrictions at its two endpoints
(`TauCeti.localHomologyRestriction_comp_localHomologyTransport`), and this property together with
compatibility with composition characterizes the transport
(`TauCeti.eq_localHomologyTransport`).

## Main definitions and results

* `TauCeti.localHomology R S k`: the relative singular homology `Hₖ(M, M ∖ S)`.
* `TauCeti.localHomologyPointClass_coefficient_naturality`: the class of a point in local homology
  is natural in the coefficients.
* `TauCeti.localHomologyRestriction`: for `S ⊆ T`, the map `Hₖ(M, M ∖ T) ⟶ Hₖ(M, M ∖ S)`
  induced by the identity of `M`.
* `TauCeti.localHomologyFunctor`: the groups `Hₖ(M, M ∖ S)` with these restrictions, as a
  presheaf on the subsets of `M`; it is constant along compact convex sets of charts
  (`TauCeti.isChartConstant_localHomologyFunctor`).
* `TauCeti.singularHomologyToLocalHomology`: with module coefficients, the map
  `Hₖ(M; N) → Hₖ(M, M ∖ {x}; N)` from singular homology to the local homology at `x`, the map of
  the long exact sequence of the pair `(M, M ∖ {x})`
  (`TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ`), vanishing on classes pushed
  forward from subsets avoiding `x`
  (`TauCeti.singularHomologyToLocalHomology_map_subtypeVal_eq_zero_of_notMem`). For `x ∈ S` it
  factors through the local homology along `S`
  (`TauCeti.singularHomologyToLocalHomology_eq_localHomologyRestriction`). It sends the class of a
  point `y` to its point class (`TauCeti.singularHomologyToLocalHomology_singularHomology₀Section`).
  It is surjective exactly when removing `x` is injective on homology one degree lower
  (`TauCeti.singularHomologyToLocalHomology_surjective_iff`).
* `TauCeti.localHomologyPointClass_eq_zero_of_notMem`: the point class of a point outside `S`
  vanishes in `H₀(M, M ∖ S)`.
* `TauCeti.singularHomologyπ_compl_univ_bijective`: the quotient map `Hₖ(M) → Hₖ(M, M ∖ M)` is
  bijective.
* `TauCeti.localHomologySingletonIso` identifies local homology in a specified top degree
  with the coefficients via a chart.
* `TauCeti.localHomologySingletonLinearEquiv`: with coefficients `N ≃ₗ[Λ] Λ`, the local homology
  `Hₙ(M, M ∖ {x}; N)` of an `n`-manifold is a copy of `Λ`.
* `TauCeti.localHomologySingletonIntAddEquiv` gives an integer coordinate on integral local
  homology in the top degree using a transported chart.
* `TauCeti.localHomologyMap`: for a continuous map `j : M → N` with `j ⁻¹' T ⊆ S`, the map
  `Hₖ(M, M ∖ S) ⟶ Hₖ(N, N ∖ T)` induced by `j`. It is functorial, is the restriction map for `j`
  the identity, and is compatible with restriction on both sides. Restricted to a point of `T`
  outside the range of `j` it is zero
  (`TauCeti.localHomologyMap_comp_localHomologyRestriction_eq_zero_of_notMem_range`).
* `TauCeti.localHomologyMap_comp_localHomologyMap_symm`,
  `TauCeti.isIso_localHomologyMap_homeomorph`: a homeomorphism `e : M ≃ₜ N` with
  `e ⁻¹' T ⊆ S` and `e.symm ⁻¹' S ⊆ T` induces an isomorphism from the local homology along `S`
  to the local homology along `T`, with inverse induced by `e.symm`.
* `TauCeti.homologyMap_comp_singularHomologyπ_ofSubset`: passing from `Hₖ(M)` to `Hₖ(M, M ∖ S)`
  is natural in continuous maps.
* `TauCeti.singularHomologyπ_univ_singularHomologyMap`: its element-level form for
  `Hₖ(M, M ∖ M)`.
* `TauCeti.singularHomologyToLocalHomology_singularHomologyMap`: passing to local homology is
  natural in maps `j` for which `x` is the only preimage of `j x`.
* `TauCeti.localHomologyMap_subtypeVal_comp_singularHomologyComplSingletonIsoOfChart_hom`: the
  local homology isomorphism of a chart is the map induced by the chart on its source.
* `TauCeti.isZero_localHomology_empty`: `Hₖ(M, M) = 0`.
* `TauCeti.isIso_singularHomologyδ_ofSubset_compl`: the connecting morphism of the triple
  `(M, M ∖ T, M ∖ S)` is an isomorphism when the local homology along `S` vanishes.
* `TauCeti.isIso_localHomologyRestriction_symm_image`: the restriction from a compact set in a
  chart, star-convex about one of its points, to that point is an isomorphism.
* `TauCeti.exists_isCompact_subset_mem_nhds_isIso_localHomologyRestriction`: inside every
  neighbourhood of a point there is a compact neighbourhood `B` from which the restriction to each
  of its points is an isomorphism;
  `TauCeti.exists_isCompact_subset_mem_nhds_isIso_localHomologyRestriction_of_mem_source` is the
  version for a single chart `φ` at the point.
* `TauCeti.localHomologyTransport`: the transport of local homology along a path class.
* `TauCeti.localHomologySystem`: the local homology groups as a functor out of the fundamental
  groupoid, with these transport maps.
* `TauCeti.localHomologyRestriction_comp_localHomologyTransport`: the transport along a path
  inside a compact convex set in a chart.
* `TauCeti.eq_localHomologyTransport`: the transport is the only family of maps compatible with
  composition that has this property.
* `TauCeti.singularHomologyToLocalHomology_eq_zero_of_joined`: vanishing in local homology
  transports along paths on any Hausdorff boundaryless manifold.

## Implementation notes

The local homology groups `Hₖ(M, M ∖ S)` of the subsets `S` of `M` form a presheaf,
`TauCeti.localHomologyFunctor`, which is constant along compact convex sets of charts
(`TauCeti.isChartConstant_localHomologyFunctor`). The transport is the transport
`TauCeti.chartTransportMap` of any such presheaf, glued from comparisons through patches of
charts.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, the local homology groups `Hₙ(M | x)`, local
  orientations, and the comparison through `Hₙ(M | B)` for balls `B` in charts, which Hatcher
  uses to topologize the orientation covering `M_R`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

section Restriction

variable {M : Type w} [TopologicalSpace M]

/-- The relative singular homology `Hₖ(M, M ∖ S)` of `M` modulo the complement of `S`. For
`S = {x}` it is the local homology of `M` at `x`. -/
abbrev localHomology (S : Set M) (k : ℕ) : A :=
  (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomology R k

/-- The degree-zero relative class of a point, as the coefficient morphism into local homology
along a set. This is the actual point section followed by the quotient map. -/
def localHomologyPointClass (S : Set M) (x : M) : R ⟶ localHomology R S 0 :=
  singularHomology₀Section R (X := TopCat.of M) x ≫
    (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ R 0

/-- The point class is the image of the absolute point section under the relative quotient. -/
@[elementwise]
lemma localHomologyPointClass_def (S : Set M) (x : M) :
    localHomologyPointClass R S x = singularHomology₀Section R (X := TopCat.of M) x ≫
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ R 0 := by rfl

variable {R} in
/-- **The class of a point in local homology is natural in the coefficients**: the map induced by
a morphism of coefficients `ψ` sends the class of `x` in `H₀(M, M ∖ S; R)` with coefficient `r` to
its class in `H₀(M, M ∖ S; R')` with coefficient `ψ r`. -/
@[reassoc, elementwise]
theorem localHomologyPointClass_coefficient_naturality {R' : A} (ψ : R ⟶ R') (S : Set M) (x : M) :
    localHomologyPointClass R S x ≫
        (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ 0 =
      ψ ≫ localHomologyPointClass R' S x := by
  have h2 : (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ R 0 ≫
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ 0 =
      HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor A).map ψ).app (TopCat.toSSet.obj (TopCat.of M))) 0 ≫
        (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ R' 0 :=
    (SSetPair.homologyπ_coefficient_naturality _ ψ 0).symm
  have h3 : singularHomology₀Section R (x : TopCat.of M) ≫ HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor A).map ψ).app (TopCat.toSSet.obj (TopCat.of M))) 0 =
      ψ ≫ singularHomology₀Section R' (x : TopCat.of M) := by
    rw [singularHomology₀Section_def, singularHomology₀Section_def]
    exact SSet.ιHomology₀_coefficient_naturality ψ _ _
  rw [localHomologyPointClass_def, localHomologyPointClass_def]
  -- The section and the quotient map are typed on objects that agree only up to unfolding, so
  -- the composites are reassociated by unification rather than by `rw`.
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) h2).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans (Category.assoc _ _ _))

/-- In a `T₁` space, the inverse of a rank-zero chart's homology coordinate is the actual relative
point class. -/
@[elementwise nosimp]
lemma singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [T1Space M] (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source)
    (h : Module.finrank ℝ E = 0) :
    (singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).inv =
      localHomologyPointClass R {x} x := by
  rw [localHomologyPointClass_def]
  apply (cancel_mono (singularHomologyComplSingletonIsoOfChart R φ hx 0).hom).1
  calc
    _ = singularHomology₀Section R (φ x) ≫
        (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).singularHomologyπ R 0 := by
      rw [singularHomologyComplSingletonIsoOfFinrankEqZero_inv]
      -- The point section uses the singular functor's object, whereas the projection uses
      -- simplicial homology; `erw` unfolds these equal presentations before reassociating.
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := (singularHomology₀Section_comp_singularHomologyComplSingletonIsoOfChart_hom
      R φ hx).symm

/-- The point class of a point outside `S` vanishes in the local homology along `S`: the point
lies in the subspace `M ∖ S`. -/
@[simp]
lemma localHomologyPointClass_eq_zero_of_notMem {S : Set M} {y : M} (hy : y ∉ S) :
    localHomologyPointClass R S y = 0 :=
  (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomology₀Section_comp_singularHomologyπ R
    ⟨y, hy⟩

/-- The subspace `M ∖ M` of the pair `(M, M ∖ M)` is empty, so `Hₖ(M, M ∖ M)` is the singular
homology of `M`. -/
instance isEmpty_ofSubset_compl_univ_snd :
    IsEmpty (TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).snd := by
  simp only [compl_univ]
  exact inferInstanceAs (IsEmpty (∅ : Set M))

/-- For `S ⊆ T`, the map `Hₖ(M, M ∖ T) ⟶ Hₖ(M, M ∖ S)` on relative singular homology induced by
the identity of `M`. -/
def localHomologyRestriction {S T : Set M} (h : S ⊆ T) (k : ℕ) :
    localHomology R T k ⟶ localHomology R S k :=
  TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (compl_subset_compl.2 h)) R k

lemma localHomologyRestriction_def {S T : Set M} (h : S ⊆ T) (k : ℕ) :
    localHomologyRestriction R h k =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
        (compl_subset_compl.2 h)) R k :=
  (rfl)

@[simp]
lemma localHomologyRestriction_refl (S : Set M) (k : ℕ) :
    localHomologyRestriction R (subset_refl S) k = 𝟙 _ :=
  (congrArg (TopPair.singularHomologyMap · R k) (TopPair.ofSubsetMap_id _)).trans
    (TopPair.singularHomologyMap_id _ R k)

@[reassoc (attr := simp), elementwise (attr := simp)]
lemma localHomologyRestriction_comp {S T W : Set M} (h₁ : S ⊆ T) (h₂ : T ⊆ W) (k : ℕ) :
    localHomologyRestriction R h₂ k ≫ localHomologyRestriction R h₁ k =
      localHomologyRestriction R (h₁.trans h₂) k := by
  rw [localHomologyRestriction, localHomologyRestriction, localHomologyRestriction,
    ← TopPair.singularHomologyMap_comp]
  -- `𝟙 ≫ 𝟙` is definitionally `𝟙` in `TopCat`, so `ofSubsetMap_comp` applies up to the `MapsTo`
  -- proofs; rewriting with `Category.id_comp` is blocked because those proofs depend on the map.
  exact congrArg (TopPair.singularHomologyMap · R k)
    (TopPair.ofSubsetMap_comp (𝟙 (TopCat.of M)) (𝟙 (TopCat.of M)) _ _ _).symm

variable (M) in
/-- The local homology groups `Hₖ(M, M ∖ S)` of the subsets `S` of `M`, with the restriction maps,
as a presheaf on the subsets of `M`. -/
@[expose, simps]
def localHomologyFunctor (k : ℕ) : (Set M)ᵒᵖ ⥤ A where
  obj S := localHomology R S.unop k
  map f := localHomologyRestriction R (leOfHom f.unop) k
  map_id S := localHomologyRestriction_refl R S.unop k
  map_comp f g := (localHomologyRestriction_comp R (leOfHom g.unop) (leOfHom f.unop) k).symm

/-- Restricting the quotient map `Hₖ(M; R) ⟶ Hₖ(M, M ∖ T; R)` along `S ⊆ T` gives the quotient map
`Hₖ(M; R) ⟶ Hₖ(M, M ∖ S; R)`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma singularHomologyπ_localHomologyRestriction {S T : Set M} (h : S ⊆ T) (k : ℕ) :
    (TopPair.ofSubset (Tᶜ : Set (TopCat.of M))).singularHomologyπ R k ≫
        localHomologyRestriction R h k =
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ R k := by
  rw [localHomologyRestriction_def]
  exact TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id R
    (compl_subset_compl.2 h) k

/-- Restricting the relative point class is the point class in the smaller pair. -/
@[reassoc, elementwise]
lemma localHomologyPointClass_restriction {S T : Set M} (h : S ⊆ T) (x : M) :
    localHomologyPointClass R T x ≫ localHomologyRestriction R h 0 =
      localHomologyPointClass R S x := by
  rw [localHomologyPointClass_def, localHomologyPointClass_def]
  exact (Category.assoc _ _ _).trans
    (singularHomology₀Section R x ≫= singularHomologyπ_localHomologyRestriction R h 0)

/-- **Local homology along the empty set vanishes**: `Hₖ(M, M) = 0`. -/
theorem isZero_localHomology_empty (k : ℕ) : IsZero (localHomology R (∅ : Set M) k) := by
  rw [IsZero.iff_id_eq_zero, ← TopPair.singularHomologyMap_id]
  exact TopPair.singularHomologyMap_eq_zero_of_fac _ R
    (TopCat.ofHom (⟨fun x ↦ ⟨x, by simp⟩, by fun_prop⟩ : C(M, ((∅ : Set M)ᶜ : Set M)))) rfl k

/-- The connecting morphism `Hₖ₊₁(M, M ∖ T) ⟶ Hₖ(M ∖ T, M ∖ S)` of the triple
`(M, M ∖ T, M ∖ S)` for `T ⊆ S` is an isomorphism when the local homology along `S` vanishes in
the two adjacent degrees. -/
theorem isIso_singularHomologyδ_ofSubset_compl {S T : Set M} (h : T ⊆ S) (k : ℕ)
    (hk : IsZero (localHomology R S (k + 1))) (hk' : IsZero (localHomology R S k)) :
    IsIso ((TopTriple.ofSubset (X := TopCat.of M) (compl_subset_compl.2 h)).singularHomologyδ R
      (k + 1) k) :=
  -- `localHomology R S` is by definition the homology of the pair `TopPair.ofSubset Sᶜ`.
  TopTriple.isIso_singularHomologyδ_of_isZero _ R (k + 1) k
    (hk.of_iso (TopPair.singularHomologyMapIso R (TopTriple.ofSubsetTotalPairIso _) _).symm)
    (hk'.of_iso (TopPair.singularHomologyMapIso R (TopTriple.ofSubsetTotalPairIso _) _).symm)

end Restriction

section Singleton

variable {M E : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : OpenPartialHomeomorph M E)
  {x : M} (hx : x ∈ φ.source) {n : ℕ} (hn : Module.finrank ℝ E = n)

/-- In a `T₁` space `M`, a chart of dimension `n` at `x` identifies `Hₙ(M, M ∖ {x}; R)` with `R`,
including when `n = 0`. -/
def localHomologySingletonIso : localHomology R {x} n ≅ R :=
  eqToIso (congrArg (localHomology R {x}) hn.symm) ≪≫
    singularHomologyComplSingletonFinrankIso R φ hx

/-- The chart isomorphism in degree `n` first identifies the degree with the dimension of
the model space, then applies the local homology computation in that chart. -/
@[elementwise]
lemma localHomologySingletonIso_hom :
    (localHomologySingletonIso R φ hx hn).hom =
      eqToHom (congrArg (localHomology R {x}) hn.symm) ≫
        (singularHomologyComplSingletonFinrankIso R φ hx).hom :=
  (rfl)

end Singleton

section SingularHomology

variable {M : Type w} [TopologicalSpace M] {Λ : Type*} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- The map `Hₖ(M; N) → Hₖ(M, M ∖ {x}; N)` from the singular homology of `M` to its local
homology at `x`: the quotient map to `Hₖ(M, M ∖ M; N)` followed by restriction to `{x}`. -/
def singularHomologyToLocalHomology (x : M) (k : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of M)).homology N k : ModuleCat.{w} Λ) →ₗ[Λ]
      (localHomology N ({x} : Set M) k : ModuleCat.{w} Λ) :=
  ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ (C := ModuleCat.{w} Λ) N k ≫
    localHomologyRestriction N (subset_univ {x}) k).hom

theorem singularHomologyToLocalHomology_apply (x : M) {k : ℕ}
    (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N k : ModuleCat.{w} Λ)) :
    singularHomologyToLocalHomology N x k μ =
      localHomologyRestriction N (subset_univ {x}) k
        (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
          (C := ModuleCat.{w} Λ) N k).hom μ) :=
  (rfl)

/-- The map to the local homology at `x` is the map `Hₖ(M; N) → Hₖ(M, M ∖ {x}; N)` of the long exact
sequence of the pair `(M, M ∖ {x})`. -/
theorem singularHomologyToLocalHomology_eq_singularHomologyπ (x : M) {k : ℕ}
    (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N k : ModuleCat.{w} Λ)) :
    singularHomologyToLocalHomology N x k μ =
      ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
        (C := ModuleCat.{w} Λ) N k).hom μ := by
  rw [singularHomologyToLocalHomology_apply, localHomologyRestriction_def]
  exact congrArg (fun φ ↦ ModuleCat.Hom.hom φ μ)
    (TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id N
      (fun _ h ↦ absurd h (by simp)) k)

/-- **Local classes that are restrictions of global classes.** Every class of `Hₙ(M, M ∖ {x}; N)` is
the image of a class of `Hₙ(M; N)` exactly when the map `Hₘ(M ∖ {x}; N) → Hₘ(M; N)`, for
`m + 1 = n`, is injective. -/
theorem singularHomologyToLocalHomology_surjective_iff (x : M) {m n : ℕ} (h : m + 1 = n) :
    Function.Surjective (singularHomologyToLocalHomology N x n) ↔
      Function.Injective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) m).obj
        N).map (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).map) := by
  let P := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))
  have hπ : ⇑(singularHomologyToLocalHomology N x n) = P.singularHomologyπ N n :=
    funext fun μ ↦ singularHomologyToLocalHomology_eq_singularHomologyπ N x μ
  rw [hπ, singularHomologyFunctor_obj_map]
  -- Both conditions say that the connecting morphism `Hₙ(M, M ∖ {x}; N) ⟶ Hₘ(M ∖ {x}; N)` is zero.
  exact ((ModuleCat.epi_iff_surjective _).symm.trans
    (P.singularHomology_exact_relative N n m h).epi_f_iff).trans
      ((P.singularHomology_exact_subspace N n m h).mono_g_iff.symm.trans
        (ModuleCat.mono_iff_injective _))

/-- Changing the coefficients of a class of `Hₖ(M; N)` along `φ : N ⟶ N'` and taking its image in
the local homology at `x` is taking the image first and changing the coefficients there. -/
theorem singularHomologyToLocalHomology_singularHomologyFunctor_map {N' : ModuleCat.{w} Λ}
    (φ : N ⟶ N') (x : M) {k : ℕ}
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of M)) :
    singularHomologyToLocalHomology N' x k
        (((AlgebraicTopology.singularHomologyFunctor _ k).map φ).app _ z) =
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap φ k
        (singularHomologyToLocalHomology N x k z) := by
  refine (singularHomologyToLocalHomology_eq_singularHomologyπ N' x _).trans (Eq.trans ?_
    (congrArg _ (singularHomologyToLocalHomology_eq_singularHomologyπ N x z).symm))
  exact ConcreteCategory.congr_hom ((TopPair.toSSetPair.obj
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)))).homologyπ_coefficient_naturality φ k) z

/-- The local image at `x` of the class of a point `y` is the point class of `y` in the local
homology at `x`; it vanishes for `y ≠ x` (`TauCeti.localHomologyPointClass_eq_zero_of_notMem`). -/
@[simp]
theorem singularHomologyToLocalHomology_singularHomology₀Section (x y : M) (a : N) :
    singularHomologyToLocalHomology N x 0 (singularHomology₀Section N (X := TopCat.of M) y a) =
      localHomologyPointClass N {x} y a :=
  (singularHomologyToLocalHomology_eq_singularHomologyπ N x _).trans
    (localHomologyPointClass_def_apply N {x} y a).symm

private lemma homologyMap_subtypeVal_comp_singularHomologyπ_eq_zero {K : Set M} {x : M}
    (hx : x ∉ K) (k : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal K))) N k ≫
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ (C := ModuleCat.{w} Λ) N k =
        0 := by
  let P := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))
  let j : TopCat.of K ⟶ P.snd := TopCat.ofHom ⟨fun y ↦ ⟨y.val, fun h ↦ hx (h ▸ y.property)⟩,
      by fun_prop⟩
  have hj : (TopCat.ofHom (ContinuousMap.subtypeVal K) : TopCat.of K ⟶ P.fst) = j ≫ P.map := by
    ext; rfl
  -- `P.fst` is definitionally `TopCat.of M`.
  change SSet.homologyMap (TopCat.toSSet.map (Y := P.fst)
      (TopCat.ofHom (ContinuousMap.subtypeVal K))) N k ≫
    P.singularHomologyπ (C := ModuleCat.{w} Λ) N k = 0
  rw [hj, TopCat.toSSet.map_comp, SSet.homologyMap_comp]
  exact (Category.assoc _ _ _).trans (by simp)

/-- A class pushed forward from a subset `K ⊆ M` vanishes in the local homology at every point
outside `K`. -/
theorem singularHomologyToLocalHomology_map_subtypeVal_eq_zero_of_notMem {K : Set M} {x : M}
    (hx : x ∉ K) {k : ℕ}
    (α : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of K)) :
    singularHomologyToLocalHomology N x k
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).map
          (TopCat.ofHom (ContinuousMap.subtypeVal K)) α) = 0 := by
  -- `((singularHomologyFunctor _ k).obj N).obj X` and `.map f` are definitionally
  -- `(TopCat.toSSet.obj X).homology N k` and `SSet.homologyMap (TopCat.toSSet.map f) N k`.
  let α' : ((TopCat.toSSet.obj (TopCat.of K)).homology N k : ModuleCat.{w} Λ) := α
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (homologyMap_subtypeVal_comp_singularHomologyπ_eq_zero N hx k)) α'
  rw [ModuleCat.hom_zero, LinearMap.zero_apply] at h
  exact (singularHomologyToLocalHomology_eq_singularHomologyπ N x _).trans
    ((ConcreteCategory.comp_apply _ _ α').symm.trans h)

variable (M) in
/-- The quotient map `Hₖ(M) → Hₖ(M, M ∖ M)` is bijective, the subspace `M ∖ M` being empty. -/
theorem singularHomologyπ_compl_univ_bijective (k : ℕ) :
    Function.Bijective ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
      (C := ModuleCat.{w} Λ) N k) :=
  (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

/-- With coefficients `N ≃ₗ[Λ] Λ`, the local homology `Hₙ(M, M ∖ {x}; N)` of a manifold of
dimension `n` at a point `x` is a copy of `Λ`, through the computation of local homology in the
chart at `x` (`TauCeti.localHomologySingletonIso`). -/
def localHomologySingletonLinearEquiv [T1Space M] {E : Type w} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
    (hn : Module.finrank ℝ E = n) (eN : N ≃ₗ[Λ] Λ) (x : M) :
    (localHomology N ({x} : Set M) n : ModuleCat.{w} Λ) ≃ₗ[Λ] Λ :=
  (localHomologySingletonIso N (chartAt E x) (mem_chart_source E x) hn).toLinearEquiv.trans eN

/-- On a manifold of dimension `d`, the transported chart at `z` identifies
`H_d(M, M ∖ {z}; ℤ)` with `ℤ`. The sign depends on both `chartAt E z` and the choice of
`ContinuousLinearEquiv.ofFinrankEq` from `E` to `ULift (Fin d) → ℝ`. -/
def localHomologySingletonIntAddEquiv [T1Space M] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}
    (hd : Module.finrank ℝ E = d) (z : M) :
    (localHomology (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) {z} d :
      ModuleCat.{w} (ULift.{w} ℤ)) ≃+ ℤ :=
  -- Transport the chart to the universe of M to apply localHomologySingletonLinearEquiv
  -- with lifted integral coefficients.
  let F := ULift.{w} (Fin d) → ℝ
  letI : ChartedSpace F M := ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := E) M (by simp [F, hd])
  (localHomologySingletonLinearEquiv (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ))
    (E := F) (n := d) (by simp [F]) (LinearEquiv.refl _ _) z).toAddEquiv.trans AddEquiv.ulift

open scoped Manifold in
/-- The local integer coordinate is the value of the top-degree isomorphism for the
composite of `chartAt E z` with the chosen linear change of coordinates. -/
theorem localHomologySingletonIntAddEquiv_apply [T1Space M] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}
    (hd : Module.finrank ℝ E = d) (z : M)
    (a : (localHomology (ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)) {z} d :
      ModuleCat.{w} (ULift.{w} ℤ))) :
    let F := ULift.{w} (Fin d) → ℝ
    have hF : Module.finrank ℝ F = d := by simp [F]
    let e := ContinuousLinearEquiv.ofFinrankEq (hd.trans hF.symm)
    let N := ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)
    localHomologySingletonIntAddEquiv hd z a =
      ((localHomologySingletonIso N
        (chartAt E z ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph)
        ⟨mem_chart_source E z, mem_univ _⟩ hF).hom a).down := by
  simp [localHomologySingletonIntAddEquiv, localHomologySingletonLinearEquiv,
    ChartedSpace.chartAt_ofFinrankEq]

/-- The local class of `μ` at a point `x` of a set `S` is the restriction to `x` of the image of
`μ` in the local homology `Hₖ(M, M ∖ S; N)` along `S`. -/
theorem singularHomologyToLocalHomology_eq_localHomologyRestriction {S : Set M} {x : M}
    (hx : x ∈ S) {k : ℕ}
    (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N k : ModuleCat.{w} Λ)) :
    singularHomologyToLocalHomology N x k μ =
      localHomologyRestriction N (singleton_subset_iff.2 hx) k
        (((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ
          (C := ModuleCat.{w} Λ) N k).hom μ) := by
  rw [singularHomologyToLocalHomology_eq_singularHomologyπ]
  exact congrArg (fun φ ↦ ModuleCat.Hom.hom φ μ)
    (singularHomologyπ_localHomologyRestriction N (singleton_subset_iff.2 hx) k).symm

end SingularHomology

section Map

variable {M N P : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  (j : C(M, N))

/-- For a continuous map `j : M → N` and sets `S ⊆ M`, `T ⊆ N` with `j ⁻¹' T ⊆ S`, the map
`Hₖ(M, M ∖ S) ⟶ Hₖ(N, N ∖ T)` of local homology induced by the map of pairs
`j : (M, M ∖ S) ⟶ (N, N ∖ T)`. -/
def localHomologyMap {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    localHomology R S k ⟶ localHomology R T k :=
  TopPair.singularHomologyMap
    (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N) (B := Sᶜ) (B' := Tᶜ)
      (TopCat.ofHom j) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) R k

lemma localHomologyMap_def {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    localHomologyMap R j h k =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N) (B := Sᶜ) (B' := Tᶜ)
          (TopCat.ofHom j) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) R k :=
  (rfl)

/-- A map of local homology carries the actual relative point class to its image point. -/
@[reassoc, elementwise]
lemma localHomologyPointClass_map {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (x : M) :
    localHomologyPointClass R S x ≫ localHomologyMap R j h 0 =
      localHomologyPointClass R T (j x) := by
  let hf : Set.MapsTo (TopCat.ofHom j) Sᶜ Tᶜ :=
    (mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h)
  let f := TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N)
    (B := Sᶜ) (B' := Tᶜ) (TopCat.ofHom j) hf
  rw [localHomologyPointClass_def, localHomologyPointClass_def, localHomologyMap_def]
  exact TopPair.singularHomology₀Section_singularHomologyMap _ R f x (j x)
    (TopPair.ofSubsetMap_fst_apply (X := TopCat.of M) (Y := TopCat.of N)
      (TopCat.ofHom j) hf x)

/-- Equal continuous maps induce equal maps of local homology, with the preimage hypothesis
transported along the equality. -/
lemma localHomologyMap_congr {j₁ j₂ : C(M, N)} (hj : j₁ = j₂) {S : Set M} {T : Set N}
    (h : j₁ ⁻¹' T ⊆ S) (k : ℕ) :
    localHomologyMap R j₁ h k = localHomologyMap R j₂ (hj ▸ h) k := by
  subst hj
  rfl

/-- The map of local homology induced by the identity is the restriction map. -/
@[simp]
lemma localHomologyMap_id {S T : Set M} (h : ContinuousMap.id M ⁻¹' T ⊆ S) (k : ℕ) :
    localHomologyMap R (ContinuousMap.id M) h k = localHomologyRestriction R h k := by
  rw [localHomologyMap, localHomologyRestriction_def]
  exact congrArg (TopPair.singularHomologyMap · R k) (TopPair.hom_ext_of_fst _ (rfl))

/-- A continuous self-map equal to the identity induces the identity on the local homology at any
set whose preimage it keeps inside the set. -/
lemma localHomologyMap_eq_id {j : C(M, M)} (hj : j = ContinuousMap.id M) {S : Set M}
    (h : j ⁻¹' S ⊆ S) (k : ℕ) : localHomologyMap R j h k = 𝟙 _ := by
  subst hj
  rw [localHomologyMap_id]
  exact localHomologyRestriction_refl R S k

/-- The maps of local homology are functorial. -/
@[reassoc (attr := simp)]
lemma localHomologyMap_comp (j' : C(N, P)) {S : Set M} {T : Set N} {W : Set P}
    (h : j ⁻¹' T ⊆ S) (h' : j' ⁻¹' W ⊆ T) (k : ℕ) :
    localHomologyMap R j h k ≫ localHomologyMap R j' h' k =
      localHomologyMap R (j'.comp j) ((preimage_mono h').trans h) k := by
  rw [localHomologyMap, localHomologyMap, localHomologyMap, ← TopPair.singularHomologyMap_comp]
  exact congrArg (TopPair.singularHomologyMap · R k)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (rfl))

variable {j} in
/-- The maps of local homology are functorial, for any continuous map `j''` agreeing pointwise with
the composite of `j` and `j'`. -/
@[reassoc, elementwise]
lemma localHomologyMap_comp_of_apply_eq {j' : C(N, P)} {j'' : C(M, P)}
    (hj : ∀ x, j' (j x) = j'' x) {S : Set M} {T : Set N} {W : Set P} (h : j ⁻¹' T ⊆ S)
    (h' : j' ⁻¹' W ⊆ T) (h'' : j'' ⁻¹' W ⊆ S) (k : ℕ) :
    localHomologyMap R j h k ≫ localHomologyMap R j' h' k = localHomologyMap R j'' h'' k := by
  obtain rfl : j'.comp j = j'' := ContinuousMap.ext hj
  exact localHomologyMap_comp R j j' h h' k

/-- A homeomorphism `e : M ≃ₜ N` with `e ⁻¹' T ⊆ S` and `e.symm ⁻¹' S ⊆ T` induces a map from
the local homology along `S` to the local homology along `T` with left inverse the map induced
by `e.symm`. -/
@[reassoc]
lemma localHomologyMap_comp_localHomologyMap_symm (e : M ≃ₜ N) {S : Set M} {T : Set N}
    (h : e ⁻¹' T ⊆ S) (h' : e.symm ⁻¹' S ⊆ T) (k : ℕ) :
    localHomologyMap R e.toContinuousMap h k ≫ localHomologyMap R e.symm.toContinuousMap h' k =
      𝟙 _ := by
  refine (localHomologyMap_comp R e.toContinuousMap e.symm.toContinuousMap h h' k).trans ?_
  exact localHomologyMap_eq_id R (ContinuousMap.ext e.symm_apply_apply) _ k

/-- A homeomorphism `e : M ≃ₜ N` with `e ⁻¹' T ⊆ S` and `e.symm ⁻¹' S ⊆ T` induces an
isomorphism from the local homology along `S` to the local homology along `T`. -/
theorem isIso_localHomologyMap_homeomorph (e : M ≃ₜ N) {S : Set M} {T : Set N}
    (h : e ⁻¹' T ⊆ S) (h' : e.symm ⁻¹' S ⊆ T) (k : ℕ) :
    IsIso (localHomologyMap R e.toContinuousMap h k) :=
  ⟨localHomologyMap R e.symm.toContinuousMap h' k,
    localHomologyMap_comp_localHomologyMap_symm R e h h' k,
    localHomologyMap_comp_localHomologyMap_symm R e.symm h' h k⟩

/-- Restricting before the map of local homology is the map from the larger set. -/
@[reassoc (attr := simp)]
lemma localHomologyRestriction_comp_localHomologyMap {S S' : Set M} {T : Set N} (hS : S ⊆ S')
    (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    localHomologyRestriction R hS k ≫ localHomologyMap R j h k =
      localHomologyMap R j (h.trans hS) k := by
  rw [localHomologyRestriction_def, localHomologyMap, localHomologyMap,
    ← TopPair.singularHomologyMap_comp]
  exact congrArg (TopPair.singularHomologyMap · R k)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _))

/-- Restricting after the map of local homology is the map to the smaller set. -/
@[reassoc (attr := simp)]
lemma localHomologyMap_comp_localHomologyRestriction {S : Set M} {T T' : Set N} (hT : T ⊆ T')
    (h : j ⁻¹' T' ⊆ S) (k : ℕ) :
    localHomologyMap R j h k ≫ localHomologyRestriction R hT k =
      localHomologyMap R j ((preimage_mono hT).trans h) k := by
  rw [localHomologyRestriction_def, localHomologyMap, localHomologyMap,
    ← TopPair.singularHomologyMap_comp]
  exact congrArg (TopPair.singularHomologyMap · R k)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _))

/-- Restricting the map of local homology `Hₖ(M, M ∖ S) ⟶ Hₖ(N, N ∖ T)` to a point `y ∈ T` outside
the range of `j` gives zero: no point of `M` lies over `y`, so the composite factors through
`Hₖ(M, M) = 0`. -/
theorem localHomologyMap_comp_localHomologyRestriction_eq_zero_of_notMem_range {S : Set M}
    {T : Set N} (h : j ⁻¹' T ⊆ S) {y : N} (hy : y ∈ T) (hyj : y ∉ range j) (k : ℕ) :
    localHomologyMap R j h k ≫ localHomologyRestriction R (singleton_subset_iff.2 hy) k = 0 := by
  have h' : j ⁻¹' {y} ⊆ ∅ := fun z hz ↦ hyj ⟨z, hz⟩
  rw [localHomologyMap_comp_localHomologyRestriction,
    ← localHomologyRestriction_comp_localHomologyMap R j (empty_subset S) h',
    (isZero_localHomology_empty R k).eq_zero_of_tgt (localHomologyRestriction R _ k), zero_comp]

/-- **Homotopy invariance of the maps of local homology.** Maps `j₀, j₁ : M → N` joined by a
homotopy that never sends a point outside `S` into `T` induce the same map
`Hₖ(M, M ∖ S) ⟶ Hₖ(N, N ∖ T)`. -/
theorem localHomologyMap_eq_of_homotopy {j₀ j₁ : C(M, N)} (F : j₀.Homotopy j₁) {S : Set M}
    {T : Set N} (hF : ∀ (τ : unitInterval) (y : M), y ∉ S → F (τ, y) ∉ T)
    (h₀ : j₀ ⁻¹' T ⊆ S) (h₁ : j₁ ⁻¹' T ⊆ S) (k : ℕ) :
    localHomologyMap R j₀ h₀ k = localHomologyMap R j₁ h₁ k :=
  (TopPair.ofSubsetHomotopy (g₀ := TopCat.ofHom j₀) (g₁ := TopCat.ofHom j₁)
    (B := (Sᶜ : Set (TopCat.of M))) (B' := (Tᶜ : Set (TopCat.of N))) F
    fun τ y hy ↦ hF τ y hy).congr_singularHomologyMap R k

/-- **Naturality of the passage to relative homology.** For `j : M → N` with `j ⁻¹' T ⊆ S`,
mapping `Hₖ(M) ⟶ Hₖ(N)` by `j` and then passing to `Hₖ(N, N ∖ T)` is passing to
`Hₖ(M, M ∖ S)` followed by the map of local homology induced by `j`. -/
@[reassoc]
theorem homologyMap_comp_singularHomologyπ_ofSubset {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S)
    (k : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom j)) R k ≫
        (TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularHomologyπ R k =
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ R k ≫
        localHomologyMap R j h k := by
  have h' := TopPair.singularHomologyπ_naturality
    (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N) (B := Sᶜ) (B' := Tᶜ)
      (TopCat.ofHom j) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) R k
  simp only [TopPair.ofSubsetMap_fst] at h'
  rw [localHomologyMap_def]
  exact h'

end Map

section SingularHomologyMap

variable {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] {Λ : Type*} [Ring Λ]
  (L : ModuleCat.{w} Λ)

/-- The image of `j_* μ ∈ Hₖ(N; L)` in `Hₖ(N, N ∖ N; L)` is the image of `μ` in `Hₖ(M, M ∖ M; L)`
under the map of local homology induced by `j`, the map of pairs `j : (M, M ∖ M) → (N, N ∖ N)`. -/
theorem singularHomologyπ_univ_singularHomologyMap (j : C(M, N)) {k : ℕ}
    (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology L k : ModuleCat.{w} Λ)) :
    ((TopPair.ofSubset ((univ : Set (TopCat.of N))ᶜ)).singularHomologyπ
        (C := ModuleCat.{w} Λ) L k).hom
        ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom j)) L k).hom μ) =
      localHomologyMap L j (subset_univ _) k
        (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
          (C := ModuleCat.{w} Λ) L k).hom μ) :=
  congrArg (fun φ ↦ φ.hom μ)
    (homologyMap_comp_singularHomologyπ_ofSubset L j (T := univ) (subset_univ _) k)

/-- **Naturality of the passage to local homology.** If `x` is the only preimage of `j x` under
`j : M → N`, the image in the local homology at `j x` of `j_* μ ∈ Hₖ(N; L)` is the image of the
local class of `μ` at `x` under the map of local homology `Hₖ(M, M ∖ {x}) ⟶ Hₖ(N, N ∖ {j x})`
induced by `j`. -/
theorem singularHomologyToLocalHomology_singularHomologyMap (j : C(M, N)) {x : M}
    (hx : j ⁻¹' {j x} ⊆ {x}) {k : ℕ}
    (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology L k : ModuleCat.{w} Λ)) :
    singularHomologyToLocalHomology L (j x) k
        ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom j)) L k).hom μ) =
      localHomologyMap L j hx k (singularHomologyToLocalHomology L x k μ) := by
  -- On local homology, `j` followed by restriction to `{j x}` is restriction to `{x}` followed by
  -- `j`: both are the map of pairs `(M, ∅) ⟶ (N, N ∖ {j x})`.
  have key : localHomologyMap L j (S := univ) (T := univ) (subset_univ _) k ≫
      localHomologyRestriction L (subset_univ {j x}) k =
        localHomologyRestriction L (subset_univ {x}) k ≫ localHomologyMap L j hx k := by
    rw [localHomologyMap_comp_localHomologyRestriction,
      localHomologyRestriction_comp_localHomologyMap]
  have h' := congrArg (fun φ ↦ φ.hom
    (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
      (C := ModuleCat.{w} Λ) L k).hom μ)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h'
  rw [singularHomologyToLocalHomology_apply, singularHomologyToLocalHomology_apply,
    singularHomologyπ_univ_singularHomologyMap]
  exact h'

end SingularHomologyMap

section ChartIso

variable {M : Type w} [TopologicalSpace M] [T1Space M] {E : Type w} [TopologicalSpace E]
  [T1Space E] (φ : OpenPartialHomeomorph M E)

/-- **The chart isomorphism through the source.** For `T₁` spaces `M` and `E`, the local homology
isomorphism of a chart `φ` at `a` (`TauCeti.singularHomologyComplSingletonIsoOfChart`) is the
inverse of the excision isomorphism of the source of `φ`, followed by the map induced by its
canonical source restriction `φ.sourceRestrict`. -/
theorem localHomologyMap_subtypeVal_comp_singularHomologyComplSingletonIsoOfChart_hom
    {a : M} (ha : a ∈ φ.source)
    (h : φ.sourceRestrict ⁻¹' {φ a} ⊆ ContinuousMap.subtypeVal φ.source ⁻¹' {a}) (k : ℕ) :
    localHomologyMap R (ContinuousMap.subtypeVal φ.source)
        (S := ContinuousMap.subtypeVal φ.source ⁻¹' {a}) (T := {a}) subset_rfl k ≫
          (singularHomologyComplSingletonIsoOfChart R φ ha k).hom =
      localHomologyMap R φ.sourceRestrict h k := by
  have h₁ : localHomologyMap R (ContinuousMap.subtypeVal φ.source)
      (S := ContinuousMap.subtypeVal φ.source ⁻¹' {a}) (T := {a}) subset_rfl k =
        TopPair.singularHomologyMap
        (TopPair.excisionMap (X := TopCat.of M) φ.source {a}ᶜ) R k := by
    -- The pairs agree only after unfolding the preimages of complements.
    erw [localHomologyMap_def]
    congr 1
    apply TopPair.hom_ext_of_fst
    ext z
    erw [TopPair.excisionMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
    rfl
  have h₂ : localHomologyMap R φ.sourceRestrict h k =
      TopPair.singularHomologyMap ((TopPair.ofSubsetIso (X := TopCat.of φ.source)
          (Y := TopCat.of φ.target) φ.toHomeomorphSourceTarget
          (B := Subtype.val ⁻¹' {a}ᶜ) (B' := Subtype.val ⁻¹' {φ a}ᶜ)
          fun z ↦ (φ.injOn.eq_iff z.property ha).not.symm).hom ≫
        TopPair.excisionMap (X := TopCat.of E) φ.target {φ a}ᶜ) R k := by
    -- The pairs agree only after unfolding the preimages of complements.
    erw [localHomologyMap_def]
    congr 1
    apply TopPair.hom_ext_of_fst
    ext z
    rw [TopPair.Hom.fst_comp]
    erw [ConcreteCategory.comp_apply, TopPair.excisionMap_fst_apply, TopPair.ofSubsetIso_hom,
      TopPair.ofSubsetMap_fst_apply,
      TopPair.ofSubsetMap_fst_apply]
    exact φ.sourceRestrict_apply z
  rw [h₁, h₂, TopPair.singularHomologyMap_comp]
  exact singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom R φ ha k

end ChartIso

section Chart

variable {M : Type w} [TopologicalSpace M] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Local homology is constant along a compact star-convex set in a chart.** Let `M` be a
Hausdorff space. If
`x ∈ φ.source` and `K ⊆ φ.target` is compact and star-convex about `φ x ∈ K`, then the restriction
`Hₖ(M, M ∖ φ.symm '' K) ⟶ Hₖ(M, M ∖ {x})` is an isomorphism. -/
theorem isIso_localHomologyRestriction_symm_image [T2Space M] (φ : OpenPartialHomeomorph M E)
    {K : Set E} {x : M} (hK : StarConvex ℝ (φ x) K) (hKc : IsCompact K) (hKφ : K ⊆ φ.target)
    (hx : x ∈ φ.source) (hxK : φ x ∈ K) (k : ℕ) :
    IsIso (localHomologyRestriction R
      (singleton_subset_iff.2 ⟨φ x, hxK, φ.left_inv hx⟩ : {x} ⊆ φ.symm '' K) k) :=
  isIso_singularHomologyMap_compl_of_chart R φ hx hK hxK hKc.isBounded
    hKc.isClosed (φ.isClosed_image_symm_of_isCompact hKc hKφ) hKφ k

/-- **Inside a chart, every neighbourhood of a point contains a compact neighbourhood along which
local homology is constant.** Let `M` be a Hausdorff space, `φ` a partial homeomorphism from `M` to
a finite-dimensional real normed space with `x ∈ φ.source`, and `U` a neighbourhood of `x`. There is
a compact neighbourhood `B ⊆ U` of `x`, the image under `φ.symm` of a closed ball, such that the
restriction `Hₖ(M, M ∖ B) ⟶ Hₖ(M, M ∖ {y})` is an isomorphism for every `y ∈ B`. -/
theorem exists_isCompact_subset_mem_nhds_isIso_localHomologyRestriction_of_mem_source [T2Space M]
    [FiniteDimensional ℝ E] (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source)
    {U : Set M} (hU : U ∈ 𝓝 x) (k : ℕ) :
    ∃ B ∈ 𝓝 x, IsCompact B ∧ B ⊆ U ∧
      ∀ y (hy : y ∈ B), IsIso (localHomologyRestriction R (singleton_subset_iff.2 hy) k) := by
  -- A closed ball about `φ x` inside the target whose image under `φ.symm` lies in `U`.
  obtain ⟨ε, -, hKφ, hKU, hKn⟩ := φ.exists_symm_image_closedBall_subset hx hU
  have hKc : IsCompact (closedBall (φ x) ε) := isCompact_closedBall _ _
  refine ⟨φ.symm '' closedBall (φ x) ε, hKn,
    hKc.image_of_continuousOn (φ.continuousOn_symm.mono hKφ), hKU, ?_⟩
  rintro y ⟨w, hw, rfl⟩
  have hw' : w ∈ φ.target := hKφ hw
  have hw'' : φ (φ.symm w) ∈ closedBall (φ x) ε := by rwa [φ.right_inv hw']
  exact isIso_localHomologyRestriction_symm_image R φ ((convex_closedBall _ _).starConvex hw'')
    hKc hKφ (φ.map_target hw') hw'' k

/-- **Every neighbourhood of a point of a manifold contains a compact neighbourhood along which
local homology is constant.** If `M` is a Hausdorff space modelled on a finite-dimensional real
normed space and `U` is a neighbourhood of `x ∈ M`, there is a compact neighbourhood `B ⊆ U` of
`x`, the image under a chart of a closed ball, such that the restriction
`Hₖ(M, M ∖ B) ⟶ Hₖ(M, M ∖ {y})` is an isomorphism for every `y ∈ B`. -/
theorem exists_isCompact_subset_mem_nhds_isIso_localHomologyRestriction [T2Space M]
    [ChartedSpace E M] [FiniteDimensional ℝ E] {x : M} {U : Set M} (hU : U ∈ 𝓝 x) (k : ℕ) :
    ∃ B ∈ 𝓝 x, IsCompact B ∧ B ⊆ U ∧
      ∀ y (hy : y ∈ B), IsIso (localHomologyRestriction R (singleton_subset_iff.2 hy) k) :=
  exists_isCompact_subset_mem_nhds_isIso_localHomologyRestriction_of_mem_source R (chartAt E x)
    (mem_chart_source E x) hU k

/-- **Every point of a manifold has a compact neighbourhood along which local homology is
constant.** If `M` is a Hausdorff space modelled on a finite-dimensional real normed space, every
`x ∈ M` has a compact neighbourhood `B`, the image under a chart of a closed ball, such that the
restriction `Hₖ(M, M ∖ B) ⟶ Hₖ(M, M ∖ {y})` is an isomorphism for every `y ∈ B`. -/
theorem exists_isCompact_mem_nhds_isIso_localHomologyRestriction [T2Space M] [ChartedSpace E M]
    [FiniteDimensional ℝ E] (x : M) (k : ℕ) :
    ∃ B ∈ 𝓝 x, IsCompact B ∧
      ∀ y (hy : y ∈ B), IsIso (localHomologyRestriction R (singleton_subset_iff.2 hy) k) := by
  obtain ⟨B, hB, hBc, -, hiso⟩ :=
    exists_isCompact_subset_mem_nhds_isIso_localHomologyRestriction (E := E) R
      (Filter.univ_mem : univ ∈ 𝓝 x) k
  exact ⟨B, hB, hBc, hiso⟩

/-- **Local homology of a Hausdorff space is constant along compact convex sets of charts**, in the
sense of
`TauCeti.IsChartConstant`. -/
theorem isChartConstant_localHomologyFunctor [T2Space M] (k : ℕ) :
    IsChartConstant E (localHomologyFunctor R M k) :=
  fun φ _ hK hKc hKφ _ hx hxK ↦
    isIso_localHomologyRestriction_symm_image R φ (hK.starConvex hxK) hKc hKφ hx hxK k

variable [FiniteDimensional ℝ E]

variable (M E) [T2Space M] [ChartedSpace E M]

/-- The transport `Hₖ(M, M ∖ {x}) ⟶ Hₖ(M, M ∖ {y})` of local homology along a path class from
`x` to `y`, for a Hausdorff space `M` modelled on a finite-dimensional real normed space `E`: the
transport `TauCeti.chartTransportMap` of the presheaf `TauCeti.localHomologyFunctor`. Along a path
inside a compact convex set of a chart it is described by
`TauCeti.localHomologyRestriction_comp_localHomologyTransport`. -/
def localHomologyTransport (k : ℕ) {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    localHomology R {x.as} k ⟶ localHomology R {y.as} k :=
  chartTransportMap E (localHomologyFunctor R M k) (isChartConstant_localHomologyFunctor R k) f

@[simp]
theorem localHomologyTransport_id (k : ℕ) (x : FundamentalGroupoid M) :
    localHomologyTransport R M E k (𝟙 x) = 𝟙 _ :=
  chartTransportMap_id (isChartConstant_localHomologyFunctor R k) x

@[simp]
theorem localHomologyTransport_comp (k : ℕ) {x y z : FundamentalGroupoid M} (f : x ⟶ y)
    (g : y ⟶ z) :
    localHomologyTransport R M E k (f ≫ g) =
      localHomologyTransport R M E k f ≫ localHomologyTransport R M E k g :=
  chartTransportMap_comp (isChartConstant_localHomologyFunctor R k) f g

/-- **The local homology system.** For a Hausdorff space `M` modelled on a finite-dimensional
real normed space `E`, the local homology groups `Hₖ(M, M ∖ {x})` form a functor out of the
fundamental groupoid of `M`, with the transport maps `TauCeti.localHomologyTransport`. For
`k = dim E` and integer coefficients it is the orientation local system of `M`. -/
@[expose, simps]
def localHomologySystem (k : ℕ) : FundamentalGroupoid M ⥤ A where
  obj x := localHomology R {x.as} k
  map f := localHomologyTransport R M E k f
  map_id := localHomologyTransport_id R M E k
  map_comp := localHomologyTransport_comp R M E k

variable {M E}

/-- **Transport of local homology along a path in a chart.** Let `K ⊆ φ.target` be compact and
convex, and let `γ` be a path from `x` to `y` inside `φ.symm '' K`. Then the transport along `γ`
is compatible with the restrictions `Hₖ(M, M ∖ φ.symm '' K) ⟶ Hₖ(M, M ∖ {x})` and
`Hₖ(M, M ∖ φ.symm '' K) ⟶ Hₖ(M, M ∖ {y})`. Since the first of these is an isomorphism
(`TauCeti.isIso_localHomologyRestriction_symm_image`), this determines the transport. -/
theorem localHomologyRestriction_comp_localHomologyTransport (φ : OpenPartialHomeomorph M E)
    {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) (hKφ : K ⊆ φ.target) {x y : M}
    (γ : Path x y) (hγ : ∀ t, γ t ∈ φ.symm '' K) (k : ℕ) :
    localHomologyRestriction R (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
        localHomologyTransport R M E k
          (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) =
      localHomologyRestriction R (singleton_subset_iff.2 (γ.target ▸ hγ 1)) k :=
  map_comp_chartTransportMap (isChartConstant_localHomologyFunctor R k) φ hK hKc hKφ γ hγ

/-- **Uniqueness of the transport.** A family of maps `Hₖ(M, M ∖ {x}) ⟶ Hₖ(M, M ∖ {y})` indexed by
path classes from `x` to `y`, compatible with composition and satisfying the conclusion of
`TauCeti.localHomologyRestriction_comp_localHomologyTransport` along paths inside compact convex
sets of charts, is the transport `TauCeti.localHomologyTransport`. -/
theorem eq_localHomologyTransport (k : ℕ)
    (t : ∀ {x y : FundamentalGroupoid M}, (x ⟶ y) →
      (localHomology R {x.as} k ⟶ localHomology R {y.as} k))
    (ht : ∀ {x y z : FundamentalGroupoid M} (f : x ⟶ y) (g : y ⟶ z), t (f ≫ g) = t f ≫ t g)
    (hchart : ∀ (φ : OpenPartialHomeomorph M E) {K : Set E}, Convex ℝ K → IsCompact K →
      K ⊆ φ.target → ∀ {x y : M} (γ : Path x y) (hγ : ∀ s, γ s ∈ φ.symm '' K),
        localHomologyRestriction R (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
            t (Path.Homotopic.Quotient.mk γ :
              FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) =
          localHomologyRestriction R (singleton_subset_iff.2 (γ.target ▸ hγ 1)) k)
    {x y : FundamentalGroupoid M} (f : x ⟶ y) : t f = localHomologyTransport R M E k f :=
  eq_chartTransportMap (isChartConstant_localHomologyFunctor R k) t ht hchart f

/-- **Restrictions of a global class are parallel.** The restrictions
`Hₖ(M, M ∖ M) ⟶ Hₖ(M, M ∖ {x})` to the points of `M` are compatible with the transport of local
homology along every path class, in every degree. -/
@[reassoc (attr := simp)]
theorem localHomologyRestriction_univ_comp_localHomologyTransport (k : ℕ)
    {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    localHomologyRestriction R (subset_univ {x.as}) k ≫ localHomologyTransport R M E k f =
      localHomologyRestriction R (subset_univ {y.as}) k :=
  map_univ_comp_chartTransportMap (isChartConstant_localHomologyFunctor R k) f

end Chart

section SingularHomologyTransport

variable {M : Type w} [TopologicalSpace M] [T2Space M] {Λ : Type*} [Ring Λ] (N : ModuleCat.{w} Λ)

private theorem singularHomologyToLocalHomology_eq_zero_of_joined_aux (E : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {x y : M} (hxy : Joined x y) {k : ℕ}
    {α : ((TopCat.toSSet.obj (TopCat.of M)).homology N k : ModuleCat.{w} Λ)}
    (hα : singularHomologyToLocalHomology N x k α = 0) :
    singularHomologyToLocalHomology N y k α = 0 := by
  let f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
    Path.Homotopic.Quotient.mk hxy.somePath
  let β₀ := ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
    (C := ModuleCat.{w} Λ) N k).hom α
  have hx₀ : localHomologyRestriction N (subset_univ {x}) k β₀ = 0 :=
    (singularHomologyToLocalHomology_apply N x α).symm.trans hα
  have hw := ConcreteCategory.congr_hom
    (localHomologyRestriction_univ_comp_localHomologyTransport N (E := E) k f) β₀
  exact (singularHomologyToLocalHomology_apply N y α).trans
    (hw.symm.trans ((ConcreteCategory.comp_apply _ _ _).trans
      ((congrArg (localHomologyTransport N M E k f) hx₀).trans (map_zero _))))

/-- **Vanishing in local homology transports along paths.** On a Hausdorff boundaryless manifold,
if `α ∈ Hₖ(M; N)` vanishes in the local homology `Hₖ(M, M ∖ {x}; N)`, then it vanishes in
`Hₖ(M, M ∖ {y}; N)` for every point `y` in the path component of `x`. -/
theorem singularHomologyToLocalHomology_eq_zero_of_joined (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {x y : M} (hxy : Joined x y) {k : ℕ}
    {α : ((TopCat.toSSet.obj (TopCat.of M)).homology N k : ModuleCat.{w} Λ)}
    (hα : singularHomologyToLocalHomology N x k α = 0) :
    singularHomologyToLocalHomology N y k α = 0 := by
  let _ : ChartedSpace (ULift.{w} (Fin (Module.finrank ℝ E)) → ℝ) M :=
    ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := E) M (by simp)
  exact singularHomologyToLocalHomology_eq_zero_of_joined_aux N
    (ULift.{w} (Fin (Module.finrank ℝ E)) → ℝ) hxy hα

/-- **Transport of a loop-invariant local class does not depend on the path.** If a local class
`z` at `x` is fixed by the transport along every loop at `x`, then for paths `p : x ⟶ y` and
`p' : x ⟶ y'` and `f : y ⟶ y'`, transporting `z` along `p` and then `f` is transporting it along
`p'`. -/
theorem localHomologyTransport_localHomologyTransport_of_forall_loop {E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
    {x y y' : FundamentalGroupoid M} {z : (localHomology N {x.as} n : ModuleCat.{w} Λ)}
    (hz : ∀ g : x ⟶ x, localHomologyTransport N M E n g z = z) (p : x ⟶ y) (p' : x ⟶ y')
    (f : y ⟶ y') :
    localHomologyTransport N M E n f (localHomologyTransport N M E n p z) =
      localHomologyTransport N M E n p' z := by
  -- `p ≫ f` is the loop `p ≫ f ≫ inv p'` at `x`, followed by `p'`.
  have hf : p ≫ f = (p ≫ f ≫ inv p') ≫ p' := by simp
  rw [← ConcreteCategory.comp_apply, ← localHomologyTransport_comp, hf,
    localHomologyTransport_comp, ConcreteCategory.comp_apply, hz]

end SingularHomologyTransport

end TauCeti
