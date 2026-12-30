/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.Geometry.Manifold.Boundary.Collar.Deformation
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Dense
import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Triple

/-!
# The fundamental class of a compact manifold relative to its collared boundary

Let `X` be a compact Hausdorff space, and let `ι : M → X` be an open embedding of a Hausdorff
space `M` modelled on a real normed space `E` of finite dimension `n`, a topological `n`-manifold
without boundary. Suppose that the complement of `ι(M)` is the image of a collared map
`f : N → X` (`TauCeti.IsCollared`): there is an open embedding `c : N × [0, 1) → X` with
`c (y, 0) = f y`. This is the situation of a compact topological manifold `X` with boundary
`∂X = f(N)` and interior `M`. For a compact manifold with boundary the half-space charts collar the
boundary locally (`TauCeti.isLocallyCollared_subtypeVal_boundary`,
`TauCeti.isCollared_subtypeVal_boundary`), and for a compact manifold with corners the quadrant
charts do
(`TauCeti.isLocallyCollared_subtypeVal_boundary_modelWithCornersEuclideanQuadrant`,
`TauCeti.isCollared_subtypeVal_boundary_modelWithCornersEuclideanQuadrant`). In both cases Brown's
collaring theorem (`TauCeti.IsLocallyCollared.isCollared`) assembles local collars of a compact
boundary into a global one, and the interior is a manifold without boundary
(`ModelWithCorners.instChartedSpaceInterior`, `ModelWithCorners.range_subtypeVal_interior`).

Let `R` be a module over a ring `Λ`. A family of local classes `α x ∈ Hₙ(M, M ∖ {x}; R)` invariant
under transport along paths is the family of interior local images of exactly one class of
`Hₙ(X, ∂X; R)` (`TauCeti.existsUnique_localHomologyRestriction_range_eq_of_invariant`): its image in
`Hₙ(X, X ∖ {ι x}; R) ≅ Hₙ(M, M ∖ {x}; R)` is `α x` at every point `x` of the interior. The class
is written in the local homology `Hₙ(X, X ∖ ι(M); R)` of `X` along `ι(M)`, since `X ∖ ι(M) = ∂X`.
Two families give the *fundamental class of `X` relative to its boundary*:

* with integral coefficients, the local orientations `o x` of an orientation `o` of `M` give the
  class `o.fundamentalClassRel hn hι hιf hf` of `Hₙ(X, ∂X; ℤ)`. Its image in
  `Hₙ(X, X ∖ ι(K); ℤ) ≅ Hₙ(M, M ∖ K; ℤ)` is the fundamental class of `M` along `K` for every
  compact `K ⊆ M`, and reversing the orientation negates it;
* with coefficients in a Dedekind-finite ring `K` whose only unit is `1`, such as `ZMod 2`, the
  local homology `Hₙ(M, M ∖ {x}; K) ≅ K` has a single generator, and transport preserves it. So
  `Hₙ(X, ∂X; K)` has exactly one class generating the local homology at every interior point
  (`TauCeti.existsUnique_span_localHomologyRestriction_range_eq_top`), with no orientation of `M`:
  the mod `2` fundamental class relative to the boundary.

The proof follows Hatcher. For `0 < t`, let `Cₜ = c(N × [0, t))` be the collar of depth less than
`t` and `Kₜ = X ∖ Cₜ`. Then `Kₜ` is a compact subset of `ι(M)`, and the restriction
`Hₙ(X, ∂X) ⟶ Hₙ(X, X ∖ Kₜ) = Hₙ(X, Cₜ)` is an isomorphism, by the long exact sequence of the
triple `(X, Cₜ, ∂X)`: the collar coordinates deform `Cₜ` onto `∂X` relative to `∂X`
(`TauCeti.IsCollar.collarDeformation`), so `H_*(Cₜ, ∂X)` vanishes. This comparison holds for
coefficients in any abelian category
(`TauCeti.IsCollar.isIso_localHomologyRestriction_compl_collarPart`). By excision,
`Hₙ(X, X ∖ Kₜ) ≅ Hₙ(M, M ∖ ι⁻¹(Kₜ))`, in which the family `α` glues to a single class over the
compact set `ι⁻¹(Kₜ)` (`TauCeti.existsUnique_localHomologyRestriction_eq_of_invariant`), and a
class there is determined by its local images (`TauCeti.localHomology_ext_of_isCompact`). Every
interior point lies in `Kₜ` for `t` small enough, and these classes are compatible as `t`
decreases.

The relative cycles representing these classes are the fundamental chains of `X` relative to its
boundary. Through the cubical–singular comparison,
`TopPair.exists_boundary_eq_of_singularHomologyδ_eq` lifts a relative class to a normalized
cubical chain of `X` whose boundary is any prescribed cycle of `∂X` representing its image under
the connecting morphism.

## Main definitions

* `TauCeti.HomologicalOrientation.fundamentalClassRel`: the fundamental class
  `[X, ∂X] ∈ Hₙ(X, ∂X; ℤ)` of a compact manifold `X` relative to its collared boundary.

## Main results

* `TauCeti.IsCollar.isIso_localHomologyRestriction_compl_collarPart`: for `0 < t`, the restriction
  `Hₖ(X, ∂X) ⟶ Hₖ(X, Cₜ)` is an isomorphism, for coefficients in any abelian category.
* `TauCeti.HomologicalOrientation.fundamentalClassRel_injective`: the relative fundamental class
  determines the orientation.
* `TauCeti.existsUnique_localHomologyRestriction_range_eq_of_invariant`: a transport-invariant
  family of local classes of the interior, with coefficients in any module, is the family of
  interior local images of exactly one class of `Hₙ(X, ∂X)`.
* `TauCeti.localHomology_range_ext_of_isCollared`: a class of `Hₙ(X, ∂X)`, with coefficients in any
  module, is determined by its interior local images.
* `TauCeti.exists_units_smul_eq_of_forall_span_eq_top`: with coefficients in a Dedekind-finite ring
  `K`, such as a commutative ring, two classes of `Hₙ(X, ∂X; K)` generating the local homology at
  every interior point differ by a unit of `K` when the interior is connected.
* `TauCeti.existsUnique_span_localHomologyRestriction_range_eq_top`: when the coefficients form a
  Dedekind-finite ring whose only unit is `1`, exactly one class of `Hₙ(X, ∂X)` generates the
  local homology at every interior point.
* `TauCeti.HomologicalOrientation.localHomologyRestriction_fundamentalClassRel`: the image of the
  integral relative fundamental class in the local homology at every interior point is the local
  orientation there.
* `TauCeti.HomologicalOrientation.isLocalOrientation_localHomologyRestriction_fundamentalClassRel`:
  so it restricts to a local orientation at every interior point.
* `TauCeti.HomologicalOrientation.eq_fundamentalClassRel`: it is the only class with this
  property.
* `TauCeti.HomologicalOrientation.localHomologyRestriction_fundamentalClassRel_image`: its image
  along `ι(K)`, for compact `K ⊆ M`, is the fundamental class of `M` along `K`.
* `TauCeti.HomologicalOrientation.fundamentalClassRel_ne_zero`: it is nonzero when `M` is
  nonempty.
* `TauCeti.HomologicalOrientation.fundamentalClassRel_neg`: reversing the orientation negates it.
* `TauCeti.HomologicalOrientation.fundamentalClassRel_congr`: it does not depend on the collared map
  presenting the boundary.
* `TauCeti.HomologicalOrientation.localHomologyRestriction_uliftInt_fundamentalClassRel`: read with
  coefficients `ℤ`, it restricts at an interior point `ι x` to the image under `ι` of the local
  orientation at `x`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, the fundamental
  class of a compact manifold with boundary through a collar (Lefschetz duality, Theorem 3.43), and
  the `R`-orientations and mod `2` fundamental classes (Theorem 3.26).
* M. Brown, *Locally flat imbeddings of topological manifolds*, Annals of Mathematics 75 (1962),
  331–341.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Annals of
  Mathematics 166 (2007), Lemma 2.2 and Appendix A, where fundamental chains relative to the
  boundary of the compactified trajectory spaces, with coefficients in `ℤ/2`, form the representing
  chain systems.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Module

universe w v u

namespace TauCeti

/-! ### The collar comparison -/

section Collar

variable {X : Type w} {M N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {c : N × Ico (0 : ℝ) 1 → X} (hc : IsCollar f c) (hιf : range ι = (range f)ᶜ)
include hc hιf

omit hιf in
/-- The relative homology of a pair `(T, S)` with `S = ∂X = f(N)` and `T` the collar `Cₜ` of
positive depth vanishes: the collar coordinates deform `Cₜ` onto `∂X` relative to `∂X`. -/
private lemma isZero_singularHomology_of_eq_collarPart {S T : Set X} (hST : S ⊆ T)
    (hS : S = range f) {t : ℝ} (ht : 0 < t) (hT : T = collarPart c t) (k : ℕ) :
    IsZero ((TopPair.ofInclusion (X := TopCat.of X) hST).singularHomology R k) := by
  subst hS hT
  exact TopPair.isZero_singularHomology_ofInclusion_of_homotopyRel _ _
    (hc.collarDeformation ht) _ k

/-- **Restriction to the complement of a collar is an isomorphism.** For `0 < t`, the restriction
`Hₖ(X, ∂X) ⟶ Hₖ(X, Cₜ)` from the local homology along `ι(M)` to the local homology along
`Kₜ = X ∖ Cₜ` is an isomorphism, by the long exact sequence of the triple `(X, Cₜ, ∂X)`. -/
theorem IsCollar.isIso_localHomologyRestriction_compl_collarPart {t : ℝ} (ht : 0 < t) (k : ℕ) :
    IsIso (localHomologyRestriction R (hc.compl_collarPart_subset_range hιf ht) k) := by
  have hsub : (range ι)ᶜ ⊆ (collarPart c t)ᶜᶜ := by
    rw [compl_compl, hιf, compl_compl]
    exact hc.range_subset_collarPart ht
  have hz (m : ℕ) := isZero_singularHomology_of_eq_collarPart R hc hsub
    (by rw [hιf, compl_compl]) ht (compl_compl _) m
  have := TopTriple.isIso_singularHomologyMap_totalToOuter_of_isZero
    (TopTriple.ofSubset (X := TopCat.of X) hsub) R k (hz k) fun m _ ↦ hz m
  rw [TopTriple.totalToOuter_app_ofSubset] at this
  rw [localHomologyRestriction_def]
  exact this

end Collar

section Coefficients

variable {X M : Type w} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} {Λ : Type w} [Ring Λ] (R : ModuleCat.{w} Λ)

variable [TopologicalSpace M]

variable [T1Space X] [CompactSpace X] [T2Space M] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n)
  (hι : IsOpenEmbedding ι) (hιf : range ι = (range f)ᶜ)

include hn hι hιf in
/-- For `0 < t`, a transport-invariant family `α` of local classes glues over the compact set
`ι⁻¹(Kₜ)`, `Kₜ = X ∖ Cₜ`, to a class of `Hₙ(M, M ∖ ι⁻¹(Kₜ))`, which excision carries to a class of
`Hₙ(X, X ∖ Kₜ)` with local image the image of `α x` at every point `ι x` of `Kₜ`. -/
private lemma exists_localHomologyRestriction_compl_collarPart_eq {c : N × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar f c) (α : ∀ x : M, (localHomology R {x} n : ModuleCat.{w} Λ))
    (hα : ∀ {x y : FundamentalGroupoid M} (g : x ⟶ y),
      localHomologyTransport R M E n g (α x.as) = α y.as) {t : ℝ} (ht : 0 < t) :
    ∃ β : (localHomology R (collarPart c t)ᶜ n : ModuleCat.{w} Λ),
      ∀ x (hx : ι x ∈ (collarPart c t)ᶜ), localHomologyRestriction R (singleton_subset_iff.2 hx) n
        β = (localHomologyIsoOfIsOpenEmbedding R hι x n).hom (α x) := by
  obtain ⟨δ, hδ, -⟩ := existsUnique_localHomologyRestriction_eq_of_invariant R hn
    (hc.isCompact_preimage_compl_collarPart hι.isInducing hιf ht) α hα
  refine ⟨localHomologyMap R ⟨ι, hι.continuous⟩ (subset_refl _) n δ, fun x hx ↦ ?_⟩
  rw [localHomologyMap_comp_localHomologyRestriction_singleton_apply _ hι _ hx, hδ x hx]

include hn hιf in
/-- **Relative classes with prescribed interior local classes.** Let `ι : M → X` be an open
embedding of an `n`-manifold `M` into a compact `T₁` space `X`, such as a compact Hausdorff space,
whose complement
`∂X = X ∖ ι(M)` is the image of a collared map `f : N → X`, and let `R` be a module over a ring
`Λ`. A family `α` of local classes `α x ∈ Hₙ(M, M ∖ {x}; R)` invariant under transport along paths
is the family of interior local images of exactly one class of `Hₙ(X, ∂X; R)`, written as the
local homology `Hₙ(X, X ∖ ι(M); R)` along `ι(M)`.

For integral coefficients and the local orientations of an orientation this is the fundamental
class relative to the boundary, `TauCeti.HomologicalOrientation.fundamentalClassRel`; with
coefficients in a Dedekind-finite ring whose only unit is `1` the generators of the local homology
form such a family without any orientation
(`TauCeti.existsUnique_span_localHomologyRestriction_range_eq_top`). -/
theorem existsUnique_localHomologyRestriction_range_eq_of_invariant (hf : IsCollared f)
    (α : ∀ x : M, (localHomology R {x} n : ModuleCat.{w} Λ))
    (hα : ∀ {x y : FundamentalGroupoid M} (g : x ⟶ y),
      localHomologyTransport R M E n g (α x.as) = α y.as) :
    ∃! γ : (localHomology R (range ι) n : ModuleCat.{w} Λ), ∀ x : M,
      localHomologyRestriction R (singleton_subset_iff.2 (mem_range_self x)) n γ =
        (localHomologyIsoOfIsOpenEmbedding R hι x n).hom (α x) := by
  obtain ⟨c, hc⟩ := isCollared_iff.1 hf
  -- Glue along the complements `Kₜ` of the collars, where `Hₙ(X, ∂X) ⟶ Hₙ(X, X ∖ Kₜ)` is an
  -- isomorphism and classes are determined by their local images.
  exact hc.existsUnique_forall_eq_of_compl_collarPart hιf
    (fun x ↦ localHomologyRestriction R (singleton_subset_iff.2 (mem_range_self x)) n)
    (fun t ht ↦ localHomologyRestriction R (hc.compl_collarPart_subset_range hιf ht) n)
    (fun t x hx ↦ localHomologyRestriction R (singleton_subset_iff.2 hx) n)
    (fun t ht x hx γ ↦ localHomologyRestriction_comp_apply ..)
    (fun t ht ↦ by
      have := hc.isIso_localHomologyRestriction_compl_collarPart R hιf ht n
      exact ConcreteCategory.bijective_of_isIso _)
    (fun t ht _ _ h ↦ localHomology_ext_of_isOpenEmbedding R hn hι
      (hc.isOpen_collarPart t).isClosed_compl (hc.compl_collarPart_subset_range hιf ht)
      (hc.isCompact_preimage_compl_collarPart hι.isInducing hιf ht) h)
    _ fun t ht ↦ exists_localHomologyRestriction_compl_collarPart_eq R hn hι hιf hc α hα ht

include hn hι hιf in
/-- **Relative classes are determined by their interior local classes.** Let `ι : M → X` be an open
embedding of an `n`-manifold `M` into a compact `T₁` space `X` whose complement is collared. Two
classes of `Hₙ(X, ∂X; R)` with the same image in the local homology `Hₙ(X, X ∖ {ι x}; R)` at every
interior point `ι x` are equal. -/
theorem localHomology_range_ext_of_isCollared (hf : IsCollared f)
    {γ γ' : (localHomology R (range ι) n : ModuleCat.{w} Λ)}
    (h : ∀ x : M, localHomologyRestriction R (singleton_subset_iff.2 (mem_range_self x)) n γ =
      localHomologyRestriction R (singleton_subset_iff.2 (mem_range_self x)) n γ') :
    γ = γ' := by
  -- The difference and `0` both have the local classes `0`, a transport-invariant family.
  refine sub_eq_zero.1 ((existsUnique_localHomologyRestriction_range_eq_of_invariant R hn hι hιf hf
    (fun _ ↦ 0) fun _ ↦ map_zero _).unique (fun x ↦ ?_) fun x ↦ ?_)
  · rw [map_sub, h x, sub_self, map_zero]
  · rw [map_zero, map_zero]

section DedekindFinite

variable (K : Type w) [Ring K] [IsDedekindFiniteMonoid K]

include hn hι hιf in
/-- **Relative fundamental classes over a connected interior differ by a unit.** Let `ι : M → X` be
an open embedding of a connected `n`-manifold `M` into a compact Hausdorff space `X` whose
complement `∂X = X ∖ ι(M)` is collared. With coefficients in a ring `K` in which one-sided inverses
are inverses, such as a commutative ring, any two classes of `Hₙ(X, ∂X; K)` that generate the local
homology `Hₙ(X, X ∖ {ι x}; K) ≅ K` at every interior point are unit multiples of one another. For
`K = ℤ` they agree up to sign: these are the fundamental classes of the two orientations. -/
theorem exists_units_smul_eq_of_forall_span_eq_top [T2Space X] [PreconnectedSpace M]
    (hf : IsCollared f) {γ γ' : (localHomology (ModuleCat.of K K) (range ι) n : ModuleCat.{w} K)}
    (hγ : ∀ x : M, Submodule.span K
      {localHomologyRestriction (ModuleCat.of K K) (singleton_subset_iff.2 (mem_range_self x)) n
        γ} = ⊤)
    (hγ' : ∀ x : M, Submodule.span K
      {localHomologyRestriction (ModuleCat.of K K) (singleton_subset_iff.2 (mem_range_self x)) n
        γ'} = ⊤) :
    ∃ u : Kˣ, γ' = (u : K) • γ := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, localHomology_range_ext_of_isCollared _ hn hι hιf hf fun x ↦ hM.elim x⟩
  -- In the local homology at `ι x₀`, a copy of `K`, both classes are generators.
  let e := (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of K K) hι x₀ n).symm.toLinearEquiv.trans
    (localHomologySingletonLinearEquiv (ModuleCat.of K K) hn (LinearEquiv.refl K K) x₀)
  obtain ⟨u, hu⟩ := e.exists_units_smul_eq_of_span_singleton_eq_top (hγ x₀) (hγ' x₀)
  refine ⟨u, localHomology_range_ext_of_isCollared _ hn hι hιf hf fun x ↦ ?_⟩
  -- The local class of `γ' - u • γ` vanishes at `ι x₀`, so it vanishes everywhere.
  rw [← sub_eq_zero, ← map_sub]
  refine localHomologyRestriction_eq_zero_of_isOpenEmbedding (E := E) _ hι mem_range_self
    isPreconnected_univ (mem_univ x₀) (mem_univ x) ?_
  rw [map_sub, map_smul, sub_eq_zero]
  exact hu.symm

end DedekindFinite

section SubsingletonUnits

variable (K : Type w) [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]

include hn hι hιf in
/-- **The fundamental class relative to the boundary when `1` is the only unit of the
coefficients.** Let `ι : M → X` be an open embedding of an `n`-manifold `M` into a compact `T₁`
space `X`, such as a compact Hausdorff space, whose complement `∂X = X ∖ ι(M)` is collared, as for
a compact topological manifold with boundary or with corners. With coefficients in a ring `K`
whose only unit is `1`, such as `ZMod 2`, and in which one-sided inverses are inverses, exactly one
class of `Hₙ(X, ∂X; K)` generates the local homology `Hₙ(X, X ∖ {ι x}; K) ≅ K` at every interior
point. No orientation of `M` is needed: the local homology of `M` at each point has a single
generator, and these generators form a family invariant under transport. For `K = ZMod 2` this is
the mod `2` fundamental class of `X` relative to its boundary (Hatcher, Section 3.3). -/
theorem existsUnique_span_localHomologyRestriction_range_eq_top (hf : IsCollared f) :
    ∃! γ : (localHomology (ModuleCat.of K K) (range ι) n : ModuleCat.{w} K), ∀ x : M,
      Submodule.span K
        {localHomologyRestriction (ModuleCat.of K K) (singleton_subset_iff.2 (mem_range_self x)) n
          γ} = ⊤ := by
  -- The generator of the local homology of `M` at `x`, the class corresponding to `1`.
  let g (x : M) := (localHomologySingletonLinearEquiv (ModuleCat.of K K) hn
    (LinearEquiv.refl K K) x).symm 1
  have hg (x : M) : Submodule.span K {g x} = ⊤ :=
    LinearEquiv.span_singleton_apply_eq_top_iff _ |>.2 Ideal.span_singleton_one
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_localHomologyRestriction_range_eq_of_invariant
    (ModuleCat.of K K) hn hι hιf hf g fun h ↦ localHomologyTransport_eq_of_span_eq_top K hn h
      (hg _) (hg _)
  refine ⟨γ, fun x ↦ ?_, fun γ' hγ' ↦ huniq γ' fun x ↦ ?_⟩
  · rw [hγ x, ModuleCat.span_singleton_apply_eq_top_iff]
    exact hg x
  · -- The preimage of the local image of `γ'` in the local homology of `M` is a generator.
    set e := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of K K) hι x n
    have := eq_of_span_localHomology_eq_top K hn (x := x)
      ((ModuleCat.span_singleton_apply_eq_top_iff e.inv).2 (hγ' x)) (hg x)
    rw [← this, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

end SubsingletonUnits

end Coefficients

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
  (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ)

include hn hι hιf in
private theorem existsUnique_fundamentalClassRel (hf : IsCollared f) :
    ∃! γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (range ι) n,
      ∀ x : M, localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (mem_range_self x)) n γ =
          (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x n).hom
            (o x).val :=
  existsUnique_localHomologyRestriction_range_eq_of_invariant _ hn hι hιf hf (fun x ↦ (o x).val)
    fun g ↦ by rw [← coe_localOrientationTransport, localOrientationTransport_apply]

variable (hf : IsCollared f)

/-- **The fundamental class of a compact manifold relative to its collared boundary.** Let
`ι : M → X` be an open embedding of an oriented `n`-manifold `M` into a compact Hausdorff space
`X` whose complement `∂X = X ∖ ι(M)` is the image of a collared map `f : N → X`. This is the unique
class of `Hₙ(X, ∂X; ℤ)`, written as the local homology `Hₙ(X, X ∖ ι(M); ℤ)` along `ι(M)`, whose
image in the local homology `Hₙ(X, X ∖ {ι x}; ℤ) ≅ Hₙ(M, M ∖ {x}; ℤ)` is the local orientation
`o x` at every `x : M`. -/
def fundamentalClassRel :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (range ι) n :=
  (o.existsUnique_fundamentalClassRel hn hι hιf hf).exists.choose

/-- The relative fundamental class restricts to the local orientation at every interior point. -/
@[simp]
theorem localHomologyRestriction_fundamentalClassRel (x : M) :
    localHomologyRestriction (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (mem_range_self x)) n (o.fundamentalClassRel hn hι hιf hf) =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x n).hom (o x).val :=
  (o.existsUnique_fundamentalClassRel hn hι hιf hf).exists.choose_spec x

/-- The relative fundamental class restricts to a local orientation at every interior point. -/
theorem isLocalOrientation_localHomologyRestriction_fundamentalClassRel {p : X}
    (hp : p ∈ range ι) :
    IsLocalOrientation p n (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (singleton_subset_iff.2 hp) n (o.fundamentalClassRel hn hι hιf hf)) := by
  obtain ⟨x, rfl⟩ := hp
  rw [o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x]
  exact (o x).property.map _

/-- **Uniqueness of the relative fundamental class**: a class of `Hₙ(X, ∂X; ℤ)` restricting to the
local orientation at every interior point is the relative fundamental class. -/
theorem eq_fundamentalClassRel
    {γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (range ι) n}
    (hγ : ∀ x : M, localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (singleton_subset_iff.2 (mem_range_self x)) n γ =
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x n).hom (o x).val) :
    γ = o.fundamentalClassRel hn hι hιf hf :=
  (o.existsUnique_fundamentalClassRel hn hι hιf hf).unique hγ
    (o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf)

/-- The relative fundamental class does not depend on the collared map `f` presenting the boundary
`∂X = X ∖ ι(M)`, only on the boundary itself. -/
theorem fundamentalClassRel_congr {N' : Type*} [TopologicalSpace N'] {f' : N' → X}
    (hιf' : range ι = (range f')ᶜ) (hf' : IsCollared f') :
    o.fundamentalClassRel hn hι hιf' hf' = o.fundamentalClassRel hn hι hιf hf :=
  o.eq_fundamentalClassRel hn hι hιf hf
    (o.localHomologyRestriction_fundamentalClassRel hn hι hιf' hf')

/-- The fundamental class relative to the boundary determines the interior orientation. -/
theorem fundamentalClassRel_injective :
    Function.Injective (fun o : HomologicalOrientation M E n =>
      o.fundamentalClassRel hn hι hιf hf) := by
  intro o₁ o₂ h
  apply HomologicalOrientation.ext
  intro x
  apply Subtype.ext
  let e := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x n
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  rw [← o₁.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x,
    ← o₂.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x]
  exact congrArg _ h

/-- **The relative fundamental class along a compact set.** For compact `K ⊆ M`, the image of the
relative fundamental class in `Hₙ(X, X ∖ ι(K); ℤ)` is the image under `ι` of the fundamental class
of `M` along `K`. -/
@[simp]
theorem localHomologyRestriction_fundamentalClassRel_image {K : Set M} (hK : IsCompact K) :
    localHomologyRestriction (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (image_subset_range ι K) n (o.fundamentalClassRel hn hι hιf hf) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩
        (hι.injective.preimage_image K).subset n (o.fundamentalClassOn hn hK) := by
  refine o.eq_localHomologyMap_fundamentalClassOn hn hι hK (hι.injective.preimage_image K)
    (hK.image hι.continuous).isClosed (image_subset_range ι K) fun x hx ↦ ?_
  rw [← ConcreteCategory.comp_apply, localHomologyRestriction_comp]
  exact o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x

/-- **The relative fundamental class is nonzero** when the interior `M` is nonempty: it restricts
to a local orientation, a generator of the infinite cyclic local homology, at every interior
point. -/
theorem fundamentalClassRel_ne_zero [Nonempty M] : o.fundamentalClassRel hn hι hιf hf ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  intro h₀
  have h := o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x
  rw [h₀, map_zero] at h
  have hz : (o x).val = 0 :=
    ConcreteCategory.injective_of_mono_of_preservesPullback
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x n).hom
      (h.symm.trans (map_zero _).symm)
  have h₁ := o.localOrientationEquiv_symm_apply_self hn x
  rw [hz, map_zero] at h₁
  exact zero_ne_one h₁

/-- The restriction of `d • [X, ∂X]` to an interior point `ι x` is nonzero exactly when `d ≠ 0`:
it is `d` times the image of the local orientation at `x`, which has infinite order. -/
theorem localHomologyRestriction_zsmul_fundamentalClassRel_eq_zero_iff (d : ℤ) (x : M) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (mem_range_self x)) n
        (d • o.fundamentalClassRel hn hι hιf hf) = 0 ↔ d = 0 := by
  rw [map_zsmul, o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x, ← map_zsmul,
    map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x n).hom).1]
  exact ⟨fun h ↦ o.zsmul_left_injective hn x (h.trans (zero_smul ℤ _).symm),
    fun h ↦ h ▸ zero_smul ℤ _⟩

/-- Reversing the orientation negates the relative fundamental class. -/
@[simp]
theorem fundamentalClassRel_neg :
    (-o).fundamentalClassRel hn hι hιf hf = -o.fundamentalClassRel hn hι hιf hf := by
  refine ((-o).eq_fundamentalClassRel hn hι hιf hf fun x ↦ ?_).symm
  rw [map_neg, o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x, neg_apply,
    LocalOrientation.coe_neg, map_neg]

/-- **The relative fundamental class at an interior point, with coefficients `ℤ`.** Read with
coefficients `ℤ`, the relative fundamental class `[X, ∂X]` restricts in the local homology at an
interior point `ι x` to the image under `ι` of the local orientation of `o` at `x`. -/
theorem localHomologyRestriction_uliftInt_fundamentalClassRel (x : M) :
    localHomologyRestriction (ModuleCat.of ℤ ℤ) (singleton_subset_iff.2 (mem_range_self x)) n
        ((TopPair.uliftIntSingularHomologyIso _ n).hom (o.fundamentalClassRel hn hι hιf hf)) =
      localHomologyMap (ModuleCat.of ℤ ℤ) ⟨ι, hι.continuous⟩
        (by rw [ContinuousMap.coe_mk, ← image_singleton, hι.injective.preimage_image]) n
        ((TopPair.uliftIntSingularHomologyIso _ n).hom (o x).val) := by
  have h : (⟨ι, hι.continuous⟩ : C(M, X)) ⁻¹' {ι x} ⊆ {x} := by
    rw [ContinuousMap.coe_mk, ← image_singleton, hι.injective.preimage_image]
  -- Change coefficients on both sides, and compare the classes with coefficients `ULift ℤ`.
  have e := congr(($(TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom
    (TopPair.ofSubsetMap (𝟙 (TopCat.of X))
      (compl_subset_compl.2 (singleton_subset_iff.2 (mem_range_self x)))) n)).hom
    (o.fundamentalClassRel hn hι hιf hf))
  have e' := congr(($(TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom
    (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of X) (B := ({x} : Set M)ᶜ)
      (B' := ({ι x} : Set X)ᶜ) (TopCat.ofHom ⟨ι, hι.continuous⟩)
      ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) n)).hom (o x).val)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e e'
  rw [localHomologyRestriction_def, localHomologyMap_def]
  refine e.symm.trans (Eq.trans (congrArg _ ?_) e')
  have := o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x
  rw [localHomologyRestriction_def, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyMap_def] at this
  exact this

end HomologicalOrientation

end TauCeti
