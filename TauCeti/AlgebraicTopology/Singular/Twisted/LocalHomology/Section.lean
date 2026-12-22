/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Detection
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.System
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall

/-!
# Sections of the local homology system with local coefficients

Let `M` be a Hausdorff space modelled on a finite-dimensional real normed space `E`, that is, a
topological manifold without boundary, let `L` be a local coefficient system of modules on `M`,
which need not be constant, and let `V ⊆ M`. A family of local classes
`s x ∈ Hₖ(M, M ∖ {x}; L)`, `x ∈ V`, is a *locally represented section* over `V`
(`TauCeti.LocalCoefficientSystem.IsLocallyRepresentedSection`) if every point of `V` has a
neighbourhood `B ⊆ V` and a class of `Hₖ(M, M ∖ B; L)` whose restriction to every point `y ∈ B`
is `s y`. In the top degree these are the local data of fundamental classes with coefficients in
`L`.

For open `V` this file proves that the locally represented sections are exactly the sections of
the local homology system `T_L` (`TauCeti.LocalCoefficientSystem.twistedLocalHomologySystem`)
restricted to `V`:

* a locally represented section is represented on a closed ball of the chart at each point of
  `V`
  (`IsLocallyRepresentedSection.exists_twistedHomologyComplRestriction_eq_closedBall`, for any
  `V`), and it is compatible with the transport of local homology along every path class in `V`
  (`TauCeti.LocalCoefficientSystem.IsLocallyRepresentedSection.twistedLocalHomologyTransport_eq`);
* conversely, a transport-compatible section is represented on a closed ball of the chart at each
  point of `V`, so on a coordinate ball inside `V`
  (`TauCeti.LocalCoefficientSystem.exists_twistedHomologyComplRestriction_eq_of_transport`);
* together, `TauCeti.LocalCoefficientSystem.isLocallyRepresentedSection_iff`, and the
  locally represented sections over `V` correspond to the natural transformations from the
  constant functor on the rank-one module `R` to the restriction of `T_L` to the fundamental
  groupoid of `V`
  (`TauCeti.LocalCoefficientSystem.locallyRepresentedSectionEquivHom`).

In the top degree `n = dim E`, a locally represented section over a neighbourhood of a compact
set `A` comes from exactly one class of `Hₙ(M, M ∖ A; L)`
(`IsLocallyRepresentedSection.existsUnique_twistedHomologyComplRestriction_eq`),
by Hatcher's Lemma 3.27(a) with local coefficients
(`TauCeti.LocalCoefficientSystem.existsUnique_twistedHomologyComplRestriction_eq_of_isCompact`).

For constant module coefficients the transport-compatible sections are glued by
`TauCeti.existsUnique_localHomologyRestriction_eq_of_invariant`.

## The proofs

The restriction of a class along a compact convex set `K` of a chart to its points is compatible
with the transport along paths inside `K`
(`twistedHomologyComplRestriction_comp_twistedLocalHomologyTransport`).
For a locally represented section, closed chart balls inside the representing neighbourhoods
cover `V`, and the path classes inside the members of such a cover generate the fundamental
groupoid of `V` (`TauCeti.FundamentalGroupoid.hom_induction`). Conversely, on a closed chart ball
`K ⊆ V` about `x` the restriction to `x` is an isomorphism
(`TauCeti.LocalCoefficientSystem.isIso_twistedHomologyComplRestriction_symm_image`), and the
preimage of `s x` restricts to `s y` at every `y ∈ K` by transport along a path in `K`; this
argument is `TauCeti.exists_map_eq_of_transport`, for any presheaf constant along chart sets.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, Lemma 3.27 and the sections of the covering
  space `M_R`, and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology

universe u' u

namespace TauCeti.LocalCoefficientSystem

variable {M : Type u} [TopologicalSpace M]

section General

variable {R : Type u'} [Ring R] (L : LocalCoefficientSystem.{u', u, u} R (TopCat.of M))

/-- A family of local classes `s x ∈ Hₖ(M, M ∖ {x}; L)` indexed by the points of `V ⊆ M` is a
*locally represented section* over `V` if every point of `V` has a neighbourhood `B ⊆ V` with a
class of `Hₖ(M, M ∖ B; L)` whose restriction to every point `y ∈ B` is `s y`. On a manifold
the neighbourhood may be taken to be a closed ball of a chart
(`IsLocallyRepresentedSection.exists_twistedHomologyComplRestriction_eq_closedBall`), and
for open `V` these are the transport-compatible sections
(`TauCeti.LocalCoefficientSystem.isLocallyRepresentedSection_iff`). -/
def IsLocallyRepresentedSection (k : ℕ) (V : Set M)
    (s : ∀ x : V, L.twistedLocalHomology {x.val} k) : Prop :=
  ∀ x : V, ∃ B ∈ 𝓝 (x : M), ∃ hBV : B ⊆ V, ∃ β : L.twistedLocalHomology B k,
    ∀ y (hy : y ∈ B),
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) k β = s ⟨y, hBV hy⟩

/-- Unfolding `TauCeti.LocalCoefficientSystem.IsLocallyRepresentedSection`. -/
theorem isLocallyRepresentedSection_def {k : ℕ} {V : Set M}
    {s : ∀ x : V, L.twistedLocalHomology {x.val} k} :
    L.IsLocallyRepresentedSection k V s ↔
      ∀ x : V, ∃ B ∈ 𝓝 (x : M), ∃ hBV : B ⊆ V, ∃ β : L.twistedLocalHomology B k,
        ∀ y (hy : y ∈ B),
          L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) k β = s ⟨y, hBV hy⟩ :=
  Iff.rfl

variable [T2Space M] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M]

variable (E) in
omit [T2Space M] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Locally represented sections are represented on coordinate balls.** If `s` is a locally
represented section over `V`, then every `x ∈ V` is the centre of a closed ball `K` of its chart,
with `K` in the target of the chart and its image a neighbourhood of `x` inside `V`, such that
some class of `Hₖ(M, M ∖ K; L)` restricts to `s y` at every point `y` of the image. -/
theorem IsLocallyRepresentedSection.exists_twistedHomologyComplRestriction_eq_closedBall {k : ℕ}
    {V : Set M} {s : ∀ x : V, L.twistedLocalHomology {x.val} k}
    (hs : L.IsLocallyRepresentedSection k V s) (x : V) :
    ∃ r > 0, closedBall (chartAt E (x : M) x) r ⊆ (chartAt E (x : M)).target ∧
      ∃ hKV : (chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r ⊆ V,
      (chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r ∈ 𝓝 (x : M) ∧
      ∃ β : L.twistedLocalHomology
        ((chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r) k,
        ∀ y (hy : y ∈ (chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r),
          L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) k β = s ⟨y, hKV hy⟩ := by
  obtain ⟨B, hB, hBV, β, hβ⟩ := hs x
  obtain ⟨r, hr, hrt, hrB, hrn⟩ :=
    (chartAt E (x : M)).exists_symm_image_closedBall_subset (mem_chart_source E (x : M)) hB
  refine ⟨r, hr, hrt, hrB.trans hBV, hrn, L.twistedHomologyComplRestriction hrB k β,
    fun y hy ↦ ?_⟩
  rw [twistedHomologyComplRestriction_comp_apply]
  exact hβ y (hrB hy)

/-- **Locally represented sections are parallel.** A locally represented section of twisted
local homology over `V` is compatible with the transport of local homology along every path class
in `V`. -/
theorem IsLocallyRepresentedSection.twistedLocalHomologyTransport_eq {k : ℕ} {V : Set M}
    {s : ∀ x : V, L.twistedLocalHomology {x.val} k} (hs : L.IsLocallyRepresentedSection k V s)
    {x y : FundamentalGroupoid V} (f : x ⟶ y) :
    L.twistedLocalHomologyTransport E k
        ((FundamentalGroupoid.map (ContinuousMap.subtypeVal V)).map f) (s x.as) = s y.as := by
  -- Around each point of `V`, a closed chart ball on which `s` is represented.
  choose r _hr hrt hSV hSn β hβ using hs.exists_twistedHomologyComplRestriction_eq_closedBall L E
  let S (z : V) : Set M := (chartAt E (z : M)).symm '' closedBall (chartAt E (z : M) z) (r z)
  -- The transport along path classes of `V` is the functor `G`, and `s` is a family `σ` of its
  -- values.
  let G := FundamentalGroupoid.map (ContinuousMap.subtypeVal V) ⋙ L.twistedLocalHomologySystem E k
  let σ (c : FundamentalGroupoid V) : G.obj c := s c.as
  -- Compatibility is preserved by inverses and composites, and holds along paths in the balls.
  refine FundamentalGroupoid.hom_induction (U := fun z : V ↦ Subtype.val ⁻¹' S z)
    (fun z ↦ ⟨z, continuous_subtypeVal.continuousAt.preimage_mem_nhds (hSn z)⟩)
    (motive := fun c d f ↦ G.map f (σ c) = σ d) ?_ ?_ ?_ f
  · intro c d f hf
    rw [← hf, ← ConcreteCategory.comp_apply, ← G.map_comp, Groupoid.comp_inv, G.map_id,
      ConcreteCategory.id_apply]
  · intro c d e f g hf hg
    rw [G.map_comp, ConcreteCategory.comp_apply, hf, hg]
  · intro z a b γ hγ
    let γ' : Path (a : M) b := γ.map continuous_subtypeVal
    have h := twistedHomologyComplRestriction_comp_twistedLocalHomologyTransport_apply L _
      (convex_closedBall _ _) (isCompact_closedBall _ _) (hrt z) γ' hγ k (β z)
    rw [hβ z a (γ.source ▸ hγ 0), hβ z b (γ.target ▸ hγ 1)] at h
    -- The image of the class of `γ` in `M` is the class of `γ'`; then `h` is the goal, with
    -- `σ` unfolded (a local definition) and the points of `V` written as subtype pairs.
    rwa [Functor.comp_map, FundamentalGroupoid.map_map, ← Path.Homotopic.Quotient.mk_map]

/-- **Transport-compatible sections are represented on coordinate balls.** Let `V` be open and
let `s` be a family of local classes `s x ∈ Hₖ(M, M ∖ {x}; L)`, `x ∈ V`, compatible with the
transport of twisted local homology along path classes in `V`. Then every `x ∈ V` is the centre
of a closed ball `K` of its chart, with `K` in the target of the chart and its image a
neighbourhood of `x` inside `V`, such that some class of `Hₖ(M, M ∖ K; L)` restricts to `s y` at
every point `y` of the image. This is `TauCeti.exists_map_eq_of_transport` for twisted local
homology. -/
theorem exists_twistedHomologyComplRestriction_eq_of_transport {k : ℕ} {V : Set M}
    (hV : IsOpen V) {s : ∀ x : V, L.twistedLocalHomology {x.val} k}
    (hs : ∀ {x y : FundamentalGroupoid V} (f : x ⟶ y),
      L.twistedLocalHomologyTransport E k
          ((FundamentalGroupoid.map (ContinuousMap.subtypeVal V)).map f) (s x.as) = s y.as)
    (x : V) :
    ∃ r > 0, closedBall (chartAt E (x : M) x) r ⊆ (chartAt E (x : M)).target ∧
      ∃ hKV : (chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r ⊆ V,
      (chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r ∈ 𝓝 (x : M) ∧
      ∃ β : L.twistedLocalHomology
        ((chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r) k,
        ∀ y (hy : y ∈ (chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r),
          L.twistedHomologyComplRestriction (singleton_subset_iff.2 hy) k β = s ⟨y, hKV hy⟩ := by
  refine exists_map_eq_of_transport (M := TopCat.of M)
    (L.isChartConstant_twistedLocalHomologyFunctor k) (L.twistedLocalHomologyTransport E k)
    (fun φ _ hK hKc hKφ _ _ γ hγ ↦
      twistedHomologyComplRestriction_comp_twistedLocalHomologyTransport L φ hK hKc hKφ γ hγ k)
    hV (fun {a b} γ hγ ↦ ?_) x
  -- A path in `V` is the image of its corestriction to `V`.
  let γV : Path (⟨a, γ.source ▸ hγ 0⟩ : V) ⟨b, γ.target ▸ hγ 1⟩ := γ.codRestrict hγ
  have hmap : (FundamentalGroupoid.map (ContinuousMap.subtypeVal V)).map
      (Path.Homotopic.Quotient.mk γV :
        FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk _) =
      Path.Homotopic.Quotient.mk γ := by
    rw [FundamentalGroupoid.map_map, ← Path.Homotopic.Quotient.mk_map]
    exact congrArg _ (Path.map_codRestrict (x := ⟨a, γ.source ▸ hγ 0⟩) (y := ⟨b, γ.target ▸ hγ 1⟩)
      γ hγ)
  have hst := hs (Path.Homotopic.Quotient.mk γV :
    FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk _)
  rwa [hmap] at hst

/-- **Locally represented sections are the transport-compatible ones.** Over an open set `V`, a
family of local classes `s x ∈ Hₖ(M, M ∖ {x}; L)` is a locally represented section if and only if
it is compatible with the transport of twisted local homology along every path class in `V`. -/
theorem isLocallyRepresentedSection_iff {k : ℕ} {V : Set M} (hV : IsOpen V)
    {s : ∀ x : V, L.twistedLocalHomology {x.val} k} :
    L.IsLocallyRepresentedSection k V s ↔
      ∀ {x y : FundamentalGroupoid V} (f : x ⟶ y),
        L.twistedLocalHomologyTransport E k
          ((FundamentalGroupoid.map (ContinuousMap.subtypeVal V)).map f) (s x.as) = s y.as := by
  refine ⟨fun hs _ _ f ↦ hs.twistedLocalHomologyTransport_eq L f, fun hs x ↦ ?_⟩
  obtain ⟨r, -, -, hKV, hKn, β, hβ⟩ :=
    exists_twistedHomologyComplRestriction_eq_of_transport L hV hs x
  exact ⟨_, hKn, hKV, β, hβ⟩

end General

section RankOne

variable [T2Space M] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {R : Type u} [Ring R]
  (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of M))

variable (E) in
/-- **Locally represented sections are natural transformations.** Over an open set `V`, the
locally represented sections of twisted local homology in degree `k` correspond to the natural
transformations from the constant functor on the rank-one module `R` to the local homology system
`TauCeti.LocalCoefficientSystem.twistedLocalHomologySystem` restricted to the fundamental groupoid
of `V`. A section `s` gives the transformation sending `r` to `r • s x` at `x`, and a
transformation gives the section of its values at `1`. -/
def locallyRepresentedSectionEquivHom (k : ℕ) {V : Set M} (hV : IsOpen V) :
    {s : ∀ x : V, L.twistedLocalHomology {x.val} k // L.IsLocallyRepresentedSection k V s} ≃
      ((Functor.const (FundamentalGroupoid V)).obj (ModuleCat.of R R) ⟶
        FundamentalGroupoid.map (ContinuousMap.subtypeVal V) ⋙
          L.twistedLocalHomologySystem E k) where
  toFun s :=
    { app x := ModuleCat.ofHom
        (LinearMap.toSpanSingleton R (L.twistedLocalHomology {x.as.val} k) (s.val x.as))
      -- The components are typed into `L.twistedLocalHomology {x.as.val} k`, which is the object
      -- `(FundamentalGroupoid.map _ ⋙ L.twistedLocalHomologySystem E k).obj x` only after
      -- unfolding that functor, so rewriting the composites with `Category.id_comp` or
      -- `ModuleCat.hom_comp` fails to unify. We compare them pointwise instead: applied to `r`,
      -- the left side is by definition `r • s y` (the constant functor maps `f` to `𝟙`), and
      -- the right side is the transport along `f` of `r • s x`.
      naturality x y f := ModuleCat.hom_ext <| LinearMap.ext fun (r : R) ↦
        ((map_smul (L.twistedLocalHomologyTransport E k
          ((FundamentalGroupoid.map (ContinuousMap.subtypeVal V)).map f)).hom r (s.val x.as)).trans
          (congrArg (r • ·) (s.property.twistedLocalHomologyTransport_eq L f))).symm }
  invFun η := ⟨fun x ↦ η.app (FundamentalGroupoid.mk x) (1 : R), by
    refine (isLocallyRepresentedSection_iff (E := E) L hV).2 fun {x y} f ↦ ?_
    have h := ConcreteCategory.congr_hom (η.naturality f) (1 : R)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      Functor.comp_map, twistedLocalHomologySystem_map] at h
    exact h.symm⟩
  -- For the same reason as in `naturality`, `ModuleCat.hom_ofHom` does not rewrite the
  -- components here; applied to `r`, the component of `s` is by definition
  -- `LinearMap.toSpanSingleton _ _ (s x) r = r • s x`.
  left_inv s := Subtype.ext <| funext fun x ↦ LinearMap.toSpanSingleton_apply_one R _ (s.val x)
  right_inv η := NatTrans.ext <| funext fun x ↦ ModuleCat.hom_ext <| LinearMap.ext fun (r : R) ↦
    (map_smul (η.app x).hom r (1 : R)).symm.trans (congrArg (η.app x).hom (mul_one r))

@[simp]
theorem locallyRepresentedSectionEquivHom_apply_app (k : ℕ) {V : Set M} (hV : IsOpen V)
    (s : {s : ∀ x : V, L.twistedLocalHomology {x.val} k // L.IsLocallyRepresentedSection k V s})
    (x : FundamentalGroupoid V) :
    (L.locallyRepresentedSectionEquivHom E k hV s).app x =
      ModuleCat.ofHom
        (LinearMap.toSpanSingleton R (L.twistedLocalHomology {x.as.val} k) (s.val x.as)) :=
  (rfl)

@[simp]
theorem locallyRepresentedSectionEquivHom_symm_apply (k : ℕ) {V : Set M} (hV : IsOpen V)
    (η : (Functor.const (FundamentalGroupoid V)).obj (ModuleCat.of R R) ⟶
      FundamentalGroupoid.map (ContinuousMap.subtypeVal V) ⋙ L.twistedLocalHomologySystem E k)
    (x : V) :
    ((L.locallyRepresentedSectionEquivHom E k hV).symm η).val x =
      η.app (FundamentalGroupoid.mk x) (1 : R) :=
  (rfl)

end RankOne

section Compact

variable [T2Space M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] {R : Type u} [Ring R] (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of M))

/-- **Gluing a locally represented section over a compact set.** On a manifold of dimension `n`,
a locally represented section of twisted local homology in degree `n` over a set `V` containing a
compact set `A` comes from exactly one class of `Hₙ(M, M ∖ A; L)`: the class whose restriction to
every point `x ∈ A` is the value of the section at `x`. This is Hatcher's Lemma 3.27(a) with
local coefficients
(`TauCeti.LocalCoefficientSystem.existsUnique_twistedHomologyComplRestriction_eq_of_isCompact`). -/
theorem IsLocallyRepresentedSection.existsUnique_twistedHomologyComplRestriction_eq {n : ℕ}
    (hn : Module.finrank ℝ E = n) {V : Set M} {s : ∀ x : V, L.twistedLocalHomology {x.val} n}
    (hs : L.IsLocallyRepresentedSection n V s) {A : Set M} (hA : IsCompact A) (hAV : A ⊆ V) :
    ∃! γ : L.twistedLocalHomology A n, ∀ x (hx : x ∈ A),
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n γ = s ⟨x, hAV hx⟩ := by
  classical
  -- Extend the section by zero off `V`.
  let α (x : M) : L.twistedLocalHomology {x} n := if hx : x ∈ V then s ⟨x, hx⟩ else 0
  have hα (x : M) (hx : x ∈ V) : α x = s ⟨x, hx⟩ := by simp only [α, hx, ↓reduceDIte]
  obtain ⟨γ, hγ, huniq⟩ := L.existsUnique_twistedHomologyComplRestriction_eq_of_isCompact hn hA α
    fun x hx ↦ by
      obtain ⟨B, hB, hBV, β, hβ⟩ := hs ⟨x, hAV hx⟩
      exact ⟨B, mem_nhdsWithin_of_mem_nhds hB, β, fun y hy _ ↦ (hβ y hy).trans (hα y _).symm⟩
  exact ⟨γ, fun x hx ↦ (hγ x hx).trans (hα x _), fun δ hδ ↦
    huniq δ fun x hx ↦ (hδ x hx).trans (hα x _).symm⟩

end Compact

end TauCeti.LocalCoefficientSystem
