/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.GraphSpace
public import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
public import TauCeti.RepresentationTheory.Continuous.KernelCokernel
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
public import TauCeti.RepresentationTheory.Continuous.WithLpProd
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining

/-!
# The graph space of an equivariant closed operator

Let a monoid `G` act on normed spaces `E` and `F` by continuous representations `π` and `ρ`, and
let `f : E →ₗ.[𝕜] F` be an unbounded operator commuting with the actions
(`LinearPMap.IsEquivariant`): every `π g × ρ g` maps the graph of `f` into itself, that is, `π g`
preserves the domain of `f` and `f (π g x) = ρ g (f x)`. The graph space of `f`
(`LinearPMap.graphSpace`), the domain of `f` with the graph norm, then carries the representation
`π g × ρ g` (`LinearPMap.graphSpaceRepresentation`), which acts on the domain of `f` as `π` does.
For unitary representations on Hilbert spaces it is unitary for the graph inner product
`⟪x, y⟫ + ⟪f x, f y⟫` (`LinearPMap.isUnitary_graphSpaceRepresentation`), and it is strongly
continuous when `π` and `ρ` are (`LinearPMap.continuous_graphSpaceRepresentation_apply`). The
operator `f`, as the bounded map `f.graphSnd` on its graph space, becomes an intertwining map into
`ρ`
(`LinearPMap.graphSndIntertwiningMap`), whose kernel representation is the restriction of `π` to
the kernel of `f` (`LinearPMap.kerRepresentationGraphSndEquiv`).

The closure of an equivariant operator is equivariant (`LinearPMap.IsEquivariant.closure`), since
each `π g × ρ g` is continuous. So an operator is equivariant as soon as its restriction to a core
is (`LinearPMap.IsEquivariant.of_hasCore`): for an elliptic operator between bundles, it is
enough to check equivariance on smooth sections.

This turns an equivariant closed operator, such as an invariant elliptic operator between
`L²`-sections with its Sobolev domain, into an intertwining map between strongly continuous unitary
representations on fixed Hilbert spaces; when `f` is closed and `E`, `F` are Hilbert spaces, the
graph space is a Hilbert space (`LinearPMap.IsClosed.completeSpace_graphSpace`). When this
intertwining map is Fredholm, its equivariant index `ContIntertwiningMap.equivariantIndex` is
defined. The same representations serve every bounded equivariant operator on the graph space,
such as an equivariant approximation of `f` in the norm of bounded operators from the graph space
to `F`.

For a Banach space `D` and an injective `ι : D →L E`, closed equivariant operators `ι x ↦ A x` and
`ι x ↦ A' x` with the same domain `range ι` have equivalent graph space representations, through
`(ι x, A x) ↦ (ι x, A' x)` (`ContinuousLinearMap.domainOperatorGraphSpaceRepresentationEquiv`).
Read through it, the second operator on the graph space of the first is `A'` composed with a fixed
isomorphism onto `D`. So the graph space of one realization of an elliptic operator serves all
operators with the same Sobolev domain. Conversely, an operator `ι x ↦ A' x` which, read on the
graph space of `ι x ↦ A x`, intertwines the representations, is equivariant
(`ContinuousLinearMap.isEquivariant_domainOperator_of_toContinuousLinearMap_eq`).

An operator `A` on `E` is equivariant for `π` exactly when every `π g` intertwines `A` with itself
(`LinearPMap.Intertwines`), and then, at every resolvent point `z`, the resolvent `(z - A)⁻¹`
commutes with every `π g`; conversely, commuting with the resolvent at a single resolvent point
already makes `A` equivariant. The eigenspaces of an equivariant operator are invariant.

The representation of `G` on the `L²` product `WithLp 2 (E × F)` used here is the direct sum
`ContRepresentation.withLpProd`.

## Main declarations

* `LinearPMap.IsEquivariant`: the operator `f` commutes with `π` and `ρ`.
* `LinearPMap.IsEquivariant.closure`, `LinearPMap.IsEquivariant.of_hasCore`: closures of
  equivariant operators, and operators with an equivariant core, are equivariant.
* `LinearPMap.isEquivariant_iff_forall_intertwines`,
  `LinearPMap.isEquivariant_iff_forall_commute_resolvent`: an operator on `E` is equivariant for
  `π` exactly when every `π g` intertwines it with itself, or equivalently commutes with its
  resolvent at one resolvent point.
* `LinearPMap.graphSpaceRepresentation`: the representation on the graph space of an equivariant
  operator.
* `LinearPMap.graphFstIntertwiningMap`, `LinearPMap.graphSndIntertwiningMap`: the inclusion into
  `E` and the operator `f`, as intertwining maps into `π` and `ρ`.
* `LinearPMap.IsEquivariant.kerRepresentation`: the restriction of `π` to the kernel of `f`.
* `LinearPMap.kerRepresentationGraphSndEquiv`: the kernel representation of
  `LinearPMap.graphSndIntertwiningMap` is the restriction of `π` to the kernel of `f`.
* `LinearPMap.graphSpaceRepresentationEquiv`: an injective intertwining map `B` onto the domain of
  a closed `f` gives an equivalence `x ↦ (B x, f (B x))` onto the graph space representation.
* `LinearPMap.kerRepresentationEquivOfComp`, `LinearPMap.cokerRepresentationEquivOfRange`: for such
  a `B`, the kernel and the cokernel of `f ∘ B` are those of `f`, through `B` and through the
  identity of the target.
* `ContinuousLinearMap.domainOperatorGraphSpaceRepresentationEquiv`: equivariant closed operators
  `ι x ↦ A x` and `ι x ↦ A' x` with the same domain `range ι` have equivalent graph space
  representations.
* `ContinuousLinearMap.isEquivariant_domainOperator_of_toContinuousLinearMap_eq`: an operator
  `ι x ↦ A' x` which, read on the graph space of an equivariant closed `ι x ↦ A x`, is an
  intertwining map, is equivariant.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (equivariant elliptic operators and their index in `R(G)`).
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Graduate Texts in
  Mathematics 265, Springer (2012), §1.1 (the graph scalar product of a closed operator).
-/

public section

open scoped InnerProductSpace ContRepresentation

namespace LinearPMap

open ContRepresentation

/-! ### Equivariant operators -/

section IsEquivariant

variable {R G E F : Type*} [Ring R] [Monoid G] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module R E] [AddCommGroup F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [Module R F]

/-- A partial linear map `f` is **equivariant** for representations `π` and `ρ` when every
`π g × ρ g` maps the graph of `f` into itself, that is, `π g` preserves the domain of `f` and
`f (π g x) = ρ g (f x)` (`LinearPMap.IsEquivariant.of_map_apply`). -/
def IsEquivariant (f : E →ₗ.[R] F) (π : ContRepresentation R G E) (ρ : ContRepresentation R G F) :
    Prop :=
  ∀ g x y, (x, y) ∈ f.graph → (π g x, ρ g y) ∈ f.graph

variable {f : E →ₗ.[R] F} {π : ContRepresentation R G E} {ρ : ContRepresentation R G F}

/-- An operator is equivariant exactly when every `π g × ρ g` maps its graph into itself. -/
theorem isEquivariant_iff :
    f.IsEquivariant π ρ ↔ ∀ g x y, (x, y) ∈ f.graph → (π g x, ρ g y) ∈ f.graph :=
  Iff.rfl

/-- The domain of an equivariant operator is invariant. -/
theorem IsEquivariant.apply_mem_domain (hf : f.IsEquivariant π ρ) (g : G) (x : f.domain) :
    π g x ∈ f.domain :=
  mem_domain_of_mem_graph (hf g _ _ (f.mem_graph x))

/-- **Equivariance**: `f (π g x) = ρ g (f x)` on the domain of `f`. -/
theorem IsEquivariant.map_apply (hf : f.IsEquivariant π ρ) (g : G) (x : f.domain) :
    f ⟨π g x, hf.apply_mem_domain g x⟩ = ρ g (f x) :=
  ((image_iff (hf.apply_mem_domain g x)).2 (hf g _ _ (f.mem_graph x))).symm

/-- An operator whose domain is invariant under `π` and which satisfies `f (π g x) = ρ g (f x)` is
equivariant. -/
theorem IsEquivariant.of_map_apply (hdom : ∀ g (x : f.domain), π g x ∈ f.domain)
    (happ : ∀ g (x : f.domain), f ⟨π g x, hdom g x⟩ = ρ g (f x)) : f.IsEquivariant π ρ :=
  fun g _ _ h ↦ by
    obtain ⟨x, rfl, rfl⟩ := (f.mem_graph_iff).1 h
    rw [← happ g x]
    exact f.mem_graph ⟨π g x, hdom g x⟩

/-- **Equivariance on a spanning set.** An operator whose domain is spanned by a set `s` is
equivariant as soon as every `π g × ρ g` maps the points `(x, f x)` of its graph with `x ∈ s` into
the graph: the points of the graph over `s` span the graph. -/
theorem IsEquivariant.of_domain_eq_span {s : Set E} (hs : f.domain = Submodule.span R s)
    (h : ∀ g, ∀ x ∈ s, ∀ y, (x, y) ∈ f.graph → (π g x, ρ g y) ∈ f.graph) :
    f.IsEquivariant π ρ := by
  intro g x y hxy
  have hx : x ∈ Submodule.span R s := hs ▸ mem_domain_of_mem_graph hxy
  induction hx using Submodule.span_induction generalizing y with
  | mem x hx => exact h g x hx y hxy
  | zero =>
    rw [f.mem_graph_snd_inj hxy f.graph.zero_mem rfl, _root_.map_zero, _root_.map_zero]
    exact f.graph.zero_mem
  | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
    -- `y = f x₁ + f x₂`, and the images of `(x₁, f x₁)` and `(x₂, f x₂)` add up.
    have h₁ := f.mem_graph ⟨x₁, hs ▸ hx₁⟩
    have h₂ := f.mem_graph ⟨x₂, hs ▸ hx₂⟩
    rw [f.mem_graph_snd_inj hxy (f.graph.add_mem h₁ h₂) rfl, _root_.map_add, _root_.map_add]
    exact f.graph.add_mem (ih₁ _ h₁) (ih₂ _ h₂)
  | smul a x hx ih =>
    have h₁ := f.mem_graph ⟨x, hs ▸ hx⟩
    rw [f.mem_graph_snd_inj hxy (f.graph.smul_mem a h₁) rfl, _root_.map_smul, _root_.map_smul]
    exact f.graph.smul_mem a (ih _ h₁)

/-- The kernel of an equivariant operator is invariant. -/
theorem IsEquivariant.apply_mem_ker (hf : f.IsEquivariant π ρ) (g : G) {x : E} (hx : x ∈ f.ker) :
    π g x ∈ f.ker := by
  obtain ⟨y, rfl, hy⟩ := mem_ker_iff.1 hx
  refine mem_ker_iff.2 ⟨⟨π g y, hf.apply_mem_domain g y⟩, rfl, ?_⟩
  rw [hf.map_apply, hy]
  exact _root_.map_zero (ρ g)

/-- The restriction of `π` to the kernel of an operator `f` commuting with `π` and `ρ`. It is the
kernel representation of the bounded realization of `f` on its graph space
(`LinearPMap.kerRepresentationGraphSndEquiv`). -/
def IsEquivariant.kerRepresentation (hf : f.IsEquivariant π ρ) : ContRepresentation R G f.ker :=
  π.subrepresentation f.ker fun g _ hx ↦ hf.apply_mem_ker g hx

@[simp]
theorem IsEquivariant.coe_kerRepresentation_apply (hf : f.IsEquivariant π ρ) (g : G) (x : f.ker) :
    (hf.kerRepresentation g x : E) = π g x :=
  coe_subrepresentation_apply g x

/-- **Eigenspaces of an equivariant operator are invariant.** If `A x = c • x`, then
`A (π g x) = c • π g x`. -/
theorem IsEquivariant.map_apply_of_apply_eq_smul {A : E →ₗ.[R] E} (hA : A.IsEquivariant π π)
    (g : G) {x : A.domain} {c : R} (hx : A x = c • (x : E)) :
    A ⟨π g x, hA.apply_mem_domain g x⟩ = c • π g x := by
  rw [hA.map_apply, hx]
  exact (π g).map_smul c x

/-- An operator `A` on `E` is equivariant for `π` exactly when every `π g` intertwines `A` with
itself (`LinearPMap.Intertwines`). -/
theorem isEquivariant_iff_forall_intertwines {A : E →ₗ.[R] E} :
    A.IsEquivariant π π ↔ ∀ g, A.Intertwines A (π g) := by
  simp only [isEquivariant_iff, intertwines_iff_forall_mem_graph, Prod.forall]

/-- **Equivariance through one resolvent.** At a resolvent point `z` of `A`, the operator `A` is
equivariant for `π` exactly when its resolvent `(z - A)⁻¹` commutes with every `π g`. -/
theorem isEquivariant_iff_forall_commute_resolvent {A : E →ₗ.[R] E} {z : R}
    (hz : z ∈ A.continuousResolventSet) :
    A.IsEquivariant π π ↔ ∀ g, Commute (A.resolvent z) (π g) := by
  simp only [isEquivariant_iff_forall_intertwines, intertwines_self_iff_commute_resolvent hz]
  exact forall_congr' fun _ ↦ ⟨Commute.symm, Commute.symm⟩

/-- **The resolvents of an equivariant operator are equivariant.** -/
theorem IsEquivariant.commute_resolvent {A : E →ₗ.[R] E} (hA : A.IsEquivariant π π) {z : R}
    (hz : z ∈ A.continuousResolventSet) (g : G) : Commute (A.resolvent z) (π g) :=
  (isEquivariant_iff_forall_commute_resolvent hz).1 hA g

end IsEquivariant

section Closure

variable {R G E F : Type*} [CommRing R] [TopologicalSpace R] [Monoid G] [AddCommGroup E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [Module R E] [ContinuousSMul R E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module R F]
  [ContinuousSMul R F] {f : E →ₗ.[R] F} {π : ContRepresentation R G E}
  {ρ : ContRepresentation R G F}

/-- **The closure of an equivariant operator is equivariant.** Every `π g × ρ g` is continuous and
maps the graph of `f` into itself, hence also its closure, which is the graph of the closure of
`f` when `f` is closable. -/
theorem IsEquivariant.closure (hf : f.IsEquivariant π ρ) : f.closure.IsEquivariant π ρ := by
  by_cases hc : f.IsClosable
  · intro g x y hxy
    rw [← hc.graph_closure_eq_closure_graph, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe] at hxy ⊢
    exact map_mem_closure (f := fun p : E × F ↦ (π g p.1, ρ g p.2))
      (((π g).continuous.comp continuous_fst).prodMk ((ρ g).continuous.comp continuous_snd)) hxy
      fun p hp ↦ hf g p.1 p.2 hp
  · rwa [closure_def' hc]

/-- **Operators with an equivariant core are equivariant.** If an operator `f` is the closure of
its restriction to a submodule `S` (`LinearPMap.HasCore`), and that restriction commutes with `π`
and `ρ`, then so does `f`. -/
theorem IsEquivariant.of_hasCore {S : Submodule R E} (hS : f.HasCore S)
    (hfS : (f.domRestrict S).IsEquivariant π ρ) : f.IsEquivariant π ρ :=
  hS.closure_eq ▸ hfS.closure

end Closure

/-! ### The graph space of an equivariant operator -/

variable {𝕜 G E F : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →ₗ.[𝕜] F)
  (π : ContRepresentation 𝕜 G E) (ρ : ContRepresentation 𝕜 G F)

variable {f π ρ} in
/-- The direct sum `π ⊕ ρ` preserves the graph space of an equivariant operator `f`. -/
theorem withLpProd_apply_mem_graphSpace (hf : f.IsEquivariant π ρ) (g : G)
    {z : WithLp 2 (E × F)} (hz : z ∈ f.graphSpace) : π.withLpProd 2 ρ g z ∈ f.graphSpace := by
  rw [withLpProd_apply, toLp_mem_graphSpace_iff]
  exact hf g _ _ ((f.mem_graphSpace_iff).1 hz)

/-- The representation of `G` on the graph space of an operator `f` commuting with `π` and `ρ`: the
restriction of the direct sum `π ⊕ ρ` to the graph space. On the domain of `f` it acts as `π`
(`LinearPMap.graphSpaceRepresentation_toGraphSpace`). -/
def graphSpaceRepresentation (hf : f.IsEquivariant π ρ) :
    ContRepresentation 𝕜 G f.graphSpace :=
  (π.withLpProd 2 ρ).subrepresentation f.graphSpace fun g _ hz ↦
    withLpProd_apply_mem_graphSpace hf g hz

variable {f π ρ} (hf : f.IsEquivariant π ρ)

@[simp]
theorem coe_graphSpaceRepresentation_apply (g : G) (z : f.graphSpace) :
    (f.graphSpaceRepresentation π ρ hf g z : WithLp 2 (E × F)) =
      WithLp.toLp 2 (π g (z : WithLp 2 (E × F)).fst, ρ g (z : WithLp 2 (E × F)).snd) :=
  (coe_subrepresentation_apply g z).trans (withLpProd_apply g _)

/-- The representation on the graph space acts on the first coordinate as `π`. -/
theorem graphFst_graphSpaceRepresentation_apply (g : G) (z : f.graphSpace) :
    f.graphFst (f.graphSpaceRepresentation π ρ hf g z) = π g (f.graphFst z) := by
  rw [graphFst_apply, coe_graphSpaceRepresentation_apply, WithLp.toLp_fst, graphFst_apply]

/-- The representation on the graph space acts on the second coordinate as `ρ`. -/
theorem graphSnd_graphSpaceRepresentation_apply (g : G) (z : f.graphSpace) :
    f.graphSnd (f.graphSpaceRepresentation π ρ hf g z) = ρ g (f.graphSnd z) := by
  rw [graphSnd_apply, coe_graphSpaceRepresentation_apply, WithLp.toLp_snd, graphSnd_apply]

/-- The representation on the graph space acts on the domain of `f` as `π`. -/
@[simp]
theorem graphSpaceRepresentation_toGraphSpace (g : G) (x : f.domain) :
    f.graphSpaceRepresentation π ρ hf g (f.toGraphSpace x) =
      f.toGraphSpace ⟨π g x, hf.apply_mem_domain g x⟩ := by
  ext1
  simp [hf.map_apply]

/-- **The graph space representation is unitary** when `π` and `ρ` are. -/
theorem isUnitary_graphSpaceRepresentation {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {f : E →ₗ.[𝕜] F}
    {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F} (hf : f.IsEquivariant π ρ)
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) : (f.graphSpaceRepresentation π ρ hf).IsUnitary :=
  (hπ.withLpProd hρ).subrepresentation _

/-- **The graph space representation is strongly continuous** when `π` and `ρ` are. -/
theorem continuous_graphSpaceRepresentation_apply [TopologicalSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    (z : f.graphSpace) : Continuous fun g ↦ f.graphSpaceRepresentation π ρ hf g z :=
  continuous_subrepresentation_apply (continuous_withLpProd_apply hπ hρ) z

/-! ### The operator as an intertwining map -/

/-- The inclusion `(x, f x) ↦ x` of the graph space into `E`, as an intertwining map into `π`. -/
def graphFstIntertwiningMap : f.graphSpaceRepresentation π ρ hf →ⁱL π where
  toContinuousLinearMap := f.graphFst
  isIntertwining' g := by
    ext z
    simp

/-- The operator `f`, as the bounded map `(x, f x) ↦ f x` on its graph space, is an intertwining
map into `ρ`. -/
def graphSndIntertwiningMap : f.graphSpaceRepresentation π ρ hf →ⁱL ρ where
  toContinuousLinearMap := f.graphSnd
  isIntertwining' g := by
    ext z
    simp

@[simp]
theorem toContinuousLinearMap_graphFstIntertwiningMap :
    (graphFstIntertwiningMap hf).toContinuousLinearMap = f.graphFst :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_graphSndIntertwiningMap :
    (graphSndIntertwiningMap hf).toContinuousLinearMap = f.graphSnd :=
  (rfl)

@[simp]
theorem graphFstIntertwiningMap_apply (z : f.graphSpace) :
    graphFstIntertwiningMap hf z = (z : WithLp 2 (E × F)).fst :=
  f.graphFst_apply z

@[simp]
theorem graphSndIntertwiningMap_apply (z : f.graphSpace) :
    graphSndIntertwiningMap hf z = (z : WithLp 2 (E × F)).snd :=
  f.graphSnd_apply z

/-- **The kernel of `f` as a representation.** The kernel representation of the intertwining map
`LinearPMap.graphSndIntertwiningMap` is equivalent to the restriction of `π` to the kernel of `f`,
through the first projection, which is isometric (`LinearPMap.kerGraphSndEquiv`). -/
noncomputable def kerRepresentationGraphSndEquiv :
    (graphSndIntertwiningMap hf).kerRepresentation.Equiv hf.kerRepresentation :=
  .mk ((LinearIsometryEquiv.ofEq _ _ (by rw [toContinuousLinearMap_graphSndIntertwiningMap])).trans
    f.kerGraphSndEquiv).toContinuousLinearEquiv fun g ↦ by
    ext z
    simp

@[simp]
theorem coe_kerRepresentationGraphSndEquiv_apply
    (z : (graphSndIntertwiningMap hf).toContinuousLinearMap.ker) :
    (kerRepresentationGraphSndEquiv hf z : E) = f.graphFst z := by
  simp [kerRepresentationGraphSndEquiv]

/-! ### Invertible maps onto the domain -/

/-- If a linear map `B` maps onto the domain of a partial linear map `f`, then `T = f ∘ B` has the
range of `f`. -/
theorem range_eq_range_toFun_of_comp {R X E F : Type*} [Ring R] [AddCommGroup X] [Module R X]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] {f : E →ₗ.[R] F}
    {B : X →ₗ[R] E} {T : X →ₗ[R] F} (hrange : LinearMap.range B = f.domain)
    (hT : ∀ x, ∃ hx : B x ∈ f.domain, T x = f ⟨B x, hx⟩) :
    LinearMap.range T = LinearMap.range f.toFun := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨hx, hTx⟩ := hT x
    exact ⟨⟨B x, hx⟩, hTx.symm⟩
  · rintro ⟨⟨u, hu⟩, rfl⟩
    obtain ⟨x, rfl⟩ : u ∈ LinearMap.range B := hrange ▸ hu
    exact ⟨x, (hT x).choose_spec⟩

section SourceEquiv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [CompleteSpace E] [CompleteSpace F] {η : ContRepresentation 𝕜 G X} (hcl : f.IsClosed)
  (B : η →ⁱL π) (hinj : Function.Injective B)
  (hrange : B.toContinuousLinearMap.range = f.domain)

/-- **Invertible maps onto the domain of a closed operator.** Let `f` be a closed operator between
Banach spaces commuting with `π` and `ρ`, and `B` an injective intertwining map from a Banach
representation `η` to `π` whose range is the domain of `f`. Then `x ↦ (B x, f (B x))` is an
equivalence of `η` with the representation on the graph space of `f`. Composed with the bounded
operator `f` on its graph space, it gives the bounded operator `f ∘ B`. -/
noncomputable def graphSpaceRepresentationEquiv : η.Equiv (f.graphSpaceRepresentation π ρ hf) :=
  have := hcl.completeSpace_graphSpace
  have hB (x : X) : B x ∈ f.domain := hrange ▸ LinearMap.mem_range_self _ x
  .mk (.ofBijective (hcl.graphSpaceLift B.toContinuousLinearMap hB)
      (LinearMap.ker_eq_bot.2 fun x y hxy ↦ hinj <| by
        simpa using congrArg f.graphFst hxy)
      (LinearMap.range_eq_top.2 fun z ↦ by
        obtain ⟨x, hx⟩ : f.graphFst z ∈ B.toContinuousLinearMap.range := by
          rw [hrange, ← range_graphFst]
          exact LinearMap.mem_range_self _ z
        exact ⟨x, f.graphFst_injective (by simpa using hx)⟩))
    fun g ↦ ContinuousLinearMap.ext fun x ↦ f.graphFst_injective <| by
      -- Both sides have first coordinate `B (η g x) = π g (B x)`.
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coeFn_ofBijective,
        graphFst_graphSpaceRepresentation_apply, IsClosed.graphFst_graphSpaceLift,
        IsClosed.graphFst_graphSpaceLift]
      exact B.isIntertwining g x

/-- The equivalence `LinearPMap.graphSpaceRepresentationEquiv` sends `x` to `(B x, f (B x))`. -/
@[simp]
theorem graphSpaceRepresentationEquiv_apply (x : X) :
    graphSpaceRepresentationEquiv hf hcl B hinj hrange x =
      f.toGraphSpace ⟨B x, hrange ▸ LinearMap.mem_range_self _ x⟩ := by
  have := hcl.completeSpace_graphSpace
  rw [graphSpaceRepresentationEquiv, ContRepresentation.Equiv.mk_apply,
    ContinuousLinearEquiv.coeFn_ofBijective, IsClosed.graphSpaceLift_apply]
  simp only [ContIntertwiningMap.toContinuousLinearMap_apply]

/-- The inverse of `LinearPMap.graphSpaceRepresentationEquiv` sends `(u, f u)` to the preimage of
`u` under `B`. -/
@[simp]
theorem apply_graphSpaceRepresentationEquiv_symm (z : f.graphSpace) :
    B ((graphSpaceRepresentationEquiv hf hcl B hinj hrange).symm z) = f.graphFst z := by
  have h := graphSpaceRepresentationEquiv_apply hf hcl B hinj hrange
    ((graphSpaceRepresentationEquiv hf hcl B hinj hrange).symm z)
  rw [ContRepresentation.Equiv.apply_symm_apply] at h
  exact ((congrArg f.graphFst h).trans (f.graphFst_toGraphSpace _)).symm

variable {T : η →ⁱL ρ} (hT : ∀ x, ∃ hx : B x ∈ f.domain, T x = f ⟨B x, hx⟩)

/-- **The kernel after an invertible change of the source.** Let `f` be a closed operator between
Banach spaces commuting with `π` and `ρ`, `B` an injective intertwining map from a Banach
representation `η` onto the domain of `f`, and `T = f ∘ B`. Then `B` restricts to an equivalence of
the representation of `G` on the kernel of `T` with that on the kernel of `f`. -/
noncomputable def kerRepresentationEquivOfComp :
    T.kerRepresentation.Equiv hf.kerRepresentation :=
  (ContIntertwiningMap.kerRepresentationCongr (T' := graphSndIntertwiningMap hf)
    (graphSpaceRepresentationEquiv hf hcl B hinj hrange) fun x ↦ by
      obtain ⟨hx, hTx⟩ := hT x
      rw [hTx, graphSndIntertwiningMap_apply, ← graphSnd_apply,
        graphSpaceRepresentationEquiv_apply, graphSnd_toGraphSpace]).trans
    (kerRepresentationGraphSndEquiv hf)

@[simp]
theorem coe_kerRepresentationEquivOfComp_apply (x : T.toContinuousLinearMap.ker) :
    (kerRepresentationEquivOfComp hf hcl B hinj hrange hT x : E) = B x := by
  simp [kerRepresentationEquivOfComp]

/-- The inverse of `LinearPMap.kerRepresentationEquivOfComp` sends `u` to its preimage under
`B`. -/
@[simp]
theorem apply_kerRepresentationEquivOfComp_symm (u : f.ker) :
    B ((kerRepresentationEquivOfComp hf hcl B hinj hrange hT).symm u) = u := by
  rw [← coe_kerRepresentationEquivOfComp_apply hf hcl B hinj hrange hT,
    ContRepresentation.Equiv.apply_symm_apply]

end SourceEquiv

/-- **The cokernel after a change of the source.** An intertwining map `T` with the range of an
operator `f` commuting with `π` and `ρ`, for instance `T = f ∘ B` for a map `B` onto the domain of
`f`, has the cokernel representation of `f`: the class of `w` corresponds to the class of `w`. -/
def cokerRepresentationEquivOfRange {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {η : ContRepresentation 𝕜 G X} {T : η →ⁱL ρ}
    (hT : T.toContinuousLinearMap.range = LinearMap.range f.toFun) :
    T.cokerRepresentation.Equiv (graphSndIntertwiningMap hf).cokerRepresentation :=
  ContIntertwiningMap.cokerRepresentationCongr (.refl ρ) <| by
    rw [toContinuousLinearMap_graphSndIntertwiningMap, range_graphSnd, ← hT]
    exact ContRepresentation.Equiv.map_toLinearEquiv_refl _

@[simp]
theorem cokerRepresentationEquivOfRange_apply_mk {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {η : ContRepresentation 𝕜 G X} {T : η →ⁱL ρ}
    (hT : T.toContinuousLinearMap.range = LinearMap.range f.toFun) (w : F) :
    cokerRepresentationEquivOfRange hf hT (Submodule.Quotient.mk w) = Submodule.Quotient.mk w :=
  ContIntertwiningMap.cokerRepresentationCongr_apply_mk _ _ w

@[simp]
theorem cokerRepresentationEquivOfRange_symm_apply_mk {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {η : ContRepresentation 𝕜 G X} {T : η →ⁱL ρ}
    (hT : T.toContinuousLinearMap.range = LinearMap.range f.toFun) (w : F) :
    (cokerRepresentationEquivOfRange hf hT).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk w :=
  ContIntertwiningMap.cokerRepresentationCongr_symm_apply_mk _ _ w

/-- The restriction of a strongly continuous representation to a finite-dimensional kernel is
continuous for the operator norm. This is
`ContRepresentation.continuous_subrepresentation_of_finiteDimensional`, stated for
`LinearPMap.IsEquivariant.kerRepresentation`, whose body is not exposed to other modules. -/
theorem IsEquivariant.continuous_kerRepresentation [CompleteSpace 𝕜] [TopologicalSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) [FiniteDimensional 𝕜 f.ker] :
    Continuous hf.kerRepresentation :=
  continuous_subrepresentation_of_finiteDimensional hπ

end LinearPMap

/-! ### Equivariant operators on a common domain -/

namespace ContinuousLinearMap

open LinearPMap

variable {𝕜 G D H K : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [NormedAddCommGroup D]
  [NormedSpace 𝕜 D] [CompleteSpace D] [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [NormedSpace 𝕜 K] [CompleteSpace K] {π : ContRepresentation 𝕜 G H}
  {ρ : ContRepresentation 𝕜 G K} {ι : D →L[𝕜] H} {hι : Function.Injective ι} {A A' : D →L[𝕜] K}
  (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed)
  (hcl' : (ι.toLinearMap.domainOperator A'.toLinearMap hι).IsClosed)
  (hf : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsEquivariant π ρ)
  (hf' : (ι.toLinearMap.domainOperator A'.toLinearMap hι).IsEquivariant π ρ)

/-- **Equivariant closed operators on a common domain have equivalent graph spaces.** Let `A` and
`A'` be operators on a Banach space `D` whose partial operators `ι x ↦ A x` and `ι x ↦ A' x`, with
the common domain `range ι`, are closed and commute with `π` and `ρ`. Then
`(ι x, A x) ↦ (ι x, A' x)` is an equivalence between the representations on their graph spaces:
both graph norms are equivalent to the norm of `D`
(`ContinuousLinearMap.domainOperatorGraphSpaceEquiv`). So the graph space of `A`, with its
representation, serves as a fixed Hilbert space for every such `A'`. -/
noncomputable def domainOperatorGraphSpaceRepresentationEquiv :
    ((ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpaceRepresentation π ρ hf).Equiv
      ((ι.toLinearMap.domainOperator A'.toLinearMap hι).graphSpaceRepresentation π ρ hf') :=
  .mk ((domainOperatorGraphSpaceEquiv hcl).symm.trans (domainOperatorGraphSpaceEquiv hcl'))
    fun g ↦ by
      ext1 z
      refine graphFst_injective _ ?_
      simp [graphFst_apply]

/-- The equivalence `ContinuousLinearMap.domainOperatorGraphSpaceRepresentationEquiv` sends
`(ι x, A x)` to `(ι x, A' x)`. -/
@[simp]
theorem coe_domainOperatorGraphSpaceRepresentationEquiv_apply (x : D) :
    (domainOperatorGraphSpaceRepresentationEquiv hcl hcl' hf hf'
        (domainOperatorGraphSpaceEquiv hcl x) : WithLp 2 (H × K)) =
      WithLp.toLp 2 (ι x, A' x) := by
  simp [domainOperatorGraphSpaceRepresentationEquiv]

/-- Read on the graph space of `A` through
`ContinuousLinearMap.domainOperatorGraphSpaceRepresentationEquiv`, the operator `A'` is `A'`
composed with the inverse of `x ↦ (ι x, A x)`. -/
@[simp]
theorem graphSnd_comp_domainOperatorGraphSpaceRepresentationEquiv :
    (ι.toLinearMap.domainOperator A'.toLinearMap hι).graphSnd ∘L
        ContIntertwiningMap.toContinuousLinearMap
          (domainOperatorGraphSpaceRepresentationEquiv hcl hcl' hf hf').toContIntertwiningMap =
      A' ∘L ((domainOperatorGraphSpaceEquiv hcl).symm : _ →L[𝕜] D) := by
  ext z
  obtain ⟨x, rfl⟩ := (domainOperatorGraphSpaceEquiv hcl).surjective z
  simp [domainOperatorGraphSpaceRepresentationEquiv,
    ContRepresentation.Equiv.toContinuousLinearEquiv_mk']

/-- The equivalence `ContinuousLinearMap.domainOperatorGraphSpaceRepresentationEquiv` keeps the
first coordinate: read through it, the inclusion of the graph space of `A'` into `H` is that of
the graph space of `A`. -/
@[simp]
theorem graphFst_comp_domainOperatorGraphSpaceRepresentationEquiv :
    (ι.toLinearMap.domainOperator A'.toLinearMap hι).graphFst ∘L
        ContIntertwiningMap.toContinuousLinearMap
          (domainOperatorGraphSpaceRepresentationEquiv hcl hcl' hf hf').toContIntertwiningMap =
      (ι.toLinearMap.domainOperator A.toLinearMap hι).graphFst := by
  ext z
  obtain ⟨x, rfl⟩ := (domainOperatorGraphSpaceEquiv hcl).surjective z
  simp [domainOperatorGraphSpaceRepresentationEquiv,
    ContRepresentation.Equiv.toContinuousLinearEquiv_mk']

/-- `ContinuousLinearMap.graphSnd_comp_domainOperatorGraphSpaceRepresentationEquiv` for the
intertwining map `LinearPMap.graphSndIntertwiningMap`: on the graph space of `A`, the operator `A'`
read through `ContinuousLinearMap.domainOperatorGraphSpaceRepresentationEquiv` is `A'` composed
with the inverse of `x ↦ (ι x, A x)`. -/
theorem
    toContinuousLinearMap_graphSndIntertwiningMap_comp_domainOperatorGraphSpaceRepresentationEquiv :
    ((graphSndIntertwiningMap hf').comp
        (domainOperatorGraphSpaceRepresentationEquiv hcl hcl' hf hf').toContIntertwiningMap
      ).toContinuousLinearMap =
      A' ∘L ((domainOperatorGraphSpaceEquiv hcl).symm : _ →L[𝕜] D) := by
  rw [ContIntertwiningMap.toContinuousLinearMap_comp, toContinuousLinearMap_graphSndIntertwiningMap]
  exact graphSnd_comp_domainOperatorGraphSpaceRepresentationEquiv hcl hcl' hf hf'

omit hcl' in
/-- **An operator read as an intertwining map on a graph space is equivariant.** Let `ι x ↦ A x`,
with domain `range ι`, be closed and commute with `π` and `ρ`. If `A'` composed with the inverse of
`x ↦ (ι x, A x)` is an intertwining map `T` from the representation on the graph space of `A` to
`ρ`, then `ι x ↦ A' x` commutes with `π` and `ρ`: the representation moves `(ι x, A x)` to
`(ι y, A y)` with `ι y = π g (ι x)`, and then `A' y = T (π g (ι x), ρ g (A x)) = ρ g (A' x)`. -/
theorem isEquivariant_domainOperator_of_toContinuousLinearMap_eq
    (T : (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpaceRepresentation π ρ hf →ⁱL ρ)
    (hT : T.toContinuousLinearMap =
      A' ∘L ((domainOperatorGraphSpaceEquiv hcl).symm : _ →L[𝕜] D)) :
    (ι.toLinearMap.domainOperator A'.toLinearMap hι).IsEquivariant π ρ := by
  set ε := domainOperatorGraphSpaceEquiv hcl
  have hA' (z) : A' (ε.symm z) = T z := (DFunLike.congr_fun hT z).symm
  rw [isEquivariant_iff]
  intro g p q hpq
  obtain ⟨x, rfl, rfl⟩ := (LinearMap.mem_graph_domainOperator_iff _ _ _).1 hpq
  obtain ⟨y, hy₁, hy₂⟩ := (LinearMap.mem_graph_domainOperator_iff _ _ _).1
    (isEquivariant_iff.1 hf g _ _ ((LinearMap.mem_graph_domainOperator_iff _ _ _).2
      ⟨x, rfl, rfl⟩))
  dsimp only at hy₁ hy₂
  -- The representation on the graph space of `A` moves `(ι x, A x)` to `(ι y, A y)`.
  have hεy : ε y = (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpaceRepresentation π ρ
      hf g (ε x) := by
    ext1
    rw [coe_graphSpaceRepresentation_apply, coe_domainOperatorGraphSpaceEquiv_apply,
      coe_domainOperatorGraphSpaceEquiv_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    exact congrArg (WithLp.toLp 2) (Prod.ext hy₁ hy₂)
  refine (LinearMap.mem_graph_domainOperator_iff _ _ _).2 ⟨y, hy₁, ?_⟩
  calc A' y = A' (ε.symm (ε y)) := by rw [ε.symm_apply_apply]
    _ = ρ g (A' (ε.symm (ε x))) := by rw [hA', hεy, T.isIntertwining, hA']
    _ = ρ g (A' x) := by rw [ε.symm_apply_apply]

end ContinuousLinearMap
