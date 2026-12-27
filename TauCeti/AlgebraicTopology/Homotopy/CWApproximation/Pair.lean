/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
public import TauCeti.Topology.CWComplex.Abstract.AttachCells
public import TauCeti.Topology.CWComplex.Classical.CellularApproximation
public import TauCeti.Topology.CWComplex.Classical.MappingCylinder
public import TauCeti.Topology.CWComplex.Classical.Trans
public import TauCeti.Topology.Homeomorph.Sigma

/-!
# CW approximation of pairs

Every map `i : A ⟶ X` of topological spaces, with no connectedness assumption on `A` or `X`, has a
CW approximation (Hatcher, Example 4.14): a CW complex `C`, a closed embedding `j : C ⟶ W` into a
space `W` that is a CW complex relative to the range of `j`, and weak homotopy equivalences
`g : C ⟶ A` and `h : W ⟶ X` with `j ≫ h = g ≫ i`
(`TauCeti.exists_relCWComplex_cwApproximation_pair`). The relative cells of `W` are attached along
arbitrary maps, so `W` carries Mathlib's classical structure `Topology.RelCWComplex` relative to the
range of `j`; it is not a CW complex with that range as a subcomplex.

* **Over a path-connected target** (`TauCeti.exists_relCWComplex_isWeakHomotopyEquivalence`). For
  a map `f : Z ⟶ X` from a Hausdorff space to a path-connected space, attach to `Z` a vertex sent
  to a point of `X`, and take the relative CW approximation `TauCeti.relCWApproximation` of the
  extended map, built from the vertex. Its first stage joins the vertex by an arc to every point of
  `Z`, so `Z` may be empty or disconnected. The vertex and the cells of the approximation make `W` a
  CW complex relative to `Z` (`TauCeti.relCWComplexTrans`), and `W → X` is a weak homotopy
  equivalence (`TauCeti.isWeakHomotopyEquivalence_relCWApproximationMap`).
* **Assembly over the path components.** For a general `i`, the CW complex `C` is the CW
  approximation `TauCeti.sigmaCWApproximation A`, the disjoint union of approximations of the path
  components of `A`. Its summands are grouped by the path component of `X` into which `i` sends
  them. Over each path component `c` of `X` the previous step approximates the map from these
  summands into `c`, and `W` is the disjoint union of these approximations, a CW complex relative to
  the range of `j` (`Topology.RelCWComplex.sigma`). Its map to `X` is a weak homotopy equivalence
  since each summand approximates its path component
  (`ContinuousMap.isWeakHomotopyEquivalence_sigma_of_forall_bijective`).

## Main results

* `TauCeti.exists_cwComplex_isWeakHomotopyEquivalence_comp_eq`: a map from a CW complex to a space
  is the inclusion of a subcomplex followed by a weak homotopy equivalence.
* `TauCeti.exists_relCWComplex_isWeakHomotopyEquivalence`: a map from a Hausdorff space to a
  path-connected space factors through a relative CW complex over its source by a weak homotopy
  equivalence.
* `TauCeti.exists_relCWComplex_cwApproximation_pair`: CW approximation of an arbitrary map, path
  connected or not.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Proposition 4.13 (CW approximation) and Example 4.14 (CW approximation of pairs).
-/

public section

noncomputable section

universe u

open CategoryTheory Topology Topology.RelCWComplex Set

namespace TauCeti

/-- **Every map from a CW complex is a subcomplex inclusion followed by a weak homotopy
equivalence** from a CW complex: the mapping cylinder of a cellular lift of the map to a CW
approximation of the target. The map `i` carries the characteristic maps of `Z` to
characteristic maps of `W`. -/
theorem exists_cwComplex_isWeakHomotopyEquivalence_comp_eq {Z : Type u} [TopologicalSpace Z]
    [T2Space Z] [CWComplex (univ : Set Z)] {X : TopCat.{u}} (f : C(Z, X)) :
    ∃ (W : TopCat.{u}) (_ : T2Space W) (_ : CWComplex (univ : Set W)) (i : C(Z, W)) (φ : C(W, X))
      (ι : ∀ n, cell (univ : Set Z) n → cell (univ : Set W) n),
      IsClosedEmbedding i ∧ (∀ n c, ⇑(map n (ι n c)) = i ∘ map n c) ∧ φ.comp i = f ∧
        φ.IsWeakHomotopyEquivalence := by
  have hγ := isWeakHomotopyEquivalence_sigmaCWApproximationMap X
  have := CWType.of_cwComplex_univ Z
  -- Lift `f` to the CW approximation of `X`, and make the lift cellular.
  obtain ⟨g₀, hg₀⟩ := hγ.exists_comp_homotopic f
  obtain ⟨g, hg, hgg⟩ : ∃ g : C(Z, sigmaCWApproximation X), (∀ n : ℕ, MapsTo g
      (skeletonLT (univ : Set Z) (n : ℕ∞))
        (skeletonLT (univ : Set (sigmaCWApproximation X)) (n : ℕ∞))) ∧ g₀.Homotopic g := by
    let j : C((univ : Set Z), Z) := .subtypeVal univ
    let v : C((univ : Set (sigmaCWApproximation X)), sigmaCWApproximation X) := .subtypeVal univ
    let j' : C(Z, (univ : Set Z)) := ⟨fun z ↦ ⟨z, trivial⟩, by fun_prop⟩
    let v' : C(sigmaCWApproximation X, (univ : Set (sigmaCWApproximation X))) :=
      ⟨fun z ↦ ⟨z, trivial⟩, by fun_prop⟩
    obtain ⟨g, hg, hgg⟩ := exists_isCellular_homotopic (TopCat.ofHom ((v'.comp g₀).comp j))
    exact ⟨(v.comp g.hom).comp j', fun n z hz ↦ hg n (x := ⟨z, trivial⟩) hz,
      ((ContinuousMap.Homotopic.refl v).comp hgg).comp (.refl j')⟩
  -- The mapping cylinder of `g` maps to `X` by a homotopy from `f` to the composite with `g`.
  obtain ⟨H⟩ : f.Homotopic ((sigmaCWApproximationMap X).hom.comp g) :=
    hg₀.symm.trans ((ContinuousMap.Homotopic.refl _).comp hgg)
  let φ : C(MappingCylinder g, X) :=
    MappingCylinder.lift H.toContinuousMap (sigmaCWApproximationMap X).hom H.apply_one
  have hφ : φ.comp (MappingCylinder.mkBase g) = (sigmaCWApproximationMap X).hom :=
    ContinuousMap.ext fun y ↦ MappingCylinder.lift_mkBase _ y
  let := MappingCylinder.t2Space_of_cwComplex g
  let := MappingCylinder.cwComplex g hg
  refine ⟨TopCat.of (MappingCylinder g), inferInstance, MappingCylinder.cwComplex g hg,
    MappingCylinder.incl g, φ, MappingCylinder.inclCell hg, MappingCylinder.isClosedEmbedding_incl,
    MappingCylinder.coe_map_inclCell hg, ?_, ?_⟩
  · ext x
    exact (congrArg φ (MappingCylinder.incl_apply x)).trans <|
      (MappingCylinder.lift_mkCyl (f := g) H.apply_one (0, x)).trans (H.apply_zero x)
  · have h : (MappingCylinder.mkBase g).IsWeakHomotopyEquivalence := by
      convert (MappingCylinder.homotopyEquiv g).symm.isWeakHomotopyEquivalence using 1
      exact ContinuousMap.ext fun y ↦ (MappingCylinder.homotopyEquiv_symm_apply y).symm
    exact h.of_precomp (hφ ▸ hγ)

section PathConnected

variable {Z X : TopCat.{u}} [T2Space Z] [PathConnectedSpace X] (f : Z ⟶ X)

/-- **Relative CW approximation over a path-connected target** (Hatcher, Proposition 4.13). A map
`f : Z ⟶ X` from a Hausdorff space to a path-connected space factors as a closed embedding
`j : Z ⟶ W`, with `W` a CW complex relative to the range of `j`, followed by a weak homotopy
equivalence `h : W ⟶ X`. The space `Z` may be empty or disconnected. -/
theorem exists_relCWComplex_isWeakHomotopyEquivalence :
    ∃ (W : TopCat.{u}) (j : Z ⟶ W) (_ : RelCWComplex (univ : Set W) (range j)) (h : W ⟶ X),
      IsClosedEmbedding j ∧ j ≫ h = f ∧ h.hom.IsWeakHomotopyEquivalence := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
  -- Attach a vertex, sent to `x`, as the base point of the relative CW approximation: `Z` may be
  -- empty.
  let φ := cwApproximationVertexAttachingMap Z
  let v : cellAttachment φ :=
    cellAttachmentCell φ PUnit.unit (ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  let f' : cellAttachment φ ⟶ X := cellAttachmentLift φ f
    (fun _ ↦ TopCat.ofHom (ContinuousMap.const _ x)) fun _ ↦ by ext s; exact isEmptyElim s
  let c := relCWApproximationRelativeCWComplex f' v
  refine ⟨relCWApproximation f' v, cellAttachmentIncl φ ≫ relCWApproximationIncl f' v, ?_,
    relCWApproximationMap f' v, c.isClosedEmbedding.comp (isClosedEmbedding_cellAttachmentIncl φ),
    ?_, isWeakHomotopyEquivalence_relCWApproximationMap f' v⟩
  · -- The vertex, carried into `W`, followed by the cells of the relative CW approximation: the
    -- vertex is a `0`-cell and the approximation attaches no `0`-cells, so they compose.
    letI : RelCWComplex (univ : Set (cellAttachment φ)) (range (cellAttachmentIncl φ)) :=
      (cellAttachmentAttachCells φ).toRelativeCWComplex.toRelCWComplex
    letI : RelCWComplex (range (relCWApproximationIncl f' v))
        (range (cellAttachmentIncl φ ≫ relCWApproximationIncl f' v)) :=
      -- The function of a composite of morphisms is the composite of the functions.
      c.isClosedEmbedding.relCWComplex image_univ (by rw [← range_comp]; rfl)
    letI := c.toRelCWComplex
    refine relCWComplexTrans univ (range (relCWApproximationIncl f' v))
      (range (cellAttachmentIncl φ ≫ relCWApproximationIncl f' v)) fun n k ↦ ?_
    rcases n with _ | n
    · exact isEmptyElim (c.toRelCWComplexCellEquiv 0 k)
    · refine inter_subset_right.trans
        (skeletonLT_eq_complex_of_isEmpty_cell _ (n + 1) fun m hm ↦ ?_).superset
      exact (IsClosedEmbedding.relCWComplexCellEquiv _ _ _ m).isEmpty_congr.2
        ((cellAttachmentAttachCells φ).isEmpty_cell_toRelCWComplex (by omega))
  · rw [Category.assoc, relCWApproximationIncl_comp_relCWApproximationMap]
    exact cellAttachmentIncl_lift _ _ _ _

end PathConnected

section Pair

variable {A X : TopCat.{u}} (i : A ⟶ X)

/-- The path component of `X` into which `i` sends a path component of `A`. -/
private def componentImage (a : ZerothHomotopy A) : ZerothHomotopy X :=
  ZerothHomotopy.mk (i (Quotient.out a))

/-- The summands of the CW approximation of `A` sent by `i` into the path component `c` of `X`. -/
private abbrev componentSource (c : ZerothHomotopy X) : TopCat.{u} :=
  TopCat.of (Σ a : {a // componentImage i a = c}, cwApproximation A (Quotient.out a.val))

/-- The image under `i` of a point of the CW approximation of `A` over the path component `c` of `X`
lies in `c`: it is joined to the image of the point of its path component of `A`. -/
private theorem mem_pathComponent_componentImage {c : ZerothHomotopy X}
    (a : {a // componentImage i a = c}) (p : cwApproximation A (Quotient.out a.val)) :
    i (cwApproximationMap A _ p) ∈ pathComponent (Quotient.out c) := by
  have hp := (PathConnectedSpace.joined (cwApproximationBasepoint A _) p).map
    (cwApproximationMap A (Quotient.out a.val) ≫ i).hom.continuous
  rw [TopCat.hom_comp, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    cwApproximationMap_cwApproximationBasepoint] at hp
  exact (Quotient.exact ((Quotient.out_eq c).trans a.property.symm)).trans hp

/-- The map from the summands of the CW approximation of `A` over the path component `c` of `X`
into `c`, induced by `i`. -/
private def componentMap (c : ZerothHomotopy X) :
    componentSource i c ⟶ TopCat.of (pathComponent (Quotient.out c)) :=
  TopCat.ofHom ⟨fun q ↦
    ⟨i (cwApproximationMap A _ q.2), mem_pathComponent_componentImage i q.1 q.2⟩,
    (continuous_sigma fun a ↦ i.hom.continuous.comp
      (cwApproximationMap A (Quotient.out a.val)).hom.continuous).subtype_mk _⟩

/-- `componentMap i c` sends a point of a summand to the image under `i` of its image in `A`. -/
private lemma coe_componentMap_apply (c : ZerothHomotopy X) (q : componentSource i c) :
    (componentMap i c q : X) = i (cwApproximationMap A _ q.2) :=
  (rfl)

/-- **CW approximation of pairs** (Hatcher, Example 4.14). For every map `i : A ⟶ X`, path
connected or not, there are a CW complex `C`, a closed embedding `j : C ⟶ W` into a space `W` that
is a CW complex relative to the range of `j`, and weak homotopy equivalences `g : C ⟶ A` and
`h : W ⟶ X` with `j ≫ h = g ≫ i`. For the inclusion of a subspace `A` of `X`, the pair formed by `W`
and the range of `j` approximates the pair `(X, A)`. -/
theorem exists_relCWComplex_cwApproximation_pair :
    ∃ (C W : TopCat.{u}) (_ : CWComplex (univ : Set C)) (j : C ⟶ W)
      (_ : RelCWComplex (univ : Set W) (range j)) (g : C ⟶ A) (h : W ⟶ X),
      IsClosedEmbedding j ∧ j ≫ h = g ≫ i ∧ g.hom.IsWeakHomotopyEquivalence ∧
        h.hom.IsWeakHomotopyEquivalence := by
  have (c : ZerothHomotopy X) :=
    have (a : ZerothHomotopy A) : T2Space (cwApproximation A (Quotient.out a)) :=
      inferInstance
    have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_pathComponent (x :=
      Quotient.out c))
    exists_relCWComplex_isWeakHomotopyEquivalence (componentMap i c)
  choose W j S h hj hjh hh using this
  let e := Homeomorph.sigmaFiberRegroup
    (fun a : ZerothHomotopy A ↦ cwApproximation A (Quotient.out a)) (componentImage i)
  let jt : sigmaCWApproximation A ⟶ TopCat.of (Σ c, W c) :=
    TopCat.ofHom ⟨Sigma.map (β₂ := fun c ↦ W c) id (fun c ↦ ⇑(ConcreteCategory.hom (j c))) ∘ e,
      ((continuous_sigma_map (f₁ := id)).2 fun c ↦
      (j c).hom.continuous).comp e.continuous⟩
  -- `jt` regroups the summands of `C` by the path component of `X` they map into, then applies
  -- `j`: `Sigma.map id j` keeps the index and applies `j` to the summand (`Sigma.map_mk`).
  have hjt : ⇑jt = (fun q ↦ ⟨q.1, j q.1 q.2⟩ : (Σ c, componentSource i c) → Σ c, W c) ∘ e := rfl
  have hrange : range jt = univ.sigma fun c ↦ range (j c) := by
    rw [hjt]
    exact (e.surjective.range_comp _).trans
      (sigma_univ_range_eq (f := fun c ↦ ⇑(ConcreteCategory.hom (j c)))).symm
  refine ⟨sigmaCWApproximation A, TopCat.of (Σ c, W c), inferInstance, jt, ?_,
    sigmaCWApproximationMap A,
    TopCat.ofHom (ContinuousMap.sigma fun c ↦ (ContinuousMap.subtypeVal _).comp (h c).hom),
    ((isClosedEmbedding_sigmaMap (τ := fun c ↦ W c) (f₁ := id)
      Function.injective_id).2 hj).comp e.isClosedEmbedding, ?_,
    isWeakHomotopyEquivalence_sigmaCWApproximationMap A, ?_⟩
  · -- `Set.univ_sigma_univ` only covers a constant family of fibres, so `Set.sigma_univ` is used.
    have hu : (univ : Set (TopCat.of (Σ c, W c))) = univ.sigma fun _ ↦ univ :=
      (sigma_univ.trans preimage_univ).symm
    rw [hu, hrange]
    exact @RelCWComplex.sigma _ _ _ (fun _ ↦ univ) (fun c ↦ range (j c)) S
  · ext ⟨a, p⟩
    -- `jt` sends `⟨a, p⟩` to `j` of `⟨⟨a, rfl⟩, p⟩` in the summand of the path component of `X`
    -- into which `i` sends `a`; there `j` followed by `h` is `componentMap i` (`hjh`).
    have he : e ⟨a, p⟩ = ⟨componentImage i a, ⟨a, rfl⟩, p⟩ :=
      Homeomorph.sigmaFiberRegroup_apply _ _ _
    have hq : jt ⟨a, p⟩ = ⟨componentImage i a, j _ ⟨⟨a, rfl⟩, p⟩⟩ := by
      rw [hjt, Function.comp_apply, he]
    exact (congrArg (fun q : Σ c, W c ↦ ((h q.1) q.2).val) hq).trans
      ((congrArg Subtype.val (ConcreteCategory.congr_hom (hjh _) ⟨⟨a, rfl⟩, p⟩)).trans
        ((coe_componentMap_apply i _ _).trans (congrArg i (sigmaCWApproximationMap_mk A a p).symm)))
  · -- Each `W c` approximates the path component `c`, into which it maps.
    have (c : ZerothHomotopy X) : PathConnectedSpace (W c) := (hh c).pathConnectedSpace_iff.2
      (isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent)
    exact ContinuousMap.isWeakHomotopyEquivalence_sigma_of_forall_bijective
      (fun c ↦ (ContinuousMap.subtypeVal _).comp (h c).hom)
      (fun c p ↦ (ZerothHomotopy.sound ((h c).hom p).property.somePath).symm.trans
        (Quotient.out_eq c))
      fun c ↦ (hh c).map_subtypeVal_comp_bijective

end Pair

end TauCeti
