/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.Component
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.ClassSet
public import TauCeti.Topology.Covering.BalancedProduct.ConnectedComponents
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.Maps.OpenQuotient

/-!
# The connected components of the analytic points

Let `(G, X)` be a pure Shimura datum and `K` an open subgroup of `G(𝔸_f)`. This file decomposes
`Sh_K(G, X) = G(ℚ)\(X × G(𝔸_f)/K)` into its connected components.

Let `c` be a connected component of `X` and `a ∈ G(𝔸_f)`. Let `Γ` be the stabilizer of `c` in the
level subgroup `Γ_a = G(ℚ) ∩ a K a⁻¹`. The map `[x] ↦ [x, a]_K` identifies `Γ\c` with a connected
component of `Sh_K(G, X)`, and every component is of this form. Two pairs `(c, a)` and `(d, b)` give
the same component exactly when `d = q c` and `b = q a k` for some `q ∈ G(ℚ)` and `k ∈ K`. So

`π₀(Sh_K(G, X)) ≃ G(ℚ)\(π₀(X) × G(𝔸_f)/K)`.

Suppose that `G(ℚ)` permutes the connected components of `X` transitively, and fix one component
`X⁺`, with stabilizer `G(ℚ)₊` in `G(ℚ)`. Then all pairs can be taken with first entry `X⁺`, and

`Sh_K(G, X) ≃ ⊔_a Γ_a⁺\X⁺`, `Γ_a⁺ = G(ℚ)₊ ∩ a K a⁻¹`,

where `a` runs over representatives of `G(ℚ)₊\G(𝔸_f)/K`. The transitivity is a hypothesis here. It
follows from the density of `G(ℚ)` in `G(ℝ)` (real approximation), and it is proved for the `GL₂`
datum in `TauCeti.Geometry.Shimura.ShimuraData.GL2.Component`. In Milne's text `G(ℚ)₊` is
the preimage of the identity component of the real points of the adjoint group. This file does not
compare the two groups.

The groups `Γ` are written as stabilizers of `c` in `TauCeti.AdelicPoints.levelArithmetic a K`. By
`MulAction.stabilizer_subgroupOf` they are the traces on `Γ_a` of the stabilizer of `c` in `G(ℚ)`.
If `K` is also compact, the groups `Γ_a` are arithmetic subgroups of `G(ℚ)`. For general open `K`
they need not be: if `K = G(𝔸_f)`, then `Γ_a = G(ℚ)`. The decomposition only needs `K` to be open.

The statements are about topological spaces. No complex structure is involved. They are the case
`E = X`, `A = G(𝔸_f)/K` of the decomposition of a balanced product `E ×_G A` with discrete labels in
`TauCeti.Topology.Covering.BalancedProduct.ConnectedComponents`.

## Main definitions

* `TauCeti.Shimura.AnalyticPoints.ComponentClasses D K`: the set `G(ℚ)\(π₀(X) × G(𝔸_f)/K)`.
* `TauCeti.Shimura.AnalyticPoints.componentMap K c a`: the map `Γ\c → Sh_K(G, X)`,
  `[x] ↦ [x, a]_K`.
* `TauCeti.Shimura.AnalyticPoints.componentHomeomorph`: change of representatives, the
  homeomorphism `Γ\c ≃ Γ'\(q c)`, `[x] ↦ [q x]`, between the quotients for `(c, a)` and for
  `(q c, q a k)`.
* `TauCeti.Shimura.AnalyticPoints.connectedComponentsEquiv`: the bijection
  `π₀(Sh_K(G, X)) ≃ G(ℚ)\(π₀(X) × G(𝔸_f)/K)`.
* `TauCeti.Shimura.AnalyticPoints.sigmaComponentHomeomorph`: the decomposition of `Sh_K(G, X)` into
  connected components, for representatives `(c i, a i)` of the classes.
* `TauCeti.Shimura.AnalyticPoints.componentDecomposition`: the decomposition along one component of
  `X`, when `G(ℚ)` permutes the components transitively.
* `TauCeti.Shimura.AnalyticPoints.connectedComponentsEquivComponentDoubleCosets`: the bijection
  `π₀(Sh_K(G, X)) ≃ G(ℚ)₊\G(𝔸_f)/K` in that case.

## Main results

* `TauCeti.Shimura.AnalyticPoints.isOpenEmbedding_componentMap` and
  `TauCeti.Shimura.AnalyticPoints.range_componentMap_coe`: `Γ\c` is an open subspace of
  `Sh_K(G, X)`, and it is a connected component.
* `TauCeti.Shimura.AnalyticPoints.connectedComponents_mk_eq_mk_iff`: when `[x, a]_K` and `[y, b]_K`
  lie in the same component.
* `TauCeti.Shimura.AnalyticPoints.componentMap_componentHomeomorph`: the change of representatives
  is compatible with the maps to `Sh_K(G, X)`.
* `TauCeti.Shimura.AnalyticPoints.finite_connectedComponents` and
  `TauCeti.Shimura.AnalyticPoints.finite_componentDoubleCosets`: if `G(ℚ)\G(𝔸_f)/K` is finite, so
  are `π₀(Sh_K(G, X))` and `G(ℚ)₊\G(𝔸_f)/K`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemmas 5.11–5.13,
  pp. 56–57.
-/

public section

open MulAction Set Topology

open ConnectedComponents (orbitRelQuotientHomeomorphOfEq orbitRelQuotientHomeomorphOfEq_mk)

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.AnalyticPoints

open AdelicPoints (LocallySymmetricSpace)

noncomputable section

variable {D : PureDatum} {K K' : Subgroup D.FiniteAdelicPoints}

/-! ### The class of a component -/

variable (D K) in
/-- The classes `[c, a]` of a connected component `c` of `X` and a coset `a K`, up to the diagonal
action of `G(ℚ)`: the orbit space `G(ℚ)\(π₀(X) × G(𝔸_f)/K)`. -/
abbrev ComponentClasses : Type :=
  BalancedProduct D.RationalPoints (ConnectedComponents D.Point) (D.FiniteAdelicPoints ⧸ K)

/-- For open `K`, the space `G(ℚ)\(π₀(X) × G(𝔸_f)/K)` is discrete. -/
theorem discreteTopology_componentClasses (hK : IsOpen (K : Set D.FiniteAdelicPoints)) :
    DiscreteTopology (ComponentClasses D K) :=
  have := QuotientGroup.discreteTopology hK
  isQuotientMap_quotient_mk'.discreteTopology

/-- The projection `Sh_K(G, X) → G(ℚ)\(π₀(X) × G(𝔸_f)/K)` sends `[x, a]_K` to the class of the
connected component of `x` and the coset of `a`. For open `K` this class determines the connected
component of `[x, a]_K` (`TauCeti.Shimura.AnalyticPoints.connectedComponentsEquiv`). -/
@[simp]
theorem componentClass_mk (x : D.Point) (a : D.FiniteAdelicPoints) :
    BalancedProduct.componentClass (LocallySymmetricSpace.mk K x a) =
      .mk _ (x : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints ⧸ K) := by
  rw [LocallySymmetricSpace.mk_def, BalancedProduct.componentClass_mk]

/-- Change of level is compatible with the projections to the classes `[c, a]` of a component `c` of
`X` and a coset of `a`. -/
@[simp]
theorem componentClass_levelMap (h : K' ≤ K) (s : AnalyticPoints D K') :
    BalancedProduct.componentClass (LocallySymmetricSpace.levelMap h s) =
      BalancedProduct.mapRight (Subgroup.quotientMapOfLE h)
        (Subgroup.quotientMapOfLE_smul h) (BalancedProduct.componentClass s) := by
  rw [LocallySymmetricSpace.levelMap_def, BalancedProduct.componentClass_mapRight]

/-! ### The quotients of the components by level subgroups -/

variable (K) in
/-- For a connected component `c` of `X` and `a ∈ G(𝔸_f)`, the map `Γ\c → Sh_K(G, X)`,
`[x] ↦ [x, a]_K`, where `Γ` is the stabilizer of `c` in `Γ_a = G(ℚ) ∩ a K a⁻¹`. -/
def componentMap (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints) :
    orbitRel.Quotient (stabilizer (AdelicPoints.levelArithmetic a K) c)
      (c.toSubMulAction (AdelicPoints.levelArithmetic a K)) → AnalyticPoints D K :=
  LocallySymmetricSpace.fiberMap K a ∘
    (c.toSubMulAction (AdelicPoints.levelArithmetic a K)).orbitRelQuotientMap

/-- The map `Γ\c → Sh_K(G, X)` sends the orbit of `x` to `[x, a]_K`. -/
@[simp]
theorem componentMap_mk (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints)
    (x : c.toSubMulAction (AdelicPoints.levelArithmetic a K)) :
    componentMap K c a (Quotient.mk _ x) = LocallySymmetricSpace.mk K (x : D.Point) a := by
  rw [componentMap, Function.comp_apply, SubMulAction.orbitRelQuotientMap_mk,
    LocallySymmetricSpace.fiberMap_mk]

/-- The map `Γ\c → Sh_K(G, X)` is the map of the balanced product `Sh_K(G, X)` for the label
`a K`, whose stabilizer is `Γ_a`. -/
theorem componentMap_eq (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints) :
    componentMap K c a = BalancedProduct.componentMap c (a : D.FiniteAdelicPoints ⧸ K) ∘
      orbitRelQuotientHomeomorphOfEq (AdelicPoints.stabilizer_mk a K).symm c := by
  ext y
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  rw [componentMap_mk, Function.comp_apply, orbitRelQuotientHomeomorphOfEq_mk,
    BalancedProduct.componentMap_mk, LocallySymmetricSpace.mk_def]

/-- The map `Γ\c → Sh_K(G, X)` is injective. -/
theorem componentMap_injective (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints) :
    Function.Injective (componentMap K c a) :=
  componentMap_eq (K := K) c a ▸ (BalancedProduct.componentMap_injective c _).comp
    (orbitRelQuotientHomeomorphOfEq _ c).injective

/-- The image of `Γ\c` in `Sh_K(G, X)` is the fibre over the class `[c, a]`. -/
theorem range_componentMap (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints) :
    range (componentMap K c a) =
      BalancedProduct.componentClass ⁻¹' {.mk _ c (a : D.FiniteAdelicPoints ⧸ K)} := by
  rw [componentMap_eq, (orbitRelQuotientHomeomorphOfEq _ c).surjective.range_comp,
    BalancedProduct.range_componentMap]

/-- The map `Γ\c → Sh_K(G, X)` is continuous. -/
@[fun_prop]
theorem continuous_componentMap (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints) :
    Continuous (componentMap K c a) :=
  componentMap_eq (K := K) c a ▸ (BalancedProduct.continuous_componentMap c _).comp
    (orbitRelQuotientHomeomorphOfEq _ c).continuous

/-- For open `K`, the quotient `Γ\c` is an open subspace of `Sh_K(G, X)`. -/
theorem isOpenEmbedding_componentMap (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints) :
    IsOpenEmbedding (componentMap K c a) :=
  have := QuotientGroup.discreteTopology hK
  componentMap_eq (K := K) c a ▸ (BalancedProduct.isOpenEmbedding_componentMap
    ((isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe) _).comp
    (orbitRelQuotientHomeomorphOfEq _ c).isOpenEmbedding

/-! ### Change of representatives -/

section ChangeOfRepresentatives

variable {c d : ConnectedComponents D.Point} {a b k : D.FiniteAdelicPoints} {q : D.RationalPoints}

/-- **Change of representatives.** If `d = q c` and `b = q a k` with `q ∈ G(ℚ)` and `k ∈ K`,
translation by `q` is a homeomorphism `Γ\c ≃ Γ'\d`, `[x] ↦ [q x]`, where `Γ` and `Γ'` are the
stabilizers of `c` and `d` in `G(ℚ) ∩ a K a⁻¹` and `G(ℚ) ∩ b K b⁻¹`. -/
def componentHomeomorph (q : D.RationalPoints) (hk : k ∈ K) (hd : d = q • c) (hb : b = q • a * k) :
    orbitRel.Quotient (stabilizer (AdelicPoints.levelArithmetic a K) c)
        (c.toSubMulAction (AdelicPoints.levelArithmetic a K)) ≃ₜ
      orbitRel.Quotient (stabilizer (AdelicPoints.levelArithmetic b K) d)
        (d.toSubMulAction (AdelicPoints.levelArithmetic b K)) :=
  (orbitRelQuotientHomeomorphOfEq (AdelicPoints.stabilizer_mk a K).symm c).trans <|
    (BalancedProduct.componentHomeomorph q hd (by
      rw [hb, MulAction.Quotient.smul_mk, QuotientGroup.mk_mul_of_mem _ hk])).trans <|
      orbitRelQuotientHomeomorphOfEq (AdelicPoints.stabilizer_mk b K) d

/-- The change of representatives sends the orbit of `x` to that of `q x`. -/
@[simp]
theorem componentHomeomorph_mk (hk : k ∈ K) (hd : d = q • c) (hb : b = q • a * k)
    (x : c.toSubMulAction (AdelicPoints.levelArithmetic a K)) :
    componentHomeomorph q hk hd hb (Quotient.mk _ x) =
      Quotient.mk _
        ⟨q • (x : D.Point), ConnectedComponents.smul_mem_toSubMulAction hd x.property⟩ := by
  unfold componentHomeomorph
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, orbitRelQuotientHomeomorphOfEq_mk,
    BalancedProduct.componentHomeomorph_mk, orbitRelQuotientHomeomorphOfEq_mk]

/-- The change of representatives is compatible with the maps to `Sh_K(G, X)`. -/
@[simp]
theorem componentMap_componentHomeomorph (hk : k ∈ K) (hd : d = q • c) (hb : b = q • a * k)
    (y : orbitRel.Quotient (stabilizer (AdelicPoints.levelArithmetic a K) c)
      (c.toSubMulAction (AdelicPoints.levelArithmetic a K))) :
    componentMap K d b (componentHomeomorph q hk hd hb y) = componentMap K c a y := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  rw [componentHomeomorph_mk, componentMap_mk, componentMap_mk, hb,
    LocallySymmetricSpace.mk_mul_of_mem _ _ hk, LocallySymmetricSpace.mk_smul_smul]

/-- The inverse change of representatives sends the orbit of `y` to that of `q⁻¹ y`. -/
@[simp]
theorem componentHomeomorph_symm_mk (hk : k ∈ K) (hd : d = q • c) (hb : b = q • a * k)
    (y : d.toSubMulAction (AdelicPoints.levelArithmetic b K)) :
    (componentHomeomorph q hk hd hb).symm (Quotient.mk _ y) =
      Quotient.mk _ ⟨q⁻¹ • (y : D.Point),
        ConnectedComponents.smul_mem_toSubMulAction (eq_inv_smul_iff.2 hd.symm) y.property⟩ := by
  simp only [Homeomorph.symm_apply_eq, componentHomeomorph_mk, smul_inv_smul]

end ChangeOfRepresentatives

/-! ### The connected components -/

/-- **The connected components of `Sh_K(G, X)`.** For open `K`, the connected component of
`[x, a]_K` is the image of the quotient `Γ\c` of the connected component `c` of `x`. -/
theorem range_componentMap_coe (hK : IsOpen (K : Set D.FiniteAdelicPoints)) (x : D.Point)
    (a : D.FiniteAdelicPoints) :
    range (componentMap K (x : ConnectedComponents D.Point) a) =
      connectedComponent (LocallySymmetricSpace.mk K x a) := by
  have := discreteTopology_componentClasses hK
  rw [range_componentMap, ← BalancedProduct.range_componentMap,
    BalancedProduct.range_componentMap_coe, LocallySymmetricSpace.mk_def]

/-- For open `K`, the classes `[x, a]_K` and `[y, b]_K` lie in the same connected component of
`Sh_K(G, X)` exactly when `b = q a k` with `k ∈ K` and `q ∈ G(ℚ)` carrying the connected component
of `x` to that of `y`. -/
theorem connectedComponents_mk_eq_mk_iff (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    {x y : D.Point} {a b : D.FiniteAdelicPoints} :
    (LocallySymmetricSpace.mk K x a : ConnectedComponents (AnalyticPoints D K)) =
        LocallySymmetricSpace.mk K y b ↔
      ∃ q : D.RationalPoints, ∃ k ∈ K,
        (y : ConnectedComponents D.Point) = q • (x : ConnectedComponents D.Point) ∧
          b = q • a * k := by
  have := discreteTopology_componentClasses hK
  rw [← BalancedProduct.componentClass_eq_componentClass_iff, componentClass_mk, componentClass_mk,
    BalancedProduct.mk_coe_eq_mk_coe_iff]

/-- **The set of connected components of `Sh_K(G, X)`** is `G(ℚ)\(π₀(X) × G(𝔸_f)/K)`, for open
`K`. -/
def connectedComponentsEquiv (hK : IsOpen (K : Set D.FiniteAdelicPoints)) :
    ConnectedComponents (AnalyticPoints D K) ≃ ComponentClasses D K :=
  have := discreteTopology_componentClasses hK
  BalancedProduct.connectedComponentsEquiv

/-- The component of `s` corresponds to the class of `s`. -/
@[simp]
theorem connectedComponentsEquiv_coe (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (s : AnalyticPoints D K) :
    connectedComponentsEquiv hK s = BalancedProduct.componentClass s :=
  have := discreteTopology_componentClasses hK
  BalancedProduct.connectedComponentsEquiv_coe s

/-- The class `[x, a]` corresponds to the component of `[x, a]_K`. -/
@[simp]
theorem connectedComponentsEquiv_symm_mk (hK : IsOpen (K : Set D.FiniteAdelicPoints)) (x : D.Point)
    (a : D.FiniteAdelicPoints) :
    (connectedComponentsEquiv hK).symm
        (.mk _ (x : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints ⧸ K)) =
      LocallySymmetricSpace.mk K x a := by
  rw [Equiv.symm_apply_eq, connectedComponentsEquiv_coe, componentClass_mk]

/-- If `G(ℚ)\G(𝔸_f)/K` is finite, `Sh_K(G, X)` has finitely many connected components, because `X`
has finitely many. -/
instance finite_connectedComponents [Finite (AdelicPoints.ClassSet K)] :
    Finite (ConnectedComponents (AnalyticPoints D K)) := by
  have := Finite.of_equiv _ (AdelicPoints.doubleCosetEquivOrbitRelQuotient K)
  exact BalancedProduct.finite_connectedComponents

/-! ### The decomposition -/

section Family

variable {ι : Type*}

/-- **The decomposition of the analytic points into connected components.** Let `K` be open and let
`(c i, a i)` represent the classes in `G(ℚ)\(π₀(X) × G(𝔸_f)/K)`. The maps `[x] ↦ [x, a i]_K` form
a homeomorphism from the disjoint union of the quotients `Γ_i\(c i)`, where `Γ_i` is the stabilizer
of `c i` in `G(ℚ) ∩ a_i K a_i⁻¹`, onto `Sh_K(G, X)`. -/
def sigmaComponentHomeomorph (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ι → ConnectedComponents D.Point) (a : ι → D.FiniteAdelicPoints)
    (h : Function.Bijective fun i ↦
      (.mk _ (c i) (a i : D.FiniteAdelicPoints ⧸ K) : ComponentClasses D K)) :
    (Σ i, orbitRel.Quotient (stabilizer (AdelicPoints.levelArithmetic (a i) K) (c i))
      ((c i).toSubMulAction (AdelicPoints.levelArithmetic (a i) K))) ≃ₜ AnalyticPoints D K :=
  have := QuotientGroup.discreteTopology hK
  (Homeomorph.sigmaCongrRight fun i ↦
    orbitRelQuotientHomeomorphOfEq (AdelicPoints.stabilizer_mk (a i) K).symm (c i)).trans <|
      BalancedProduct.sigmaComponentHomeomorph c (fun i ↦ (a i : D.FiniteAdelicPoints ⧸ K)) h

/-- On the piece of `i` the decomposition is the map `Γ_i\(c i) → Sh_K(G, X)`. -/
theorem sigmaComponentHomeomorph_apply (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ι → ConnectedComponents D.Point) (a : ι → D.FiniteAdelicPoints)
    (h : Function.Bijective fun i ↦
      (.mk _ (c i) (a i : D.FiniteAdelicPoints ⧸ K) : ComponentClasses D K)) (i : ι)
    (x : orbitRel.Quotient (stabilizer (AdelicPoints.levelArithmetic (a i) K) (c i))
      ((c i).toSubMulAction (AdelicPoints.levelArithmetic (a i) K))) :
    sigmaComponentHomeomorph hK c a h ⟨i, x⟩ = componentMap K (c i) (a i) x := by
  have := QuotientGroup.discreteTopology hK
  rw [componentMap_eq, Function.comp_apply]
  -- By definition this is the decomposition of the balanced product, with the pieces identified.
  exact (Homeomorph.trans_apply ..).trans <|
    (congrArg _ (Homeomorph.sigmaCongrRight_apply ..)).trans
      (BalancedProduct.sigmaComponentHomeomorph_apply c _ h i _)

/-- The decomposition sends the orbit of `x` in the piece of `i` to `[x, a i]_K`. -/
@[simp]
theorem sigmaComponentHomeomorph_mk (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ι → ConnectedComponents D.Point) (a : ι → D.FiniteAdelicPoints)
    (h : Function.Bijective fun i ↦
      (.mk _ (c i) (a i : D.FiniteAdelicPoints ⧸ K) : ComponentClasses D K)) (i : ι)
    (x : (c i).toSubMulAction (AdelicPoints.levelArithmetic (a i) K)) :
    sigmaComponentHomeomorph hK c a h ⟨i, Quotient.mk _ x⟩ =
      LocallySymmetricSpace.mk K (x : D.Point) (a i) :=
  (sigmaComponentHomeomorph_apply hK c a h i _).trans (componentMap_mk (c i) (a i) x)

end Family

/-! ### The decomposition for a fixed component -/

variable (K) in
/-- The double cosets `G(ℚ)₊\G(𝔸_f)/K`, where `G(ℚ)₊` is the stabilizer in `G(ℚ)` of the connected
component `c` of `X`. -/
abbrev ComponentDoubleCosets (c : ConnectedComponents D.Point) : Type :=
  DoubleCoset.Quotient (((AdelicPoints.finiteDiagonal ℤ ℚ D.G.obj.obj).domRestrict
    (stabilizer D.RationalPoints c)).range : Set D.FiniteAdelicPoints) K

/-- If `G(ℚ)\G(𝔸_f)/K` is finite, so is `G(ℚ)₊\G(𝔸_f)/K`, because `X` has finitely many connected
components. -/
instance finite_componentDoubleCosets [Finite (AdelicPoints.ClassSet K)]
    (c : ConnectedComponents D.Point) : Finite (ComponentDoubleCosets K c) :=
  have := Finite.of_equiv _ (AdelicPoints.doubleCosetEquivOrbitRelQuotient K)
  .of_equiv _ (AdelicPoints.doubleCosetSubgroupEquivOrbitRelQuotient K _).symm

variable [IsPretransitive D.RationalPoints (ConnectedComponents D.Point)]

/-- If `G(ℚ)` permutes the connected components of `X` transitively, every class in
`G(ℚ)\(π₀(X) × G(𝔸_f)/K)` is represented by a pair with first entry `c`, and the double coset of
`a` in `G(ℚ)₊\G(𝔸_f)/K` corresponds to the class `[c, a]`. -/
def componentDoubleCosetsEquiv (c : ConnectedComponents D.Point) :
    ComponentDoubleCosets K c ≃ ComponentClasses D K :=
  (AdelicPoints.doubleCosetSubgroupEquivOrbitRelQuotient K _).trans <|
    (TauCeti.MulAction.orbitRelQuotientStabilizerEquiv c).trans <|
      TauCeti.MulAction.orbitRelQuotientProdComm _ _ _

/-- The double coset of `a` corresponds to the class `[c, a]`. -/
@[simp]
theorem componentDoubleCosetsEquiv_mk (c : ConnectedComponents D.Point)
    (a : D.FiniteAdelicPoints) :
    componentDoubleCosetsEquiv c (DoubleCoset.mk _ K a) =
      .mk _ c (a : D.FiniteAdelicPoints ⧸ K) := by
  rw [componentDoubleCosetsEquiv, Equiv.trans_apply, Equiv.trans_apply,
    AdelicPoints.doubleCosetSubgroupEquivOrbitRelQuotient_mk,
    TauCeti.MulAction.orbitRelQuotientStabilizerEquiv_mk]
  exact TauCeti.MulAction.orbitRelQuotientProdComm_mk _

/-- The class `[c, a]` corresponds to the double coset of `a`. -/
@[simp]
theorem componentDoubleCosetsEquiv_symm_mk (c : ConnectedComponents D.Point)
    (a : D.FiniteAdelicPoints) :
    (componentDoubleCosetsEquiv c).symm (.mk _ c (a : D.FiniteAdelicPoints ⧸ K)) =
      DoubleCoset.mk _ K a := by
  rw [Equiv.symm_apply_eq, componentDoubleCosetsEquiv_mk]

/-- For open `K`, if `G(ℚ)` permutes the connected components of `X` transitively, the connected
components of `Sh_K(G, X)` correspond to the double cosets `G(ℚ)₊\G(𝔸_f)/K`. -/
def connectedComponentsEquivComponentDoubleCosets (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ConnectedComponents D.Point) :
    ConnectedComponents (AnalyticPoints D K) ≃ ComponentDoubleCosets K c :=
  (connectedComponentsEquiv hK).trans (componentDoubleCosetsEquiv c).symm

/-- For `x` in the component `c`, the component of `[x, a]_K` corresponds to the double coset of
`a`. -/
@[simp]
theorem connectedComponentsEquivComponentDoubleCosets_mk
    (hK : IsOpen (K : Set D.FiniteAdelicPoints)) (x : D.Point) (a : D.FiniteAdelicPoints) :
    connectedComponentsEquivComponentDoubleCosets hK (x : ConnectedComponents D.Point)
        (LocallySymmetricSpace.mk K x a) =
      DoubleCoset.mk _ K a := by
  rw [connectedComponentsEquivComponentDoubleCosets, Equiv.trans_apply, Equiv.symm_apply_eq,
    connectedComponentsEquiv_coe, componentClass_mk, componentDoubleCosetsEquiv_mk]

/-- For `x` in the component `c`, the double coset of `a` corresponds to the component of
`[x, a]_K`. -/
@[simp]
theorem connectedComponentsEquivComponentDoubleCosets_symm_mk
    (hK : IsOpen (K : Set D.FiniteAdelicPoints)) (x : D.Point) (a : D.FiniteAdelicPoints) :
    (connectedComponentsEquivComponentDoubleCosets hK (x : ConnectedComponents D.Point)).symm
      (DoubleCoset.mk _ K a) = LocallySymmetricSpace.mk K x a := by
  rw [Equiv.symm_apply_eq, connectedComponentsEquivComponentDoubleCosets_mk]

/-- **The decomposition of the analytic points along one component of `X`.** Let `K` be open, let
`G(ℚ)` permute the connected components of `X` transitively, and let `c` be one of them. If `rep d`
represents the double coset `d ∈ G(ℚ)₊\G(𝔸_f)/K`, the maps `[x] ↦ [x, rep d]_K` form a
homeomorphism from the disjoint union of the quotients `Γ_d\c`, where
`Γ_d = G(ℚ)₊ ∩ (rep d) K (rep d)⁻¹`, onto `Sh_K(G, X)`. -/
def componentDecomposition (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ConnectedComponents D.Point) (rep : ComponentDoubleCosets K c → D.FiniteAdelicPoints)
    (hrep : ∀ d, DoubleCoset.mk _ K (rep d) = d) :
    (Σ d, orbitRel.Quotient (stabilizer (AdelicPoints.levelArithmetic (rep d) K) c)
      (c.toSubMulAction (AdelicPoints.levelArithmetic (rep d) K))) ≃ₜ AnalyticPoints D K :=
  sigmaComponentHomeomorph hK (fun _ ↦ c) rep <| by
    convert (componentDoubleCosetsEquiv (K := K) c).bijective using 2 with d
    rw [← componentDoubleCosetsEquiv_mk, hrep]

/-- On the piece of `d` the decomposition is the map `Γ_d\c → Sh_K(G, X)`. -/
theorem componentDecomposition_apply (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ConnectedComponents D.Point) (rep : ComponentDoubleCosets K c → D.FiniteAdelicPoints)
    (hrep : ∀ d, DoubleCoset.mk _ K (rep d) = d) (d : ComponentDoubleCosets K c)
    (x : orbitRel.Quotient (stabilizer (AdelicPoints.levelArithmetic (rep d) K) c)
      (c.toSubMulAction (AdelicPoints.levelArithmetic (rep d) K))) :
    componentDecomposition hK c rep hrep ⟨d, x⟩ = componentMap K c (rep d) x :=
  sigmaComponentHomeomorph_apply hK (fun _ ↦ c) rep _ d x

/-- The decomposition sends the orbit of `x` in the piece of `d` to `[x, rep d]_K`. -/
@[simp]
theorem componentDecomposition_mk (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ConnectedComponents D.Point) (rep : ComponentDoubleCosets K c → D.FiniteAdelicPoints)
    (hrep : ∀ d, DoubleCoset.mk _ K (rep d) = d) (d : ComponentDoubleCosets K c)
    (x : c.toSubMulAction (AdelicPoints.levelArithmetic (rep d) K)) :
    componentDecomposition hK c rep hrep ⟨d, Quotient.mk _ x⟩ =
      LocallySymmetricSpace.mk K (x : D.Point) (rep d) :=
  (componentDecomposition_apply hK c rep hrep d _).trans (componentMap_mk c (rep d) x)

end

end TauCeti.Shimura.AnalyticPoints
