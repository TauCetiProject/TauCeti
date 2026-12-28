/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.DoubleCosetFiber
public import TauCeti.Geometry.Shimura.ShimuraData.Component
public import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Algebra.GroupAction.DiagonalOrbits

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

The statements are about topological spaces. No complex structure is involved.

## Main definitions

* `TauCeti.Shimura.AnalyticPoints.ComponentClasses D K`: the set `G(ℚ)\(π₀(X) × G(𝔸_f)/K)`.
* `TauCeti.Shimura.AnalyticPoints.componentMap K c a`: the map `Γ\c → Sh_K(G, X)`,
  `[x] ↦ [x, a]_K`.
* `TauCeti.Shimura.AnalyticPoints.connectedComponentsEquiv`: the bijection
  `π₀(Sh_K(G, X)) ≃ G(ℚ)\(π₀(X) × G(𝔸_f)/K)`.
* `TauCeti.Shimura.AnalyticPoints.sigmaComponentHomeomorph`: the decomposition of `Sh_K(G, X)` into
  connected components, for representatives `(c i, a i)` of the classes.
* `TauCeti.Shimura.AnalyticPoints.componentDecomposition`: the decomposition along one component of
  `X`, when `G(ℚ)` permutes the components transitively.
* `TauCeti.Shimura.AnalyticPoints.connectedComponentsEquivDoubleCosets`: the bijection
  `π₀(Sh_K(G, X)) ≃ G(ℚ)₊\G(𝔸_f)/K` in that case.

## Main results

* `TauCeti.Shimura.AnalyticPoints.isOpenEmbedding_componentMap` and
  `TauCeti.Shimura.AnalyticPoints.range_componentMap_coe`: `Γ\c` is an open subspace of
  `Sh_K(G, X)`, and it is a connected component.
* `TauCeti.Shimura.AnalyticPoints.connectedComponents_mk_eq_mk_iff`: when `[x, a]_K` and `[y, b]_K`
  lie in the same component.
* `TauCeti.Shimura.AnalyticPoints.componentMap_smul_smul_mul`: change of representatives.
* `TauCeti.Shimura.AnalyticPoints.finite_connectedComponents` and
  `TauCeti.Shimura.AnalyticPoints.finite_componentDoubleCosets`: if `G(ℚ)\G(𝔸_f)/K` is finite, so
  are `π₀(Sh_K(G, X))` and `G(ℚ)₊\G(𝔸_f)/K`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemmas 5.11–5.13,
  pp. 56–57.
-/

public section

open MulAction Set Topology

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.AnalyticPoints

noncomputable section

variable {D : PureDatum} {K : Subgroup D.FiniteAdelicPoints}

/-! ### The class of a component -/

variable (D K) in
/-- The classes `[c, a]` of a connected component `c` of `X` and a coset `a K`, up to the diagonal
action of `G(ℚ)`: the orbit space `G(ℚ)\(π₀(X) × G(𝔸_f)/K)`. -/
abbrev ComponentClasses : Type :=
  BalancedProduct D.RationalPoints (ConnectedComponents D.Point) (D.FiniteAdelicPoints ⧸ K)

/-- Two classes `[c, a]` and `[d, b]` agree exactly when `d = q c` and `b = q a k` for some
`q ∈ G(ℚ)` and `k ∈ K`. -/
theorem componentClasses_mk_eq_mk_iff {c d : ConnectedComponents D.Point}
    {a b : D.FiniteAdelicPoints} :
    (BalancedProduct.mk _ c (a : D.FiniteAdelicPoints ⧸ K) : ComponentClasses D K) =
        BalancedProduct.mk _ d (b : D.FiniteAdelicPoints ⧸ K) ↔
      ∃ q : D.RationalPoints, ∃ k ∈ K, d = q • c ∧ b = q • a * k := by
  rw [eq_comm, BalancedProduct.mk_eq_mk_iff]
  refine exists_congr fun q ↦ ?_
  rw [AdelicPoints.rational_smul_mk, QuotientGroup.eq, ← AdelicPoints.rational_smul_def]
  exact ⟨fun ⟨hc, hk⟩ ↦ ⟨_, hk, hc.symm, (mul_inv_cancel_left _ _).symm⟩, by
    rintro ⟨k, hk, rfl, rfl⟩
    exact ⟨rfl, by rwa [inv_mul_cancel_left]⟩⟩

/-- The projection `Sh_K(G, X) → G(ℚ)\(π₀(X) × G(𝔸_f)/K)` sending `[x, a]_K` to the class of the
connected component of `x` and the coset of `a`. -/
def componentClass : AnalyticPoints D K → ComponentClasses D K :=
  lift (fun x a ↦ .mk _ (x : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints ⧸ K))
    fun q x _ k hk ↦ (componentClasses_mk_eq_mk_iff.2
      ⟨q, k, hk, (ConnectedComponents.smul_mk q x).symm, rfl⟩).symm

/-- The class `[x, a]_K` maps to the class of the component of `x` and the coset of `a`. -/
@[simp]
theorem componentClass_mk (x : D.Point) (a : D.FiniteAdelicPoints) :
    componentClass (mk K x a) =
      .mk _ (x : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints ⧸ K) :=
  lift_mk ..

/-- Every class `[c, a]` is attained. -/
theorem componentClass_surjective : Function.Surjective (componentClass (D := D) (K := K)) := by
  rintro ⟨⟨x⟩, ⟨a⟩⟩
  exact ⟨mk K x a, componentClass_mk x a⟩

/-! ### The quotients of the components by level subgroups -/

variable (K) in
/-- For a connected component `c` of `X` and `a ∈ G(𝔸_f)`, the map `Γ\c → Sh_K(G, X)`,
`[x] ↦ [x, a]_K`, where `Γ` is the stabilizer of `c` in `Γ_a = G(ℚ) ∩ a K a⁻¹`. -/
def componentMap (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints) :
    orbitRel.Quotient (stabilizer (AdelicPoints.levelArithmetic a K) c)
      (c.toSubMulAction (AdelicPoints.levelArithmetic a K)) → AnalyticPoints D K :=
  fiberMap K a ∘ (c.toSubMulAction (AdelicPoints.levelArithmetic a K)).orbitRelQuotientMap

/-- The map `Γ\c → Sh_K(G, X)` sends the orbit of `x` to `[x, a]_K`. -/
@[simp]
theorem componentMap_mk (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints)
    (x : c.toSubMulAction (AdelicPoints.levelArithmetic a K)) :
    componentMap K c a (Quotient.mk _ x) = mk K (x : D.Point) a := by
  rw [componentMap, Function.comp_apply, SubMulAction.orbitRelQuotientMap_mk, fiberMap_mk]

/-- **Change of representatives.** For `q ∈ G(ℚ)` and `k ∈ K`, the pieces of `Sh_K(G, X)` attached
to `(c, a)` and to `(q c, q a k)` correspond by `[x] ↦ [q x]`. -/
theorem componentMap_smul_smul_mul (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints)
    (q : D.RationalPoints) {k : D.FiniteAdelicPoints} (hk : k ∈ K)
    (x : c.toSubMulAction (AdelicPoints.levelArithmetic a K)) :
    componentMap K (q • c) (q • a * k) (Quotient.mk _ ⟨q • (x : D.Point),
      ConnectedComponents.mem_toSubMulAction.2 (by
        rw [← ConnectedComponents.smul_mk, ConnectedComponents.mem_toSubMulAction.1 x.property])⟩) =
      componentMap K c a (Quotient.mk _ x) := by
  rw [componentMap_mk, componentMap_mk, mk_mul_of_mem _ _ hk, mk_smul_smul]

/-- The image of `Γ\c` in `Sh_K(G, X)` is the fibre over the class `[c, a]`. -/
theorem range_componentMap (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints) :
    range (componentMap K c a) =
      componentClass ⁻¹' {.mk _ c (a : D.FiniteAdelicPoints ⧸ K)} := by
  ext s
  cases s with | _ y b
  rw [mem_preimage, componentClass_mk, mem_singleton_iff, eq_comm, componentClasses_mk_eq_mk_iff]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    rw [componentMap_mk, mk_eq_mk_iff] at hz
    obtain ⟨q, k, hk, rfl, rfl⟩ := hz
    exact ⟨q, k, hk, by
      rw [← ConnectedComponents.smul_mk, ConnectedComponents.mem_toSubMulAction.1 x.property], rfl⟩
  · rintro ⟨q, k, hk, hy, rfl⟩
    refine ⟨Quotient.mk _ ⟨q⁻¹ • y, ?_⟩, ?_⟩
    · rw [ConnectedComponents.mem_toSubMulAction, ← ConnectedComponents.smul_mk, hy, inv_smul_smul]
    · rw [componentMap_mk, mk_mul_of_mem _ _ hk, ← mk_smul_smul q, smul_inv_smul]

/-- For open `K`, the quotient `Γ\c` is an open subspace of `Sh_K(G, X)`. -/
theorem isOpenEmbedding_componentMap (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints) :
    IsOpenEmbedding (componentMap K c a) :=
  (isOpenEmbedding_fiberMap hK a).comp c.isOpenEmbedding_orbitRelQuotientMap_toSubMulAction

/-- For open `K`, the projection to the classes of components is locally constant. -/
theorem isLocallyConstant_componentClass (hK : IsOpen (K : Set D.FiniteAdelicPoints)) :
    IsLocallyConstant (componentClass (D := D) (K := K)) := by
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun z ↦ ?_
  obtain ⟨c, a⟩ := z
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  exact range_componentMap c a ▸ (isOpenEmbedding_componentMap hK c a).isOpen_range

/-! ### The connected components -/

/-- **The connected components of `Sh_K(G, X)`.** For open `K`, the connected component of
`[x, a]_K` is the image of the quotient `Γ\c` of the connected component `c` of `x`. -/
theorem range_componentMap_coe (hK : IsOpen (K : Set D.FiniteAdelicPoints)) (x : D.Point)
    (a : D.FiniteAdelicPoints) :
    range (componentMap K (x : ConnectedComponents D.Point) a) = connectedComponent (mk K x a) := by
  refine IsPreconnected.eq_connectedComponent_of_isClopen
    (isPreconnected_range (isOpenEmbedding_componentMap hK _ a).continuous) ?_
    ⟨Quotient.mk _ ⟨x, ConnectedComponents.mem_toSubMulAction.2 rfl⟩, componentMap_mk _ a _⟩
  rw [range_componentMap]
  exact (isLocallyConstant_componentClass hK).isClopen_fiber _

/-- For open `K`, two points of `Sh_K(G, X)` lie in the same connected component exactly when they
have the same class in `G(ℚ)\(π₀(X) × G(𝔸_f)/K)`. -/
theorem componentClass_eq_componentClass_iff (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    {s t : AnalyticPoints D K} :
    componentClass s = componentClass t ↔
      (s : ConnectedComponents (AnalyticPoints D K)) = t := by
  cases t with | _ y b
  rw [ConnectedComponents.coe_eq_coe', ← range_componentMap_coe hK, range_componentMap,
    mem_preimage, mem_singleton_iff, componentClass_mk]

/-- For open `K`, the classes `[x, a]_K` and `[y, b]_K` lie in the same connected component of
`Sh_K(G, X)` exactly when `b = q a k` with `k ∈ K` and `q ∈ G(ℚ)` carrying the connected component
of `x` to that of `y`. -/
theorem connectedComponents_mk_eq_mk_iff (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    {x y : D.Point} {a b : D.FiniteAdelicPoints} :
    (mk K x a : ConnectedComponents (AnalyticPoints D K)) = mk K y b ↔
      ∃ q : D.RationalPoints, ∃ k ∈ K,
        (y : ConnectedComponents D.Point) = q • (x : ConnectedComponents D.Point) ∧
          b = q • a * k := by
  rw [← componentClass_eq_componentClass_iff hK, componentClass_mk, componentClass_mk,
    componentClasses_mk_eq_mk_iff]

/-- **The set of connected components of `Sh_K(G, X)`** is `G(ℚ)\(π₀(X) × G(𝔸_f)/K)`, for open
`K`. -/
def connectedComponentsEquiv (hK : IsOpen (K : Set D.FiniteAdelicPoints)) :
    ConnectedComponents (AnalyticPoints D K) ≃ ComponentClasses D K :=
  .ofBijective
    (Quotient.lift componentClass fun _ _ h ↦
      (componentClass_eq_componentClass_iff hK).2 (Quotient.sound h))
    ⟨by rintro ⟨s⟩ ⟨t⟩ h; exact (componentClass_eq_componentClass_iff hK).1 h,
      Quotient.lift_surjective _ _ componentClass_surjective⟩

/-- The component of `s` corresponds to the class of `s`. -/
@[simp]
theorem connectedComponentsEquiv_coe (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (s : AnalyticPoints D K) : connectedComponentsEquiv hK s = componentClass s :=
  (rfl)

/-- The class `[x, a]` corresponds to the component of `[x, a]_K`. -/
@[simp]
theorem connectedComponentsEquiv_symm_mk (hK : IsOpen (K : Set D.FiniteAdelicPoints)) (x : D.Point)
    (a : D.FiniteAdelicPoints) :
    (connectedComponentsEquiv hK).symm
        (.mk _ (x : ConnectedComponents D.Point) (a : D.FiniteAdelicPoints ⧸ K)) = mk K x a := by
  rw [Equiv.symm_apply_eq, connectedComponentsEquiv_coe, componentClass_mk]

/-- If `G(ℚ)\G(𝔸_f)/K` is finite and `K` is open, `Sh_K(G, X)` has finitely many connected
components. -/
theorem finite_connectedComponents [Finite (DoubleCosets D K)]
    (hK : IsOpen (K : Set D.FiniteAdelicPoints)) :
    Finite (ConnectedComponents (AnalyticPoints D K)) :=
  have := Finite.of_equiv _ (AdelicPoints.doubleCosetEquivOrbitRelQuotient K)
  .of_equiv _ (connectedComponentsEquiv hK).symm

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
  Equiv.toHomeomorphOfContinuousOpen
    (.ofBijective (fun x ↦ componentMap K (c x.1) (a x.1) x.2) <| by
      have hclass (i) (x) : componentClass (componentMap K (c i) (a i) x) =
          .mk _ (c i) (a i : D.FiniteAdelicPoints ⧸ K) :=
        (range_componentMap (c i) (a i)).le ⟨x, rfl⟩
      constructor
      · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
        obtain rfl : i = j :=
          h.1 ((hclass i x).symm.trans ((congrArg componentClass hxy).trans (hclass j y)))
        exact congrArg _ ((isOpenEmbedding_componentMap hK _ _).injective hxy)
      · intro s
        obtain ⟨i, hi⟩ := h.2 (componentClass s)
        obtain ⟨x, hx⟩ := (range_componentMap (c i) (a i)).ge hi.symm
        exact ⟨⟨i, x⟩, hx⟩)
    (continuous_sigma fun i ↦ (isOpenEmbedding_componentMap hK (c i) (a i)).continuous)
    (isOpenMap_sigma.2 fun i ↦ (isOpenEmbedding_componentMap hK (c i) (a i)).isOpenMap)

/-- On the piece of `i` the decomposition is the map `Γ_i\(c i) → Sh_K(G, X)`. -/
theorem sigmaComponentHomeomorph_apply (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ι → ConnectedComponents D.Point) (a : ι → D.FiniteAdelicPoints)
    (h : Function.Bijective fun i ↦
      (.mk _ (c i) (a i : D.FiniteAdelicPoints ⧸ K) : ComponentClasses D K)) (i : ι)
    (x : orbitRel.Quotient (stabilizer (AdelicPoints.levelArithmetic (a i) K) (c i))
      ((c i).toSubMulAction (AdelicPoints.levelArithmetic (a i) K))) :
    sigmaComponentHomeomorph hK c a h ⟨i, x⟩ = componentMap K (c i) (a i) x :=
  (rfl)

/-- The decomposition sends the orbit of `x` in the piece of `i` to `[x, a i]_K`. -/
@[simp]
theorem sigmaComponentHomeomorph_mk (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ι → ConnectedComponents D.Point) (a : ι → D.FiniteAdelicPoints)
    (h : Function.Bijective fun i ↦
      (.mk _ (c i) (a i : D.FiniteAdelicPoints ⧸ K) : ComponentClasses D K)) (i : ι)
    (x : (c i).toSubMulAction (AdelicPoints.levelArithmetic (a i) K)) :
    sigmaComponentHomeomorph hK c a h ⟨i, Quotient.mk _ x⟩ = mk K (x : D.Point) (a i) :=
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
instance finite_componentDoubleCosets [Finite (DoubleCosets D K)]
    (c : ConnectedComponents D.Point) : Finite (ComponentDoubleCosets K c) :=
  have := Finite.of_equiv _ (AdelicPoints.doubleCosetEquivOrbitRelQuotient K)
  have := Finite.of_equiv (ComponentClasses D K) (TauCeti.MulAction.orbitRelQuotientProdComm _ _ _)
  have := Finite.of_injective _ (TauCeti.MulAction.orbitRelQuotientStabilizerMap_injective
    (G := D.RationalPoints) (X := D.FiniteAdelicPoints ⧸ K) c)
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
theorem componentDoubleCosetsEquiv_mk (c : ConnectedComponents D.Point)
    (a : D.FiniteAdelicPoints) :
    componentDoubleCosetsEquiv c (DoubleCoset.mk _ K a) =
      .mk _ c (a : D.FiniteAdelicPoints ⧸ K) := by
  rw [componentDoubleCosetsEquiv, Equiv.trans_apply, Equiv.trans_apply,
    AdelicPoints.doubleCosetSubgroupEquivOrbitRelQuotient_mk,
    TauCeti.MulAction.orbitRelQuotientStabilizerEquiv_mk]
  exact TauCeti.MulAction.orbitRelQuotientProdComm_mk _

/-- For open `K`, if `G(ℚ)` permutes the connected components of `X` transitively, the connected
components of `Sh_K(G, X)` correspond to the double cosets `G(ℚ)₊\G(𝔸_f)/K`. -/
def connectedComponentsEquivDoubleCosets (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (c : ConnectedComponents D.Point) :
    ConnectedComponents (AnalyticPoints D K) ≃ ComponentDoubleCosets K c :=
  (connectedComponentsEquiv hK).trans (componentDoubleCosetsEquiv c).symm

/-- For `x` in the component `c`, the component of `[x, a]_K` corresponds to the double coset of
`a`. -/
theorem connectedComponentsEquivDoubleCosets_mk (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (x : D.Point) (a : D.FiniteAdelicPoints) :
    connectedComponentsEquivDoubleCosets hK (x : ConnectedComponents D.Point) (mk K x a) =
      DoubleCoset.mk _ K a := by
  rw [connectedComponentsEquivDoubleCosets, Equiv.trans_apply, Equiv.symm_apply_eq,
    connectedComponentsEquiv_coe, componentClass_mk, componentDoubleCosetsEquiv_mk]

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
    componentDecomposition hK c rep hrep ⟨d, Quotient.mk _ x⟩ = mk K (x : D.Point) (rep d) :=
  (componentDecomposition_apply hK c rep hrep d _).trans (componentMap_mk c (rep d) x)

end

end TauCeti.Shimura.AnalyticPoints
