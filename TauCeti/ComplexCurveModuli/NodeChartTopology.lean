/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The topology of the local node chart `xy = s(b)`

This file supplies the topological interface for the local model of a node in a family of
curves, as required by `ComplexCurveModuli` Layer 2 (§ "restricted analytic nodal families and
the local algebra of nodes"). For a base `B` and a function `s : B → ℂ`, the node chart is the
hypersurface

`NodeChart B s = {(b, x, y) ∈ B × ℂ × ℂ | x * y = s b}`,

with its projection to the base, its fibre `NodeFiber s b` (`x * y = s b`), base change of the
chart along a continuous map `f : C → B`, the two branches over a zero of `s`, and the universal
property of the topological fibre product.

## Main results

* `TauCeti.ComplexCurveModuli.NodeChart`, `nodeProjection`, `continuous_nodeProjection`,
  `isClosed_nodeEquation`.
* `TauCeti.ComplexCurveModuli.NodeFiber`, `nodeFiberEquiv`.
* `TauCeti.ComplexCurveModuli.NodePullback`, `nodePullbackHomeomorph`, `nodePullbackEquiv`.
* `TauCeti.ComplexCurveModuli.leftNodeBranch`, `rightNodeBranch`,
  `centralNodeBranches_cover`, `centralNodeBranches_inter`.
* `TauCeti.ComplexCurveModuli.nodePullbackLift`, `continuous_nodePullbackLift`,
  `nodePullbackLift_unique`.

The analytic structure on the node chart (its structure sheaf, stalks and reducedness) is
developed separately in `TauCeti.Geometry.ComplexAnalyticSpace.NodeChart`; this file uses only
the underlying topological space of the chart.
-/

public section

noncomputable section

open Topology Set

namespace TauCeti.ComplexCurveModuli

/-- The underlying points of the node chart `xy = s(b)` over a base `B`: the points
`(b, x, y) ∈ B × ℂ × ℂ` with `x * y = s b`. -/
abbrev NodeChart (B : Type*) [TopologicalSpace B] (s : B → ℂ) :=
  {p : B × (ℂ × ℂ) // p.2.1 * p.2.2 = s p.1}

/-- Projection of the node chart to its base. -/
def nodeProjection {B : Type*} [TopologicalSpace B] {s : B → ℂ} (p : NodeChart B s) : B :=
  p.val.1

/-- The projection of the node chart to its base, as a function equality. -/
@[simp]
theorem nodeProjection_apply {B : Type*} [TopologicalSpace B] {s : B → ℂ}
    (p : NodeChart B s) : nodeProjection p = p.val.1 :=
  (rfl)

/-- The projection of the node chart to its base is continuous. -/
theorem continuous_nodeProjection {B : Type*} [TopologicalSpace B] {s : B → ℂ} :
    Continuous (@nodeProjection B _ s) :=
  continuous_fst.comp continuous_subtypeVal

/-- The equation defining `NodeChart` is closed when `s` is continuous (the target `ℂ` is
Hausdorff). -/
theorem isClosed_nodeEquation {B : Type*} [TopologicalSpace B]
    {s : B → ℂ} (hs : Continuous s) :
    IsClosed {p : B × (ℂ × ℂ) | p.2.1 * p.2.2 = s p.1} := by
  have hxy : Continuous (fun p : B × (ℂ × ℂ) => p.2.1 * p.2.2) :=
    (continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd)
  have hbase : Continuous (fun p : B × (ℂ × ℂ) => s p.1) := hs.comp continuous_fst
  exact isClosed_eq hxy hbase

/-- The fibre of `NodeChart` over `b`: the plane curve `xy = s(b)`. -/
abbrev NodeFiber {B : Type*} [TopologicalSpace B] (s : B → ℂ) (b : B) :=
  {z : ℂ × ℂ // z.1 * z.2 = s b}

/-- The points of the node chart over `b` are the points of the plane curve `xy = s(b)`. -/
def nodeFiberEquiv {B : Type*} [TopologicalSpace B] {s : B → ℂ} (b : B) :
    {p : NodeChart B s // nodeProjection p = b} ≃ NodeFiber s b where
  toFun p := by
    rcases p with ⟨⟨⟨b', z⟩, hz⟩, hp⟩
    change b' = b at hp
    subst b'
    exact ⟨z, hz⟩
  invFun z := ⟨⟨(b, z.val), z.property⟩, rfl⟩
  left_inv p := by
    rcases p with ⟨⟨⟨b', z⟩, hz⟩, hp⟩
    change b' = b at hp
    subst b'
    rfl
  right_inv z := by
    rcases z with ⟨z, hz⟩
    rfl

/-- The topological fibre product of a base map `f : C → B` with the projection of the node chart
over `B`. -/
abbrev NodePullback {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    (s : B → ℂ) (f : C → B) :=
  {q : C × NodeChart B s // f q.1 = nodeProjection q.2}

private def nodePullbackToFun {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    {s : B → ℂ} (f : C → B) : NodePullback s f → NodeChart C (s ∘ f) :=
  fun q => by
    refine ⟨(q.val.1, q.val.2.val.2), ?_⟩
    have hb : f q.val.1 = q.val.2.val.1 := q.property
    have hz := q.val.2.property
    change q.val.2.val.2.1 * q.val.2.val.2.2 = s (q.val.2.val.1) at hz
    change q.val.2.val.2.1 * q.val.2.val.2.2 = s (f q.val.1)
    rw [← hb] at hz
    exact hz

private def nodePullbackInvFun {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    {s : B → ℂ} (f : C → B) : NodeChart C (s ∘ f) → NodePullback s f :=
  fun p => by
    refine ⟨(p.val.1, ⟨(f p.val.1, p.val.2), ?_⟩), rfl⟩
    change p.val.2.1 * p.val.2.2 = s (f p.val.1)
    simpa only [Function.comp_apply] using p.property

private theorem continuous_nodePullbackToFun {B C : Type*} [TopologicalSpace B]
    [TopologicalSpace C] {s : B → ℂ} (f : C → B) :
    Continuous (nodePullbackToFun (s := s) f) := by
    have hc : Continuous fun q : NodePullback s f => q.val.1 :=
      continuous_fst.comp continuous_subtypeVal
    have hz : Continuous fun q : NodePullback s f => q.val.2.val.2 :=
      continuous_snd.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))
    have hmem : ∀ q : NodePullback s f,
        ((q.val.1, q.val.2.val.2) : C × (ℂ × ℂ)) ∈
          {p : C × (ℂ × ℂ) | p.2.1 * p.2.2 = (s ∘ f) p.1} := by
      intro q
      have hb : f q.val.1 = q.val.2.val.1 := q.property
      have hz := q.val.2.property
      change q.val.2.val.2.1 * q.val.2.val.2.2 = s (q.val.2.val.1) at hz
      change q.val.2.val.2.1 * q.val.2.val.2.2 = s (f q.val.1)
      simpa [hb] using hz
    exact Continuous.subtype_mk (hc.prodMk hz) hmem

private theorem continuous_nodePullbackInvFun {B C : Type*} [TopologicalSpace B]
    [TopologicalSpace C] {s : B → ℂ} (f : C → B) (hf : Continuous f) :
    Continuous (nodePullbackInvFun (s := s) f) := by
    have hc : Continuous fun p : NodeChart C (s ∘ f) => p.val.1 :=
      continuous_fst.comp continuous_subtypeVal
    have hz : Continuous fun p : NodeChart C (s ∘ f) => p.val.2 :=
      continuous_snd.comp continuous_subtypeVal
    have hmem : ∀ p : NodeChart C (s ∘ f),
        ((f p.val.1, p.val.2) : B × (ℂ × ℂ)) ∈
          {p : B × (ℂ × ℂ) | p.2.1 * p.2.2 = s p.1} := by
      intro p
      change p.val.2.1 * p.val.2.2 = s (f p.val.1)
      simpa only [Function.comp_apply] using p.property
    have hnode : Continuous fun p : NodeChart C (s ∘ f) =>
        (⟨(f p.val.1, p.val.2), hmem p⟩ : NodeChart B s) :=
      Continuous.subtype_mk ((hf.comp hc).prodMk hz) hmem
    have hmem' : ∀ p : NodeChart C (s ∘ f),
        ((p.val.1, ⟨(f p.val.1, p.val.2), hmem p⟩) : C × NodeChart B s) ∈
          {q : C × NodeChart B s | f q.1 = nodeProjection q.2} := by
      intro p
      rfl
    exact Continuous.subtype_mk (hc.prodMk hnode) hmem'

/-- Base change of the node chart: the fibre product of a continuous `f : C → B` with the node
chart of `s` is homeomorphic to the node chart of `s ∘ f`. -/
def nodePullbackHomeomorph {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    {s : B → ℂ} (f : C → B) (hf : Continuous f) :
    NodePullback s f ≃ₜ NodeChart C (s ∘ f) where
  toFun := nodePullbackToFun f
  invFun := nodePullbackInvFun f
  left_inv q := by
    rcases q with ⟨⟨c, p⟩, hq⟩
    rcases p with ⟨⟨b, z⟩, hz⟩
    change f c = b at hq
    subst b
    rfl
  right_inv p := by
    rcases p with ⟨⟨c, z⟩, hz⟩
    rfl
  continuous_toFun := continuous_nodePullbackToFun f
  continuous_invFun := continuous_nodePullbackInvFun f hf

/-- The set-level pullback identification is the underlying equivalence of the homeomorphism. -/
abbrev nodePullbackEquiv {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    {s : B → ℂ} (f : C → B) (hf : Continuous f) : NodePullback s f ≃ NodeChart C (s ∘ f) :=
  (nodePullbackHomeomorph f hf).toEquiv

/-- The first branch of the fibre over `b`: its points on the axis `y = 0`. -/
def leftNodeBranch {B : Type*} [TopologicalSpace B] {s : B → ℂ} (b : B) :
    Set (NodeFiber s b) :=
  {z | z.val.2 = 0}

/-- The second branch of the fibre over `b`: its points on the axis `x = 0`. -/
def rightNodeBranch {B : Type*} [TopologicalSpace B] {s : B → ℂ} (b : B) :
    Set (NodeFiber s b) :=
  {z | z.val.1 = 0}

/-- Over a zero of the smoothing function, the two branches cover the fibre. -/
theorem centralNodeBranches_cover {B : Type*} [TopologicalSpace B] {s : B → ℂ}
    (b : B) (hs : s b = 0) :
    leftNodeBranch (s := s) b ∪ rightNodeBranch (s := s) b = Set.univ := by
  ext z
  simp only [Set.mem_union, leftNodeBranch, rightNodeBranch, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  have hz : z.val.1 * z.val.2 = 0 := z.property.trans hs
  rcases mul_eq_zero.mp hz with hx | hy
  · exact Or.inr hx
  · exact Or.inl hy

/-- The two branches meet only in the node `(0, 0)`. -/
theorem centralNodeBranches_inter {B : Type*} [TopologicalSpace B] {s : B → ℂ}
    (b : B) :
    leftNodeBranch (s := s) b ∩ rightNodeBranch (s := s) b =
      {z : NodeFiber s b | z.val = (0, 0)} := by
  ext z
  change (z.val.2 = 0 ∧ z.val.1 = 0) ↔ z.val = (0, 0)
  constructor
  · rintro ⟨hy, hx⟩
    exact Prod.ext hx hy
  · intro h
    constructor
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h

/-- Compatible maps to the two legs induce a map to the topological fibre product. -/
def nodePullbackLift {B C P : Type*} [TopologicalSpace B] [TopologicalSpace C]
    {s : B → ℂ} {f : C → B} (g : P → C) (h : P → NodeChart B s)
    (comm : ∀ p, f (g p) = nodeProjection (h p)) : P → NodePullback s f :=
  fun p => ⟨(g p, h p), comm p⟩

/-- The lift to the fibre product is the pair of its two components. -/
@[simp]
theorem nodePullbackLift_apply {B C P : Type*} [TopologicalSpace B] [TopologicalSpace C]
    {s : B → ℂ} {f : C → B} (g : P → C) (h : P → NodeChart B s)
    (comm : ∀ p, f (g p) = nodeProjection (h p)) (p : P) :
    nodePullbackLift g h comm p = ⟨(g p, h p), comm p⟩ :=
  (rfl)

/-- The induced map to the fibre product is continuous when its two components are. -/
theorem continuous_nodePullbackLift {B C P : Type*} [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace P] {s : B → ℂ} {f : C → B}
    {g : P → C} {h : P → NodeChart B s}
    (comm : ∀ p, f (g p) = nodeProjection (h p))
    (hg : Continuous g) (hh : Continuous h) :
    Continuous (nodePullbackLift g h comm) :=
  (hg.prodMk hh).subtype_mk _

/-- The induced map is the only map with the two given projections. -/
theorem nodePullbackLift_unique {B C P : Type*} [TopologicalSpace B] [TopologicalSpace C]
    {s : B → ℂ} {f : C → B} (g : P → C) (h : P → NodeChart B s)
    (comm : ∀ p, f (g p) = nodeProjection (h p))
    (q : P → NodePullback s f)
    (hfirst : ∀ p, (q p).val.1 = g p) (hsecond : ∀ p, (q p).val.2 = h p) :
    q = nodePullbackLift g h comm := by
  funext p
  apply Subtype.ext
  exact Prod.ext (hfirst p) (hsecond p)

end TauCeti.ComplexCurveModuli
