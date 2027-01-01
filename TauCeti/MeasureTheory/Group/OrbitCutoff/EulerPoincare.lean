/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitalIntegral
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Acyclic.Automorphism
import TauCeti.Topology.LocallyConstant.Lindelof

/-!
# Orbital integrals of the Euler–Poincaré function of a group acting on a tree

Let `G` act on a graph `X` through `ρ : G →* (X ≃g X)`, and let `v`, `w` be adjacent vertices. The
**Euler–Poincaré function** of the action at `(v, w)` is
`ζ(g) = N⁻¹ 1[g fixes v] - ½ (1[g fixes v and w] - 1[g swaps v and w])`,
with `N` the number of neighbours of `v`. For `PGL₂` over a local field acting on its tree,
Kottwitz's Euler–Poincaré function `f_EP` weights the stabilizer of a vertex by its inverse volume
and that of an edge by minus its inverse volume, with an additional sign at the elements inverting
the edge. There `ζ = vol(S) f_EP`, where `S` is the stabilizer of the oriented edge `(v, w)`. This
normalization needs no measure on `G`.

Throughout, `G` is a second countable topological group whose orbit maps on the vertices are locally
constant, `H` is a subgroup of the centralizer of `γ`, the measure `μ` on `G` is right invariant and
invariant under `H`, and the measure `ν` on `H` is invariant under inversion and has an orbit cutoff
on `G`, so that integrals over `H \ G` are defined.

Suppose that `G` is transitive on the oriented edges of `X`. The orbital integral of `ζ` at `γ`
counts, with the volumes of their orbits, the vertices and the edges which `γ` stabilizes. Fixed
vertices count positively, edges with both ends fixed negatively, and inverted edges positively,
since the midpoint of an inverted edge is an isolated fixed point. So up to a volume factor the
orbital integral is an Euler characteristic of the fixed points of `γ`. The count is organized by a
relation `P`, with `P a b` read as "`b` is the parent of `a`", for which every edge joins a vertex
to its parent. Suppose that `P` is invariant under `γ` and `H`, and that the stabilizer of `v` has
finite orbital measure. If every vertex has exactly one parent, the edges and vertices stabilized by
`γ` match, and the orbital integral vanishes. If the vertices in a set `O` have no parent and all
others exactly one, the fixed vertices in `O` remain.

When `X` is a tree and `γ` preserves a nonempty finite set of vertices, it fixes a vertex, which
serves as the root, or it inverts exactly one edge. In both cases the orbital integral, for a
subgroup `H` acting trivially on `X`, is the volume of the set of `x ∈ H \ G` that fix `v` and
`w`, if `v` has finitely many neighbours and the orbital measures of the sets of elements which fix
`v` and which swap `v` and `w` are finite.

## Main definitions

* `TauCeti.eulerPoincareFunction`: the Euler–Poincaré function of an action on a graph.

## Main results

* `TauCeti.integral_orbitalMeasure_eulerPoincareFunction_of_parent`: the orbital integral in the
  presence of an invariant parent relation.
* `TauCeti.integral_orbitalMeasure_eulerPoincareFunction_eq_zero`: it vanishes when each vertex has
  a parent.
* `TauCeti.integral_eulerPoincareFunction_eq_zero_of_measure_eq_top`: the integral is zero, by
  convention, if the stabilizer of `v` has infinite volume and `v` has at least three, but finitely
  many, neighbours.
* `TauCeti.cutoffMeasure_setOf_apply_eq`: the volume of the set of elements carrying `v` to a given
  vertex is that of the set of elements carrying `(v, w)` to a given oriented edge, times the number
  of neighbours of `v`.
* `TauCeti.integral_orbitalMeasure_eulerPoincareFunction_of_finite`: the value at an element
  preserving a nonempty finite set of vertices of a tree.

## References

* R. E. Kottwitz, *Tamagawa numbers*, Annals of Mathematics 127 (1988), 629–646, §2.
* J.-P. Serre, *Cohomologie des groupes discrets*, Annals of Mathematics Studies 70 (1971),
  77–169, §3.
-/

public section

open MeasureTheory Measure Set SimpleGraph

namespace TauCeti

variable {V G : Type*} {X : SimpleGraph V} [Group G] {ρ : G →* (X ≃g X)} {v w : V}

/-- The **Euler–Poincaré function** of an action `ρ` of `G` on a graph `X` at the vertices `v` and
`w`: the indicator function of the stabilizer of `v` divided by the number of neighbours of `v`,
minus half the difference of the indicator functions of the elements fixing `v` and `w` and of those
swapping them. For `PGL₂` over a local field acting on its tree this is `vol(S)` times the
Euler–Poincaré function of Kottwitz, with `S` the stabilizer of the oriented edge `(v, w)`. -/
noncomputable def eulerPoincareFunction (ρ : G →* (X ≃g X)) (v w : V) (g : G) : ℝ :=
  (Nat.card (X.neighborSet v) : ℝ)⁻¹ * {g | ρ g v = v}.indicator 1 g -
    2⁻¹ * ({g | ρ g v = v ∧ ρ g w = w}.indicator 1 g - {g | ρ g v = w ∧ ρ g w = v}.indicator 1 g)

theorem eulerPoincareFunction_def (ρ : G →* (X ≃g X)) (v w : V) (g : G) :
    eulerPoincareFunction ρ v w g =
      (Nat.card (X.neighborSet v) : ℝ)⁻¹ * {g | ρ g v = v}.indicator 1 g -
        2⁻¹ * ({g | ρ g v = v ∧ ρ g w = w}.indicator 1 g -
          {g | ρ g v = w ∧ ρ g w = v}.indicator 1 g) :=
  (rfl)

/-- The Euler–Poincaré function vanishes at an element which moves `v` neither to `v` nor to `w`. -/
theorem eulerPoincareFunction_eq_zero {g : G} (hv : ρ g v ≠ v) (hw : ρ g v ≠ w) :
    eulerPoincareFunction ρ v w g = 0 := by
  simp [eulerPoincareFunction_def, hv, hw]

/-- The Euler–Poincaré function is unchanged by left multiplication by an element which acts
trivially. -/
theorem eulerPoincareFunction_mul_left {z : G} (hz : ρ z = 1) (v w : V) (g : G) :
    eulerPoincareFunction ρ v w (z * g) = eulerPoincareFunction ρ v w g := by
  classical simp [eulerPoincareFunction_def, indicator_apply, hz]

/-- The Euler–Poincaré function is unchanged by right multiplication by an element which acts
trivially. -/
theorem eulerPoincareFunction_mul_right {z : G} (hz : ρ z = 1) (v w : V) (g : G) :
    eulerPoincareFunction ρ v w (g * z) = eulerPoincareFunction ρ v w g := by
  classical simp [eulerPoincareFunction_def, indicator_apply, hz]

/-- Conjugation by `x` carries the Euler–Poincaré function at `(v, w)` to that at the translates of
`v` and `w` by `x`. -/
theorem eulerPoincareFunction_conj (ρ : G →* (X ≃g X)) (v w : V) (x g : G) :
    eulerPoincareFunction ρ (ρ x v) (ρ x w) (x * g * x⁻¹) = eulerPoincareFunction ρ v w g := by
  classical
  simp [eulerPoincareFunction_def, indicator_apply, ← Nat.card_congr ((ρ x).mapNeighborSet v)]

section Topology

variable [TopologicalSpace G]

/-- If the orbit maps of the action are locally constant, a condition on the images of `v` and `w`
defines an open set. -/
theorem isOpen_setOf_apply_apply (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) (v w : V)
    (Q : V → V → Prop) : IsOpen {g | Q (ρ g v) (ρ g w)} :=
  ((hρ v).prodMk (hρ w)) {p | Q p.1 p.2}

/-- The Euler–Poincaré function is locally constant when the orbit maps of the action are. -/
theorem isLocallyConstant_eulerPoincareFunction (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x)
    (v w : V) : IsLocallyConstant (eulerPoincareFunction ρ v w) := by
  classical
  convert ((hρ v).prodMk (hρ w)).comp fun p : V × V ↦
    (Nat.card (X.neighborSet v) : ℝ)⁻¹ * (if p.1 = v then 1 else 0) -
      2⁻¹ * ((if p.1 = v ∧ p.2 = w then 1 else 0) - if p.1 = w ∧ p.2 = v then 1 else 0) using 1
  ext g
  simp [eulerPoincareFunction_def, indicator]

variable [MeasurableSpace G] [OpensMeasurableSpace G]

/-- The integral of the Euler–Poincaré function against a measure for which the stabilizer of `v`
and the set of elements swapping `v` and `w` have finite volume. -/
theorem integral_eulerPoincareFunction (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) (κ : Measure G)
    (hv : κ {g | ρ g v = v} ≠ ⊤) (hw : κ {g | ρ g v = w ∧ ρ g w = v} ≠ ⊤) :
    ∫ g, eulerPoincareFunction ρ v w g ∂κ =
      (Nat.card (X.neighborSet v) : ℝ)⁻¹ * κ.real {g | ρ g v = v} -
        2⁻¹ * (κ.real {g | ρ g v = v ∧ ρ g w = w} - κ.real {g | ρ g v = w ∧ ρ g w = v}) := by
  have h1 : MeasurableSet {g | ρ g v = v ∧ ρ g w = w} :=
    (isOpen_setOf_apply_apply hρ v w fun a b ↦ a = v ∧ b = w).measurableSet
  have h2 : MeasurableSet {g | ρ g v = w ∧ ρ g w = v} :=
    (isOpen_setOf_apply_apply hρ v w fun a b ↦ a = w ∧ b = v).measurableSet
  have h3 : MeasurableSet {g | ρ g v = v} :=
    ((hρ v).isOpen_fiber v).measurableSet
  have i1 : Integrable ({g | ρ g v = v ∧ ρ g w = w}.indicator (1 : G → ℝ)) κ :=
    (integrable_indicator_iff h1).2 <| integrableOn_const
      (ne_top_of_le_ne_top hv (measure_mono fun g hg ↦ hg.1)) (C := (1 : ℝ))
  have i2 : Integrable ({g | ρ g v = w ∧ ρ g w = v}.indicator (1 : G → ℝ)) κ :=
    (integrable_indicator_iff h2).2 <| integrableOn_const hw (C := (1 : ℝ))
  have i3 : Integrable ({g | ρ g v = v}.indicator (1 : G → ℝ)) κ :=
    (integrable_indicator_iff h3).2 <| integrableOn_const hv (C := (1 : ℝ))
  simp only [eulerPoincareFunction_def, ← Pi.sub_apply (G := fun _ : G ↦ ℝ)]
  rw [integral_sub (i3.const_mul _) ((i1.sub i2).const_mul _), integral_const_mul,
    integral_const_mul, integral_sub' i1 i2, integral_indicator_one h1, integral_indicator_one h2,
    integral_indicator_one h3]

omit [TopologicalSpace G] [OpensMeasurableSpace G] in
/-- If `v` has at least three, but finitely many, neighbours and the stabilizer of `v` has infinite
volume, the Euler–Poincaré function is not integrable, and its integral is zero by convention. -/
theorem integral_eulerPoincareFunction_eq_zero_of_measure_eq_top
    (hN : 2 < Nat.card (X.neighborSet v)) {κ : Measure G} (hv : κ {g | ρ g v = v} = ⊤) :
    ∫ g, eulerPoincareFunction ρ v w g ∂κ = 0 := by
  refine integral_undef fun h ↦ ?_
  have hN' : (3 : ℝ) ≤ Nat.card (X.neighborSet v) := by exact_mod_cast hN
  have hN₀ : (Nat.card (X.neighborSet v) : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hN'
  have hN₁ : 0 < (Nat.card (X.neighborSet v) : ℝ)⁻¹ := by positivity
  -- On the stabilizer of `v` the function is `N⁻¹ - 2⁻¹` if `w ≠ v` is fixed, and `N⁻¹` otherwise.
  have hlt := h.measure_norm_ge_lt_top (lt_min hN₁ (by norm_num : (0 : ℝ) < 6⁻¹))
  refine (hlt.trans_le' (hv.ge.trans (measure_mono ?_))).false
  intro g (hg : ρ g v = v)
  by_cases hw : ρ g w = w ∧ v ≠ w
  · obtain ⟨hw, hvw⟩ := hw
    have : eulerPoincareFunction ρ v w g = (Nat.card (X.neighborSet v) : ℝ)⁻¹ - 2⁻¹ := by
      simp [eulerPoincareFunction_def, hg, hw, hvw]
    rw [mem_ofPred_eq, this, Real.norm_eq_abs, abs_sub_comm]
    exact (min_le_right _ _).trans ((by linarith : (6 : ℝ)⁻¹ ≤ _).trans (le_abs_self _))
  · have : eulerPoincareFunction ρ v w g = (Nat.card (X.neighborSet v) : ℝ)⁻¹ := by
      rcases eq_or_ne v w with rfl | hvw
      · simp [eulerPoincareFunction_def, hg]
      · simp [eulerPoincareFunction_def, hg, hvw, show ρ g w ≠ w from fun h ↦ hw ⟨h, hvw⟩]
    rw [mem_ofPred_eq, this]
    exact (min_le_left _ _).trans (Real.le_norm_self _)

end Topology

section Orbital

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} {γ : G} {μ : Measure G} {ν : Measure H}

/-- The orbital mass of a set of elements described by the images of `v` and `w`. -/
theorem orbitalMeasure_setOf_apply_apply (hH : H ≤ Subgroup.centralizer {γ})
    (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) (v w a b : V) :
    μ.orbitalMeasure ν hH {g | ρ g v = a ∧ ρ g w = b} =
      ν.cutoffMeasure μ {x | ρ γ (ρ x v) = ρ x a ∧ ρ γ (ρ x w) = ρ x b} := by
  rw [orbitalMeasure_apply _ _ _
    (isOpen_setOf_apply_apply hρ v w fun c d ↦ c = a ∧ d = b).measurableSet]
  congr 1
  ext x
  have h (c d : V) : ρ (x⁻¹ * γ * x) c = d ↔ ρ γ (ρ x c) = ρ x d := by
    rw [← (ρ x).injective.eq_iff, ← RelIso.mul_apply, ← map_mul, ← RelIso.mul_apply, ← map_mul]
    simp [mul_assoc]
  simp only [mem_preimage, mem_ofPred_eq, h]

/-- The orbital mass of a set of elements described by the image of `v`. -/
theorem orbitalMeasure_setOf_apply_eq (hH : H ≤ Subgroup.centralizer {γ})
    (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) (v a : V) :
    μ.orbitalMeasure ν hH {g | ρ g v = a} = ν.cutoffMeasure μ {x | ρ γ (ρ x v) = ρ x a} := by
  simpa only [and_self] using orbitalMeasure_setOf_apply_apply (μ := μ) (ν := ν) hH hρ v v a a

variable [SFinite μ] [SMulInvariantMeasure H G μ] [μ.IsMulRightInvariant] [SFinite ν]
  [ν.IsInvInvariant] [HasOrbitCutoff ν G]

/-- Right translation by `g` moves a condition `Q`, invariant under `H`, on the images of `ρ g v`
and `ρ g w` to the same condition on the images of `v` and `w`, and preserves the volume in
`H \ G`. -/
theorem cutoffMeasure_setOf_apply_apply (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) (g : G)
    (v w : V) {Q : V → V → Prop} (hQ : ∀ h ∈ H, ∀ a b, Q (ρ h a) (ρ h b) ↔ Q a b) :
    ν.cutoffMeasure μ {x | Q (ρ x (ρ g v)) (ρ x (ρ g w))} =
      ν.cutoffMeasure μ {x | Q (ρ x v) (ρ x w)} := by
  have h := identDistrib_cutoffMeasure_mul_right (ν := ν) (μ := μ) g
    (F := fun x ↦ Q (ρ x v) (ρ x w))
    (measurableSet_setOfPred.1 (isOpen_setOf_apply_apply hρ v w Q).measurableSet) fun h x ↦ by
      simpa [Subgroup.smul_def] using hQ h h.property _ _
  simpa using h.measure_mem_eq (s := {True}) (measurableSet_singleton _)

/-- **Counting along the neighbours of `v`.** Suppose that the stabilizer of `v` carries `w` to
every neighbour of `v`, and let `Q` be a relation, invariant under `H`, which associates to each
vertex at most one of its neighbours. The set
of the `x` for which `x v` has a partner has volume `N` times that of the set of the `x` for which
the partner of `x v` is `x w`, with `N` the number of neighbours of `v`, possibly infinite. -/
theorem cutoffMeasure_setOf_exists (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x)
    (htrans : ∀ b, X.Adj v b → ∃ g, ρ g v = v ∧ ρ g w = b)
    {Q : V → V → Prop} (hQ : ∀ h ∈ H, ∀ a b, Q (ρ h a) (ρ h b) ↔ Q a b)
    (hQX : ∀ a b, Q a b → X.Adj a b) (hQ' : ∀ a b c, Q a b → Q a c → b = c) :
    ν.cutoffMeasure μ {x | ∃ b, Q (ρ x v) b} =
      ENat.card (X.neighborSet v) * ν.cutoffMeasure μ {x | Q (ρ x v) (ρ x w)} := by
  -- The neighbours of `v` lie in the range of a locally constant function on `G`.
  have : Countable (X.neighborSet v) := ((hρ w).range_countable.mono fun b hb ↦
    (htrans b hb).imp fun _ ↦ And.right).to_subtype
  have hunion : {x | ∃ b, Q (ρ x v) b} = ⋃ b : X.neighborSet v, {x | Q (ρ x v) (ρ x b)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists, mem_neighborSet, exists_prop]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨b, _, hb⟩ ↦ ⟨_, hb⟩⟩
    obtain ⟨c, rfl⟩ := (ρ x).surjective b
    exact ⟨c, (ρ x).map_adj_iff.1 (hQX _ _ hb), hb⟩
  rw [hunion, measure_iUnion (f := fun b : X.neighborSet v ↦ {x | Q (ρ x v) (ρ x b)})
    (fun b c hbc ↦ disjoint_left.2 fun x hb hc ↦ hbc <| Subtype.ext <|
      (ρ x).injective (hQ' _ _ _ hb hc))
    fun b ↦ (isOpen_setOf_apply_apply hρ v b Q).measurableSet]
  have h (b : X.neighborSet v) : ν.cutoffMeasure μ {x | Q (ρ x v) (ρ x b)} =
      ν.cutoffMeasure μ {x | Q (ρ x v) (ρ x w)} := by
    obtain ⟨g, hgv, hgw⟩ := htrans b b.property
    simpa only [hgv, hgw] using cutoffMeasure_setOf_apply_apply (μ := μ) (ν := ν) hρ g v w hQ
  simp only [h, ENNReal.tsum_const]

/-- **Counting edges by their orientations.** Let `Q` be an invariant asymmetric relation, and
suppose that some `g` swaps `v` and `w`. The set of the `x` for which `Q` relates `x v` and `x w` in
one of the two orders has twice the volume of the set of the `x` with `Q (x v) (x w)`. -/
theorem cutoffMeasure_setOf_or_swap (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) {g : G}
    (hgv : ρ g v = w) (hgw : ρ g w = v) {Q : V → V → Prop}
    (hQ : ∀ h ∈ H, ∀ a b, Q (ρ h a) (ρ h b) ↔ Q a b) (hQ' : ∀ a b, Q a b → ¬Q b a) :
    ν.cutoffMeasure μ {x | Q (ρ x v) (ρ x w) ∨ Q (ρ x w) (ρ x v)} =
      2 * ν.cutoffMeasure μ {x | Q (ρ x v) (ρ x w)} := by
  have h : ν.cutoffMeasure μ {x | Q (ρ x w) (ρ x v)} =
      ν.cutoffMeasure μ {x | Q (ρ x v) (ρ x w)} := by
    simpa only [hgv, hgw] using cutoffMeasure_setOf_apply_apply (μ := μ) (ν := ν) hρ g v w hQ
  rw [two_mul]
  nth_rw 2 [← h]
  have hdisj : Disjoint {x | Q (ρ x v) (ρ x w)} {x | Q (ρ x w) (ρ x v)} :=
    disjoint_left.2 fun x hx hx' ↦ hQ' _ _ hx hx'
  exact measure_union hdisj
    (isOpen_setOf_apply_apply hρ w v Q).measurableSet

variable (hH : H ≤ Subgroup.centralizer {γ})

omit [SFinite μ] [SMulInvariantMeasure H G μ] [μ.IsMulRightInvariant] [SFinite ν]
  [ν.IsInvInvariant] [HasOrbitCutoff ν G] in
/-- The orbital integral of the Euler–Poincaré function when `γ` swaps no edge, in terms of the
volume `2 c` of the fixed edges and the volume `o + N c` of the fixed vertices. -/
private theorem integral_orbitalMeasure_eulerPoincareFunction_of_count
    (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) (hvw : X.Adj v w)
    (hfin : μ.orbitalMeasure ν hH {g | ρ g v = v} ≠ ⊤) {o c : ENNReal}
    (hA : ν.cutoffMeasure μ {x | ρ γ (ρ x v) = ρ x v} = o + ENat.card (X.neighborSet v) * c)
    (hB : ν.cutoffMeasure μ {x | ρ γ (ρ x v) = ρ x v ∧ ρ γ (ρ x w) = ρ x w} = 2 * c)
    (hB' : {x | ρ γ (ρ x v) = ρ x w ∧ ρ γ (ρ x w) = ρ x v} = ∅) :
    ∫ g, eulerPoincareFunction ρ v w g ∂μ.orbitalMeasure ν hH =
      (Nat.card (X.neighborSet v) : ℝ)⁻¹ * o.toReal := by
  have hA' := orbitalMeasure_setOf_apply_eq (μ := μ) (ν := ν) hH hρ v v
  rw [hA', hA, ENNReal.add_ne_top] at hfin
  rw [integral_eulerPoincareFunction hρ _ (by rw [hA', hA]; exact ENNReal.add_ne_top.2 hfin)
    (by rw [orbitalMeasure_setOf_apply_apply hH hρ, hB', measure_empty]; simp)]
  simp only [measureReal_def, hA', orbitalMeasure_setOf_apply_apply hH hρ, hB', hA, hB]
  rw [ENNReal.toReal_add hfin.1 hfin.2]
  have hN0 : Nonempty (X.neighborSet v) := ⟨⟨w, hvw⟩⟩
  rcases finite_or_infinite (X.neighborSet v) with hN | hN
  · have hN' : (Nat.card (X.neighborSet v) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    simp only [ENNReal.toReal_mul, ENat.card_eq_coe_natCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat, measure_empty, ENNReal.toReal_zero]
    field_simp
    ring
  · -- If `v` has infinitely many neighbours, `c` vanishes since `N c` is finite.
    have hc : c = 0 := by
      by_contra hc
      exact hfin.2 (by simp [ENNReal.top_mul hc])
    simp [hc]

variable {P : V → V → Prop} {O : Set V}

/-- **The orbital integral of the Euler–Poincaré function in the presence of parents.** Let `G` act
on `X`, transitively on oriented edges. Let `P` be a relation, read "`b` is the parent of
`a`", such that every edge joins a vertex to its parent in exactly one way, the vertices of `O` have
no parent and all others have exactly one. If `P` is invariant under `γ` and `H`, and the stabilizer
of `v` has finite orbital measure, the orbital integral at `γ` is the volume of the set of `x` for
which `x v` is fixed by `γ` and lies in `O`, divided by the number of neighbours of `v`. -/
theorem integral_orbitalMeasure_eulerPoincareFunction_of_parent
    (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) (hvw : X.Adj v w)
    (htrans : ∀ a b, X.Adj a b → ∃ g, ρ g v = a ∧ ρ g w = b)
    (hPX : ∀ a b, X.Adj a b ↔ P a b ∨ P b a) (hP : ∀ a b, P a b → ¬P b a)
    (hO : ∀ a ∈ O, ∀ b, ¬P a b) (hO' : ∀ a ∉ O, ∃! b, P a b)
    (hPγ : ∀ a b, P a b → P (ρ γ a) (ρ γ b)) (hPH : ∀ h ∈ H, ∀ a b, P (ρ h a) (ρ h b) ↔ P a b)
    (hfin : μ.orbitalMeasure ν hH {g | ρ g v = v} ≠ ⊤) :
    ∫ g, eulerPoincareFunction ρ v w g ∂μ.orbitalMeasure ν hH =
      (Nat.card (X.neighborSet v) : ℝ)⁻¹ *
        (ν.cutoffMeasure μ).real {x | ρ γ (ρ x v) = ρ x v ∧ ρ x v ∈ O} := by
  have hγ (h : G) (hh : h ∈ H) (a : V) : ρ γ (ρ h a) = ρ h (ρ γ a) := by
    have : h * γ = γ * h := Subgroup.mem_centralizer_singleton_iff.1 (hH hh)
    rw [← RelIso.mul_apply, ← RelIso.mul_apply, ← map_mul, ← map_mul, this]
  let Q (a b : V) : Prop := ρ γ a = a ∧ P a b
  have hQ (h : G) (hh : h ∈ H) (a b : V) : Q (ρ h a) (ρ h b) ↔ Q a b := by
    simp only [Q, hγ h hh, (ρ h).injective.eq_iff, hPH h hh]
  have hPu {a b c : V} (hb : P a b) (hc : P a c) : b = c :=
    (hO' a fun ha ↦ hO a ha b hb).unique hb hc
  -- `γ` fixes the parent of a vertex that it fixes.
  have hfix {a b : V} (h : Q a b) : ρ γ b = b := hPu (h.1 ▸ hPγ a b h.2) h.2
  set m := ν.cutoffMeasure μ
  set c := m {x | Q (ρ x v) (ρ x w)}
  -- The vertices fixed by `γ` with a parent.
  have hA : m {x | ρ γ (ρ x v) = ρ x v} =
      m {x | ρ γ (ρ x v) = ρ x v ∧ ρ x v ∈ O} + ENat.card (X.neighborSet v) * c := by
    have hdisj : Disjoint {x | ρ γ (ρ x v) = ρ x v ∧ ρ x v ∈ O} {x | ∃ b, Q (ρ x v) b} :=
      disjoint_left.2 fun x hx ⟨b, hb⟩ ↦ hO _ hx.2 b hb.2
    rw [← cutoffMeasure_setOf_exists hρ (fun b hb ↦ htrans v b hb) hQ
      (fun a b h ↦ (hPX a b).2 (.inl h.2)) (fun a b c hb hc ↦ hPu hb.2 hc.2),
      ← measure_union' hdisj
        (hρ v {a | ρ γ a = a ∧ a ∈ O}).measurableSet]
    congr 1
    ext x
    simp only [Q, mem_union, mem_ofPred_eq, exists_and_left, ← and_or_left]
    exact ⟨fun h ↦ ⟨h, or_iff_not_imp_left.2 fun hx ↦ (hO' _ hx).exists⟩, And.left⟩
  -- The edges fixed by `γ`: one of the ends is the parent of the other.
  have hB : m {x | ρ γ (ρ x v) = ρ x v ∧ ρ γ (ρ x w) = ρ x w} = 2 * c := by
    obtain ⟨g, hgv, hgw⟩ := htrans w v hvw.symm
    rw [← cutoffMeasure_setOf_or_swap hρ hgv hgw hQ fun a b h h' ↦ hP _ _ h.2 h'.2]
    congr 1
    ext x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · exact ((hPX _ _).1 ((ρ x).map_adj_iff.2 hvw)).imp (⟨hx.1, ·⟩) (⟨hx.2, ·⟩)
    · rintro (hx | hx)
      exacts [⟨hx.1, hfix hx⟩, ⟨hfix hx, hx.1⟩]
  -- `γ` swaps no edge.
  have hB' : {x | ρ γ (ρ x v) = ρ x w ∧ ρ γ (ρ x w) = ρ x v} = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, hx'⟩ ↦ ?_
    rcases (hPX _ _).1 ((ρ x).map_adj_iff.2 hvw) with h | h
    · exact hP _ _ h (by simpa only [hx, hx'] using hPγ _ _ h)
    · exact hP _ _ h (by simpa only [hx, hx'] using hPγ _ _ h)
  exact integral_orbitalMeasure_eulerPoincareFunction_of_count hH hρ hvw hfin hA hB hB'

/-- **Vanishing of the orbital integral of the Euler–Poincaré function.** Let `G` act on `X`,
transitively on oriented edges. Let `P` be a relation, read "`b` is the parent of `a`", such that
every edge joins a vertex to its parent in exactly one way and every vertex has exactly one parent.
If `P` is invariant under `γ` and `H`, and the stabilizer of `v` has finite orbital measure, the
orbital integral at `γ` is zero. On a tree, if `γ` and `H` fix an end,
taking the parent of a vertex to be its neighbour in the direction of that end gives such a
relation. -/
theorem integral_orbitalMeasure_eulerPoincareFunction_eq_zero
    (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) (hvw : X.Adj v w)
    (htrans : ∀ a b, X.Adj a b → ∃ g, ρ g v = a ∧ ρ g w = b)
    (hPX : ∀ a b, X.Adj a b ↔ P a b ∨ P b a) (hP : ∀ a b, P a b → ¬P b a)
    (hP' : ∀ a, ∃! b, P a b) (hPγ : ∀ a b, P a b → P (ρ γ a) (ρ γ b))
    (hPH : ∀ h ∈ H, ∀ a b, P (ρ h a) (ρ h b) ↔ P a b)
    (hfin : μ.orbitalMeasure ν hH {g | ρ g v = v} ≠ ⊤) :
    ∫ g, eulerPoincareFunction ρ v w g ∂μ.orbitalMeasure ν hH = 0 := by
  simpa using integral_orbitalMeasure_eulerPoincareFunction_of_parent (O := ∅) hH hρ hvw htrans
    hPX hP (by simp) (fun a _ ↦ hP' a) hPγ hPH hfin

/-- **Vertices and oriented edges.** Let the stabilizer of `v` carry `w` to every neighbour of `v`,
and let `H` fix the ends of the oriented edge `(a, b)`. In `H \ G`, the set of the `x` which carry
`v` to `a` has volume `N` times that of the set of the `x` which carry `(v, w)` to `(a, b)`, with
`N` the number of neighbours of `v`, which may be infinite. -/
theorem cutoffMeasure_setOf_apply_eq (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x)
    (htrans : ∀ b, X.Adj v b → ∃ g, ρ g v = v ∧ ρ g w = b) {a b : V} (hab : X.Adj a b)
    (ha : ∀ h ∈ H, ρ h a = a) (hb : ∀ h ∈ H, ρ h b = b) :
    ν.cutoffMeasure μ {x | ρ x v = a} =
      ENat.card (X.neighborSet v) * ν.cutoffMeasure μ {x | ρ x v = a ∧ ρ x w = b} := by
  simpa using cutoffMeasure_setOf_exists (μ := μ) (ν := ν) (w := w) hρ htrans
    (Q := fun c d ↦ c = a ∧ d = b)
    (fun h hh c d ↦ by
      rw [(ρ h).injective.eq_iff' (ha h hh), (ρ h).injective.eq_iff' (hb h hh)])
    (by rintro _ _ ⟨rfl, rfl⟩; exact hab) (fun c d d' hd hd' ↦ hd.2.trans hd'.2.symm)

/-- Let `G` act on a connected graph, transitively on oriented edges, and let the subgroup `H` act
trivially. If `v` has finitely many neighbours, the sets of the `x` which carry `(v, w)` to a given
oriented edge all have the same volume in `H \ G`. -/
theorem cutoffMeasure_setOf_apply_eq_apply_eq (hX : X.Connected)
    (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) [Finite (X.neighborSet v)] (hvw : X.Adj v w)
    (htrans : ∀ a b, X.Adj a b → ∃ g, ρ g v = a ∧ ρ g w = b) (hH1 : ∀ h ∈ H, ρ h = 1) {a b : V}
    (hab : X.Adj a b) : ν.cutoffMeasure μ {x | ρ x v = a ∧ ρ x w = b} =
      ν.cutoffMeasure μ {x | ρ x v = v ∧ ρ x w = w} := by
  let E (a b : V) := ν.cutoffMeasure μ {x | ρ x v = a ∧ ρ x w = b}
  have hswap (a b : V) : E a b = E b a := by
    obtain ⟨g, hgv, hgw⟩ := htrans w v hvw.symm
    simpa only [hgv, hgw, and_comm] using cutoffMeasure_setOf_apply_apply (μ := μ) (ν := ν) hρ g v w
      (Q := fun c d ↦ c = b ∧ d = a) fun h hh c d ↦ by simp [hH1 h hh]
  -- `E a b` is the volume of the `x` with `x v = a`, divided by the number of neighbours of `v`.
  have hstar {a b b' : V} (hb : X.Adj a b) (hb' : X.Adj a b') : E a b = E a b' := by
    have hN : Nat.card (X.neighborSet v) ≠ 0 := Nat.card_ne_zero.2 ⟨⟨w, hvw⟩, inferInstance⟩
    have hE {b : V} (hb : X.Adj a b) : ν.cutoffMeasure μ {x | ρ x v = a} =
        Nat.card (X.neighborSet v) * E a b := by
      simpa only [ENat.card_eq_coe_natCard, ENat.toENNReal_coe] using
        cutoffMeasure_setOf_apply_eq (μ := μ) (ν := ν) hρ (htrans v) hb
          (fun h hh ↦ by simp [hH1 h hh]) (fun h hh ↦ by simp [hH1 h hh])
    exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 hN) (ENNReal.natCast_ne_top _)).1
      ((hE hb).symm.trans (hE hb'))
  have key {a : V} (ha : Relation.ReflTransGen X.Adj v a) : ∀ b, X.Adj a b → E a b = E v w := by
    induction ha with
    | refl => exact fun b hb ↦ hstar hb hvw
    | tail _ hcd ih => exact fun b hb ↦ (hstar hb hcd.symm).trans ((hswap _ _).trans (ih _ hcd))
  exact key ((reachable_iff_reflTransGen v a).1 (hX v a)) b hab

/-- The case of `integral_orbitalMeasure_eulerPoincareFunction_of_finite` where `γ` fixes a
vertex. -/
private theorem integral_orbitalMeasure_eulerPoincareFunction_of_apply_eq (hX : X.IsTree)
    (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) [Finite (X.neighborSet v)] (hvw : X.Adj v w)
    (htrans : ∀ a b, X.Adj a b → ∃ g, ρ g v = a ∧ ρ g w = b)
    (hH1 : ∀ h ∈ H, ρ h = 1)
    {o : V} (ho : ρ γ o = o) (hv : μ.orbitalMeasure ν hH {g | ρ g v = v} ≠ ⊤) :
    ∫ g, eulerPoincareFunction ρ v w g ∂μ.orbitalMeasure ν hH =
      (ν.cutoffMeasure μ).real {x | ρ x v = v ∧ ρ x w = w} := by
  -- `γ` fixes `o`: the parent of a vertex is its neighbour closer to `o`.
  have hdist (a : V) : X.dist o (ρ γ a) = X.dist o a := by
    conv_lhs => rw [← ho, (ρ γ).dist_eq]
  have hparent := integral_orbitalMeasure_eulerPoincareFunction_of_parent (μ := μ) (ν := ν) hH hρ
    hvw htrans (P := fun a b ↦ X.Adj a b ∧ X.dist o b < X.dist o a) (O := {o})
    (fun a b ↦ ⟨fun h ↦ (hX.dist_ne_of_adj o h).lt_or_gt.symm.imp (⟨h, ·⟩) (⟨h.symm, ·⟩),
      fun h ↦ h.elim And.left fun h ↦ h.1.symm⟩)
    (fun a b h h' ↦ h.2.asymm h'.2) (by rintro _ rfl b ⟨-, h⟩; simp at h)
    (fun a ha ↦ hX.isAcyclic.existsUnique_adj_dist_lt (hX.connected o a) ha)
    (fun a b h ↦ ⟨(ρ γ).map_adj_iff.2 h.1, by simpa only [hdist] using h.2⟩)
    (fun h hh a b ↦ by simp [hH1 h hh]) hv
  obtain ⟨o', hoo'⟩ : ∃ o', X.Adj o o' := by
    by_cases hvo : o = v
    · exact ⟨w, hvo ▸ hvw⟩
    · exact (hX.isAcyclic.existsUnique_adj_dist_lt (hX.connected v o) hvo).exists.imp
        fun _ ↦ And.left
  -- All sets of the `x` carrying `(v, w)` to a given oriented edge have the same volume.
  have hedge : ν.cutoffMeasure μ {x | ρ x v = o ∧ ρ x w = o'} =
      ν.cutoffMeasure μ {x | ρ x v = v ∧ ρ x w = w} :=
    cutoffMeasure_setOf_apply_eq_apply_eq hX.connected hρ hvw htrans hH1 hoo'
  have hset : {x | ρ γ (ρ x v) = ρ x v ∧ ρ x v ∈ ({o} : Set V)} = {x | ρ x v = o} := by
    ext x
    exact ⟨And.right, fun h ↦ ⟨by rw [h, ho], h⟩⟩
  have hN : (Nat.card (X.neighborSet v) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨w, hvw⟩, inferInstance⟩)
  rw [hparent, hset, measureReal_def, cutoffMeasure_setOf_apply_eq hρ (htrans v) hoo'
    (fun h hh ↦ by simp [hH1 h hh]) (fun h hh ↦ by simp [hH1 h hh]), hedge]
  simp only [ENNReal.toReal_mul, ENat.card_eq_coe_natCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, measureReal_def]
  field_simp

/-- The case of `integral_orbitalMeasure_eulerPoincareFunction_of_finite` where `γ` inverts an
edge. -/
private theorem integral_orbitalMeasure_eulerPoincareFunction_of_adj_swap (hX : X.IsTree)
    (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) [Finite (X.neighborSet v)] (hvw : X.Adj v w)
    (htrans : ∀ a b, X.Adj a b → ∃ g, ρ g v = a ∧ ρ g w = b)
    (hH1 : ∀ h ∈ H, ρ h = 1)
    {a b : V} (hab : X.Adj a b) (ha : ρ γ a = b) (hb : ρ γ b = a)
    (hv : μ.orbitalMeasure ν hH {g | ρ g v = v} ≠ ⊤)
    (hw : μ.orbitalMeasure ν hH {g | ρ g v = w ∧ ρ g w = v} ≠ ⊤) :
    ∫ g, eulerPoincareFunction ρ v w g ∂μ.orbitalMeasure ν hH =
      (ν.cutoffMeasure μ).real {x | ρ x v = v ∧ ρ x w = w} := by
  -- `γ` inverts the edge `{a, b}` and stabilizes no other edge and no vertex.
  have hedge {a b : V} (hab : X.Adj a b) : ν.cutoffMeasure μ {x | ρ x v = a ∧ ρ x w = b} =
      ν.cutoffMeasure μ {x | ρ x v = v ∧ ρ x w = w} :=
    cutoffMeasure_setOf_apply_eq_apply_eq hX.connected hρ hvw htrans hH1 hab
  have hfix (x : G) (c : V) : ρ γ (ρ x c) ≠ ρ x c :=
    hX.apply_ne_self_of_adj_apply (ρ γ) (ha.symm ▸ hab) _
  have hA : {x | ρ γ (ρ x v) = ρ x v ∧ ρ γ (ρ x w) = ρ x w} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx ↦ hfix x v hx.1
  have hdisj : Disjoint {x | ρ x v = a ∧ ρ x w = b} {x | ρ x v = b ∧ ρ x w = a} :=
    disjoint_left.2 fun x hx hx' ↦ hab.ne (hx.1.symm.trans hx'.1)
  have hB : {x | ρ γ (ρ x v) = ρ x w ∧ ρ γ (ρ x w) = ρ x v} =
      {x | ρ x v = a ∧ ρ x w = b} ∪ {x | ρ x v = b ∧ ρ x w = a} := by
    ext x
    refine ⟨fun hx ↦ hX.eq_and_eq_or_of_adj_swap (ρ γ) hab ha ((ρ x).map_adj_iff.2 hvw)
      hx.1 hx.2, ?_⟩
    rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp [h, h', ha, hb]
  have hAv : μ.orbitalMeasure ν hH {g | ρ g v = v} = 0 := by
    simp [orbitalMeasure_setOf_apply_eq hH hρ, hfix]
  have hB' := orbitalMeasure_setOf_apply_apply (μ := μ) (ν := ν) hH hρ v w w v
  rw [hB, measure_union hdisj (isOpen_setOf_apply_apply hρ v w
    fun c d ↦ c = b ∧ d = a).measurableSet, hedge hab, hedge hab.symm, ← two_mul] at hB'
  rw [integral_eulerPoincareFunction hρ _ hv hw]
  simp only [measureReal_def, hAv, hB', orbitalMeasure_setOf_apply_apply hH hρ v w v w, hA,
    ENNReal.toReal_mul, measure_empty]
  simp

/-- **The orbital integral of the Euler–Poincaré function at an elliptic element.** Let `G` act on a
tree `X`, transitively on oriented edges, and let the subgroup `H` act trivially on `X`. Suppose
that `v` has finitely many neighbours, and that the stabilizer of `v` and the set of elements
swapping `v` and `w` have finite orbital measure. If `γ` preserves a nonempty finite set of
vertices, the orbital integral at `γ` is the volume in `H \ G` of the set of the `x` which fix
`v` and `w`. -/
theorem integral_orbitalMeasure_eulerPoincareFunction_of_finite (hX : X.IsTree)
    (hρ : ∀ x, IsLocallyConstant fun g ↦ ρ g x) [Finite (X.neighborSet v)] (hvw : X.Adj v w)
    (htrans : ∀ a b, X.Adj a b → ∃ g, ρ g v = a ∧ ρ g w = b)
    (hH1 : ∀ h ∈ H, ρ h = 1)
    {S : Set V} (hS : S.Finite) (hS₀ : S.Nonempty) (hγS : S.MapsTo (ρ γ) S)
    (hv : μ.orbitalMeasure ν hH {g | ρ g v = v} ≠ ⊤)
    (hw : μ.orbitalMeasure ν hH {g | ρ g v = w ∧ ρ g w = v} ≠ ⊤) :
    ∫ g, eulerPoincareFunction ρ v w g ∂μ.orbitalMeasure ν hH =
      (ν.cutoffMeasure μ).real {x | ρ x v = v ∧ ρ x w = w} := by
  rcases hX.exists_apply_eq_or_exists_adj_swap (ρ γ) hS hS₀ hγS with ⟨o, ho⟩ | ⟨a, b, hab, ha, hb⟩
  · exact integral_orbitalMeasure_eulerPoincareFunction_of_apply_eq hH hX hρ hvw htrans hH1 ho hv
  · exact integral_orbitalMeasure_eulerPoincareFunction_of_adj_swap hH hX hρ hvw htrans hH1
      hab ha hb hv hw

end Orbital

end TauCeti
