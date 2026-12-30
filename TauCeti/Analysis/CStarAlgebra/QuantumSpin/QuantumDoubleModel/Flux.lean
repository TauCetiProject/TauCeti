/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.Gauge
import Mathlib.Data.List.Rotate
import TauCeti.Data.Finset.Update
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Oriented boundary walks, holonomy, and flux operators of the quantum double model

Building on the edge operators and vertex gauge projectors in
`TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.Gauge`, this file introduces
oriented boundary walks, based holonomies, Kitaev's flux operators `B_h(v, p)` and flux projectors
`B(p)`, gauge-flux covariance, and the support bridge to the native local algebras
`TauCeti.QuantumSpin.inclusion`.

## Oriented edges, walks, and holonomy

An `OrientedEdge E` pairs an edge `e : E` with a traversal direction `forward : Bool`. With
`forward = true` it runs from `src e` to `tgt e` and contributes `(z e)⁻¹` to the holonomy
(`stepVal`); with `forward = false` it runs from `tgt e` to `src e` and contributes `z e`. This
matches the gauge action `z_e ↦ a_(tgt e) z_e a_(src e)⁻¹` of `Gauge.lean`: along any walk `w`
from `u` to `v` (`IsWalk src tgt u v w`), the product `pathHolonomy z w` transforms as
`a u * pathHolonomy z w * (a v)⁻¹` (`pathHolonomy_gaugePerm`). In particular, flatness
(`pathHolonomy z w = 1`) of a closed walk is invariant under gauge transformations and under
cyclic rotation of the basepoint.

## Flux operators and gauge-flux covariance

For a boundary word `w : List (OrientedEdge E)` and `h : G`, the flux operator `faceOp w h`
(Kitaev's `B_h(v, p)`) is the diagonal orthogonal projection onto configurations with
`pathHolonomy z w = h`. It agrees with the ordered sum of products of single-edge projections
`stepProj` (Kitaev's formula (11), `faceOp_eq_sum_listProd_stepProj`). The flux projector
`faceProj w` (Kitaev's `B(p)`) is `faceOp w 1`; it is independent of the choice of basepoint along
the boundary word (`faceProj_append_comm`, `faceProj_rotate`) and invariant under reversing the
orientation (`faceProj_reverseWalk`).

For a closed walk `w` based at `v`, the gauge operators satisfy Kitaev's covariance relation
`gaugeOp src tgt a * faceOp w h = faceOp w (a v * h * (a v)⁻¹) * gaugeOp src tgt a`
(`gaugeOp_mul_faceOp`), so `A_g(v) B_h(v, p) = B_(g h g⁻¹)(v, p) A_g(v)` (`vertexOp_mul_faceOp`),
while vertex operators at other vertices commute with `B_h(v, p)` (`commute_vertexOp_faceOp`).
Consequently, every `A_g(v)` and every vertex projector `A(v)` commutes with `B(p)`.

## Support in native local algebras

Reindexing `TauCeti.QuantumSpin.inclusion (Finset.subset_univ A)` to configurations `E → G` gives
the unital ⋆-algebra inclusion `edgeInclusion A`. The single-edge operators `labelProj`,
`leftShift`, and `rightShift` lie in the range of `edgeInclusion {e}`, the vertex operators and
projectors at `v` lie in the range of `edgeInclusion (starEdges src tgt v)`, and the flux
operators and projectors of `w` lie in the range of `edgeInclusion (edgeSupport w)`.

## References

* A. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), §4,
  formulas (9)–(11); arXiv:quant-ph/9707021v1.
-/

public section

open Matrix

namespace TauCeti.QuantumDoubleModel

variable {V E G : Type*}

section OrientedEdge

/-- An oriented traversal of an edge `e : E`: `forward = true` traverses along the edge arrow
(`src e → tgt e`), and `forward = false` traverses against it (`tgt e → src e`). -/
@[ext]
structure OrientedEdge (E : Type*) where
  /-- The underlying edge. -/
  edge : E
  /-- `true` when traversing along the edge arrow `src → tgt`, `false` when reversing it. -/
  forward : Bool
  deriving DecidableEq

namespace OrientedEdge

/-- Reverse the traversal direction of an oriented edge. -/
def reverse (s : OrientedEdge E) : OrientedEdge E :=
  ⟨s.edge, !s.forward⟩

@[simp]
theorem reverse_edge (s : OrientedEdge E) : s.reverse.edge = s.edge :=
  (rfl)

@[simp]
theorem reverse_forward (s : OrientedEdge E) : s.reverse.forward = !s.forward :=
  (rfl)

@[simp]
theorem reverse_reverse (s : OrientedEdge E) : s.reverse.reverse = s := by
  cases s
  simp [reverse]

/-- The initial vertex of an oriented edge. -/
def start (src tgt : E → V) (s : OrientedEdge E) : V :=
  if s.forward then src s.edge else tgt s.edge

/-- The terminal vertex of an oriented edge. -/
def finish (src tgt : E → V) (s : OrientedEdge E) : V :=
  if s.forward then tgt s.edge else src s.edge

@[simp]
theorem start_mk_true (src tgt : E → V) (e : E) :
    OrientedEdge.start src tgt ⟨e, true⟩ = src e :=
  (rfl)

@[simp]
theorem start_mk_false (src tgt : E → V) (e : E) :
    OrientedEdge.start src tgt ⟨e, false⟩ = tgt e :=
  (rfl)

@[simp]
theorem finish_mk_true (src tgt : E → V) (e : E) :
    OrientedEdge.finish src tgt ⟨e, true⟩ = tgt e :=
  (rfl)

@[simp]
theorem finish_mk_false (src tgt : E → V) (e : E) :
    OrientedEdge.finish src tgt ⟨e, false⟩ = src e :=
  (rfl)

@[simp]
theorem start_reverse (src tgt : E → V) (s : OrientedEdge E) :
    s.reverse.start src tgt = s.finish src tgt := by
  cases s with | mk e f => cases f <;> rfl

@[simp]
theorem finish_reverse (src tgt : E → V) (s : OrientedEdge E) :
    s.reverse.finish src tgt = s.start src tgt := by
  cases s with | mk e f => cases f <;> rfl

end OrientedEdge

/-- Reverse an oriented edge word, inverting each step and reversing their order. -/
def reverseWalk (w : List (OrientedEdge E)) : List (OrientedEdge E) :=
  (w.map OrientedEdge.reverse).reverse

@[simp]
theorem reverseWalk_nil : reverseWalk ([] : List (OrientedEdge E)) = [] :=
  (rfl)

@[simp]
theorem reverseWalk_cons (s : OrientedEdge E) (w : List (OrientedEdge E)) :
    reverseWalk (s :: w) = reverseWalk w ++ [s.reverse] := by
  simp [reverseWalk]

@[simp]
theorem reverseWalk_append (w₁ w₂ : List (OrientedEdge E)) :
    reverseWalk (w₁ ++ w₂) = reverseWalk w₂ ++ reverseWalk w₁ := by
  simp [reverseWalk]

@[simp]
theorem reverseWalk_reverseWalk (w : List (OrientedEdge E)) :
    reverseWalk (reverseWalk w) = w := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [reverseWalk_cons, reverseWalk_append, ih]
    simp

@[simp]
theorem length_reverseWalk (w : List (OrientedEdge E)) :
    (reverseWalk w).length = w.length := by
  simp [reverseWalk]

/-- The finite set of underlying edges appearing in an oriented edge word. -/
def edgeSupport [DecidableEq E] (w : List (OrientedEdge E)) : Finset E :=
  (w.map OrientedEdge.edge).toFinset

@[simp]
theorem mem_edgeSupport_iff [DecidableEq E] {w : List (OrientedEdge E)} {e : E} :
    e ∈ edgeSupport w ↔ ∃ s ∈ w, s.edge = e := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_nil [DecidableEq E] :
    edgeSupport ([] : List (OrientedEdge E)) = ∅ := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_cons [DecidableEq E] (s : OrientedEdge E) (w : List (OrientedEdge E)) :
    edgeSupport (s :: w) = insert s.edge (edgeSupport w) := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_append [DecidableEq E] (w₁ w₂ : List (OrientedEdge E)) :
    edgeSupport (w₁ ++ w₂) = edgeSupport w₁ ∪ edgeSupport w₂ := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_reverseWalk [DecidableEq E] (w : List (OrientedEdge E)) :
    edgeSupport (reverseWalk w) = edgeSupport w := by
  ext e
  simp only [mem_edgeSupport_iff, reverseWalk, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.reverse, ⟨s, hs, rfl⟩, rfl⟩

@[simp]
theorem edgeSupport_rotate [DecidableEq E] (w : List (OrientedEdge E)) (k : ℕ) :
    edgeSupport (w.rotate k) = edgeSupport w := by
  ext e
  simp [mem_edgeSupport_iff, List.mem_rotate]

/-- Predicate asserting that `w` is a composable oriented edge walk from `u` to `v`. -/
inductive IsWalk (src tgt : E → V) : V → V → List (OrientedEdge E) → Prop
  | nil (v : V) : IsWalk src tgt v v []
  | cons {u w : V} (s : OrientedEdge E) {l : List (OrientedEdge E)}
      (hs : s.start src tgt = u) (hl : IsWalk src tgt (s.finish src tgt) w l) :
      IsWalk src tgt u w (s :: l)

@[simp]
theorem isWalk_nil_iff {src tgt : E → V} {u v : V} :
    IsWalk src tgt u v [] ↔ u = v := by
  constructor
  · rintro ⟨⟩; rfl
  · rintro rfl; exact .nil u

@[simp]
theorem isWalk_cons_iff {src tgt : E → V} {u v : V} {s : OrientedEdge E}
    {l : List (OrientedEdge E)} :
    IsWalk src tgt u v (s :: l) ↔
      s.start src tgt = u ∧ IsWalk src tgt (s.finish src tgt) v l := by
  constructor
  · intro h
    cases h with
    | cons _ hs hl => exact ⟨hs, hl⟩
  · rintro ⟨hs, hl⟩; exact .cons s hs hl

theorem isWalk_singleton_iff {src tgt : E → V} {u v : V} {s : OrientedEdge E} :
    IsWalk src tgt u v [s] ↔ s.start src tgt = u ∧ s.finish src tgt = v := by
  simp

theorem IsWalk.append {src tgt : E → V} {u v w : V} {l₁ l₂ : List (OrientedEdge E)}
    (h₁ : IsWalk src tgt u v l₁) (h₂ : IsWalk src tgt v w l₂) :
    IsWalk src tgt u w (l₁ ++ l₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons s hs _ ih => exact .cons s hs (ih h₂)

theorem isWalk_append_iff {src tgt : E → V} {u w : V} {l₁ l₂ : List (OrientedEdge E)} :
    IsWalk src tgt u w (l₁ ++ l₂) ↔
      ∃ v, IsWalk src tgt u v l₁ ∧ IsWalk src tgt v w l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons s l₁ ih =>
    simp only [List.cons_append, isWalk_cons_iff, ih]
    constructor
    · rintro ⟨hs, v, h₁, h₂⟩
      exact ⟨v, ⟨hs, h₁⟩, h₂⟩
    · rintro ⟨v, ⟨hs, h₁⟩, h₂⟩
      exact ⟨hs, v, h₁, h₂⟩

theorem IsWalk.reverse {src tgt : E → V} {u v : V} {l : List (OrientedEdge E)}
    (h : IsWalk src tgt u v l) : IsWalk src tgt v u (reverseWalk l) := by
  induction h with
  | nil v => exact .nil v
  | cons s hs _ ih =>
    rw [reverseWalk_cons]
    refine ih.append ?_
    simp [hs]

theorem isWalk_reverseWalk_iff {src tgt : E → V} {u v : V} {l : List (OrientedEdge E)} :
    IsWalk src tgt v u (reverseWalk l) ↔ IsWalk src tgt u v l :=
  ⟨fun h => by simpa using h.reverse, IsWalk.reverse⟩

/-- Swapping the two halves of a closed walk moves its basepoint to the intermediate vertex. -/
theorem IsWalk.append_comm {src tgt : E → V} {u v : V} {w₁ w₂ : List (OrientedEdge E)}
    (h₁ : IsWalk src tgt u v w₁) (h₂ : IsWalk src tgt v u w₂) :
    IsWalk src tgt v v (w₂ ++ w₁) :=
  h₂.append h₁

/-- A cyclic rotation of a closed walk is again a closed walk (based at the rotated vertex). -/
theorem IsWalk.exists_isWalk_rotate {src tgt : E → V} {v : V} {w : List (OrientedEdge E)}
    (hw : IsWalk src tgt v v w) (k : ℕ) :
    ∃ u, IsWalk src tgt u u (w.rotate k) := by
  rw [List.rotate_eq_drop_append_take_mod]
  have hsplit : IsWalk src tgt v v (w.take (k % w.length) ++ w.drop (k % w.length)) := by
    rwa [List.take_append_drop]
  obtain ⟨u, h₁, h₂⟩ := isWalk_append_iff.mp hsplit
  exact ⟨u, h₂.append h₁⟩

/-- Predicate asserting that `w` is a closed oriented edge walk at some base vertex. -/
def IsClosedWalk (src tgt : E → V) (w : List (OrientedEdge E)) : Prop :=
  ∃ v, IsWalk src tgt v v w

theorem IsClosedWalk.of_isWalk {src tgt : E → V} {v : V} {w : List (OrientedEdge E)}
    (h : IsWalk src tgt v v w) : IsClosedWalk src tgt w :=
  ⟨v, h⟩

theorem IsClosedWalk.nil {src tgt : E → V} (v : V) :
    IsClosedWalk src tgt ([] : List (OrientedEdge E)) :=
  ⟨v, .nil v⟩

theorem IsClosedWalk.reverse {src tgt : E → V} {w : List (OrientedEdge E)}
    (h : IsClosedWalk src tgt w) : IsClosedWalk src tgt (reverseWalk w) :=
  let ⟨v, hv⟩ := h
  ⟨v, hv.reverse⟩

theorem IsClosedWalk.append_comm {src tgt : E → V} {w₁ w₂ : List (OrientedEdge E)}
    (h : IsClosedWalk src tgt (w₁ ++ w₂)) : IsClosedWalk src tgt (w₂ ++ w₁) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, h₁, h₂⟩ := isWalk_append_iff.mp hu
  exact ⟨v, h₂.append h₁⟩

theorem IsClosedWalk.rotate {src tgt : E → V} {w : List (OrientedEdge E)}
    (h : IsClosedWalk src tgt w) (k : ℕ) : IsClosedWalk src tgt (w.rotate k) :=
  let ⟨_, hv⟩ := h
  hv.exists_isWalk_rotate k

end OrientedEdge

section Holonomy

variable [Group G]

/-- The holonomy factor of one oriented edge: `(z e)⁻¹` when traversing along `src → tgt`
(`forward = true`), and `z e` when traversing against it (`forward = false`). -/
def stepVal (z : E → G) (s : OrientedEdge E) : G :=
  if s.forward then (z s.edge)⁻¹ else z s.edge

@[simp]
theorem stepVal_mk_true (z : E → G) (e : E) : stepVal z ⟨e, true⟩ = (z e)⁻¹ :=
  (rfl)

@[simp]
theorem stepVal_mk_false (z : E → G) (e : E) : stepVal z ⟨e, false⟩ = z e :=
  (rfl)

@[simp]
theorem stepVal_reverse (z : E → G) (s : OrientedEdge E) :
    stepVal z s.reverse = (stepVal z s)⁻¹ := by
  cases s with
  | mk e f =>
    cases f <;> simp [OrientedEdge.reverse]

@[simp]
theorem stepVal_one (s : OrientedEdge E) : stepVal (1 : E → G) s = 1 := by
  cases s with | mk e f => cases f <;> simp

/-- Under a gauge transformation `a`, a single oriented step transforms by conjugating with the
gauge values at its endpoints. -/
theorem stepVal_gaugePerm (src tgt : E → V) (a : V → G) (z : E → G) (s : OrientedEdge E) :
    stepVal (gaugePerm src tgt a z) s =
      a (s.start src tgt) * stepVal z s * (a (s.finish src tgt))⁻¹ := by
  cases s with
  | mk e f =>
    cases f <;> simp [gaugePerm_apply, mul_assoc]

/-- The ordered holonomy product of a configuration `z` along an oriented edge word `w`. -/
def pathHolonomy (z : E → G) (w : List (OrientedEdge E)) : G :=
  (w.map (stepVal z)).prod

@[simp]
theorem pathHolonomy_nil (z : E → G) : pathHolonomy z ([] : List (OrientedEdge E)) = 1 :=
  (rfl)

@[simp]
theorem pathHolonomy_cons (z : E → G) (s : OrientedEdge E) (w : List (OrientedEdge E)) :
    pathHolonomy z (s :: w) = stepVal z s * pathHolonomy z w := by
  simp [pathHolonomy]

theorem pathHolonomy_singleton (z : E → G) (s : OrientedEdge E) :
    pathHolonomy z [s] = stepVal z s := by
  simp [pathHolonomy]

@[simp]
theorem pathHolonomy_append (z : E → G) (w₁ w₂ : List (OrientedEdge E)) :
    pathHolonomy z (w₁ ++ w₂) = pathHolonomy z w₁ * pathHolonomy z w₂ := by
  simp [pathHolonomy]

@[simp]
theorem pathHolonomy_one (w : List (OrientedEdge E)) : pathHolonomy (1 : E → G) w = 1 := by
  induction w with
  | nil => simp
  | cons s w ih => simp [ih]

/-- Reversing an oriented edge word inverts its holonomy. -/
theorem pathHolonomy_reverseWalk (z : E → G) (w : List (OrientedEdge E)) :
    pathHolonomy z (reverseWalk w) = (pathHolonomy z w)⁻¹ := by
  induction w with
  | nil => simp
  | cons s w ih => simp [ih, _root_.mul_inv_rev]

/-- Moving the basepoint along a word conjugates the holonomy. -/
theorem pathHolonomy_append_comm (z : E → G) (w₁ w₂ : List (OrientedEdge E)) :
    pathHolonomy z (w₂ ++ w₁) =
      (pathHolonomy z w₁)⁻¹ * pathHolonomy z (w₁ ++ w₂) * pathHolonomy z w₁ := by
  simp

theorem pathHolonomy_append_eq_one_iff (z : E → G) (w₁ w₂ : List (OrientedEdge E)) :
    pathHolonomy z (w₁ ++ w₂) = 1 ↔ pathHolonomy z (w₂ ++ w₁) = 1 := by
  constructor
  · intro h
    rw [pathHolonomy_append_comm, h]
    simp
  · intro h
    rw [pathHolonomy_append_comm z w₂ w₁, h]
    simp

theorem pathHolonomy_rotate_eq_one_iff (z : E → G) (w : List (OrientedEdge E)) (k : ℕ) :
    pathHolonomy z (w.rotate k) = 1 ↔ pathHolonomy z w = 1 := by
  rw [List.rotate_eq_drop_append_take_mod, ← pathHolonomy_append_eq_one_iff,
    List.take_append_drop]

/-- The holonomy of `w` depends only on the labels of edges in `edgeSupport w`. -/
theorem pathHolonomy_congr [DecidableEq E] {z z' : E → G} {w : List (OrientedEdge E)}
    (h : ∀ e ∈ edgeSupport w, z e = z' e) :
    pathHolonomy z w = pathHolonomy z' w := by
  induction w with
  | nil => simp
  | cons s w ih =>
    have hs : z s.edge = z' s.edge := h s.edge (by simp)
    have hstep : stepVal z s = stepVal z' s := by
      cases s with | mk e f => cases f <;> simp [hs]
    have hw : pathHolonomy z w = pathHolonomy z' w :=
      ih fun e he => h e (by simp [he])
    simp [hstep, hw]

/-- Under a gauge transformation `a`, the holonomy along a walk from `u` to `v` transforms as
`a u * pathHolonomy z w * (a v)⁻¹`. -/
theorem pathHolonomy_gaugePerm (src tgt : E → V) (a : V → G) (z : E → G)
    {u v : V} {w : List (OrientedEdge E)} (hw : IsWalk src tgt u v w) :
    pathHolonomy (gaugePerm src tgt a z) w = a u * pathHolonomy z w * (a v)⁻¹ := by
  induction hw with
  | nil v => simp
  | cons s hs _ ih =>
    subst hs
    simp only [pathHolonomy_cons, stepVal_gaugePerm, ih, mul_assoc, inv_mul_cancel_left]

/-- Flatness of a closed walk is invariant under gauge transformations. -/
theorem pathHolonomy_gaugePerm_eq_one_iff (src tgt : E → V) (a : V → G) (z : E → G)
    {w : List (OrientedEdge E)} (hw : IsClosedWalk src tgt w) :
    pathHolonomy (gaugePerm src tgt a z) w = 1 ↔ pathHolonomy z w = 1 := by
  obtain ⟨v, hv⟩ := hw
  rw [pathHolonomy_gaugePerm src tgt a z hv]
  constructor
  · intro h
    have := congrArg (fun g => (a v)⁻¹ * g * a v) h
    simpa [mul_assoc] using this
  · intro h; simp [h]

end Holonomy

section FluxOperators

variable [Fintype E] [Group G] [DecidableEq G]

/-- The single-step label projection matching `stepVal`: `T⁻_g` on a forward step and `T⁺_g` on
a backward step. -/
noncomputable def stepProj (s : OrientedEdge E) (g : G) :
    Matrix (E → G) (E → G) ℂ :=
  if s.forward then labelProj s.edge g⁻¹ else labelProj s.edge g

theorem stepProj_eq_diagonal (s : OrientedEdge E) (g : G) :
    stepProj s g = diagonal fun z => if stepVal z s = g then 1 else 0 := by
  cases s with
  | mk e f =>
    cases f
    · simp [stepProj, labelProj_def, stepVal]
    · simp only [stepProj, ↓reduceIte, labelProj_def, stepVal]
      congr 1; ext z
      exact if_congr
        (show z e = g⁻¹ ↔ (z e)⁻¹ = g from ⟨fun h => by simp [h], fun h => by simp [← h]⟩)
        rfl rfl

theorem isStarProjection_stepProj [DecidableEq E] [Fintype G] (s : OrientedEdge E) (g : G) :
    IsStarProjection (stepProj s g) := by
  cases s with
  | mk e f => cases f <;> exact isStarProjection_labelProj _ _

theorem commute_stepProj [DecidableEq E] [Fintype G] (s s' : OrientedEdge E) (g g' : G) :
    Commute (stepProj s g) (stepProj s' g') := by
  rw [stepProj_eq_diagonal, stepProj_eq_diagonal]
  exact commute_diagonal _ _

/-- Product of `stepProj` along an oriented word as a single diagonal projection. -/
private theorem listProd_stepProj_eq_diagonal [DecidableEq E] [Fintype G]
    (w : List (OrientedEdge E)) (gs : Fin w.length → G) :
    (List.ofFn fun i : Fin w.length => stepProj (w.get i) (gs i)).prod =
      diagonal fun z => if ∀ i : Fin w.length, stepVal z (w.get i) = gs i then 1 else 0 := by
  induction w with
  | nil =>
    simp only [List.length_nil, List.ofFn_zero, List.prod_nil, Fin.forall_fin_zero, ↓reduceIte,
      diagonal_one]
  | cons s w ih =>
    simp only [List.length_cons, List.ofFn_succ, List.prod_cons, List.get_eq_getElem]
    change stepProj s (gs 0) *
      (List.ofFn fun i : Fin w.length => stepProj (w.get i) (gs i.succ)).prod = _
    rw [stepProj_eq_diagonal, ih (fun i => gs i.succ), diagonal_mul_diagonal]
    congr 1
    ext z
    by_cases h0 : stepVal z s = gs 0 <;>
      simp [h0, Fin.forall_fin_succ]

/-- Kitaev's flux operator `B_h(v, p)` associated with an oriented boundary word `w`: the
orthogonal projection onto configurations with `pathHolonomy z w = h`. -/
noncomputable def faceOp (w : List (OrientedEdge E)) (h : G) : Matrix (E → G) (E → G) ℂ :=
  diagonal fun z => if pathHolonomy z w = h then 1 else 0

theorem faceOp_def (w : List (OrientedEdge E)) (h : G) :
    faceOp w h = diagonal fun z => if pathHolonomy z w = h then 1 else 0 :=
  (rfl)

@[simp]
theorem faceOp_apply (w : List (OrientedEdge E)) (h : G) (x y : E → G) :
    faceOp w h x y = if x = y ∧ pathHolonomy x w = h then 1 else 0 := by
  by_cases hxy : x = y <;> simp [faceOp, hxy]

theorem faceOp_mulVec_single [DecidableEq E] [Fintype G] (w : List (OrientedEdge E)) (h : G)
    (z : E → G) :
    faceOp w h *ᵥ Pi.single z 1 = if pathHolonomy z w = h then Pi.single z 1 else 0 := by
  ext x
  by_cases hz : pathHolonomy z w = h <;> by_cases hx : x = z <;> simp [faceOp, hz, hx]

@[simp]
theorem star_faceOp (w : List (OrientedEdge E)) (h : G) :
    star (faceOp w h) = faceOp w h := by
  simp [faceOp, star_eq_conjTranspose, diagonal_conjTranspose, apply_ite]

theorem faceOp_mul_faceOp [DecidableEq E] [Fintype G] (w : List (OrientedEdge E)) (h k : G) :
    faceOp w h * faceOp w k = if h = k then faceOp w h else 0 := by
  split_ifs with hk
  · subst hk
    simp [faceOp, diagonal_mul_diagonal]
  · ext x y
    simp only [faceOp, diagonal_mul_diagonal, diagonal_apply]
    split_ifs <;> simp_all

theorem isStarProjection_faceOp [DecidableEq E] [Fintype G] (w : List (OrientedEdge E)) (h : G) :
    IsStarProjection (faceOp w h) :=
  ⟨by simp [IsIdempotentElem, faceOp_mul_faceOp], by simp [IsSelfAdjoint]⟩

/-- The flux operators of a boundary word resolve the identity. -/
theorem sum_faceOp [Fintype G] (w : List (OrientedEdge E)) : ∑ h : G, faceOp w h = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [faceOp, Matrix.sum_apply]
  · simp [faceOp, Matrix.sum_apply, one_apply_ne hxy, hxy]

theorem commute_faceOp [DecidableEq E] [Fintype G] (w w' : List (OrientedEdge E)) (h k : G) :
    Commute (faceOp w h) (faceOp w' k) :=
  commute_diagonal _ _

/-- Reversing the boundary orientation replaces `B_h` by `B_(h⁻¹)`. -/
theorem faceOp_reverseWalk (w : List (OrientedEdge E)) (h : G) :
    faceOp (reverseWalk w) h = faceOp w h⁻¹ := by
  simp only [faceOp, pathHolonomy_reverseWalk]
  congr 1; ext z
  exact if_congr (inv_eq_iff_eq_inv) rfl rfl

/-- Kitaev's formula (11): `B_h(v, p)` equals the sum over ordered tuples multiplying to `h` of
the ordered product of single-step label projections `T^±` along the boundary word. -/
theorem faceOp_eq_sum_listProd_stepProj [DecidableEq E] [Fintype G]
    (w : List (OrientedEdge E)) (h : G) :
    faceOp w h =
      ∑ gs ∈ Finset.univ.filter (fun gs : Fin w.length → G => (List.ofFn gs).prod = h),
        (List.ofFn fun i : Fin w.length => stepProj (w.get i) (gs i)).prod := by
  simp_rw [listProd_stepProj_eq_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [faceOp_apply, true_and, Matrix.sum_apply, diagonal_apply_eq]
    have hprod : (List.ofFn fun i : Fin w.length => stepVal x (w.get i)).prod =
        pathHolonomy x w := by
      congr 1
      apply List.ext_getElem <;> simp
    by_cases hx : pathHolonomy x w = h
    · rw [ite_eq_left hx, Finset.sum_eq_single (fun i : Fin w.length => stepVal x (w.get i))]
      · simp
      · intro gs _ hne
        have hnot : ¬∀ i : Fin w.length, stepVal x (w.get i) = gs i := fun hall =>
          hne (funext fun i => (hall i).symm)
        exact ite_eq_right hnot
      · intro hnotmem
        have hmem : (fun i : Fin w.length => stepVal x (w.get i)) ∈
            Finset.univ.filter (fun gs : Fin w.length → G => (List.ofFn gs).prod = h) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprod.trans hx⟩
        exact absurd hmem hnotmem
    · rw [ite_eq_right hx]
      symm
      refine Finset.sum_eq_zero fun gs hgs => ?_
      have hne : gs ≠ fun i : Fin w.length => stepVal x (w.get i) := by
        rintro rfl
        exact hx (hprod.symm.trans (Finset.mem_filter.mp hgs).2)
      have hnot : ¬∀ i : Fin w.length, stepVal x (w.get i) = gs i := fun hall =>
        hne (funext fun i => (hall i).symm)
      exact ite_eq_right hnot
  · simp [faceOp_apply, hxy, Matrix.sum_apply]

/-- Kitaev's flux projector `B(p) = B_1(v, p)`. -/
noncomputable def faceProj (w : List (OrientedEdge E)) : Matrix (E → G) (E → G) ℂ :=
  faceOp w (1 : G)

theorem faceProj_def (w : List (OrientedEdge E)) : faceProj (G := G) w = faceOp w (1 : G) :=
  (rfl)

@[simp]
theorem faceProj_apply (w : List (OrientedEdge E)) (x y : E → G) :
    faceProj (G := G) w x y = if x = y ∧ pathHolonomy x w = 1 then 1 else 0 :=
  faceOp_apply w (1 : G) x y

theorem faceProj_mulVec_single [DecidableEq E] [Fintype G] (w : List (OrientedEdge E))
    (z : E → G) :
    faceProj (G := G) w *ᵥ Pi.single z 1 = if pathHolonomy z w = 1 then Pi.single z 1 else 0 :=
  faceOp_mulVec_single w (1 : G) z

@[simp]
theorem star_faceProj (w : List (OrientedEdge E)) : star (faceProj (G := G) w) = faceProj w :=
  star_faceOp w (1 : G)

theorem isStarProjection_faceProj [DecidableEq E] [Fintype G] (w : List (OrientedEdge E)) :
    IsStarProjection (faceProj (G := G) w) :=
  isStarProjection_faceOp w (1 : G)

theorem commute_faceProj [DecidableEq E] [Fintype G] (w w' : List (OrientedEdge E)) :
    Commute (faceProj (G := G) w) (faceProj (G := G) w') :=
  commute_faceOp w w' (1 : G) (1 : G)

/-- `B(p)` is independent of reversing the orientation of the boundary word. -/
theorem faceProj_reverseWalk (w : List (OrientedEdge E)) :
    faceProj (G := G) (reverseWalk w) = faceProj w := by
  simp [faceProj, faceOp_reverseWalk]

/-- `B(p)` is independent of moving the basepoint along the boundary word. -/
theorem faceProj_append_comm (w₁ w₂ : List (OrientedEdge E)) :
    faceProj (G := G) (w₁ ++ w₂) = faceProj (w₂ ++ w₁) := by
  simp only [faceProj, faceOp]
  congr 1; ext z
  exact if_congr (pathHolonomy_append_eq_one_iff z w₁ w₂) rfl rfl

/-- `B(p)` is independent of cyclically rotating the boundary word. -/
theorem faceProj_rotate (w : List (OrientedEdge E)) (k : ℕ) :
    faceProj (G := G) (w.rotate k) = faceProj w := by
  simp only [faceProj, faceOp]
  congr 1; ext z
  exact if_congr (pathHolonomy_rotate_eq_one_iff z w k) rfl rfl

/-- Gauge-flux covariance: for a closed walk `w` based at `v`, conjugating `B_h(v, p)` by the
gauge transformation `a` yields `B_(a v * h * (a v)⁻¹)(v, p)`. -/
theorem gaugeOp_mul_faceOp [DecidableEq E] [Fintype G] (src tgt : E → V) (a : V → G) {v : V}
    {w : List (OrientedEdge E)} (hw : IsWalk src tgt v v w) (h : G) :
    gaugeOp src tgt a * faceOp w h =
      faceOp w (a v * h * (a v)⁻¹) * gaugeOp src tgt a := by
  rw [faceOp, faceOp, gaugeOp_apply, edgeOp_def, permMatrixHom_apply, diagonal_mul_permMatrix]
  congr 2
  ext z
  refine if_congr ?_ rfl rfl
  have hz_eq : (edgePerm (gaugeToEdge src tgt a))⁻¹.symm z = gaugePerm src tgt a z := by
    ext e
    simp [Equiv.Perm.inv_def]
  rw [hz_eq, pathHolonomy_gaugePerm src tgt a z hw]
  exact ⟨fun hz => by rw [hz], fun hz => mul_left_cancel (mul_right_cancel hz)⟩

/-- Gauge invariance of `B(p)` under every gauge transformation. -/
theorem commute_gaugeOp_faceProj [DecidableEq E] [Fintype G] (src tgt : E → V) (a : V → G)
    {w : List (OrientedEdge E)} (hw : IsClosedWalk src tgt w) :
    Commute (gaugeOp src tgt a) (faceProj (G := G) w) := by
  obtain ⟨v, hv⟩ := hw
  rw [Commute, SemiconjBy, faceProj, gaugeOp_mul_faceOp src tgt a hv 1]
  simp

section VertexCovariance

variable [DecidableEq V] [DecidableEq E] [Fintype G]

/-- Kitaev's vertex-flux covariance relation at the basepoint:
`A_g(v) B_h(v, p) = B_(g h g⁻¹)(v, p) A_g(v)`. -/
theorem vertexOp_mul_faceOp (src tgt : E → V) (v : V) (g : G) {w : List (OrientedEdge E)}
    (hw : IsWalk src tgt v v w) (h : G) :
    vertexOp src tgt v g * faceOp w h = faceOp w (g * h * g⁻¹) * vertexOp src tgt v g := by
  simpa [vertexOp_def] using gaugeOp_mul_faceOp src tgt (Pi.mulSingle v g) hw h

/-- Vertex operators away from the basepoint `v` commute with `B_h(v, p)`. -/
theorem commute_vertexOp_faceOp (src tgt : E → V) {u v : V} (huv : u ≠ v) (g : G)
    {w : List (OrientedEdge E)} (hw : IsWalk src tgt v v w) (h : G) :
    Commute (vertexOp src tgt u g) (faceOp w h) := by
  rw [Commute, SemiconjBy, vertexOp_def, gaugeOp_mul_faceOp src tgt (Pi.mulSingle u g) hw h,
    Pi.mulSingle_eq_of_ne (Ne.symm huv)]
  simp

/-- Vertex-flux covariance at another basepoint `u` along the same face boundary. -/
theorem vertexOp_mul_faceOp_append_comm (src tgt : E → V) {u v : V} (g : G)
    {w₁ w₂ : List (OrientedEdge E)} (hw₁ : IsWalk src tgt v u w₁) (hw₂ : IsWalk src tgt u v w₂)
    (h : G) :
    vertexOp src tgt u g * faceOp (w₂ ++ w₁) h =
      faceOp (w₂ ++ w₁) (g * h * g⁻¹) * vertexOp src tgt u g :=
  vertexOp_mul_faceOp src tgt u g (hw₂.append hw₁) h

/-- Every vertex operator `A_g(v)` commutes with every flux projector `B(p)`. -/
theorem commute_vertexOp_faceProj (src tgt : E → V) (v : V) (g : G)
    {w : List (OrientedEdge E)} (hw : IsClosedWalk src tgt w) :
    Commute (vertexOp src tgt v g) (faceProj (G := G) w) := by
  rw [vertexOp_def]
  exact commute_gaugeOp_faceProj src tgt (Pi.mulSingle v g) hw

/-- Every vertex projector `A(v)` commutes with every flux projector `B(p)`. -/
theorem commute_vertexProj_faceProj (src tgt : E → V) (v : V)
    {w : List (OrientedEdge E)} (hw : IsClosedWalk src tgt w) :
    Commute (vertexProj G src tgt v) (faceProj (G := G) w) := by
  rw [vertexProj_def]
  exact (Commute.sum_left _ _ _ fun g _ => commute_vertexOp_faceProj src tgt v g hw).smul_left _

end VertexCovariance

end FluxOperators

section LocalSupport

variable [Fintype E]

/-- Configurations on `Finset.univ : Finset E` identify with configurations on `E`. -/
private def univEdgeConfigEquiv : (↥(Finset.univ : Finset E) → G) ≃ (E → G) :=
  (Equiv.subtypeUnivEquiv Finset.mem_univ).arrowCongr (.refl _)

private theorem restrict₂_univEdgeConfigEquiv_symm (A : Finset E) (z : E → G) :
    Finset.restrict₂ (π := fun _ => G) (Finset.subset_univ A) (univEdgeConfigEquiv.symm z) =
      A.restrict z :=
  (rfl)

variable [DecidableEq E] [Fintype G] [DecidableEq G]

/-- The native local-algebra inclusion `TauCeti.QuantumSpin.inclusion` of operators supported on
an edge subset `A : Finset E` into operators on `E → G`. -/
noncomputable def edgeInclusion (A : Finset E) :
    Matrix (A → G) (A → G) ℂ →⋆ₐ[ℂ] Matrix (E → G) (E → G) ℂ :=
  (reindexStarAlgEquiv ℂ ℂ univEdgeConfigEquiv).toStarAlgHom.comp
    (QuantumSpin.inclusion (Finset.subset_univ A))

/-- The matrix entries of `edgeInclusion A x`: `x (σ|_A) (τ|_A)` when `σ` and `τ` agree outside
`A`, and `0` otherwise. -/
theorem edgeInclusion_apply (A : Finset E) (x : Matrix (A → G) (A → G) ℂ) (σ τ : E → G) :
    edgeInclusion A x σ τ =
      if ∀ e ∉ A, σ e = τ e then x (A.restrict σ) (A.restrict τ) else 0 := by
  simp only [edgeInclusion, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
    coe_reindexStarAlgEquiv, reindex_apply, submatrix_apply, QuantumSpin.inclusion_apply,
    restrict₂_univEdgeConfigEquiv_symm]
  exact if_congr ⟨fun h e he => h ⟨e, Finset.mem_univ e⟩ he, fun h e he => h e he⟩ rfl rfl

@[simp]
theorem edgeInclusion_inclusion {A B : Finset E} (h : A ⊆ B) (x : Matrix (A → G) (A → G) ℂ) :
    edgeInclusion B (QuantumSpin.inclusion h x) = edgeInclusion A x := by
  simp only [edgeInclusion, StarAlgHom.comp_apply, QuantumSpin.inclusion_inclusion]

/-- When `G` is nonempty, `edgeInclusion A` is injective. -/
theorem edgeInclusion_injective [Nonempty G] (A : Finset E) :
    Function.Injective (edgeInclusion (G := G) A) :=
  (reindexStarAlgEquiv ℂ ℂ univEdgeConfigEquiv).injective.comp
    (QuantumSpin.inclusion_injective (Finset.subset_univ A))

/-- Operators supported on disjoint edge subsets commute. -/
theorem commute_edgeInclusion_edgeInclusion {A B : Finset E} (hAB : Disjoint A B)
    (x : Matrix (A → G) (A → G) ℂ) (y : Matrix (B → G) (B → G) ℂ) :
    Commute (edgeInclusion A x) (edgeInclusion B y) := by
  rw [edgeInclusion, edgeInclusion, StarAlgHom.comp_apply, StarAlgHom.comp_apply]
  exact (QuantumSpin.commute_inclusion_inclusion (Finset.subset_univ A) (Finset.subset_univ B) hAB x
    y).map (reindexStarAlgEquiv ℂ ℂ univEdgeConfigEquiv).toStarAlgHom

/-- The finite set of edges incident to a vertex `v`. -/
def starEdges [DecidableEq V] (src tgt : E → V) (v : V) : Finset E :=
  Finset.univ.filter fun e => src e = v ∨ tgt e = v

omit [DecidableEq E] [Fintype G] [DecidableEq G] in
@[simp]
theorem mem_starEdges_iff [DecidableEq V] {src tgt : E → V} {v : V} {e : E} :
    e ∈ starEdges src tgt v ↔ src e = v ∨ tgt e = v := by
  simp [starEdges]

private theorem diagonal_mem_range_edgeInclusion [Group G] (A : Finset E) (d : (E → G) → ℂ)
    (hd : ∀ z z' : E → G, (∀ e ∈ A, z e = z' e) → d z = d z') :
    diagonal d ∈ Set.range (edgeInclusion (G := G) A) := by
  refine ⟨diagonal fun σ => d (Function.updateFinset 1 A σ), ?_⟩
  ext x y
  rw [edgeInclusion_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [forall_true_iff, ↓reduceIte, diagonal_apply_eq]
    exact hd _ _ fun e he => by simp [he]
  · simp only [diagonal_apply_ne _ hxy]
    split_ifs with hoff
    · have hne : A.restrict x ≠ A.restrict y := fun h => hxy <| funext fun e => by
        by_cases he : e ∈ A
        · exact congrFun h ⟨e, he⟩
        · exact hoff e he
      exact diagonal_apply_ne _ hne
    · rfl

private theorem edgeOp_mem_range_edgeInclusion [Group G] (A : Finset E) (c : E → G × G)
    (hc : ∀ e ∉ A, c e = 1) :
    edgeOp c ∈ Set.range (edgeInclusion (G := G) A) := by
  refine ⟨Matrix.of fun σ τ =>
      if ∀ e : A, σ e = (c e).1 * τ e * (c e).2⁻¹ then 1 else 0, ?_⟩
  ext x y
  rw [edgeInclusion_apply, edgeOp_apply]
  simp only [Matrix.of_apply, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hoff, hin⟩
    funext e
    rw [edgePerm_apply]
    by_cases he : e ∈ A
    · exact hin ⟨e, he⟩
    · simp [hc e he, hoff e he]
  · intro h
    refine ⟨fun e he => by simpa [hc e he] using congrFun h e, fun e => ?_⟩
    simpa [edgePerm_apply] using congrFun h e

/-- `labelProj e h` is supported on `{e}`. -/
theorem labelProj_mem_range_edgeInclusion (e : E) (h : G) :
    labelProj e h ∈ Set.range (edgeInclusion (G := G) {e}) := by
  refine ⟨diagonal fun σ => if σ ⟨e, Finset.mem_singleton_self e⟩ = h then 1 else 0, ?_⟩
  ext x y
  rw [edgeInclusion_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [labelProj_apply, Finset.restrict]
    rfl
  · simp only [labelProj_apply, hxy, false_and, ↓reduceIte]
    split_ifs with hoff
    · have hne : ({e} : Finset E).restrict x ≠ ({e} : Finset E).restrict y := fun heq =>
        hxy <| funext fun e' => by
          by_cases he' : e' ∈ ({e} : Finset E)
          · exact congrFun heq ⟨e', he'⟩
          · exact hoff e' he'
      exact diagonal_apply_ne _ hne
    · rfl

/-- `leftShift e g` is supported on `{e}`. -/
theorem leftShift_mem_range_edgeInclusion [Group G] (e : E) (g : G) :
    leftShift e g ∈ Set.range (edgeInclusion (G := G) {e}) := by
  rw [leftShift_def]
  exact edgeOp_mem_range_edgeInclusion {e} _ fun e' he' => by
    simp [Pi.mulSingle_eq_of_ne (by simpa using he')]

/-- `rightShift e g` is supported on `{e}`. -/
theorem rightShift_mem_range_edgeInclusion [Group G] (e : E) (g : G) :
    rightShift e g ∈ Set.range (edgeInclusion (G := G) {e}) := by
  rw [rightShift_def]
  exact edgeOp_mem_range_edgeInclusion {e} _ fun e' he' => by
    simp [Pi.mulSingle_eq_of_ne (by simpa using he')]

/-- `vertexOp src tgt v g` is supported on `starEdges src tgt v`. -/
theorem vertexOp_mem_range_edgeInclusion [Group G] [DecidableEq V] (src tgt : E → V) (v : V)
    (g : G) :
    vertexOp src tgt v g ∈ Set.range (edgeInclusion (G := G) (starEdges src tgt v)) := by
  rw [vertexOp_def, gaugeOp_apply]
  refine edgeOp_mem_range_edgeInclusion (starEdges src tgt v) _ fun e he => ?_
  have hns : src e ≠ v := fun h => he (by simp [h])
  have hnt : tgt e ≠ v := fun h => he (by simp [h])
  simp [gaugeToEdge_apply, Pi.mulSingle_eq_of_ne hns, Pi.mulSingle_eq_of_ne hnt, Prod.one_eq_mk]

/-- `vertexProj G src tgt v` is supported on `starEdges src tgt v`. -/
theorem vertexProj_mem_range_edgeInclusion [Group G] [DecidableEq V] (src tgt : E → V) (v : V) :
    vertexProj G src tgt v ∈ Set.range (edgeInclusion (G := G) (starEdges src tgt v)) := by
  rw [vertexProj_def]
  have hsub (g : G) : vertexOp src tgt v g ∈
      (edgeInclusion (G := G) (starEdges src tgt v)).range :=
    vertexOp_mem_range_edgeInclusion src tgt v g
  exact (edgeInclusion (G := G) (starEdges src tgt v)).range.smul_mem
    (sum_mem fun g _ => hsub g) _

/-- `faceOp w h` is supported on `edgeSupport w`. -/
theorem faceOp_mem_range_edgeInclusion [Group G] (w : List (OrientedEdge E)) (h : G) :
    faceOp w h ∈ Set.range (edgeInclusion (G := G) (edgeSupport w)) :=
  diagonal_mem_range_edgeInclusion (edgeSupport w) _ fun z z' hz => by
    rw [pathHolonomy_congr hz]

/-- `faceProj w` is supported on `edgeSupport w`. -/
theorem faceProj_mem_range_edgeInclusion [Group G] (w : List (OrientedEdge E)) :
    faceProj (G := G) w ∈ Set.range (edgeInclusion (G := G) (edgeSupport w)) :=
  faceOp_mem_range_edgeInclusion w (1 : G)

end LocalSupport

end TauCeti.QuantumDoubleModel
