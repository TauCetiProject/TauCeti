/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.Gauge
public import TauCeti.Combinatorics.Graph.Serre.OfEnds
public import TauCeti.Combinatorics.Graph.Serre.Path.Basic
import Mathlib.Data.List.Rotate
import TauCeti.Data.Finset.Update
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Oriented boundary walks, holonomy, and flux operators of the quantum double model

Building on the edge operators and vertex gauge projectors in
`TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.Gauge`, this file introduces
boundary walks, based holonomies, Kitaev's flux operators `B_h(v, p)` and flux projectors `B(p)`,
gauge-flux covariance, and the support bridge to the native local algebras
`TauCeti.QuantumSpin.inclusion`.

## Boundary words, walks, and holonomy

A boundary word `w : List (E × Bool)` is a list of darts of the Serre graph
`TauCeti.SerreGraph.ofEnds src tgt`: `(e, true)` runs from `src e` to `tgt e` and contributes
`(z e)⁻¹` to the holonomy (`stepVal`); `(e, false)` runs from `tgt e` to `src e` and contributes
`z e`. Reversal of words is Mathlib's `FreeGroup.invRev`. This matches the gauge action
`z_e ↦ a_(tgt e) z_e a_(src e)⁻¹` of `Gauge.lean`: along any walk `w` from `u` to `v`
(`IsWalk src tgt u v w`, i.e., the dart list of a path in `SerreGraph.ofEnds src tgt`), the
holonomy `pathHolonomy z w = FreeGroup.lift (fun e => (z e)⁻¹) (FreeGroup.mk w)` transforms as
`a u * pathHolonomy z w * (a v)⁻¹` (`pathHolonomy_gaugePerm`). In particular, flatness
(`pathHolonomy z w = 1`) of a closed walk is invariant under gauge transformations and under
cyclic rotation of the basepoint.

## Flux operators and gauge-flux covariance

For a boundary word `w : List (E × Bool)` and `h : G`, the flux operator `faceOp w h`
(Kitaev's `B_h(v, p)`) is the diagonal orthogonal projection onto configurations with
`pathHolonomy z w = h`. It agrees with the ordered sum of products of single-edge projections
`stepProj` (Kitaev's formula (11), `faceOp_eq_sum_listProd_stepProj`). The flux projector
`faceProj w` (Kitaev's `B(p)`) is `faceOp w 1`; it is independent of the choice of basepoint along
the boundary word (`faceProj_append_comm`, `faceProj_rotate`) and invariant under reversing the
orientation (`faceProj_invRev`).

Moving a diagonal matrix past `gaugeOp src tgt a` precomposes its diagonal entries by
`gaugePerm src tgt a` (`diagonal_mul_gaugeOp`). For a closed walk `w` based at `v`, this yields
Kitaev's covariance relation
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

section Walks

/-- The finite set of underlying edges appearing in a boundary word. -/
def edgeSupport [DecidableEq E] (w : List (E × Bool)) : Finset E :=
  (w.map Prod.fst).toFinset

@[simp]
theorem mem_edgeSupport_iff [DecidableEq E] {w : List (E × Bool)} {e : E} :
    e ∈ edgeSupport w ↔ ∃ d ∈ w, d.1 = e := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_nil [DecidableEq E] :
    edgeSupport ([] : List (E × Bool)) = ∅ := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_cons [DecidableEq E] (d : E × Bool) (w : List (E × Bool)) :
    edgeSupport (d :: w) = insert d.1 (edgeSupport w) := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_append [DecidableEq E] (w₁ w₂ : List (E × Bool)) :
    edgeSupport (w₁ ++ w₂) = edgeSupport w₁ ∪ edgeSupport w₂ := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_invRev [DecidableEq E] (w : List (E × Bool)) :
    edgeSupport (FreeGroup.invRev w) = edgeSupport w := by
  ext e
  simp only [mem_edgeSupport_iff, FreeGroup.invRev, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨(d.1, !d.2), ⟨d, hd, rfl⟩, rfl⟩

@[simp]
theorem edgeSupport_rotate [DecidableEq E] (w : List (E × Bool)) (k : ℕ) :
    edgeSupport (w.rotate k) = edgeSupport w := by
  ext e
  simp [mem_edgeSupport_iff, List.mem_rotate]

/-- Predicate asserting that `w` is the dart list of a path from `u` to `v` in
`SerreGraph.ofEnds src tgt`. -/
def IsWalk (src tgt : E → V) (u v : V) (w : List (E × Bool)) : Prop :=
  ∃ p : (SerreGraph.ofEnds src tgt).Path u v,
    SerreGraph.Path.darts (SerreGraph.ofEnds src tgt) p = w

theorem isWalk_iff_cons_map_tgt {src tgt : E → V} {u v : V} {w : List (E × Bool)} :
    IsWalk src tgt u v w ↔
      u :: w.map (SerreGraph.ofEnds src tgt).tgt =
        w.map (SerreGraph.ofEnds src tgt).src ++ [v] :=
  ⟨fun ⟨p, hp⟩ => hp ▸ SerreGraph.Path.cons_map_tgt_darts _ p,
    SerreGraph.exists_path_darts_eq (SerreGraph.ofEnds src tgt) w⟩

@[simp]
theorem isWalk_nil_iff {src tgt : E → V} {u v : V} :
    IsWalk src tgt u v [] ↔ u = v := by
  simp [isWalk_iff_cons_map_tgt]

@[simp]
theorem isWalk_cons_iff {src tgt : E → V} {u v : V} {d : E × Bool} {l : List (E × Bool)} :
    IsWalk src tgt u v (d :: l) ↔
      (SerreGraph.ofEnds src tgt).src d = u ∧
        IsWalk src tgt ((SerreGraph.ofEnds src tgt).tgt d) v l := by
  simp only [isWalk_iff_cons_map_tgt, List.map_cons, List.cons_append, List.cons.injEq, eq_comm]

theorem IsWalk.append {src tgt : E → V} {u v w : V} {l₁ l₂ : List (E × Bool)}
    (h₁ : IsWalk src tgt u v l₁) (h₂ : IsWalk src tgt v w l₂) :
    IsWalk src tgt u w (l₁ ++ l₂) := by
  let := (SerreGraph.ofEnds src tgt).toQuiver
  obtain ⟨p₁, rfl⟩ := h₁
  obtain ⟨p₂, rfl⟩ := h₂
  exact ⟨p₁.comp p₂, SerreGraph.Path.darts_comp _ p₁ p₂⟩

theorem isWalk_append_iff {src tgt : E → V} {u w : V} {l₁ l₂ : List (E × Bool)} :
    IsWalk src tgt u w (l₁ ++ l₂) ↔
      ∃ v, IsWalk src tgt u v l₁ ∧ IsWalk src tgt v w l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons d l₁ ih =>
    simp only [List.cons_append, isWalk_cons_iff, ih]
    constructor
    · rintro ⟨hd, v, h₁, h₂⟩
      exact ⟨v, ⟨hd, h₁⟩, h₂⟩
    · rintro ⟨v, ⟨hd, h₁⟩, h₂⟩
      exact ⟨hd, v, h₁, h₂⟩

theorem IsWalk.invRev {src tgt : E → V} {u v : V} {l : List (E × Bool)}
    (h : IsWalk src tgt u v l) : IsWalk src tgt v u (FreeGroup.invRev l) := by
  let := (SerreGraph.ofEnds src tgt).toQuiver
  let := (SerreGraph.ofEnds src tgt).toQuiverHasInvolutiveReverse
  obtain ⟨p, rfl⟩ := h
  refine ⟨p.reverse, ?_⟩
  rw [SerreGraph.Path.darts_reverse, FreeGroup.invRev, List.map_reverse]

theorem isWalk_invRev_iff {src tgt : E → V} {u v : V} {l : List (E × Bool)} :
    IsWalk src tgt v u (FreeGroup.invRev l) ↔ IsWalk src tgt u v l :=
  ⟨fun h => by simpa [FreeGroup.invRev_invRev] using h.invRev, IsWalk.invRev⟩

/-- Predicate asserting that `w` is a closed oriented boundary walk at some base vertex. -/
def IsClosedWalk (src tgt : E → V) (w : List (E × Bool)) : Prop :=
  ∃ v, IsWalk src tgt v v w

theorem IsClosedWalk.of_isWalk {src tgt : E → V} {v : V} {w : List (E × Bool)}
    (h : IsWalk src tgt v v w) : IsClosedWalk src tgt w :=
  ⟨v, h⟩

theorem IsClosedWalk.nil {src tgt : E → V} (v : V) :
    IsClosedWalk src tgt ([] : List (E × Bool)) := by
  let := (SerreGraph.ofEnds src tgt).toQuiver
  exact ⟨v, ⟨.nil, SerreGraph.Path.darts_nil (SerreGraph.ofEnds src tgt) v⟩⟩

theorem IsClosedWalk.invRev {src tgt : E → V} {w : List (E × Bool)}
    (h : IsClosedWalk src tgt w) : IsClosedWalk src tgt (FreeGroup.invRev w) :=
  let ⟨v, hv⟩ := h
  ⟨v, hv.invRev⟩

theorem IsClosedWalk.append_comm {src tgt : E → V} {w₁ w₂ : List (E × Bool)}
    (h : IsClosedWalk src tgt (w₁ ++ w₂)) : IsClosedWalk src tgt (w₂ ++ w₁) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, h₁, h₂⟩ := isWalk_append_iff.mp hu
  exact ⟨v, h₂.append h₁⟩

theorem IsClosedWalk.rotate {src tgt : E → V} {w : List (E × Bool)}
    (h : IsClosedWalk src tgt w) (k : ℕ) : IsClosedWalk src tgt (w.rotate k) := by
  rw [List.rotate_eq_drop_append_take_mod]
  exact IsClosedWalk.append_comm (by rwa [List.take_append_drop])

end Walks

section Holonomy

variable [Group G]

/-- The holonomy factor of one oriented dart: `(z e)⁻¹` when traversing along `src → tgt`
(`d.2 = true`), and `z e` when traversing against it (`d.2 = false`). -/
def stepVal (z : E → G) (d : E × Bool) : G :=
  if d.2 then (z d.1)⁻¹ else z d.1

@[simp]
theorem stepVal_mk_true (z : E → G) (e : E) : stepVal z (e, true) = (z e)⁻¹ :=
  (rfl)

@[simp]
theorem stepVal_mk_false (z : E → G) (e : E) : stepVal z (e, false) = z e :=
  (rfl)

@[simp]
theorem stepVal_mk_not (z : E → G) (e : E) (b : Bool) :
    stepVal z (e, !b) = (stepVal z (e, b))⁻¹ := by
  cases b <;> simp

@[simp]
theorem stepVal_one (d : E × Bool) : stepVal (1 : E → G) d = 1 := by
  cases d with | mk e f => cases f <;> simp

/-- Under a gauge transformation `a`, a single oriented step transforms by conjugating with the
gauge values at its endpoints. -/
theorem stepVal_gaugePerm (src tgt : E → V) (a : V → G) (z : E → G) (d : E × Bool) :
    stepVal (gaugePerm src tgt a z) d =
      a ((SerreGraph.ofEnds src tgt).src d) * stepVal z d *
        (a ((SerreGraph.ofEnds src tgt).tgt d))⁻¹ := by
  cases d with
  | mk e f =>
    cases f <;> simp [gaugePerm_apply, mul_assoc]

/-- The ordered holonomy product of a configuration `z` along a boundary word `w`, defined as the
free-group evaluation sending each edge `e` to `(z e)⁻¹`. -/
def pathHolonomy (z : E → G) (w : List (E × Bool)) : G :=
  FreeGroup.lift (fun e => (z e)⁻¹) (FreeGroup.mk w)

theorem pathHolonomy_eq_prod_map_stepVal (z : E → G) (w : List (E × Bool)) :
    pathHolonomy z w = (w.map (stepVal z)).prod := by
  rw [pathHolonomy, FreeGroup.lift_mk]
  congr 1
  exact List.map_congr_left fun ⟨e, f⟩ _ => by cases f <;> simp

@[simp]
theorem pathHolonomy_nil (z : E → G) : pathHolonomy z ([] : List (E × Bool)) = 1 := by
  simp [pathHolonomy_eq_prod_map_stepVal]

@[simp]
theorem pathHolonomy_cons (z : E → G) (d : E × Bool) (w : List (E × Bool)) :
    pathHolonomy z (d :: w) = stepVal z d * pathHolonomy z w := by
  simp [pathHolonomy_eq_prod_map_stepVal]

theorem pathHolonomy_singleton (z : E → G) (d : E × Bool) :
    pathHolonomy z [d] = stepVal z d := by
  simp [pathHolonomy_eq_prod_map_stepVal]

@[simp]
theorem pathHolonomy_append (z : E → G) (w₁ w₂ : List (E × Bool)) :
    pathHolonomy z (w₁ ++ w₂) = pathHolonomy z w₁ * pathHolonomy z w₂ := by
  rw [pathHolonomy, ← FreeGroup.mul_mk, map_mul]
  rfl

@[simp]
theorem pathHolonomy_one (w : List (E × Bool)) : pathHolonomy (1 : E → G) w = 1 := by
  rw [pathHolonomy_eq_prod_map_stepVal]
  exact List.prod_eq_one (by simp)

/-- Reversing a boundary word inverts its holonomy. -/
theorem pathHolonomy_invRev (z : E → G) (w : List (E × Bool)) :
    pathHolonomy z (FreeGroup.invRev w) = (pathHolonomy z w)⁻¹ := by
  rw [pathHolonomy, ← FreeGroup.inv_mk, map_inv]
  rfl

/-- Moving the basepoint along a word conjugates the holonomy. -/
theorem pathHolonomy_append_comm (z : E → G) (w₁ w₂ : List (E × Bool)) :
    pathHolonomy z (w₂ ++ w₁) =
      (pathHolonomy z w₁)⁻¹ * pathHolonomy z (w₁ ++ w₂) * pathHolonomy z w₁ := by
  simp

theorem pathHolonomy_append_eq_one_iff (z : E → G) (w₁ w₂ : List (E × Bool)) :
    pathHolonomy z (w₁ ++ w₂) = 1 ↔ pathHolonomy z (w₂ ++ w₁) = 1 := by
  rw [pathHolonomy_append, pathHolonomy_append, mul_eq_one_comm]

theorem pathHolonomy_rotate_eq_one_iff (z : E → G) (w : List (E × Bool)) (k : ℕ) :
    pathHolonomy z (w.rotate k) = 1 ↔ pathHolonomy z w = 1 := by
  rw [List.rotate_eq_drop_append_take_mod, ← pathHolonomy_append_eq_one_iff,
    List.take_append_drop]

/-- The holonomy of `w` depends only on the labels of edges in `edgeSupport w`. -/
theorem pathHolonomy_congr [DecidableEq E] {z z' : E → G} {w : List (E × Bool)}
    (h : ∀ e ∈ edgeSupport w, z e = z' e) :
    pathHolonomy z w = pathHolonomy z' w := by
  rw [pathHolonomy_eq_prod_map_stepVal, pathHolonomy_eq_prod_map_stepVal]
  congr 1
  refine List.map_congr_left fun ⟨e, f⟩ hd => ?_
  have he : z e = z' e := h e (mem_edgeSupport_iff.mpr ⟨(e, f), hd, rfl⟩)
  cases f <;> simp [he]

/-- Under a gauge transformation `a`, the holonomy along a walk from `u` to `v` transforms as
`a u * pathHolonomy z w * (a v)⁻¹`. -/
theorem pathHolonomy_gaugePerm (src tgt : E → V) (a : V → G) (z : E → G)
    {u v : V} {w : List (E × Bool)} (hw : IsWalk src tgt u v w) :
    pathHolonomy (gaugePerm src tgt a z) w = a u * pathHolonomy z w * (a v)⁻¹ := by
  obtain ⟨p, rfl⟩ := hw
  induction p with
  | nil =>
    rw [SerreGraph.Path.darts_nil (SerreGraph.ofEnds src tgt)]
    simp
  | cons p e ih =>
    rw [SerreGraph.Path.darts_cons, pathHolonomy_append, pathHolonomy_append, ih,
      pathHolonomy_singleton, pathHolonomy_singleton, stepVal_gaugePerm, e.property.1, e.property.2]
    simp [mul_assoc]

/-- Flatness of a closed walk is invariant under gauge transformations. -/
theorem pathHolonomy_gaugePerm_eq_one_iff (src tgt : E → V) (a : V → G) (z : E → G)
    {w : List (E × Bool)} (hw : IsClosedWalk src tgt w) :
    pathHolonomy (gaugePerm src tgt a z) w = 1 ↔ pathHolonomy z w = 1 := by
  obtain ⟨v, hv⟩ := hw
  rw [pathHolonomy_gaugePerm src tgt a z hv, conj_eq_one_iff]

end Holonomy

section FluxOperators

variable [Fintype E] [Group G] [DecidableEq G]

/-- The single-step label projection matching `stepVal`: `T⁻_g` on a forward dart and `T⁺_g` on
a backward dart. -/
noncomputable def stepProj (d : E × Bool) (g : G) :
    Matrix (E → G) (E → G) ℂ :=
  if d.2 then labelProj d.1 g⁻¹ else labelProj d.1 g

theorem stepProj_eq_diagonal (d : E × Bool) (g : G) :
    stepProj d g = diagonal fun z => if stepVal z d = g then 1 else 0 := by
  cases d with
  | mk e f =>
    cases f
    · simp [stepProj, labelProj_def, stepVal]
    · simp only [stepProj, ↓reduceIte, labelProj_def, stepVal]
      congr 1; ext z
      exact if_congr
        (show z e = g⁻¹ ↔ (z e)⁻¹ = g from ⟨fun h => by simp [h], fun h => by simp [← h]⟩)
        rfl rfl

theorem isStarProjection_stepProj [DecidableEq E] [Fintype G] (d : E × Bool) (g : G) :
    IsStarProjection (stepProj d g) := by
  cases d with
  | mk e f => cases f <;> exact isStarProjection_labelProj _ _

theorem commute_stepProj [DecidableEq E] [Fintype G] (d d' : E × Bool) (g g' : G) :
    Commute (stepProj d g) (stepProj d' g') := by
  rw [stepProj_eq_diagonal, stepProj_eq_diagonal]
  exact commute_diagonal _ _

/-- Product of `stepProj` along a boundary word as a single diagonal projection. -/
private theorem listProd_stepProj_eq_diagonal [DecidableEq E] [Fintype G]
    (w : List (E × Bool)) (gs : Fin w.length → G) :
    (List.ofFn fun i : Fin w.length => stepProj (w.get i) (gs i)).prod =
      diagonal fun z => if ∀ i : Fin w.length, stepVal z (w.get i) = gs i then 1 else 0 := by
  induction w with
  | nil =>
    simp only [List.length_nil, List.ofFn_zero, List.prod_nil, Fin.forall_fin_zero, ↓reduceIte,
      diagonal_one]
  | cons d w ih =>
    simp only [List.length_cons, List.ofFn_succ, List.prod_cons, List.get_eq_getElem]
    change stepProj d (gs 0) *
      (List.ofFn fun i : Fin w.length => stepProj (w.get i) (gs i.succ)).prod = _
    rw [stepProj_eq_diagonal, ih (fun i => gs i.succ), diagonal_mul_diagonal]
    congr 1
    ext z
    by_cases h0 : stepVal z d = gs 0 <;>
      simp [h0, Fin.forall_fin_succ]

/-- Kitaev's flux operator `B_h(v, p)` associated with a boundary word `w`: the orthogonal
projection onto configurations with `pathHolonomy z w = h`. -/
noncomputable def faceOp (w : List (E × Bool)) (h : G) : Matrix (E → G) (E → G) ℂ :=
  diagonal fun z => if pathHolonomy z w = h then 1 else 0

theorem faceOp_def (w : List (E × Bool)) (h : G) :
    faceOp w h = diagonal fun z => if pathHolonomy z w = h then 1 else 0 :=
  (rfl)

@[simp]
theorem faceOp_apply (w : List (E × Bool)) (h : G) (x y : E → G) :
    faceOp w h x y = if x = y ∧ pathHolonomy x w = h then 1 else 0 := by
  by_cases hxy : x = y <;> simp [faceOp, hxy]

theorem faceOp_mulVec_single [DecidableEq E] [Fintype G] (w : List (E × Bool)) (h : G)
    (z : E → G) :
    faceOp w h *ᵥ Pi.single z 1 = if pathHolonomy z w = h then Pi.single z 1 else 0 := by
  ext x
  by_cases hz : pathHolonomy z w = h <;> by_cases hx : x = z <;> simp [faceOp, hz, hx]

@[simp]
theorem star_faceOp (w : List (E × Bool)) (h : G) :
    star (faceOp w h) = faceOp w h := by
  simp [faceOp, star_eq_conjTranspose, diagonal_conjTranspose, apply_ite]

theorem faceOp_mul_faceOp [DecidableEq E] [Fintype G] (w : List (E × Bool)) (h k : G) :
    faceOp w h * faceOp w k = if h = k then faceOp w h else 0 := by
  split_ifs with hk
  · subst hk
    simp [faceOp, diagonal_mul_diagonal]
  · ext x y
    simp only [faceOp, diagonal_mul_diagonal, diagonal_apply]
    split_ifs <;> simp_all

theorem isStarProjection_faceOp [DecidableEq E] [Fintype G] (w : List (E × Bool)) (h : G) :
    IsStarProjection (faceOp w h) :=
  ⟨by simp [IsIdempotentElem, faceOp_mul_faceOp], by simp [IsSelfAdjoint]⟩

/-- The flux operators of a boundary word resolve the identity. -/
theorem sum_faceOp [Fintype G] (w : List (E × Bool)) : ∑ h : G, faceOp w h = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [faceOp, Matrix.sum_apply]
  · simp [faceOp, Matrix.sum_apply, one_apply_ne hxy, hxy]

theorem commute_faceOp [DecidableEq E] [Fintype G] (w w' : List (E × Bool)) (h k : G) :
    Commute (faceOp w h) (faceOp w' k) :=
  commute_diagonal _ _

/-- Reversing the boundary orientation replaces `B_h` by `B_(h⁻¹)`. -/
theorem faceOp_invRev (w : List (E × Bool)) (h : G) :
    faceOp (FreeGroup.invRev w) h = faceOp w h⁻¹ := by
  simp only [faceOp, pathHolonomy_invRev]
  congr 1; ext z
  exact if_congr inv_eq_iff_eq_inv rfl rfl

/-- Kitaev's formula (11): `B_h(v, p)` equals the sum over ordered tuples multiplying to `h` of
the ordered product of single-step label projections `T^±` along the boundary word. -/
theorem faceOp_eq_sum_listProd_stepProj [DecidableEq E] [Fintype G]
    (w : List (E × Bool)) (h : G) :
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
      rw [pathHolonomy_eq_prod_map_stepVal]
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
noncomputable def faceProj (w : List (E × Bool)) : Matrix (E → G) (E → G) ℂ :=
  faceOp w (1 : G)

theorem faceProj_def (w : List (E × Bool)) : faceProj (G := G) w = faceOp w (1 : G) :=
  (rfl)

@[simp]
theorem faceProj_apply (w : List (E × Bool)) (x y : E → G) :
    faceProj (G := G) w x y = if x = y ∧ pathHolonomy x w = 1 then 1 else 0 :=
  faceOp_apply w (1 : G) x y

theorem faceProj_mulVec_single [DecidableEq E] [Fintype G] (w : List (E × Bool))
    (z : E → G) :
    faceProj (G := G) w *ᵥ Pi.single z 1 = if pathHolonomy z w = 1 then Pi.single z 1 else 0 :=
  faceOp_mulVec_single w (1 : G) z

@[simp]
theorem star_faceProj (w : List (E × Bool)) : star (faceProj (G := G) w) = faceProj w :=
  star_faceOp w (1 : G)

theorem isStarProjection_faceProj [DecidableEq E] [Fintype G] (w : List (E × Bool)) :
    IsStarProjection (faceProj (G := G) w) :=
  isStarProjection_faceOp w (1 : G)

theorem commute_faceProj [DecidableEq E] [Fintype G] (w w' : List (E × Bool)) :
    Commute (faceProj (G := G) w) (faceProj (G := G) w') :=
  commute_faceOp w w' (1 : G) (1 : G)

/-- `B(p)` is independent of reversing the orientation of the boundary word. -/
theorem faceProj_invRev (w : List (E × Bool)) :
    faceProj (G := G) (FreeGroup.invRev w) = faceProj w := by
  simp [faceProj, faceOp_invRev]

/-- `B(p)` is independent of moving the basepoint along the boundary word. -/
theorem faceProj_append_comm (w₁ w₂ : List (E × Bool)) :
    faceProj (G := G) (w₁ ++ w₂) = faceProj (w₂ ++ w₁) := by
  simp only [faceProj, faceOp]
  congr 1; ext z
  exact if_congr (pathHolonomy_append_eq_one_iff z w₁ w₂) rfl rfl

/-- `B(p)` is independent of cyclically rotating the boundary word. -/
theorem faceProj_rotate (w : List (E × Bool)) (k : ℕ) :
    faceProj (G := G) (w.rotate k) = faceProj w := by
  simp only [faceProj, faceOp]
  congr 1; ext z
  exact if_congr (pathHolonomy_rotate_eq_one_iff z w k) rfl rfl

/-- Moving a diagonal matrix past `gaugeOp src tgt a` precomposes its diagonal entries by
`gaugePerm src tgt a`. -/
theorem diagonal_mul_gaugeOp [DecidableEq E] [Fintype G] (src tgt : E → V) (a : V → G)
    (d : (E → G) → ℂ) :
    diagonal d * gaugeOp src tgt a =
      gaugeOp src tgt a * diagonal (d ∘ gaugePerm src tgt a) := by
  rw [gaugeOp_apply, edgeOp_def, permMatrixHom_apply, diagonal_mul_permMatrix,
    Equiv.Perm.inv_def, Equiv.symm_symm]
  congr 2
  ext z
  congr 1
  ext e
  simp [gaugePerm_apply]

/-- Gauge-flux covariance: for a closed walk `w` based at `v`, conjugating `B_h(v, p)` by the
gauge transformation `a` yields `B_(a v * h * (a v)⁻¹)(v, p)`. -/
theorem gaugeOp_mul_faceOp [DecidableEq E] [Fintype G] (src tgt : E → V) (a : V → G) {v : V}
    {w : List (E × Bool)} (hw : IsWalk src tgt v v w) (h : G) :
    gaugeOp src tgt a * faceOp w h =
      faceOp w (a v * h * (a v)⁻¹) * gaugeOp src tgt a := by
  rw [faceOp, faceOp, diagonal_mul_gaugeOp]
  congr 2; ext z
  exact if_congr (by rw [pathHolonomy_gaugePerm src tgt a z hw]; simp) rfl rfl

/-- Gauge invariance of `B(p)` under every gauge transformation. -/
theorem commute_gaugeOp_faceProj [DecidableEq E] [Fintype G] (src tgt : E → V) (a : V → G)
    {w : List (E × Bool)} (hw : IsClosedWalk src tgt w) :
    Commute (gaugeOp src tgt a) (faceProj (G := G) w) := by
  obtain ⟨v, hv⟩ := hw
  rw [Commute, SemiconjBy, faceProj, gaugeOp_mul_faceOp src tgt a hv 1]
  simp

section VertexCovariance

variable [DecidableEq V] [DecidableEq E] [Fintype G]

/-- Kitaev's vertex-flux covariance relation at the basepoint:
`A_g(v) B_h(v, p) = B_(g h g⁻¹)(v, p) A_g(v)`. -/
theorem vertexOp_mul_faceOp (src tgt : E → V) (v : V) (g : G) {w : List (E × Bool)}
    (hw : IsWalk src tgt v v w) (h : G) :
    vertexOp src tgt v g * faceOp w h = faceOp w (g * h * g⁻¹) * vertexOp src tgt v g := by
  simpa [vertexOp_def] using gaugeOp_mul_faceOp src tgt (Pi.mulSingle v g) hw h

/-- Vertex operators away from the basepoint `v` commute with `B_h(v, p)`. -/
theorem commute_vertexOp_faceOp (src tgt : E → V) {u v : V} (huv : u ≠ v) (g : G)
    {w : List (E × Bool)} (hw : IsWalk src tgt v v w) (h : G) :
    Commute (vertexOp src tgt u g) (faceOp w h) := by
  rw [Commute, SemiconjBy, vertexOp_def, gaugeOp_mul_faceOp src tgt (Pi.mulSingle u g) hw h,
    Pi.mulSingle_eq_of_ne (Ne.symm huv)]
  simp

/-- Every vertex operator `A_g(v)` commutes with every flux projector `B(p)`. -/
theorem commute_vertexOp_faceProj (src tgt : E → V) (v : V) (g : G)
    {w : List (E × Bool)} (hw : IsClosedWalk src tgt w) :
    Commute (vertexOp src tgt v g) (faceProj (G := G) w) := by
  rw [vertexOp_def]
  exact commute_gaugeOp_faceProj src tgt (Pi.mulSingle v g) hw

/-- Every vertex projector `A(v)` commutes with every flux projector `B(p)`. -/
theorem commute_vertexProj_faceProj (src tgt : E → V) (v : V)
    {w : List (E × Bool)} (hw : IsClosedWalk src tgt w) :
    Commute (vertexProj G src tgt v) (faceProj (G := G) w) := by
  rw [vertexProj_def]
  exact (Commute.sum_left _ _ _ fun g _ => commute_vertexOp_faceProj src tgt v g hw).smul_left _

end VertexCovariance

end FluxOperators

section LocalSupport

variable [Fintype E]

/-- The finite set of edges incident to a vertex `v`. -/
def starEdges [DecidableEq V] (src tgt : E → V) (v : V) : Finset E :=
  Finset.univ.filter fun e => src e = v ∨ tgt e = v

@[simp]
theorem mem_starEdges_iff [DecidableEq V] {src tgt : E → V} {v : V} {e : E} :
    e ∈ starEdges src tgt v ↔ src e = v ∨ tgt e = v := by
  simp [starEdges]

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

private theorem diagonal_mem_range_edgeInclusion [Nonempty G] (A : Finset E) (d : (E → G) → ℂ)
    (hd : ∀ z z' : E → G, (∀ e ∈ A, z e = z' e) → d z = d z') :
    diagonal d ∈ Set.range (edgeInclusion (G := G) A) := by
  refine ⟨diagonal fun σ => d (Function.updateFinset (fun _ => Classical.arbitrary G) A σ), ?_⟩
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
  have : Nonempty G := ⟨h⟩
  rw [labelProj_def]
  exact diagonal_mem_range_edgeInclusion {e} _ fun z z' hz => by
    rw [hz e (Finset.mem_singleton_self e)]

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
theorem faceOp_mem_range_edgeInclusion [Group G] (w : List (E × Bool)) (h : G) :
    faceOp w h ∈ Set.range (edgeInclusion (G := G) (edgeSupport w)) :=
  diagonal_mem_range_edgeInclusion (edgeSupport w) _ fun z z' hz => by
    rw [pathHolonomy_congr hz]

/-- `faceProj w` is supported on `edgeSupport w`. -/
theorem faceProj_mem_range_edgeInclusion [Group G] (w : List (E × Bool)) :
    faceProj (G := G) w ∈ Set.range (edgeInclusion (G := G) (edgeSupport w)) :=
  faceOp_mem_range_edgeInclusion w (1 : G)

end LocalSupport

end TauCeti.QuantumDoubleModel
