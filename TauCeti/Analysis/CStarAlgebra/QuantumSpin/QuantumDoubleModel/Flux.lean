/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.Gauge
public import TauCeti.Combinatorics.Graph.Serre.Path.Walk
public import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Holonomy and flux operators of the quantum double model

Building on the edge operators, gauge operators, and vertex gauge projectors in
`TauCeti.Analysis.CStarAlgebra.QuantumSpin.QuantumDoubleModel.Gauge` and the Serre-graph walk API
in `TauCeti.Combinatorics.Graph.Serre.Path.Walk`, this file introduces based holonomies,
Kitaev's flux operators `B_h(v, p)` and flux projectors `B(p)`, gauge-flux covariance, and the
edge-support theorem for flux operators in `Finset.inclusionUniv`.

## Holonomy

For a boundary word `w : List (E × Bool)` (a dart list of `TauCeti.SerreGraph.ofEnds src tgt`),
`(e, true)` runs from `src e` to `tgt e` and contributes `(z e)⁻¹` to the holonomy (`stepVal`);
`(e, false)` runs from `tgt e` to `src e` and contributes `z e`. Reversal of words is Mathlib's
`FreeGroup.invRev`. This matches the gauge action `z_e ↦ a_(tgt e) z_e a_(src e)⁻¹` of
`Gauge.lean`: along any walk `w` from `u` to `v`
(`(SerreGraph.ofEnds src tgt).toMultiDigraph.IsWalk u v w`),
the holonomy `pathHolonomy z w = FreeGroup.lift (fun e => (z e)⁻¹) (FreeGroup.mk w)` transforms as
`a u * pathHolonomy z w * (a v)⁻¹` (`pathHolonomy_gaugePerm`), proved via the quiver telescoping
lemma `Quiver.Path.weight_inv_mul_mul`. In particular, flatness (`pathHolonomy z w = 1`) of a
closed walk is invariant under gauge transformations and under cyclic rotation of the basepoint.

## Flux operators and gauge-flux covariance

For a boundary word `w : List (E × Bool)` and `h : G`, the flux operator `faceOp w h`
(Kitaev's `B_h(v, p)`) is the diagonal orthogonal projection onto configurations with
`pathHolonomy z w = h`. It agrees with the ordered sum of products of single-step label
projections `stepProj` (Kitaev's formula (11), `faceOp_eq_sum_listProd_stepProj`). The flux
projector `faceProj w` (Kitaev's `B(p)`) is `faceOp w 1`; it is independent of the choice of
basepoint along the boundary word (`faceProj_append_comm`, `faceProj_rotate`) and invariant under
reversing the orientation (`faceProj_invRev`).

For any walk `w` from `u` to `v`, `diagonal_mul_gaugeOp` yields the open-walk covariance relation
`gaugeOp src tgt a * faceOp w h = faceOp w (a u * h * (a v)⁻¹) * gaugeOp src tgt a`
(`gaugeOp_mul_faceOp`). Thus vertex operators away from both endpoints commute with `B_h`
(`commute_vertexOp_faceOp`), while for a closed walk based at `v`,
`A_g(v) B_h(v, p) = B_(g h g⁻¹)(v, p) A_g(v)` (`vertexOp_mul_faceOp`). Consequently, for any closed
walk `w`, every `A_g(v)`, every vertex projector `A(v)`, and the global gauge projector `gaugeProj`
commute with `B(p)` (`commute_gaugeProj_faceProj`). Unordered products of flux projectors collapse
to diagonal flatness projectors (`noncommProd_faceProj_eq_diagonal`).

## Support in native local algebras

The flux operators and projectors of `w` lie in the range of `w.edgeSupport.inclusionUniv`.

## References

* A. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), §4,
  formulas (9)–(11); arXiv:quant-ph/9707021v1.
-/

public section

open Matrix

namespace TauCeti.QuantumDoubleModel

variable {V E G : Type*}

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

/-- Under a gauge transformation `a`, a single oriented step transforms by multiplying on the left
by the gauge value at its source and on the right by the inverse of the gauge value at its target
(which is conjugation when the two endpoints coincide). -/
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

/-- Defining free-group evaluation formula for `pathHolonomy`. -/
theorem pathHolonomy_def (z : E → G) (w : List (E × Bool)) :
    pathHolonomy z w = FreeGroup.lift (fun e => (z e)⁻¹) (FreeGroup.mk w) :=
  (rfl)

/-- The holonomy of `w` is the ordered product of the step values along `w`. -/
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
  simp only [pathHolonomy, ← FreeGroup.mul_mk, map_mul]

@[simp]
theorem pathHolonomy_one (w : List (E × Bool)) : pathHolonomy (1 : E → G) w = 1 := by
  rw [pathHolonomy_eq_prod_map_stepVal]
  exact List.prod_eq_one (by simp)

/-- Reversing a boundary word inverts its holonomy. -/
@[simp]
theorem pathHolonomy_invRev (z : E → G) (w : List (E × Bool)) :
    pathHolonomy z (FreeGroup.invRev w) = (pathHolonomy z w)⁻¹ := by
  simp only [pathHolonomy, ← FreeGroup.inv_mk, map_inv]

/-- Moving the basepoint along a word conjugates the holonomy. -/
theorem pathHolonomy_append_swap_eq_conj (z : E → G) (w₁ w₂ : List (E × Bool)) :
    pathHolonomy z (w₂ ++ w₁) =
      (pathHolonomy z w₁)⁻¹ * pathHolonomy z (w₁ ++ w₂) * pathHolonomy z w₁ := by
  simp

/-- Flatness of a concatenated boundary word is symmetric in the two factors. -/
theorem pathHolonomy_append_eq_one_comm (z : E → G) (w₁ w₂ : List (E × Bool)) :
    pathHolonomy z (w₁ ++ w₂) = 1 ↔ pathHolonomy z (w₂ ++ w₁) = 1 := by
  rw [pathHolonomy_append, pathHolonomy_append, mul_eq_one_comm]

/-- Flatness of a boundary word is invariant under cyclic rotation. -/
@[simp]
theorem pathHolonomy_rotate_eq_one_iff (z : E → G) (w : List (E × Bool)) (k : ℕ) :
    pathHolonomy z (w.rotate k) = 1 ↔ pathHolonomy z w = 1 := by
  rw [List.rotate_eq_drop_append_take_mod, ← pathHolonomy_append_eq_one_comm,
    List.take_append_drop]

/-- The holonomy of `w` depends only on the labels of edges in `w.edgeSupport`. -/
theorem pathHolonomy_congr [DecidableEq E] {z z' : E → G} {w : List (E × Bool)}
    (h : ∀ e ∈ w.edgeSupport, z e = z' e) :
    pathHolonomy z w = pathHolonomy z' w := by
  rw [pathHolonomy_eq_prod_map_stepVal, pathHolonomy_eq_prod_map_stepVal]
  congr 1
  refine List.map_congr_left fun ⟨e, f⟩ hd => ?_
  have he : z e = z' e := h e (List.mem_edgeSupport_iff.mpr ⟨(e, f), hd, rfl⟩)
  cases f <;> simp [he]

/-- Under a gauge transformation `a`, the holonomy along a walk from `u` to `v` transforms as
`a u * pathHolonomy z w * (a v)⁻¹`. -/
theorem pathHolonomy_gaugePerm (src tgt : E → V) (a : V → G) (z : E → G)
    {u v : V} {w : List (E × Bool)}
    (hw : (SerreGraph.ofEnds src tgt).toMultiDigraph.IsWalk u v w) :
    pathHolonomy (gaugePerm src tgt a z) w = a u * pathHolonomy z w * (a v)⁻¹ := by
  let := (SerreGraph.ofEnds src tgt).toQuiver
  obtain ⟨p, rfl⟩ := (SerreGraph.isWalk_toMultiDigraph_iff_exists_path _).mp hw
  have hL := SerreGraph.Path.weight_eq_prod_map_darts (SerreGraph.ofEnds src tgt)
    (stepVal (gaugePerm src tgt a z)) p
  have hR := SerreGraph.Path.weight_eq_prod_map_darts (SerreGraph.ofEnds src tgt) (stepVal z) p
  rw [pathHolonomy_eq_prod_map_stepVal, pathHolonomy_eq_prod_map_stepVal, ← hL, ← hR]
  have hcongr := Quiver.Path.weight_congr (p := p)
    (w₁ := fun {i j} (e : @Quiver.Hom _ (SerreGraph.ofEnds src tgt).toQuiver i j) =>
      stepVal (gaugePerm src tgt a z) e.val)
    (w₂ := fun {i j} (e : @Quiver.Hom _ (SerreGraph.ofEnds src tgt).toQuiver i j) =>
      ((a i)⁻¹)⁻¹ * stepVal z e.val * (a j)⁻¹)
    fun {i j} e => by rw [stepVal_gaugePerm, e.property.1, e.property.2, inv_inv]
  rw [hcongr, Quiver.Path.weight_inv_mul_mul (fun x => (a x)⁻¹), inv_inv]

/-- Flatness of a closed walk is invariant under gauge transformations. -/
theorem pathHolonomy_gaugePerm_eq_one_iff (src tgt : E → V) (a : V → G) (z : E → G)
    {w : List (E × Bool)} (hw : (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk w) :
    pathHolonomy (gaugePerm src tgt a z) w = 1 ↔ pathHolonomy z w = 1 := by
  obtain ⟨v, hv⟩ := MultiDigraph.isClosedWalk_iff.mp hw
  rw [pathHolonomy_gaugePerm src tgt a z hv, conj_eq_one_iff]

end Holonomy

section FluxOperators

variable [Fintype E] [Group G] [DecidableEq G]

/-- Kitaev's flux operator `B_h(v, p)` associated with a boundary word `w`: the orthogonal
projection onto configurations with `pathHolonomy z w = h`. -/
noncomputable def faceOp (w : List (E × Bool)) (h : G) : Matrix (E → G) (E → G) ℂ :=
  diagonal fun z => if pathHolonomy z w = h then 1 else 0

theorem faceOp_def (w : List (E × Bool)) (h : G) :
    faceOp w h = diagonal fun z => if pathHolonomy z w = h then 1 else 0 :=
  (rfl)

@[simp]
theorem faceOp_apply (w : List (E × Bool)) (h : G) (x y : E → G) :
    faceOp w h x y = if x = y ∧ pathHolonomy x w = h then 1 else 0 :=
  Matrix.diagonal_ite_one_zero_apply (fun z => pathHolonomy z w = h) x y

theorem faceOp_mulVec_single [DecidableEq E] [Fintype G] (w : List (E × Bool)) (h : G)
    (z : E → G) :
    faceOp w h *ᵥ Pi.single z 1 = if pathHolonomy z w = h then Pi.single z 1 else 0 :=
  Matrix.diagonal_ite_one_zero_mulVec_single (fun x => pathHolonomy x w = h) z 1

@[simp]
theorem star_faceOp (w : List (E × Bool)) (h : G) :
    star (faceOp w h) = faceOp w h :=
  Matrix.star_diagonal_ite_one_zero (fun z => pathHolonomy z w = h)

/-- Orthogonality and idempotence of the flux sectors `B_h` for a fixed boundary word `w`. -/
theorem faceOp_mul_faceOp [DecidableEq E] [Fintype G] (w : List (E × Bool)) (h k : G) :
    faceOp w h * faceOp w k = if h = k then faceOp w h else 0 :=
  Matrix.diagonal_ite_eq_mul_diagonal_ite_eq (fun z => pathHolonomy z w) h k

/-- Every flux operator `B_h(v, p)` is an orthogonal projection. -/
theorem isStarProjection_faceOp [DecidableEq E] [Fintype G] (w : List (E × Bool)) (h : G) :
    IsStarProjection (faceOp w h) := by
  rw [faceOp_def, Matrix.diagonal_ite_one_zero_eq_indicator]
  exact Matrix.isStarProjection_diagonal_indicator_one {z : E → G | pathHolonomy z w = h}

/-- The flux operators of a boundary word resolve the identity. -/
@[simp]
theorem sum_faceOp [Fintype G] (w : List (E × Bool)) : ∑ h : G, faceOp w h = 1 :=
  Matrix.sum_diagonal_ite_eq (fun z => pathHolonomy z w)

theorem commute_faceOp [DecidableEq E] [Fintype G] (w w' : List (E × Bool)) (h k : G) :
    Commute (faceOp w h) (faceOp w' k) :=
  commute_diagonal _ _

/-- For the empty boundary word, `faceOp [] h` is `1` when `h = 1` and `0` otherwise. -/
@[simp]
theorem faceOp_nil (h : G) :
    faceOp (E := E) ([] : List (E × Bool)) h = if h = 1 then 1 else 0 := by
  ext x y
  split_ifs with hh <;> simp [hh, Matrix.one_apply, eq_comm]

/-- Reversing the boundary orientation replaces `B_h` by `B_(h⁻¹)`. -/
@[simp]
theorem faceOp_invRev (w : List (E × Bool)) (h : G) :
    faceOp (FreeGroup.invRev w) h = faceOp w h⁻¹ := by
  simp only [faceOp, pathHolonomy_invRev]
  congr 1; ext z
  exact if_congr inv_eq_iff_eq_inv rfl rfl

/-- The single-step label projection matching `stepVal`: `T⁻_g` on a forward dart and `T⁺_g` on
a backward dart. -/
noncomputable def stepProj (d : E × Bool) (g : G) :
    Matrix (E → G) (E → G) ℂ :=
  if d.2 then labelProj d.1 g⁻¹ else labelProj d.1 g

/-- On a forward dart `(e, true)`, `stepProj` is Kitaev's `T⁻_g = labelProj e g⁻¹`. -/
@[simp]
theorem stepProj_mk_true (e : E) (g : G) : stepProj (e, true) g = labelProj e g⁻¹ :=
  (rfl)

/-- On a backward dart `(e, false)`, `stepProj` is Kitaev's `T⁺_g = labelProj e g`. -/
@[simp]
theorem stepProj_mk_false (e : E) (g : G) : stepProj (e, false) g = labelProj e g :=
  (rfl)

/-- `stepProj d g` is the single-dart flux operator `faceOp [d] g`. -/
theorem stepProj_eq_faceOp (d : E × Bool) (g : G) : stepProj d g = faceOp [d] g := by
  cases d with
  | mk e f =>
    cases f
    · simp [stepProj, labelProj_def, faceOp_def]
    · simp only [stepProj, ↓reduceIte, labelProj_def, faceOp_def, pathHolonomy_singleton,
        stepVal_mk_true]
      congr 1; ext z
      exact if_congr inv_eq_iff_eq_inv.symm rfl rfl

theorem stepProj_eq_diagonal (d : E × Bool) (g : G) :
    stepProj d g = diagonal fun z => if stepVal z d = g then 1 else 0 := by
  simp [stepProj_eq_faceOp, faceOp_def]

theorem isStarProjection_stepProj [DecidableEq E] [Fintype G] (d : E × Bool) (g : G) :
    IsStarProjection (stepProj d g) := by
  rw [stepProj_eq_faceOp]
  exact isStarProjection_faceOp [d] g

theorem commute_stepProj [DecidableEq E] [Fintype G] (d d' : E × Bool) (g g' : G) :
    Commute (stepProj d g) (stepProj d' g') := by
  rw [stepProj_eq_faceOp, stepProj_eq_faceOp]
  exact commute_faceOp [d] [d'] g g'

/-- Product of `stepProj` along a boundary word as a single diagonal projection. -/
private theorem listProd_stepProj_eq_diagonal [DecidableEq E] [Fintype G]
    (w : List (E × Bool)) (gs : Fin w.length → G) :
    (List.ofFn fun i : Fin w.length => stepProj (w.get i) (gs i)).prod =
      diagonal fun z => if ∀ i : Fin w.length, stepVal z (w.get i) = gs i then 1 else 0 := by
  have h : (List.ofFn fun i : Fin w.length => stepProj (w.get i) (gs i)).prod =
      (Finset.univ : Finset (Fin w.length)).noncommProd
        (fun i : Fin w.length => stepProj (w.get i) (gs i))
        (fun _ _ _ _ _ => commute_stepProj _ _ _ _) := by
    rw [List.ofFn_eq_map, ← Multiset.noncommProd_coe]
    · simp only [Finset.noncommProd, Fin.univ_def w.length, Multiset.map_coe]
    · intro x hx y hy _
      simp only [Multiset.mem_coe, List.mem_map, List.mem_finRange, true_and] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact commute_stepProj _ _ _ _
  rw [h]
  simp_rw [stepProj_eq_diagonal]
  simpa using Matrix.noncommProd_diagonal_ite_one_zero (R := ℂ) Finset.univ
    (fun (i : Fin w.length) (z : E → G) => stepVal z (w.get i) = gs i)
    (fun _ _ _ _ _ => commute_diagonal _ _)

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
      simp only [List.get_eq_getElem, List.ofFn_getElem_eq_map]
    simp_rw [← funext_iff, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, hprod]
  · simp [faceOp_apply, hxy, Matrix.sum_apply]

variable (G) in
/-- Kitaev's flux projector `B(p) = B_1(v, p)`. -/
noncomputable def faceProj (w : List (E × Bool)) : Matrix (E → G) (E → G) ℂ :=
  faceOp w (1 : G)

theorem faceProj_def (w : List (E × Bool)) : faceProj G w = faceOp w (1 : G) :=
  (rfl)

@[simp]
theorem faceProj_apply (w : List (E × Bool)) (x y : E → G) :
    faceProj G w x y = if x = y ∧ pathHolonomy x w = 1 then 1 else 0 :=
  faceOp_apply w (1 : G) x y

theorem faceProj_mulVec_single [DecidableEq E] [Fintype G] (w : List (E × Bool))
    (z : E → G) :
    faceProj G w *ᵥ Pi.single z 1 = if pathHolonomy z w = 1 then Pi.single z 1 else 0 :=
  faceOp_mulVec_single w (1 : G) z

@[simp]
theorem star_faceProj (w : List (E × Bool)) : star (faceProj G w) = faceProj G w :=
  star_faceOp w (1 : G)

/-- Every flux projector `B(p)` is an orthogonal projection. -/
theorem isStarProjection_faceProj [DecidableEq E] [Fintype G] (w : List (E × Bool)) :
    IsStarProjection (faceProj G w) :=
  isStarProjection_faceOp w (1 : G)

theorem commute_faceProj [DecidableEq E] [Fintype G] (w w' : List (E × Bool)) :
    Commute (faceProj G w) (faceProj G w') :=
  commute_faceOp w w' (1 : G) (1 : G)

/-- The unordered product of the flux projectors `B(p)` over a finite subset `s` of faces is the
diagonal projection onto configurations flat on every face in `s`. -/
theorem noncommProd_faceProj_eq_diagonal {F : Type*} [DecidableEq E] [Fintype G]
    (bdry : F → List (E × Bool)) (s : Finset F) :
    s.noncommProd (fun p => faceProj G (bdry p)) (fun _ _ _ _ _ => commute_faceProj _ _) =
      diagonal fun z => if ∀ p ∈ s, pathHolonomy z (bdry p) = 1 then 1 else 0 := by
  simp_rw [faceProj_def, faceOp_def]
  exact Matrix.noncommProd_diagonal_ite_one_zero (R := ℂ) s
    (fun p z => pathHolonomy z (bdry p) = 1) (fun _ _ _ _ _ => commute_diagonal _ _)

/-- For the empty boundary word, `faceProj G []` is `1`. -/
@[simp]
theorem faceProj_nil : faceProj G (E := E) ([] : List (E × Bool)) = 1 := by
  simp [faceProj_def]

/-- `B(p)` is independent of reversing the orientation of the boundary word. -/
@[simp]
theorem faceProj_invRev (w : List (E × Bool)) :
    faceProj G (FreeGroup.invRev w) = faceProj G w := by
  simp [faceProj, faceOp_invRev]

/-- `B(p)` is independent of moving the basepoint along the boundary word. -/
theorem faceProj_append_comm (w₁ w₂ : List (E × Bool)) :
    faceProj G (w₁ ++ w₂) = faceProj G (w₂ ++ w₁) := by
  simp only [faceProj, faceOp]
  congr 1; ext z
  exact if_congr (pathHolonomy_append_eq_one_comm z w₁ w₂) rfl rfl

/-- `B(p)` is independent of cyclically rotating the boundary word. -/
@[simp]
theorem faceProj_rotate (w : List (E × Bool)) (k : ℕ) :
    faceProj G (w.rotate k) = faceProj G w := by
  simp only [faceProj, faceOp]
  congr 1; ext z
  exact if_congr (pathHolonomy_rotate_eq_one_iff z w k) rfl rfl

/-- Gauge-flux covariance: for any walk `w` from `u` to `v`, moving `faceOp w h` past
`gaugeOp src tgt a` sends `h` to `a u * h * (a v)⁻¹` (left multiplication by `a u` and right
multiplication by `(a v)⁻¹`, which is conjugation when `u = v`). -/
theorem gaugeOp_mul_faceOp [DecidableEq E] [Fintype G] (src tgt : E → V) (a : V → G) {u v : V}
    {w : List (E × Bool)} (hw : (SerreGraph.ofEnds src tgt).toMultiDigraph.IsWalk u v w) (h : G) :
    gaugeOp src tgt a * faceOp w h =
      faceOp w (a u * h * (a v)⁻¹) * gaugeOp src tgt a := by
  rw [faceOp, faceOp, diagonal_mul_gaugeOp]
  congr 2; ext z
  refine if_congr ?_ rfl rfl
  rw [pathHolonomy_gaugePerm src tgt a z hw]
  constructor
  · intro hz
    simp [hz]
  · intro hz
    have h1 := congrArg (fun x => (a u)⁻¹ * x * a v) hz
    simpa [mul_assoc] using h1

/-- Gauge invariance of `B(p)` for a closed boundary walk under every gauge transformation. -/
theorem commute_gaugeOp_faceProj [DecidableEq E] [Fintype G] (src tgt : E → V) (a : V → G)
    {w : List (E × Bool)} (hw : (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk w) :
    Commute (gaugeOp src tgt a) (faceProj G w) := by
  obtain ⟨v, hv⟩ := MultiDigraph.isClosedWalk_iff.mp hw
  rw [Commute, SemiconjBy, faceProj, gaugeOp_mul_faceOp src tgt a hv 1]
  simp

section VertexCovariance

variable [DecidableEq V] [DecidableEq E] [Fintype G]

/-- Kitaev's vertex-flux covariance relation at the basepoint of a closed walk:
`A_g(v) B_h(v, p) = B_(g h g⁻¹)(v, p) A_g(v)`. -/
theorem vertexOp_mul_faceOp (src tgt : E → V) (v : V) (g : G) {w : List (E × Bool)}
    (hw : (SerreGraph.ofEnds src tgt).toMultiDigraph.IsWalk v v w) (h : G) :
    vertexOp src tgt v g * faceOp w h = faceOp w (g * h * g⁻¹) * vertexOp src tgt v g := by
  simpa [vertexOp_def] using gaugeOp_mul_faceOp src tgt (Pi.mulSingle v g) hw h

/-- Vertex operators away from both endpoints of a walk `w` commute with `faceOp w h`. -/
theorem commute_vertexOp_faceOp (src tgt : E → V) {u v v' : V} (huv : u ≠ v) (huv' : u ≠ v')
    (g : G) {w : List (E × Bool)}
    (hw : (SerreGraph.ofEnds src tgt).toMultiDigraph.IsWalk v v' w) (h : G) :
    Commute (vertexOp src tgt u g) (faceOp w h) := by
  rw [Commute, SemiconjBy, vertexOp_def, gaugeOp_mul_faceOp src tgt (Pi.mulSingle u g) hw h,
    Pi.mulSingle_eq_of_ne (Ne.symm huv), Pi.mulSingle_eq_of_ne (Ne.symm huv')]
  simp

/-- For a closed boundary walk `w`, every vertex operator `A_g(v)` commutes with `B(p)`. -/
theorem commute_vertexOp_faceProj (src tgt : E → V) (v : V) (g : G)
    {w : List (E × Bool)} (hw : (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk w) :
    Commute (vertexOp src tgt v g) (faceProj G w) := by
  rw [vertexOp_def]
  exact commute_gaugeOp_faceProj src tgt (Pi.mulSingle v g) hw

/-- For a closed boundary walk `w`, every vertex projector `A(v)` commutes with `B(p)`. -/
theorem commute_vertexProj_faceProj (src tgt : E → V) (v : V)
    {w : List (E × Bool)} (hw : (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk w) :
    Commute (vertexProj G src tgt v) (faceProj G w) := by
  rw [vertexProj_def]
  exact (Commute.sum_left _ _ _ fun g _ => commute_vertexOp_faceProj src tgt v g hw).smul_left _

/-- For a closed boundary walk `w`, `gaugeProj` commutes with `faceProj G w`. -/
theorem commute_gaugeProj_faceProj [Fintype V] (src tgt : E → V) {w : List (E × Bool)}
    (hw : (SerreGraph.ofEnds src tgt).toMultiDigraph.IsClosedWalk w) :
    Commute (gaugeProj G src tgt) (faceProj G w) := by
  rw [gaugeProj_def]
  exact (Commute.sum_left _ _ _ fun a _ => commute_gaugeOp_faceProj src tgt a hw).smul_left _

end VertexCovariance

section LocalSupport

variable [DecidableEq E] [Fintype G]

/-- `faceOp w h` is supported on `w.edgeSupport`. -/
theorem faceOp_mem_range_inclusionUniv (w : List (E × Bool)) (h : G) :
    faceOp w h ∈ Set.range (w.edgeSupport.inclusionUniv (R := ℂ) (S := G)) := by
  rw [faceOp_def, Finset.diagonal_mem_range_inclusionUniv_iff]
  intro z z' hz
  dsimp only
  rw [pathHolonomy_congr hz]

/-- `faceProj G w` is supported on `w.edgeSupport`. -/
theorem faceProj_mem_range_inclusionUniv (w : List (E × Bool)) :
    faceProj G w ∈ Set.range (w.edgeSupport.inclusionUniv (R := ℂ) (S := G)) :=
  faceOp_mem_range_inclusionUniv w (1 : G)

end LocalSupport

end FluxOperators

end TauCeti.QuantumDoubleModel
