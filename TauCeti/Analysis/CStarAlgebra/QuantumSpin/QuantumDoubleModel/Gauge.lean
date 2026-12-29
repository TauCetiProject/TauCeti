/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Invariants
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Average

/-!
# Edge operators and vertex gauge projectors of the quantum double model

Kitaev's quantum double model for a finite group `G` lives on an oriented graph with vertices `V`
and edges `E`, the edge `e` running from `src e` to `tgt e`. Each edge carries a copy of `ℓ²(G)`,
so the Hilbert space is `ℓ²(G^E)` with orthonormal basis `|z⟩` indexed by the configurations
`z : E → G`. We write operators as matrices indexed by configurations, the convention of the
local algebras `TauCeti.QuantumSpin.inclusion` with the edges as sites and `G` as single-site
basis.

## Edge operators

The group `G × G` acts on the label of one edge by `(g, k) • z = g z k⁻¹`; doing so on all edges
at once gives an action of `E → G × G` on configurations, `edgePerm`, and its permutation
matrices `edgeOp c`, with `edgeOp c |z⟩ = |edgePerm c z⟩`. On a single edge `e` this gives
Kitaev's operators
* `leftShift e g` (written `L⁺_g`), `|z⟩ ↦ |g z⟩` on the label of `e`;
* `rightShift e g` (written `L⁻_g`), `|z⟩ ↦ |z g⁻¹⟩` on the label of `e`;
* `labelProj e h` (written `T⁺_h`), the orthogonal projection onto the configurations with label
  `h` on `e`. Kitaev's `T⁻_h`, projecting onto label `h⁻¹`, is `labelProj e h⁻¹`.

They are unitary, `L±` are group homomorphisms in `g`, the `T⁺_h` on one edge are orthogonal
projections resolving the identity, and the operators on distinct edges commute. Kitaev's mixed
relations (10) are `leftShift_mul_labelProj` and `rightShift_mul_labelProj` (the two relations
with `T⁻` are the instances at `h⁻¹`), special cases of the covariance `edgeOp_mul_labelProj` of
the label projections.

## Gauge transformations

A gauge transformation `a : V → G` acts on a configuration by `z_e ↦ a_(tgt e) z_e a_(src e)⁻¹`,
`gaugePerm`. Its unitary operator is `gaugeOp src tgt a`. The vertex operator
`A_g(v) = vertexOp src tgt v g` is the gauge transformation by `g` at `v` alone: it acts by
`L⁺_g` on the edges entering `v` and by `L⁻_g` on the edges leaving `v`, so by `L⁺_g L⁻_g` on a
loop at `v` (`vertexOp_eq_noncommProd`), and every gauge transformation is the product of the
commuting vertex operators (`gaugeOp_eq_noncommProd`). The vertex projector
`A(v) = |G|⁻¹ ∑_g A_g(v)` is `vertexProj G src tgt v`, the image of the averaging idempotent
`GroupAlgebra.average` under `g ↦ A_g(v)`. It is an orthogonal projection
(`isStarProjection_vertexProj`) onto the vectors fixed by every `A_g(v)`
(`vertexProj_mulVec_eq_self_iff`), and the vertex operators and projectors at distinct
vertices commute, also when the two vertices share edges.

## References

* A. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), §4:
  formulas (9)–(10) for the edge operators, and the gauge transformations, vertex operators and
  vertex projectors defined there; arXiv:quant-ph/9707021.
-/

public section

open Matrix

namespace TauCeti.QuantumDoubleModel

variable {V E G : Type*}

section EdgePerm

variable [Group G]

/-- The action of `E → G × G` on configurations `E → G`, where `c e = (g, k)` sends the label
`z` of the edge `e` to `g z k⁻¹`. -/
def edgePerm : (E → G × G) →* Equiv.Perm (E → G) where
  toFun c :=
    { toFun := fun z e => (c e).1 * z e * (c e).2⁻¹
      invFun := fun z e => (c e).1⁻¹ * z e * (c e).2
      left_inv := fun z => by ext e; simp [mul_assoc]
      right_inv := fun z => by ext e; simp [mul_assoc] }
  map_one' := by ext; simp
  map_mul' c d := by ext; simp [mul_assoc]

@[simp]
theorem edgePerm_apply (c : E → G × G) (z : E → G) (e : E) :
    edgePerm c z e = (c e).1 * z e * (c e).2⁻¹ :=
  (rfl)

variable [DecidableEq E] in
/-- The action of `(g, k)` on the single edge `e` alone changes only the label of `e`, to
`g z_e k⁻¹`. -/
theorem edgePerm_mulSingle (e : E) (p : G × G) (z : E → G) :
    edgePerm (Pi.mulSingle e p) z = Function.update z e (p.1 * z e * p.2⁻¹) := by
  ext e'
  by_cases he : e' = e
  · subst he; simp
  · simp [he]

end EdgePerm

section GaugePerm

variable [Group G] (src tgt : E → V)

/-- The gauge transformations `a : V → G` as edge data: the edge `e` gets
`(a (tgt e), a (src e))`. -/
def gaugeToEdge : (V → G) →* (E → G × G) :=
  MonoidHom.pi fun e => (Pi.evalMonoidHom (fun _ => G) (tgt e)).prod
    (Pi.evalMonoidHom (fun _ => G) (src e))

@[simp]
theorem gaugeToEdge_apply (a : V → G) (e : E) :
    gaugeToEdge src tgt a e = (a (tgt e), a (src e)) :=
  (rfl)

/-- The gauge action of `a : V → G` on configurations: the label `z` of an edge from `v` to `w`
becomes `a w * z * (a v)⁻¹`. -/
def gaugePerm : (V → G) →* Equiv.Perm (E → G) :=
  edgePerm.comp (gaugeToEdge src tgt)

@[simp]
theorem gaugePerm_apply (a : V → G) (z : E → G) (e : E) :
    gaugePerm src tgt a z e = a (tgt e) * z e * (a (src e))⁻¹ :=
  (rfl)

variable [DecidableEq V] in
/-- The gauge transformation at `v` multiplies the labels of the edges entering `v` on the left
by `g`, and those of the edges leaving `v` on the right by `g⁻¹`. -/
theorem gaugePerm_mulSingle_apply (v : V) (g : G) (z : E → G) (e : E) :
    gaugePerm src tgt (Pi.mulSingle v g) z e =
      (if tgt e = v then g else 1) * z e * (if src e = v then g else 1)⁻¹ := by
  simp [Pi.mulSingle_apply]

end GaugePerm

variable [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]

section EdgeOp

variable [Group G]

/-- The unitary operator of `c : E → G × G` on `ℓ²(G^E)`, `|z⟩ ↦ |edgePerm c z⟩`. -/
noncomputable def edgeOp : (E → G × G) →* Matrix (E → G) (E → G) ℂ :=
  (permMatrixHom (R := ℂ)).comp edgePerm

theorem edgeOp_def (c : E → G × G) : edgeOp c = permMatrixHom (edgePerm c) :=
  (rfl)

@[simp]
theorem edgeOp_apply (c : E → G × G) (x y : E → G) :
    edgeOp c x y = if x = edgePerm c y then 1 else 0 := by
  simp [edgeOp, PEquiv.toMatrix_apply, Equiv.eq_symm_apply, eq_comm]

theorem edgeOp_mulVec_single (c : E → G × G) (z : E → G) :
    edgeOp c *ᵥ Pi.single z 1 = Pi.single (edgePerm c z) 1 := by
  ext x
  simp [edgeOp_apply, Pi.single_apply]

@[simp]
theorem star_edgeOp (c : E → G × G) : star (edgeOp c) = edgeOp c⁻¹ := by
  simp [edgeOp, star_eq_conjTranspose]

theorem edgeOp_mem_unitaryGroup (c : E → G × G) : edgeOp c ∈ unitaryGroup (E → G) ℂ := by
  rw [edgeOp, MonoidHom.comp_apply, permMatrixHom_apply]
  exact permMatrix_mem_unitary _

end EdgeOp

section LabelProj

/-- Kitaev's `T⁺_h` on the edge `e`: the orthogonal projection onto the configurations whose
label on `e` is `h`. Kitaev's `T⁻_h` is `labelProj e h⁻¹`. -/
noncomputable def labelProj (e : E) (h : G) : Matrix (E → G) (E → G) ℂ :=
  diagonal fun z => if z e = h then 1 else 0

omit [DecidableEq E] [Fintype G] in
theorem labelProj_def (e : E) (h : G) :
    labelProj e h = diagonal fun z => if z e = h then 1 else 0 :=
  (rfl)

omit [DecidableEq E] [Fintype G] in
@[simp]
theorem labelProj_apply (e : E) (h : G) (x y : E → G) :
    labelProj e h x y = if x = y ∧ x e = h then 1 else 0 := by
  by_cases hxy : x = y <;> simp [labelProj, hxy]

theorem labelProj_mulVec_single (e : E) (h : G) (z : E → G) :
    labelProj e h *ᵥ Pi.single z 1 = if z e = h then Pi.single z 1 else 0 := by
  ext x
  by_cases hz : z e = h <;> by_cases hx : x = z <;> simp [labelProj, hz, hx]

omit [DecidableEq E] [Fintype G] in
@[simp]
theorem star_labelProj (e : E) (h : G) : star (labelProj e h) = labelProj e h := by
  simp [labelProj, star_eq_conjTranspose, diagonal_conjTranspose, apply_ite]

theorem labelProj_mul_labelProj (e : E) (h k : G) :
    labelProj e h * labelProj e k = if h = k then labelProj e h else 0 := by
  split_ifs with hk
  · subst hk
    simp [labelProj, diagonal_mul_diagonal]
  · ext x y
    simp only [labelProj, diagonal_mul_diagonal, diagonal_apply]
    split_ifs <;> simp_all

theorem isStarProjection_labelProj (e : E) (h : G) : IsStarProjection (labelProj e h) :=
  ⟨by simp [IsIdempotentElem, labelProj_mul_labelProj], by simp [IsSelfAdjoint]⟩

omit [DecidableEq E] in
/-- The label projections of one edge resolve the identity. -/
theorem sum_labelProj (e : E) : ∑ h : G, labelProj e h = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [labelProj, Matrix.sum_apply]
  · simp [labelProj, Matrix.sum_apply, one_apply_ne hxy, hxy]

theorem commute_labelProj (e e' : E) (h k : G) : Commute (labelProj e h) (labelProj e' k) :=
  commute_diagonal _ _

end LabelProj

section Covariance

variable [Group G]

/-- Covariance of the label projections under the edge operators: conjugating `T⁺_h` on `e` by
`edgeOp c` with `c e = (g, k)` gives `T⁺_(g h k⁻¹)`. -/
theorem edgeOp_mul_labelProj (c : E → G × G) (e : E) (h : G) :
    edgeOp c * labelProj e h = labelProj e ((c e).1 * h * (c e).2⁻¹) * edgeOp c := by
  rw [labelProj, labelProj, edgeOp, MonoidHom.comp_apply, permMatrixHom_apply,
    diagonal_mul_permMatrix]
  congr 2
  ext z
  simp [Equiv.Perm.inv_def, mul_assoc]

theorem commute_edgeOp_labelProj {c : E → G × G} {e : E} (hc : c e = 1) (h : G) :
    Commute (edgeOp c) (labelProj e h) := by
  rw [Commute, SemiconjBy, edgeOp_mul_labelProj, hc]
  simp

end Covariance

section Shift

variable [Group G]

/-- Kitaev's `L⁺_g` on the edge `e`: left multiplication of the label of `e` by `g`. -/
noncomputable def leftShift (e : E) (g : G) : Matrix (E → G) (E → G) ℂ :=
  edgeOp (Pi.mulSingle e (g, 1))

/-- Kitaev's `L⁻_g` on the edge `e`: right multiplication of the label of `e` by `g⁻¹`. -/
noncomputable def rightShift (e : E) (g : G) : Matrix (E → G) (E → G) ℂ :=
  edgeOp (Pi.mulSingle e (1, g))

theorem leftShift_def (e : E) (g : G) : leftShift e g = edgeOp (Pi.mulSingle e (g, 1)) :=
  (rfl)

theorem rightShift_def (e : E) (g : G) : rightShift e g = edgeOp (Pi.mulSingle e (1, g)) :=
  (rfl)

theorem leftShift_mulVec_single (e : E) (g : G) (z : E → G) :
    leftShift e g *ᵥ Pi.single z 1 = Pi.single (Function.update z e (g * z e)) 1 := by
  rw [leftShift, edgeOp_mulVec_single, edgePerm_mulSingle]
  simp

theorem rightShift_mulVec_single (e : E) (g : G) (z : E → G) :
    rightShift e g *ᵥ Pi.single z 1 = Pi.single (Function.update z e (z e * g⁻¹)) 1 := by
  rw [rightShift, edgeOp_mulVec_single, edgePerm_mulSingle]
  simp

@[simp]
theorem leftShift_one (e : E) : leftShift e (1 : G) = 1 := by
  simp [leftShift, ← Prod.one_eq_mk]

@[simp]
theorem rightShift_one (e : E) : rightShift e (1 : G) = 1 := by
  simp [rightShift, ← Prod.one_eq_mk]

theorem leftShift_mul (e : E) (g k : G) : leftShift e (g * k) = leftShift e g * leftShift e k := by
  simp only [leftShift, ← map_mul, ← Pi.mulSingle_mul, Prod.mk_mul_mk, mul_one]

theorem rightShift_mul (e : E) (g k : G) :
    rightShift e (g * k) = rightShift e g * rightShift e k := by
  simp only [rightShift, ← map_mul, ← Pi.mulSingle_mul, Prod.mk_mul_mk, mul_one]

@[simp]
theorem star_leftShift (e : E) (g : G) : star (leftShift e g) = leftShift e g⁻¹ := by
  simp [leftShift, ← Pi.mulSingle_inv]

@[simp]
theorem star_rightShift (e : E) (g : G) : star (rightShift e g) = rightShift e g⁻¹ := by
  simp [rightShift, ← Pi.mulSingle_inv]

theorem leftShift_mem_unitaryGroup (e : E) (g : G) :
    leftShift e g ∈ unitaryGroup (E → G) ℂ :=
  edgeOp_mem_unitaryGroup _

theorem rightShift_mem_unitaryGroup (e : E) (g : G) :
    rightShift e g ∈ unitaryGroup (E → G) ℂ :=
  edgeOp_mem_unitaryGroup _

/-- The edge operator of `(g, k)` on the single edge `e` alone is `L⁺_g L⁻_k`. -/
theorem edgeOp_mulSingle (e : E) (g k : G) :
    edgeOp (Pi.mulSingle e (g, k)) = leftShift e g * rightShift e k := by
  rw [leftShift, rightShift, ← map_mul, ← Pi.mulSingle_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- Left and right multiplications commute, on the same edge or on different edges. -/
theorem commute_leftShift_rightShift (e e' : E) (g k : G) :
    Commute (leftShift e g) (rightShift e' k) := by
  refine Commute.map ?_ edgeOp
  by_cases he : e = e'
  · subst he
    simp only [Commute, SemiconjBy, ← Pi.mulSingle_mul, Prod.mk_mul_mk, mul_one, one_mul]
  · exact Pi.mulSingle_commute he _ _

theorem commute_leftShift_leftShift {e e' : E} (he : e ≠ e') (g k : G) :
    Commute (leftShift e g) (leftShift e' k) :=
  (Pi.mulSingle_commute he _ _).map edgeOp

theorem commute_rightShift_rightShift {e e' : E} (he : e ≠ e') (g k : G) :
    Commute (rightShift e g) (rightShift e' k) :=
  (Pi.mulSingle_commute he _ _).map edgeOp

/-- Kitaev's relation `L⁺_g T⁺_h = T⁺_(g h) L⁺_g`; at `h⁻¹` it is `L⁺_g T⁻_h = T⁻_(h g⁻¹) L⁺_g`. -/
theorem leftShift_mul_labelProj (e : E) (g h : G) :
    leftShift e g * labelProj e h = labelProj e (g * h) * leftShift e g := by
  rw [leftShift, edgeOp_mul_labelProj]
  simp

/-- Kitaev's relation `L⁻_g T⁺_h = T⁺_(h g⁻¹) L⁻_g`; at `h⁻¹` it is `L⁻_g T⁻_h = T⁻_(g h) L⁻_g`. -/
theorem rightShift_mul_labelProj (e : E) (g h : G) :
    rightShift e g * labelProj e h = labelProj e (h * g⁻¹) * rightShift e g := by
  rw [rightShift, edgeOp_mul_labelProj]
  simp

theorem commute_leftShift_labelProj {e e' : E} (he : e ≠ e') (g h : G) :
    Commute (leftShift e g) (labelProj e' h) :=
  commute_edgeOp_labelProj (Pi.mulSingle_eq_of_ne (Ne.symm he) _) h

theorem commute_rightShift_labelProj {e e' : E} (he : e ≠ e') (g h : G) :
    Commute (rightShift e g) (labelProj e' h) :=
  commute_edgeOp_labelProj (Pi.mulSingle_eq_of_ne (Ne.symm he) _) h

/-- The factors `L⁺_g L⁻_k` of edge operators on distinct edges commute. -/
theorem commute_leftShift_mul_rightShift {e e' : E} (he : e ≠ e') (g k g' k' : G) :
    Commute (leftShift e g * rightShift e k) (leftShift e' g' * rightShift e' k') := by
  rw [← edgeOp_mulSingle, ← edgeOp_mulSingle]
  exact (Pi.mulSingle_commute (f := fun _ => G × G) he _ _).map edgeOp

/-- The edge operator of `c` is the product over the edges of the left and right multiplications
`L⁺_(c e).1 L⁻_(c e).2`; these factors commute, so the product needs no ordering of the edges. -/
theorem edgeOp_eq_noncommProd (c : E → G × G) :
    edgeOp c = Finset.univ.noncommProd (fun e => leftShift e (c e).1 * rightShift e (c e).2)
      fun _ _ _ _ he => commute_leftShift_mul_rightShift he _ _ _ _ := by
  conv_lhs => rw [← Finset.noncommProd_mulSingle c]
  exact (Finset.map_noncommProd _ _ _ (edgeOp (E := E) (G := G))).trans
    (Finset.noncommProd_congr rfl (fun e _ => edgeOp_mulSingle e _ _) _)

end Shift

section Gauge

variable [Group G] (src tgt : E → V)

/-- The unitary operator of the gauge transformation `a : V → G`,
`|z⟩ ↦ |gaugePerm src tgt a z⟩`. -/
noncomputable def gaugeOp : (V → G) →* Matrix (E → G) (E → G) ℂ :=
  edgeOp.comp (gaugeToEdge src tgt)

theorem gaugeOp_apply (a : V → G) : gaugeOp src tgt a = edgeOp (gaugeToEdge src tgt a) :=
  (rfl)

theorem gaugeOp_mulVec_single (a : V → G) (z : E → G) :
    gaugeOp src tgt a *ᵥ Pi.single z 1 = Pi.single (gaugePerm src tgt a z) 1 :=
  edgeOp_mulVec_single _ _

@[simp]
theorem star_gaugeOp (a : V → G) : star (gaugeOp src tgt a) = gaugeOp src tgt a⁻¹ := by
  simp [gaugeOp]

theorem gaugeOp_mem_unitaryGroup (a : V → G) : gaugeOp src tgt a ∈ unitaryGroup (E → G) ℂ :=
  edgeOp_mem_unitaryGroup _

/-- Covariance of the label projections under gauge transformations: on an edge `e` from `v`
to `w`, conjugation by the gauge transformation `a` sends `T⁺_h` to `T⁺_(a_w h a_v⁻¹)`. -/
theorem gaugeOp_mul_labelProj (a : V → G) (e : E) (h : G) :
    gaugeOp src tgt a * labelProj e h =
      labelProj e (a (tgt e) * h * (a (src e))⁻¹) * gaugeOp src tgt a :=
  edgeOp_mul_labelProj _ e h

variable [DecidableEq V]

/-- Kitaev's vertex operator `A_g(v)`: the gauge transformation by `g` at the vertex `v` alone. -/
noncomputable def vertexOp (v : V) (g : G) : Matrix (E → G) (E → G) ℂ :=
  gaugeOp src tgt (Pi.mulSingle v g)

theorem vertexOp_def (v : V) (g : G) : vertexOp src tgt v g = gaugeOp src tgt (Pi.mulSingle v g) :=
  (rfl)

theorem vertexOp_mulVec_single (v : V) (g : G) (z : E → G) :
    vertexOp src tgt v g *ᵥ Pi.single z 1 =
      Pi.single (gaugePerm src tgt (Pi.mulSingle v g) z) 1 :=
  gaugeOp_mulVec_single _ _ _ _

/-- `A_g(v)` is `L⁺_g` on the edges entering `v` and `L⁻_g` on the edges leaving `v`, so
`L⁺_g L⁻_g` on a loop at `v`; the factors on distinct edges commute. -/
theorem vertexOp_eq_noncommProd (v : V) (g : G) :
    vertexOp src tgt v g = Finset.univ.noncommProd
      (fun e => leftShift e (if tgt e = v then g else 1) *
        rightShift e (if src e = v then g else 1))
      fun _ _ _ _ he => commute_leftShift_mul_rightShift he _ _ _ _ := by
  rw [vertexOp, gaugeOp, MonoidHom.comp_apply, edgeOp_eq_noncommProd]
  refine Finset.noncommProd_congr rfl (fun e _ => ?_) _
  simp [gaugeToEdge, Pi.mulSingle_apply]

@[simp]
theorem vertexOp_one (v : V) : vertexOp src tgt v (1 : G) = 1 := by
  simp [vertexOp]

theorem vertexOp_mul (v : V) (g k : G) :
    vertexOp src tgt v (g * k) = vertexOp src tgt v g * vertexOp src tgt v k := by
  simp only [vertexOp, ← map_mul, ← Pi.mulSingle_mul]

@[simp]
theorem star_vertexOp (v : V) (g : G) : star (vertexOp src tgt v g) = vertexOp src tgt v g⁻¹ := by
  simp [vertexOp, ← Pi.mulSingle_inv]

theorem vertexOp_mem_unitaryGroup (v : V) (g : G) :
    vertexOp src tgt v g ∈ unitaryGroup (E → G) ℂ :=
  gaugeOp_mem_unitaryGroup _ _ _

/-- Vertex operators at distinct vertices commute, also when the vertices share edges. -/
theorem commute_vertexOp {v w : V} (hvw : v ≠ w) (g k : G) :
    Commute (vertexOp src tgt v g) (vertexOp src tgt w k) := by
  have hc : Commute (Pi.mulSingle v g : V → G) (Pi.mulSingle w k) :=
    Pi.mulSingle_commute (f := fun _ => G) hvw g k
  rw [vertexOp, vertexOp]
  exact hc.map (gaugeOp src tgt)

/-- A gauge transformation is the product of the vertex operators `A_(a v)(v)`; these factors
commute, so the product needs no ordering of the vertices. -/
theorem gaugeOp_eq_noncommProd [Fintype V] (a : V → G) :
    gaugeOp src tgt a = Finset.univ.noncommProd (fun v => vertexOp src tgt v (a v))
      fun _ _ _ _ hvw => commute_vertexOp src tgt hvw _ _ := by
  conv_lhs => rw [← Finset.noncommProd_mulSingle a]
  exact Finset.map_noncommProd _ _ _ (gaugeOp src tgt)

variable (G) in
/-- Kitaev's vertex projector `A(v) = |G|⁻¹ ∑_g A_g(v)`. -/
noncomputable def vertexProj (v : V) : Matrix (E → G) (E → G) ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, vertexOp src tgt v g

theorem vertexProj_def (v : V) :
    vertexProj G src tgt v = (Fintype.card G : ℂ)⁻¹ • ∑ g, vertexOp src tgt v g :=
  (rfl)

/-- `A(v)` is the image of the averaging idempotent `GroupAlgebra.average` of `ℂ[G]` under
the group homomorphism `g ↦ A_g(v)`. -/
theorem vertexProj_eq_lift_average [Invertible (Fintype.card G : ℂ)] (v : V) :
    vertexProj G src tgt v = MonoidAlgebra.lift ℂ _ G
      ((gaugeOp src tgt).comp (MonoidHom.mulSingle (fun _ => G) v)) (GroupAlgebra.average ℂ G) := by
  simp [vertexProj, GroupAlgebra.average, invOf_eq_inv, vertexOp]

theorem vertexOp_mul_vertexProj (v : V) (g : G) :
    vertexOp src tgt v g * vertexProj G src tgt v = vertexProj G src tgt v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)
  rw [vertexProj_eq_lift_average]
  conv_rhs => rw [← GroupAlgebra.mul_average_left ℂ G g]
  rw [map_mul, MonoidAlgebra.lift_single, one_smul]
  rfl

theorem vertexProj_mul_vertexOp (v : V) (g : G) :
    vertexProj G src tgt v * vertexOp src tgt v g = vertexProj G src tgt v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)
  rw [vertexProj_eq_lift_average]
  conv_rhs => rw [← GroupAlgebra.mul_average_right ℂ G g]
  rw [map_mul, MonoidAlgebra.lift_single, one_smul]
  rfl

/-- `A(v)` is an orthogonal projection. -/
theorem isStarProjection_vertexProj (v : V) : IsStarProjection (vertexProj G src tgt v) := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)
  refine ⟨?_, ?_⟩
  · rw [vertexProj_eq_lift_average]
    exact (GroupAlgebra.isIdempotentElem_average ℂ G).map _
  · rw [IsSelfAdjoint, vertexProj, star_smul, star_sum, star_inv₀, star_natCast]
    simp_rw [star_vertexOp]
    exact congrArg _ (Equiv.sum_comp (Equiv.inv G) (vertexOp src tgt v))

/-- The range of `A(v)` consists of the vectors fixed by every `A_g(v)`. -/
theorem vertexProj_mulVec_eq_self_iff (v : V) (ψ : (E → G) → ℂ) :
    vertexProj G src tgt v *ᵥ ψ = ψ ↔ ∀ g, vertexOp src tgt v g *ᵥ ψ = ψ := by
  refine ⟨fun h g => ?_, fun h => ?_⟩
  · rw [← h, mulVec_mulVec, vertexOp_mul_vertexProj]
  · simp [vertexProj, smul_mulVec, sum_mulVec, h, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      Fintype.card_ne_zero]

/-- Every vertex operator commutes with every vertex projector: at its own vertex by the
absorption laws, at distinct vertices also when they share edges. -/
theorem commute_vertexOp_vertexProj (v w : V) (g : G) :
    Commute (vertexOp src tgt v g) (vertexProj G src tgt w) := by
  by_cases hvw : v = w
  · subst hvw
    exact (vertexOp_mul_vertexProj src tgt v g).trans (vertexProj_mul_vertexOp src tgt v g).symm
  · exact (Commute.sum_right _ _ _ fun k _ => commute_vertexOp src tgt hvw g k).smul_right _

/-- The vertex projectors commute, also at distinct vertices sharing edges. -/
theorem commute_vertexProj (v w : V) :
    Commute (vertexProj G src tgt v) (vertexProj G src tgt w) :=
  (Commute.sum_left _ _ _ fun g _ => commute_vertexOp_vertexProj src tgt v w g).smul_left _

end Gauge

end TauCeti.QuantumDoubleModel
