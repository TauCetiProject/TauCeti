/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
import TauCeti.Analysis.InnerProductSpace.RegularSimplex
import TauCeti.Analysis.Matrix.Elliptope
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sandwich
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThreeForms

/-!
# Vector colourings and the Lovász theta function

A *vector colouring* of a graph `G` with parameter `t ≥ 1` assigns to every vertex `x` a unit
vector `u x` of some `ℝ^d` such that `(t - 1) ⟪u x, u y⟫ ≤ -1` whenever `x` and `y` are adjacent;
it is *strict* when equality holds at every edge. For `t > 1` the condition says that adjacent
vertices get vectors at inner product at most, respectively exactly, `-1 / (t - 1)`; for `t = 1`
it can only hold when `G` has no edges. The *vector chromatic number* and the *strict vector
chromatic number* are the infima of the admissible parameters.

The vertices of a regular simplex turn a colouring with `m ≥ 2` colours into a strict vector
colouring with parameter `m`, which is why these numbers are relaxations of the chromatic number.
On a nonempty vertex type, the strict vector chromatic number is the Lovász theta function of the
complement, `ϑ(Gᶜ)`. This is a reformulation of the eigenvalue form of `ϑ(Gᶜ)`
(`SimpleGraph.isLeast_eigenvalue`): a matrix `A` that is `1` on the diagonal and at the edges of
`G` and has `t • 1 - A` positive semidefinite gives, for `t > 1`, the positive semidefinite matrix
`(t • 1 - A) / (t - 1)` with unit diagonal and entry `-1 / (t - 1)` at the edges, which is the
Gram matrix of a strict vector colouring with parameter `t`; conversely a strict vector colouring
`u` with parameter `t` gives the matrix `t • 1 - (t - 1) • gram u` of this kind.

## Main definitions

* `SimpleGraph.IsVectorColouring G u t`, `SimpleGraph.IsStrictVectorColouring G u t`: `u` is a
  (strict) vector colouring of `G` with parameter `t`.
* `SimpleGraph.vectorChromaticNumber G`, `SimpleGraph.strictVectorChromaticNumber G`: the infima
  of the parameters.

## Main results

* `SimpleGraph.isVectorColouring_iff`, `SimpleGraph.isStrictVectorColouring_iff`: the defining
  conditions.
* `SimpleGraph.IsStrictVectorColouring.isVectorColouring`: a strict vector colouring is a vector
  colouring.
* `SimpleGraph.vectorChromaticNumber_le`, `SimpleGraph.strictVectorChromaticNumber_le`: the
  parameter of a (strict) vector colouring bounds the (strict) vector chromatic number.
* `SimpleGraph.le_vectorChromaticNumber`, `SimpleGraph.le_strictVectorChromaticNumber`: on a
  finite vertex type, a lower bound for the parameters of all (strict) vector colourings bounds
  the (strict) vector chromatic number.
* `SimpleGraph.one_le_vectorChromaticNumber`,
  `SimpleGraph.vectorChromaticNumber_le_strictVectorChromaticNumber`: `1 ≤ χ_v ≤ χ_sv` on a
  finite vertex type.
* `SimpleGraph.isStrictVectorColouring_one_iff`: a strict vector colouring with parameter `1` is
  a family of unit vectors on a graph without edges.
* `SimpleGraph.Colorable.exists_isStrictVectorColouring`: a colouring with `m ≥ 1` colours gives a
  strict vector colouring with parameter `m`.
* `SimpleGraph.isLeast_strictVectorColouring`: on a nonempty vertex type, `ϑ(Gᶜ)` is the least
  parameter of a strict vector colouring.
* `SimpleGraph.strictVectorChromaticNumber_eq`: on a nonempty vertex type the strict vector
  chromatic number is `ϑ(Gᶜ)`, and `χ_v ≤ χ_sv ≤ χ`.

## References

* D. Karger, R. Motwani and M. Sudan, *Approximate graph coloring by semidefinite programming*,
  J. ACM 45 (1998), 246–265.
* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A vector colouring of `G` with parameter `t ≥ 1`: unit vectors `u x` in some `ℝ^d` with
`(t - 1) ⟪u x, u y⟫ ≤ -1` at adjacent pairs. -/
def IsVectorColouring {d : ℕ} (u : V → EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  1 ≤ t ∧ (∀ x, ‖u x‖ = 1) ∧ ∀ x y, G.Adj x y → (t - 1) * ⟪u x, u y⟫_ℝ ≤ -1

/-- A strict vector colouring of `G` with parameter `t ≥ 1`: unit vectors `u x` in some `ℝ^d`
with `(t - 1) ⟪u x, u y⟫ = -1` at adjacent pairs. -/
def IsStrictVectorColouring {d : ℕ} (u : V → EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  1 ≤ t ∧ (∀ x, ‖u x‖ = 1) ∧ ∀ x y, G.Adj x y → (t - 1) * ⟪u x, u y⟫_ℝ = -1

/-- The vector chromatic number of `G`: the infimum of the parameters of vector colourings. -/
noncomputable def vectorChromaticNumber : ℝ :=
  sInf {t | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)), G.IsVectorColouring u t}

/-- The strict vector chromatic number of `G`: the infimum of the parameters of strict vector
colourings. -/
noncomputable def strictVectorChromaticNumber : ℝ :=
  sInf {t | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)), G.IsStrictVectorColouring u t}

/-- The vector chromatic number is the infimum of the parameters of vector colourings. -/
theorem vectorChromaticNumber_eq_sInf : G.vectorChromaticNumber =
    sInf {t | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)), G.IsVectorColouring u t} :=
  (rfl)

/-- The strict vector chromatic number is the infimum of the parameters of strict vector
colourings. -/
theorem strictVectorChromaticNumber_eq_sInf : G.strictVectorChromaticNumber =
    sInf {t | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)), G.IsStrictVectorColouring u t} :=
  (rfl)

variable {G} {d : ℕ} {u : V → EuclideanSpace ℝ (Fin d)} {t : ℝ}

/-- The defining conditions of a vector colouring. -/
theorem isVectorColouring_iff : G.IsVectorColouring u t ↔
    1 ≤ t ∧ (∀ x, ‖u x‖ = 1) ∧ ∀ x y, G.Adj x y → (t - 1) * ⟪u x, u y⟫_ℝ ≤ -1 :=
  Iff.rfl

/-- The defining conditions of a strict vector colouring. -/
theorem isStrictVectorColouring_iff : G.IsStrictVectorColouring u t ↔
    1 ≤ t ∧ (∀ x, ‖u x‖ = 1) ∧ ∀ x y, G.Adj x y → (t - 1) * ⟪u x, u y⟫_ℝ = -1 :=
  Iff.rfl

namespace IsVectorColouring

/-- The parameter of a vector colouring is at least `1`. -/
theorem one_le (h : G.IsVectorColouring u t) : 1 ≤ t := h.1

/-- The vectors of a vector colouring are unit vectors. -/
theorem norm_eq_one (h : G.IsVectorColouring u t) (x : V) : ‖u x‖ = 1 := h.2.1 x

/-- At an edge, the vectors of a vector colouring satisfy `(t - 1) ⟪u x, u y⟫ ≤ -1`. -/
theorem mul_inner_le (h : G.IsVectorColouring u t) {x y : V} (hxy : G.Adj x y) :
    (t - 1) * ⟪u x, u y⟫_ℝ ≤ -1 :=
  h.2.2 x y hxy

end IsVectorColouring

namespace IsStrictVectorColouring

/-- The parameter of a strict vector colouring is at least `1`. -/
theorem one_le (h : G.IsStrictVectorColouring u t) : 1 ≤ t := h.1

/-- The vectors of a strict vector colouring are unit vectors. -/
theorem norm_eq_one (h : G.IsStrictVectorColouring u t) (x : V) : ‖u x‖ = 1 := h.2.1 x

/-- At an edge, the vectors of a strict vector colouring satisfy `(t - 1) ⟪u x, u y⟫ = -1`. -/
theorem mul_inner_eq (h : G.IsStrictVectorColouring u t) {x y : V} (hxy : G.Adj x y) :
    (t - 1) * ⟪u x, u y⟫_ℝ = -1 :=
  h.2.2 x y hxy

/-- A strict vector colouring is a vector colouring. -/
theorem isVectorColouring (h : G.IsStrictVectorColouring u t) : G.IsVectorColouring u t :=
  ⟨h.one_le, h.norm_eq_one, fun _ _ hxy ↦ (h.mul_inner_eq hxy).le⟩

end IsStrictVectorColouring

/-- The parameter of a vector colouring is an upper bound for the vector chromatic number. -/
theorem vectorChromaticNumber_le (h : G.IsVectorColouring u t) : G.vectorChromaticNumber ≤ t :=
  csInf_le ⟨1, fun _ ⟨_, _, h⟩ ↦ h.one_le⟩ ⟨d, u, h⟩

/-- The parameter of a strict vector colouring is an upper bound for the strict vector chromatic
number. -/
theorem strictVectorChromaticNumber_le (h : G.IsStrictVectorColouring u t) :
    G.strictVectorChromaticNumber ≤ t :=
  csInf_le ⟨1, fun _ ⟨_, _, h⟩ ↦ h.one_le⟩ ⟨d, u, h⟩

/-- A strict vector colouring with parameter `1` is a family of unit vectors on a graph without
edges. -/
theorem isStrictVectorColouring_one_iff :
    G.IsStrictVectorColouring u 1 ↔ (∀ x, ‖u x‖ = 1) ∧ G = ⊥ := by
  refine ⟨fun h ↦ ⟨h.norm_eq_one, eq_bot_iff_forall_not_adj.2 fun x y hxy ↦ ?_⟩,
    fun ⟨hu, hG⟩ ↦ ⟨le_rfl, hu, fun x y hxy ↦ by simp [hG] at hxy⟩⟩
  simpa using h.mul_inner_eq hxy

/-- **A colouring gives a strict vector colouring.** If `G` is colourable with `m ≥ 1` colours,
then `G` has a strict vector colouring with parameter `m` in `ℝ^m`. -/
theorem Colorable.exists_isStrictVectorColouring {m : ℕ} (h : G.Colorable m) (hm : 1 ≤ m) :
    ∃ u : V → EuclideanSpace ℝ (Fin m), G.IsStrictVectorColouring u m := by
  -- For `m = 1` the graph has no edges and any unit vectors will do; for `m ≥ 2` the vertices
  -- of a regular simplex with `m` vertices are assigned along the colouring.
  rcases hm.eq_or_lt with rfl | hm
  · refine ⟨fun _ ↦ EuclideanSpace.single 0 1, ?_⟩
    rw [Nat.cast_one, isStrictVectorColouring_one_iff]
    exact ⟨fun _ ↦ by simp, colorable_one_iff.1 h⟩
  obtain ⟨C⟩ := h
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun x ↦ TauCeti.EuclideanSpace.regularSimplexVertex m (C x), hm'.le, fun x ↦ ?_,
    fun x y hxy ↦ ?_⟩
  · exact TauCeti.EuclideanSpace.norm_regularSimplexVertex hm _
  · simp only [TauCeti.EuclideanSpace.inner_regularSimplexVertex hm, C.valid hxy, ↓reduceIte]
    field_simp [show (m : ℝ) - 1 ≠ 0 by linarith]

variable (G) in
/-- Every graph on a finite vertex type has a strict vector colouring. -/
theorem exists_isStrictVectorColouring [Finite V] :
    ∃ (t : ℝ) (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)), G.IsStrictVectorColouring u t := by
  have := Fintype.ofFinite V
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨1, 0, isEmptyElim, le_rfl, isEmptyElim, fun x ↦ isEmptyElim x⟩
  | inr _ =>
    obtain ⟨u, hu⟩ := G.colorable_of_fintype.exists_isStrictVectorColouring Fintype.card_pos
    exact ⟨_, _, u, hu⟩

/-- On a finite vertex type, a lower bound for the parameters of all vector colourings is a lower
bound for the vector chromatic number. -/
theorem le_vectorChromaticNumber [Finite V] {s : ℝ}
    (h : ∀ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)) (t : ℝ), G.IsVectorColouring u t → s ≤ t) :
    s ≤ G.vectorChromaticNumber := by
  obtain ⟨t, d, u, hu⟩ := G.exists_isStrictVectorColouring
  exact le_csInf ⟨t, d, u, hu.isVectorColouring⟩ fun t ⟨d, u, hu⟩ ↦ h d u t hu

/-- On a finite vertex type, a lower bound for the parameters of all strict vector colourings is
a lower bound for the strict vector chromatic number. -/
theorem le_strictVectorChromaticNumber [Finite V] {s : ℝ}
    (h : ∀ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)) (t : ℝ),
      G.IsStrictVectorColouring u t → s ≤ t) :
    s ≤ G.strictVectorChromaticNumber := by
  obtain ⟨t, d, u, hu⟩ := G.exists_isStrictVectorColouring
  exact le_csInf ⟨t, d, u, hu⟩ fun t ⟨d, u, hu⟩ ↦ h d u t hu

variable (G) in
/-- On a finite vertex type, the vector chromatic number is at least `1`. -/
theorem one_le_vectorChromaticNumber [Finite V] : 1 ≤ G.vectorChromaticNumber :=
  le_vectorChromaticNumber fun _ _ _ h ↦ h.one_le

variable (G) in
/-- On a finite vertex type, the vector chromatic number is at most the strict vector chromatic
number. -/
theorem vectorChromaticNumber_le_strictVectorChromaticNumber [Finite V] :
    G.vectorChromaticNumber ≤ G.strictVectorChromaticNumber := by
  obtain ⟨t, d, u, hu⟩ := G.exists_isStrictVectorColouring
  exact csInf_le_csInf ⟨1, fun _ ⟨_, _, h⟩ ↦ h.one_le⟩ ⟨t, d, u, hu⟩
    fun _ ⟨d, u, hu⟩ ↦ ⟨d, u, hu.isVectorColouring⟩

variable (G)

/-- **Strict vector colourings and `ϑ`.** On a nonempty vertex type, `ϑ(Gᶜ)` is the least
parameter of a strict vector colouring of `G`, and the minimum is attained. -/
theorem isLeast_strictVectorColouring [Fintype V] [Nonempty V] :
    IsLeast {t | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)), G.IsStrictVectorColouring u t}
      Gᶜ.lovaszTheta := by
  classical
  refine ⟨?_, fun t ⟨d, u, ht, hu, huG⟩ ↦ ?_⟩
  · by_cases hG : G = ⊥
    · subst hG
      rw [compl_bot, lovaszTheta_top]
      exact ⟨1, fun _ ↦ EuclideanSpace.single 0 1,
        isStrictVectorColouring_one_iff.2 ⟨fun _ ↦ by simp, rfl⟩⟩
    obtain ⟨x, y, hxy⟩ : ∃ x y, G.Adj x y := by simpa [eq_bot_iff_forall_not_adj] using hG
    -- The edge `xy` of `G` is a coclique of `Gᶜ`, so `ϑ(Gᶜ) ≥ 2`.
    have h2 : (2 : ℝ) ≤ Gᶜ.lovaszTheta := by
      have hs : Gᶜ.IsIndepSet ↑({x, y} : Finset V) := by
        rw [Finset.coe_pair, isIndepSet_compl, isClique_pair]
        exact fun _ ↦ hxy
      simpa [Finset.card_pair hxy.ne] using hs.card_le_lovaszTheta
    obtain ⟨A, hAG, hA⟩ := Gᶜ.exists_posSemidef_lovaszTheta_smul_one_sub
    have hθ : 0 < Gᶜ.lovaszTheta - 1 := by linarith
    -- `(t • 1 - A) / (t - 1)` is the Gram matrix of a strict vector colouring in
    -- `EuclideanSpace ℝ V`, which transports to `EuclideanSpace ℝ (Fin (card V))`.
    obtain ⟨u, hu, hBu⟩ := (TauCeti.mem_elliptope_iff_exists_eq_gram
      (X := (Gᶜ.lovaszTheta - 1)⁻¹ • (Gᶜ.lovaszTheta • 1 - A))).1
      (TauCeti.mem_elliptope_iff.2 ⟨hA.smul (inv_nonneg.2 hθ.le),
        fun z ↦ by simp [hAG z z (by simp), hθ.ne']⟩)
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin V)
    refine ⟨Fintype.card V, fun z ↦ e (u z), by linarith, fun z ↦ by rw [e.norm_map, hu],
      fun z w hzw ↦ ?_⟩
    rw [e.inner_map_map, ← gram_apply, ← hBu]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hzw.ne,
      hAG z w (by simp [hzw]), smul_eq_mul, mul_zero, zero_sub]
    field_simp
  -- Conversely, `t • 1 - (t - 1) • gram u` is `1` off the edges of `Gᶜ`.
  refine Gᶜ.lovaszTheta_le_of_posSemidef_smul_one_sub
    (A := t • (1 : Matrix V V ℝ) - (t - 1) • gram ℝ u) (fun i j hij ↦ ?_) ?_
  · rcases eq_or_ne i j with rfl | hne
    · simp [gram_apply, hu]
    · have hadj : G.Adj i j := by simpa [hne] using hij
      simp [gram_apply, hne, huG i j hadj]
  · rw [sub_sub_cancel]
    exact (posSemidef_gram ℝ u).smul (by linarith)

/-- **Vector colourings and `ϑ`.** On a nonempty vertex type the strict vector chromatic number
is `ϑ(Gᶜ)`, and `χ_v ≤ χ_sv ≤ χ`. -/
theorem strictVectorChromaticNumber_eq [Fintype V] [Nonempty V] :
    G.strictVectorChromaticNumber = Gᶜ.lovaszTheta ∧
      G.vectorChromaticNumber ≤ G.strictVectorChromaticNumber ∧
      G.strictVectorChromaticNumber ≤ G.chromaticNumber.toNat := by
  have h := G.isLeast_strictVectorColouring
  have heq : G.strictVectorChromaticNumber = Gᶜ.lovaszTheta := h.csInf_eq
  refine ⟨heq, G.vectorChromaticNumber_le_strictVectorChromaticNumber, ?_⟩
  -- The upper half of the sandwich theorem for `Gᶜ`.
  rw [heq]
  exact Gᶜ.lovaszTheta_le_of_colorable_compl
    ((compl_compl G).symm ▸ G.colorable_chromaticNumber_of_fintype)

end SimpleGraph
