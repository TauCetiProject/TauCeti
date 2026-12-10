/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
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
* `SimpleGraph.simplexVertex m k`: the `k`-th vertex of a regular simplex with `m` vertices, a
  unit vector of `ℝ^m`.

## Main results

* `SimpleGraph.IsStrictVectorColouring.isVectorColouring`: a strict vector colouring is a vector
  colouring.
* `SimpleGraph.isStrictVectorColouring_one_iff`: a strict vector colouring with parameter `1` is
  a family of unit vectors on a graph without edges.
* `SimpleGraph.inner_simplexVertex`: the vertices of a regular simplex with `m ≥ 2` vertices are
  unit vectors at inner product `-1 / (m - 1)`.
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

variable {G}

/-- A strict vector colouring is a vector colouring. -/
theorem IsStrictVectorColouring.isVectorColouring {d : ℕ} {u : V → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (h : G.IsStrictVectorColouring u t) : G.IsVectorColouring u t :=
  ⟨h.1, h.2.1, fun x y hxy ↦ (h.2.2 x y hxy).le⟩

/-- A strict vector colouring with parameter `1` is a family of unit vectors on a graph without
edges: at an edge, `0 * ⟪u x, u y⟫ = -1` fails. -/
theorem isStrictVectorColouring_one_iff {d : ℕ} {u : V → EuclideanSpace ℝ (Fin d)} :
    G.IsStrictVectorColouring u 1 ↔ (∀ x, ‖u x‖ = 1) ∧ G = ⊥ := by
  refine ⟨fun h ↦ ⟨h.2.1, eq_bot_iff_forall_not_adj.2 fun x y hxy ↦ ?_⟩,
    fun ⟨hu, hG⟩ ↦ ⟨le_rfl, hu, fun x y hxy ↦ by simp [hG] at hxy⟩⟩
  simpa using h.2.2 x y hxy

/-- The vectors of a regular simplex with `m` vertices in `ℝ^m`: the vector `e_k - 𝟙 / m`,
scaled to unit length. -/
noncomputable def simplexVertex (m : ℕ) (k : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun l ↦ √(m / (m - 1)) * ((if l = k then 1 else 0) - 1 / m)

/-- For `m ≥ 2`, the vertices of the regular simplex are unit vectors at inner product
`-1 / (m - 1)`. -/
theorem inner_simplexVertex {m : ℕ} (hm : 2 ≤ m) (k l : Fin m) :
    ⟪simplexVertex m k, simplexVertex m l⟫_ℝ = if k = l then 1 else (-1 / (m - 1) : ℝ) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hs : √(m / (m - 1) : ℝ) ^ 2 = m / (m - 1) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  simp only [simplexVertex, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial]
  generalize √(m / (m - 1) : ℝ) = s at hs ⊢
  have hsum : ∀ i : Fin m, s * ((if i = l then 1 else 0) - 1 / m) *
      (s * ((if i = k then 1 else 0) - 1 / m)) =
      s ^ 2 * ((if i = k then if k = l then 1 else 0 else 0) -
        1 / m * (if i = k then 1 else 0) - 1 / m * (if i = l then 1 else 0) + 1 / m ^ 2) := by
    intro i
    clear hs hm'
    by_cases hik : i = k <;> by_cases hil : i = l <;> simp only [hik, hil] <;>
      simp_all <;> ring
  simp only [hsum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hs]
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  split_ifs <;> field_simp <;> ring

/-- **A colouring gives a strict vector colouring.** If `G` is colourable with `m ≥ 1` colours,
then `G` has a strict vector colouring with parameter `m` in `ℝ^m`: for `m ≥ 2`, the vertices of a
regular simplex with `m` vertices, assigned along the colouring; for `m = 1`, the graph has no
edges and any unit vectors will do. -/
theorem Colorable.exists_isStrictVectorColouring {m : ℕ} (h : G.Colorable m) (hm : 1 ≤ m) :
    ∃ u : V → EuclideanSpace ℝ (Fin m), G.IsStrictVectorColouring u m := by
  rcases hm.eq_or_lt with rfl | hm
  · refine ⟨fun _ ↦ EuclideanSpace.single 0 1, ?_⟩
    rw [Nat.cast_one, isStrictVectorColouring_one_iff]
    exact ⟨fun _ ↦ by simp, colorable_one_iff.1 h⟩
  obtain ⟨C⟩ := h
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun x ↦ simplexVertex m (C x), hm'.le, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [norm_eq_sqrt_real_inner, inner_simplexVertex hm]
    simp
  · simp only [inner_simplexVertex hm, C.valid hxy, ↓reduceIte]
    field_simp [show (m : ℝ) - 1 ≠ 0 by linarith]

variable (G) in
private theorem bddBelow_isVectorColouring :
    BddBelow {t | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)), G.IsVectorColouring u t} :=
  ⟨1, fun _ ⟨_, _, h⟩ ↦ h.1⟩

/-- A positive semidefinite real matrix with unit diagonal and `(t - 1) B x y = -1` at the edges
of `G` is the Gram matrix of a strict vector colouring with parameter `t`. -/
private theorem exists_isStrictVectorColouring_of_posSemidef [Finite V] {B : Matrix V V ℝ}
    (hB : B.PosSemidef) (hdiag : ∀ x, B x x = 1) {t : ℝ} (ht : 1 ≤ t)
    (hBG : ∀ x y, G.Adj x y → (t - 1) * B x y = -1) :
    ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)), G.IsStrictVectorColouring u t := by
  have := Fintype.ofFinite V
  obtain ⟨u, hu, rfl⟩ := (TauCeti.mem_elliptope_iff_exists_eq_gram (X := B)).1
    (TauCeti.mem_elliptope_iff.2 ⟨hB, hdiag⟩)
  -- Transport the vectors from `EuclideanSpace ℝ V` to `EuclideanSpace ℝ (Fin (card V))`.
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin V)
  refine ⟨Fintype.card V, fun x ↦ e (u x), ht, fun x ↦ by rw [e.norm_map, hu],
    fun x y hxy ↦ ?_⟩
  rw [e.inner_map_map, ← gram_apply]
  exact hBG x y hxy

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
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [hxy.symm]
      simpa [Finset.card_pair hxy.ne] using hs.card_le_lovaszTheta
    obtain ⟨A, hAG, hA⟩ := Gᶜ.exists_posSemidef_lovaszTheta_smul_one_sub
    have hθ : 0 < Gᶜ.lovaszTheta - 1 := by linarith
    refine exists_isStrictVectorColouring_of_posSemidef
      (B := (Gᶜ.lovaszTheta - 1)⁻¹ • (Gᶜ.lovaszTheta • 1 - A)) (hA.smul (inv_nonneg.2 hθ.le))
      (fun z ↦ ?_) (by linarith) (fun z w hzw ↦ ?_)
    · simp [hAG z z (by simp), hθ.ne']
    · simp [hAG z w (by simp [hzw]), hzw.ne]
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
  refine ⟨heq, csInf_le_csInf (bddBelow_isVectorColouring G) ⟨_, h.1⟩
    fun t ⟨d, u, hu⟩ ↦ ⟨d, u, hu.isVectorColouring⟩, ?_⟩
  -- The upper half of the sandwich theorem for `Gᶜ`.
  rw [heq]
  exact Gᶜ.lovaszTheta_le_of_colorable_compl
    ((compl_compl G).symm ▸ G.colorable_chromaticNumber_of_fintype)

end SimpleGraph
