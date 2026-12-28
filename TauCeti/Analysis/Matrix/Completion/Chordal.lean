/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Matrix.Completion.Basic
public import TauCeti.Combinatorics.SimpleGraph.Chordal.Basic

import TauCeti.Analysis.Matrix.Completion.OneEntry
import TauCeti.Analysis.Matrix.DiagonallyDominant
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Combinatorics.SimpleGraph.Chordal.AddEdge
import TauCeti.Combinatorics.SimpleGraph.Copy
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Weighted
import TauCeti.Logic.Function.Extend
import TauCeti.Topology.MetricSpace.DiscreteEnergy.Basic

/-!
# The Grone–Johnson–Sá–Wolkowicz theorem

A partial matrix with pattern a graph `G` can only have a positive definite completion if it is
partially positive definite, that is, if its principal submatrices on the cliques of `G` are
positive definite. The theorem of Grone, Johnson, Sá and Wolkowicz says that, for a finite
pattern `G` and partial matrices over an `RCLike` field, this necessary condition is also
sufficient for every partial matrix exactly when `G` is chordal
(`SimpleGraph.isChordal_iff_forall_exists_posDef_completion`).

* *Sufficiency* (`SimpleGraph.IsChordal.exists_posDef_completion`). A finite chordal graph that is
  not complete has a nonedge `uv` such that `G ⊔ edge u v` is chordal and every clique through
  `u` and `v` lies in one clique `C` (`SimpleGraph.IsChordal.exists_isChordal_sup_edge`). Choosing
  the entry at `(u, v)` so that the principal submatrix on `C` is positive definite, by
  `Matrix.exists_posDef_completion_of_posDef_submatrix_ne`, keeps the matrix partially positive
  definite (`SimpleGraph.IsPartiallyPosDef.exists_isPartiallyPosDef_sup_edge`). Adding edges one
  at a time ends at the complete graph, where partial positive definiteness is positive
  definiteness. Banded patterns are chordal, so every partially positive definite matrix on a
  banded pattern has a positive definite completion
  (`SimpleGraph.IsPartiallyPosDef.exists_posDef_completion_band`).
* *Necessity*
  (`SimpleGraph.exists_isPartiallyPosDef_not_exists_posSemidef_completion_of_not_isChordal`).
  A graph that is not chordal has an induced cycle `0, 1, …, n - 1` with `n ≥ 4`. Put `1` on the
  diagonal, `c = 1 - 2 / n²` on the edges `{a, a + 1}`, `-c` on the edge `{0, n - 1}`, and the
  entries of the identity matrix elsewhere. On a clique, which meets the cycle in at most one
  edge, this matrix is strictly diagonally dominant, hence positive definite. A positive
  semidefinite completion would be the Gram matrix of unit vectors `w₀, …, w_{n-1}` with
  `‖wₐ - wₐ₊₁‖ = 2 / n` and `‖w₀ - w_{n-1}‖² = 4 - 4 / n²`, which contradicts the triangle
  inequality along the path.

The completion theorems hold over any partially ordered star field in which addition is monotone
(`AddLeftMono`), the counterexample over `ℝ` or `ℂ`.

## Main results

* `SimpleGraph.IsPartiallyPosDef.exists_isPartiallyPosDef_sup_edge`: specifying the entry at a
  pair `uv` whose cliques in `G ⊔ edge u v` lie in one finite clique.
* `SimpleGraph.IsChordal.exists_posDef_completion`: partial positive definite matrices on finite
  chordal patterns have positive definite completions.
* `SimpleGraph.IsPartiallyPosDef.exists_posDef_completion_band`: every partially positive definite
  matrix on a banded pattern has a positive definite completion.
* `SimpleGraph.exists_isPartiallyPosDef_not_exists_posSemidef_completion_of_not_isChordal`: on a
  pattern that is not chordal, some partially positive definite matrix has no positive
  semidefinite, and in particular no positive definite, completion.
* `SimpleGraph.isChordal_iff_forall_exists_posDef_completion`: the Grone–Johnson–Sá–Wolkowicz
  theorem.

## References

* R. Grone, C. R. Johnson, E. M. Sá and H. Wolkowicz, *Positive definite completions of partial
  Hermitian matrices*, Linear Algebra Appl. 58 (1984), 109–124.
* M. Bakonyi and H. J. Woerdeman, *Matrix Completions, Moments, and Sums of Hermitian Squares*,
  Princeton University Press, 2011, Theorem 2.1.4, Corollary 2.1.5, Theorem 2.2.4, Lemma 2.2.5
  and Proposition 2.2.6.
-/

public section

open Matrix

namespace SimpleGraph

variable {V K : Type*} [Field K] [PartialOrder K] [StarRing K] [AddLeftMono K]

/-- Let `u ≠ v`. On a finite clique `s` of `G ⊔ edge u v` through `u` and `v`, the principal
submatrix of a partially positive definite matrix with pattern `G` has a positive definite
completion at `(u, v)`. -/
private theorem IsPartiallyPosDef.exists_posDef_completion_isClique_sup_edge {G : SimpleGraph V}
    {A : Matrix V V K} (hA : G.IsPartiallyPosDef A) {u v : V} (huv : u ≠ v)
    {s : Finset V} (hs : (G ⊔ edge u v).IsClique (s : Set V)) (hus : u ∈ s) (hvs : v ∈ s) :
    ∃ N : Matrix s s K, N.PosDef ∧ ∀ i j : s, s(i.val, j.val) ≠ s(u, v) → N i j = A i j := by
  -- the principal submatrices on `s` avoiding `u` or `v` are on cliques of `G`
  obtain ⟨hsu, hsv⟩ := (isClique_sup_edge_of_ne_iff huv).1 hs
  have hM (w : s) (hw : G.IsClique ((s : Set V) \ {w.val})) :
      ((A.submatrix Subtype.val Subtype.val).submatrix (Subtype.val : {i // i ≠ w} → s)
        Subtype.val).PosDef :=
    hA.posDef_submatrix (f := fun i : {i // i ≠ w} ↦ i.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) <| hw.subset <| by
        rintro _ ⟨i, rfl⟩
        exact ⟨i.val.property, fun h ↦ i.property (Subtype.ext h)⟩
  obtain ⟨N, hN, hNM⟩ := exists_posDef_completion_of_posDef_submatrix_ne
    (u := (⟨u, hus⟩ : s)) (v := ⟨v, hvs⟩) (fun h ↦ huv (congrArg Subtype.val h))
    (hM _ hsu) (hM _ hsv)
  refine ⟨N, hN, fun i j hij ↦ hNM i j fun h ↦ hij ?_⟩
  simpa using congrArg (Sym2.map Subtype.val) h

/-- **Specifying one more entry.** Let `C` be a finite clique of `G ⊔ edge u v` that contains
every clique of `G ⊔ edge u v` through `u` and `v`. Then the entry of a partially positive definite
matrix with pattern `G` at `(u, v)` can be chosen so that it becomes partially positive definite
with pattern `G ⊔ edge u v`. (If `u = v` or `u` and `v` are adjacent, the pattern does not change
and the matrix itself works.) -/
theorem IsPartiallyPosDef.exists_isPartiallyPosDef_sup_edge {G : SimpleGraph V}
    {A : Matrix V V K} (hA : G.IsPartiallyPosDef A) {u v : V}
    {C : Set V} (hCf : C.Finite) (hC : (G ⊔ edge u v).IsClique C)
    (hmax : ∀ t, (G ⊔ edge u v).IsClique t → u ∈ t → v ∈ t → t ⊆ C) :
    ∃ A' : Matrix V V K, (G ⊔ edge u v).IsPartiallyPosDef A' ∧
      ∀ i j, s(i, j) ≠ s(u, v) → A' i j = A i j := by
  classical
  by_cases hle : edge u v ≤ G
  · exact ⟨A, by rwa [sup_eq_left.2 hle], fun _ _ _ ↦ rfl⟩
  obtain ⟨huv, hnadj⟩ := not_or.1 (mt (edge_le_iff (G := G)).2 hle)
  -- complete the principal submatrix on `C`, which contains `u` and `v`, at `(u, v)`
  have huvC : ({u, v} : Set V) ⊆ C :=
    hmax {u, v} (isClique_pair.2 fun _ ↦ by simp [sup_adj, edge_adj, huv]) (by simp) (by simp)
  let s : Finset V := hCf.toFinset
  obtain ⟨N, hN, hNM⟩ := hA.exists_posDef_completion_isClique_sup_edge huv (s := s)
    (by simpa [s] using hC) (hCf.mem_toFinset.2 (huvC (by simp)))
    (hCf.mem_toFinset.2 (huvC (by simp)))
  -- put the completed block `N` in place
  have hinj : Function.Injective (Prod.map Subtype.val Subtype.val : s × s → V × V) :=
    Subtype.val_injective.prodMap Subtype.val_injective
  let A' : Matrix V V K := of <| Function.curry <|
    Function.extend (Prod.map Subtype.val Subtype.val) (Function.uncurry N) (Function.uncurry A)
  have hA'A {i j : V} (hij : s(i, j) ≠ s(u, v)) : A' i j = A i j := by
    simp only [A', of_apply, Function.curry_apply]
    refine Function.extend_eq_of_forall _ _ fun ⟨a, b⟩ hab ↦ ?_
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hab
    exact hNM a b hij
  refine ⟨A', isPartiallyPosDef_iff.2 fun t ht ↦ ?_, fun i j ↦ hA'A⟩
  by_cases htuv : u ∈ (t : Set V) ∧ v ∈ (t : Set V)
  · -- a clique through `u` and `v` lies in `C`, where `A'` is `N`
    have hts (i : t) : i.val ∈ s := hCf.mem_toFinset.2 (hmax _ ht htuv.1 htuv.2 i.property)
    have : A'.submatrix (Subtype.val : t → V) Subtype.val =
        N.submatrix (fun i ↦ ⟨i.val, hts i⟩) (fun i ↦ ⟨i.val, hts i⟩) := by
      ext i j
      simp only [submatrix_apply, A', of_apply, Function.curry_apply]
      exact hinj.extend_apply _ _ (⟨i, hts i⟩, ⟨j, hts j⟩)
    rw [this]
    exact hN.submatrix (Subtype.coind_injective hts Subtype.val_injective)
  · -- any other clique is a clique of `G`, where `A'` is `A`
    have : A'.submatrix (Subtype.val : t → V) Subtype.val =
        A.submatrix Subtype.val (Subtype.val : t → V) := by
      ext i j
      refine hA'A fun h ↦ htuv ?_
      rcases Sym2.eq_iff.1 h with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact ⟨hi ▸ i.property, hj ▸ j.property⟩
      · exact ⟨hj ▸ j.property, hi ▸ i.property⟩
    rw [this]
    exact isPartiallyPosDef_iff.1 hA t
      (not_not.1 fun h ↦ htuv ((ht.not_isClique_iff_of_sup_edge huv hnadj).1 h))

/-- **Chordal patterns are completable.** On a finite chordal pattern `G`, every partially
positive definite matrix has a positive definite completion. -/
theorem IsChordal.exists_posDef_completion [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) {A : Matrix V V K} (hA : G.IsPartiallyPosDef A) :
    ∃ B : Matrix V V K, B.PosDef ∧ G.IsPatternCompletion A B := by
  -- add edges one at a time, by induction on the pattern ordered by `≥`
  induction G using WellFoundedGT.induction generalizing A with
  | _ G ih =>
  by_cases htop : G = ⊤
  · subst htop
    exact ⟨A, isPartiallyPosDef_top_iff.1 hA, .refl _ _⟩
  obtain ⟨u, v, huv, hnadj, hc, C, hC, hmax⟩ := hG.exists_isChordal_sup_edge htop
  obtain ⟨A', hA', hA'A⟩ := hA.exists_isPartiallyPosDef_sup_edge C.toFinite hC hmax
  obtain ⟨B, hB, hBA'⟩ := ih _ (G.lt_sup_edge u v huv hnadj) hc hA'
  refine ⟨B, hB, isPatternCompletion_iff.2 fun i j hij ↦
    (hBA'.apply_eq (hij.imp_right fun h ↦ Or.inl h)).trans (hA'A i j ?_)⟩
  intro h
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hij.elim huv hnadj
  · exact hij.elim (fun h ↦ huv h.symm) fun h ↦ hnadj h.symm

/-- **Banded completions.** A partially positive definite matrix whose pattern is the band
`|i - j| ≤ p` has a positive definite completion. -/
theorem IsPartiallyPosDef.exists_posDef_completion_band {n p : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : (fromRel fun i j : Fin n ↦ (i : ℕ) ≤ j + p ∧ (j : ℕ) ≤ i + p).IsPartiallyPosDef A) :
    ∃ B : Matrix (Fin n) (Fin n) K, B.PosDef ∧
      (fromRel fun i j : Fin n ↦ (i : ℕ) ≤ j + p ∧ (j : ℕ) ≤ i + p).IsPatternCompletion A B := by
  refine IsChordal.exists_posDef_completion ?_ hA
  -- the natural order of `Fin n` is a perfect elimination ordering of the band
  refine IsPerfectEliminationOrder.isChordal (σ := Equiv.refl _) <|
    isPerfectEliminationOrder_iff.2 fun v x y hx hy hvx hvy hxy ↦ ?_
  simp only [fromRel_adj, Equiv.refl_apply, Fin.lt_def] at hx hy hvx hvy ⊢
  exact ⟨hxy, Or.inl (by omega)⟩

section RCLike

open scoped ComplexOrder InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The weight `1 - 2 / n²` of the edges of the partial matrix on the cycle of length `n` that
has no positive definite completion. -/
private noncomputable def cycleWeight (n : ℕ) : ℝ := 1 - 2 / (n : ℝ) ^ 2

private theorem cycleWeight_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ cycleWeight n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [cycleWeight, sub_nonneg, div_le_one (by positivity)]
  nlinarith

private theorem cycleWeight_lt_one {n : ℕ} (hn : 1 ≤ n) : cycleWeight n < 1 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [cycleWeight, sub_lt_self_iff]
  positivity

/-- The edge weights of the partial matrix on the cycle of length `n`: `c = cycleWeight n` on the
edges `{a, a + 1}` of the path and `-c` on the closing edge `{0, n - 1}`. -/
private noncomputable def cycleEdgeWeight (n : ℕ) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ (pathGraph n).edgeSet then cycleWeight n else -cycleWeight n

/-- The partial matrix on the cycle of length `n` with diagonal `1` and the weights
`cycleEdgeWeight n` on the edges: the identity plus their weight matrix. -/
private noncomputable def cycleData (n : ℕ) : Matrix (Fin n) (Fin n) 𝕜 :=
  1 + ((cycleGraph n).weightMatrix (cycleEdgeWeight n)).map ((↑) : ℝ → 𝕜)

private theorem cycleData_self (n : ℕ) (a : Fin n) : cycleData (𝕜 := 𝕜) n a a = 1 := by
  simp [cycleData]

private theorem cycleData_of_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    cycleData (𝕜 := 𝕜) n a b = ((cycleGraph n).weightMatrix (cycleEdgeWeight n) a b : 𝕜) := by
  simp [cycleData, one_apply_ne hab]

private theorem star_cycleData (n : ℕ) (a b : Fin n) :
    star (cycleData (𝕜 := 𝕜) n b a) = cycleData n a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [cycleData_self]
  rw [cycleData_of_ne hab, cycleData_of_ne hab.symm, (isSymm_weightMatrix _).apply,
    RCLike.star_def, RCLike.conj_ofReal]

private theorem norm_cycleData_le {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ‖cycleData (𝕜 := 𝕜) n a b‖ ≤ cycleWeight n := by
  have := cycleWeight_nonneg (n := n) (by have := Fin.val_ne_of_ne hab; omega)
  rw [cycleData_of_ne hab, RCLike.norm_ofReal, weightMatrix_apply, cycleEdgeWeight]
  split_ifs <;> simp [abs_of_nonneg this, this]

private theorem cycleGraph_adj_of_cycleData_ne_zero {n : ℕ} {a b : Fin n}
    (hab : a ≠ b) (h : cycleData (𝕜 := 𝕜) n a b ≠ 0) : (cycleGraph n).Adj a b := by
  by_contra hadj
  rw [cycleData_of_ne hab, weightMatrix_apply_of_not_adj hadj] at h
  simp at h

/-- **The cycle data has no positive semidefinite completion.** If unit vectors `w₀, …, w_{n-1}`
had the Gram entries `c` at consecutive indices and `-c` at `(0, n - 1)`, then
`‖wₐ - wₐ₊₁‖ = 2 / n`, while `‖w₀ - w_{n-1}‖² = 4 - 4 / n²` exceeds `((n - 1) · 2 / n)²`,
against the triangle inequality. -/
private theorem not_posSemidef_of_cycleData {n : ℕ} (hn : 4 ≤ n) {B : Matrix (Fin n) (Fin n) 𝕜}
    (hB : ∀ a b, (a = b ∨ (cycleGraph n).Adj a b) → B a b = cycleData n a b) :
    ¬B.PosSemidef := by
  intro hpos
  obtain ⟨w, hw⟩ := posSemidef_iff_exists_eq_gram.1 hpos
  have hinner (a b : Fin n) (h : a = b ∨ (cycleGraph n).Adj a b) :
      ⟪w a, w b⟫_𝕜 = cycleData n a b := by
    rw [← hB a b h, hw, gram_apply]
  have hnorm (a : Fin n) : ‖w a‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), hinner a a (Or.inl rfl), cycleData_self, RCLike.one_re]
  have hsub (a b : Fin n) (h : (cycleGraph n).Adj a b) :
      ‖w a - w b‖ ^ 2 = 2 - 2 * RCLike.re (cycleData (𝕜 := 𝕜) n a b) := by
    rw [norm_sub_sq (𝕜 := 𝕜), hnorm, hnorm, hinner a b (Or.inr h)]
    ring
  -- write `n = m + 1`, so that the path `0, 1, …, n - 1` ends at `Fin.last m`
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn' : (4 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hn
  -- consecutive vectors are at distance `2 / n`
  have hstep (i : Fin m) : Dist.dist (w i.castSucc) (w i.succ) = 2 / (m + 1 : ℕ) := by
    have hadj : (cycleGraph (m + 1)).Adj i.castSucc i.succ :=
      (TauCeti.cycleGraph_adj_iff_val (by omega)).2 (Or.inl (by simp))
    have h := hsub _ _ hadj
    have hp : (pathGraph (m + 1)).Adj i.castSucc i.succ := pathGraph_adj.2 (Or.inl (by simp))
    simp only [cycleData_of_ne hadj.ne, weightMatrix_apply_of_adj hadj, cycleEdgeWeight,
      mem_edgeSet, hp, ite_true] at h
    rw [dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [h, RCLike.ofReal_re, cycleWeight]
    field_simp
    ring
  -- the first and the last vector are at squared distance `2 + 2c`
  have hwrap : ‖w 0 - w (Fin.last m)‖ ^ 2 = 2 + 2 * cycleWeight (m + 1) := by
    have hadj : (cycleGraph (m + 1)).Adj 0 (Fin.last m) :=
      (TauCeti.cycleGraph_adj_iff_val (by omega)).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h := hsub _ _ hadj
    have hp : ¬(pathGraph (m + 1)).Adj 0 (Fin.last m) := by
      simp only [pathGraph_adj, Fin.val_zero, Fin.val_last]
      omega
    simp only [cycleData_of_ne hadj.ne, weightMatrix_apply_of_adj hadj, cycleEdgeWeight,
      mem_edgeSet, hp, ite_false] at h
    rw [h, RCLike.ofReal_neg, map_neg, RCLike.ofReal_re]
    ring
  -- against the triangle inequality along the path `0, 1, …, n - 1`
  have htri := TauCeti.dist_le_sum_adjacent_dist w (Fin.last m)
  rw [Finset.sum_congr rfl fun i _ ↦ hstep i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, dist_eq_norm] at htri
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [hwrap, cycleWeight] at hsq
  push_cast at hsq hn'
  field_simp at hsq
  nlinarith

/-- The cycle data `cycleData n` on an induced cycle `f` of `G`: its off-diagonal entries are
those of `cycleData n` on the edges of the cycle, extended by zero, and its diagonal is `1`. -/
private noncomputable def cycleExtension [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (f : cycleGraph n ↪g G) : Matrix V V 𝕜 :=
  of fun i j ↦ if i = j then 1 else f.toCopy.extendByZero (cycleData n) i j

section CycleExtension

variable [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (f : cycleGraph n ↪g G)

private theorem cycleExtension_self (i : V) : cycleExtension (𝕜 := 𝕜) f i i = 1 := by
  simp [cycleExtension]

private theorem cycleExtension_of_ne {i j : V} (hij : i ≠ j) :
    cycleExtension (𝕜 := 𝕜) f i j = f.toCopy.extendByZero (cycleData n) i j := by
  simp [cycleExtension, hij]

private theorem cycleExtension_apply_apply (a b : Fin n) :
    cycleExtension (𝕜 := 𝕜) f (f a) (f b) = cycleData n a b := by
  rcases eq_or_ne a b with rfl | hab
  · rw [cycleExtension_self, cycleData_self]
  rw [cycleExtension_of_ne f (f.injective.ne hab)]
  by_cases hadj : (cycleGraph n).Adj a b
  · exact f.toCopy.extendByZero_apply_apply_of_adj (cycleData (𝕜 := 𝕜) n) hadj
  · exact (f.toCopy.extendByZero_apply_apply_of_not_adj (cycleData (𝕜 := 𝕜) n) hadj).trans
      (not_not.1 (mt (cycleGraph_adj_of_cycleData_ne_zero hab) hadj)).symm

private theorem exists_of_cycleExtension_ne_zero {i j : V} (hij : i ≠ j)
    (h : cycleExtension (𝕜 := 𝕜) f i j ≠ 0) :
    ∃ a b, f a = i ∧ f b = j ∧ (cycleGraph n).Adj a b ∧ cycleData (𝕜 := 𝕜) n a b ≠ 0 :=
  (f.toCopy.extendByZero_ne_zero_iff (cycleData (𝕜 := 𝕜) n)).1
    (cycleExtension_of_ne (𝕜 := 𝕜) f hij ▸ h)

private theorem star_cycleExtension (i j : V) :
    star (cycleExtension (𝕜 := 𝕜) f j i) = cycleExtension f i j := by
  by_cases h' : i ∈ Set.range f ∧ j ∈ Set.range f
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h'
    rw [cycleExtension_apply_apply, cycleExtension_apply_apply, star_cycleData]
  · rcases eq_or_ne i j with rfl | hij
    · rw [cycleExtension_self, star_one]
    · rw [cycleExtension_of_ne f hij, cycleExtension_of_ne f hij.symm]
      rcases not_and_or.1 h' with hi | hj
      · rw [f.toCopy.extendByZero_eq_zero_of_notMem_range_right (cycleData (𝕜 := 𝕜) n) _ hi,
          f.toCopy.extendByZero_eq_zero_of_notMem_range_left (cycleData (𝕜 := 𝕜) n) hi,
          star_zero]
      · rw [f.toCopy.extendByZero_eq_zero_of_notMem_range_left (cycleData (𝕜 := 𝕜) n) hj,
          f.toCopy.extendByZero_eq_zero_of_notMem_range_right (cycleData (𝕜 := 𝕜) n) _ hj,
          star_zero]

private theorem norm_cycleExtension_le (hn : 2 ≤ n) {i j : V} (hij : i ≠ j) :
    ‖cycleExtension (𝕜 := 𝕜) f i j‖ ≤ cycleWeight n := by
  by_cases h : cycleExtension (𝕜 := 𝕜) f i j = 0
  · simpa [h] using cycleWeight_nonneg hn
  obtain ⟨a, b, rfl, rfl, -, -⟩ := exists_of_cycleExtension_ne_zero f hij h
  rw [cycleExtension_apply_apply]
  exact norm_cycleData_le fun h ↦ hij (h ▸ rfl)

/-- On a clique of `G`, a row of the cycle extension has at most one nonzero entry off the
diagonal, since a vertex of the cycle has no two adjacent neighbours. -/
private theorem eq_of_cycleExtension_ne_zero (hn : 4 ≤ n) {t : Set V} (ht : G.IsClique t)
    {k j₁ j₂ : V} (hj₁ : j₁ ∈ t) (hj₂ : j₂ ∈ t) (h₁ : j₁ ≠ k) (h₂ : j₂ ≠ k)
    (hA₁ : cycleExtension (𝕜 := 𝕜) f k j₁ ≠ 0) (hA₂ : cycleExtension (𝕜 := 𝕜) f k j₂ ≠ 0) :
    j₁ = j₂ := by
  by_contra h₁₂
  obtain ⟨a, b₁, ha, hb₁, hadj₁, -⟩ := exists_of_cycleExtension_ne_zero f h₁.symm hA₁
  obtain ⟨a', b₂, ha', hb₂, hadj₂, -⟩ := exists_of_cycleExtension_ne_zero f h₂.symm hA₂
  rw [show a' = a from f.injective (ha'.trans ha.symm)] at hadj₂
  have hadj : (cycleGraph n).Adj b₁ b₂ := by
    rw [← f.map_adj_iff, hb₁, hb₂]
    exact ht hj₁ hj₂ h₁₂
  exact TauCeti.cliqueFree_three_cycleGraph hn {a, b₁, b₂}
    (is3Clique_triple_iff.2 ⟨hadj₁, hadj₂, hadj⟩)

/-- The cycle extension is partially positive definite: on a clique of `G` it is Hermitian and
strictly diagonally dominant. -/
private theorem isPartiallyPosDef_cycleExtension (hn : 4 ≤ n) :
    G.IsPartiallyPosDef (cycleExtension (𝕜 := 𝕜) f) := by
  classical
  refine isPartiallyPosDef_iff.2 fun t ht ↦ ?_
  refine IsHermitian.posDef_of_sum_row_lt_diag ?_ fun k ↦ ?_
  · ext i j
    exact star_cycleExtension f i j
  simp only [submatrix_apply, cycleExtension_self, RCLike.one_re]
  have hne {x y : t} (hxy : x ≠ y) : (x : V) ≠ y := fun h ↦ hxy (Subtype.ext h)
  by_cases hex : ∃ j ∈ Finset.univ.erase k, cycleExtension (𝕜 := 𝕜) f k j ≠ 0
  · obtain ⟨j₀, hj₀, hA₀⟩ := hex
    rw [Finset.sum_eq_single_of_mem j₀ hj₀ fun j hj hjne ↦ norm_eq_zero.2 <| by_contra fun h ↦
      hjne <| Subtype.ext <| eq_of_cycleExtension_ne_zero f hn ht j.property j₀.property
        (hne (Finset.ne_of_mem_erase hj)) (hne (Finset.ne_of_mem_erase hj₀)) h hA₀]
    exact (norm_cycleExtension_le f (by omega) (hne (Finset.ne_of_mem_erase hj₀)).symm).trans_lt
      (cycleWeight_lt_one (by omega))
  · simp only [not_exists, not_and, not_not] at hex
    rw [Finset.sum_eq_zero fun j hj ↦ by simp [hex j hj]]
    exact one_pos

end CycleExtension

/-- **Non-chordal patterns are not completable.** If `G` is not chordal, then some partially
positive definite matrix with pattern `G` has no positive semidefinite completion, and so no
positive definite one. -/
theorem exists_isPartiallyPosDef_not_exists_posSemidef_completion_of_not_isChordal
    {G : SimpleGraph V} (hG : ¬G.IsChordal) :
    ∃ A : Matrix V V 𝕜, G.IsPartiallyPosDef A ∧
      ¬∃ B : Matrix V V 𝕜, B.PosSemidef ∧ G.IsPatternCompletion A B := by
  classical
  obtain ⟨n, hn, ⟨f⟩⟩ : ∃ n, 4 ≤ n ∧ cycleGraph n ⊴ G := by
    simpa [isChordal_def] using hG
  refine ⟨cycleExtension f, isPartiallyPosDef_cycleExtension f hn, ?_⟩
  rintro ⟨B, hB, hBA⟩
  refine not_posSemidef_of_cycleData hn (B := B.submatrix f f) (fun a b hab ↦ ?_)
    (hB.submatrix f)
  rw [submatrix_apply, hBA.apply_eq (hab.imp (congrArg f) f.map_adj_iff.2),
    cycleExtension_apply_apply]

/-- **Grone–Johnson–Sá–Wolkowicz.** On a finite index type, every partially positive definite
matrix with pattern `G` has a positive definite completion exactly when `G` is chordal. -/
theorem isChordal_iff_forall_exists_posDef_completion [Finite V]
    (G : SimpleGraph V) :
    G.IsChordal ↔ ∀ A : Matrix V V 𝕜, G.IsPartiallyPosDef A →
      ∃ B, B.PosDef ∧ G.IsPatternCompletion A B := by
  refine ⟨fun hG A hA ↦ hG.exists_posDef_completion hA, fun h ↦ by_contra fun hG ↦ ?_⟩
  obtain ⟨A, hA, hno⟩ := exists_isPartiallyPosDef_not_exists_posSemidef_completion_of_not_isChordal
    (𝕜 := 𝕜) hG
  obtain ⟨B, hB, hBA⟩ := h A hA
  exact hno ⟨B, hB.posSemidef, hBA⟩

end RCLike

end SimpleGraph
