/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The distance matrix of a tree

The distance matrix `Δ = G.distMatrix` of a finite graph is the real matrix of the graph
distances. For a finite tree on `n` vertices with Laplacian `L` and `τ = (2 - d(x))_x`, it
satisfies `L Δ = τ 𝟙ᵀ - 2 I` and `Δ τ = (n - 1) 𝟙`. Consequently, for `n ≥ 2`, `Δ` is
invertible with the Graham–Lovász inverse `Δ⁻¹ = -½ L + τ τᵀ / (2 (n - 1))`, it has exactly one
positive and `n - 1` negative eigenvalues, and its determinant is the Graham–Pollak value
`(-1)^(n-1) (n - 1) 2^(n-2)`, which depends only on `n`.

## Main definitions

* `SimpleGraph.distMatrix`: the distance matrix `Δ`.
* `SimpleGraph.treeDegreeVec`: the vector `τ = (2 - d(x))_x`.

## Main results

* `SimpleGraph.isHermitian_distMatrix`: `Δ` is symmetric; `SimpleGraph.distMatrix_apply_self`,
  `SimpleGraph.trace_distMatrix`: its diagonal and trace vanish.
* `SimpleGraph.IsTree.sum_treeDegreeVec`: `𝟙ᵀ τ = 2` for a tree.
* `SimpleGraph.IsTree.lapMatrix_mul_distMatrix`: `L Δ = τ 𝟙ᵀ - 2 I`.
* `SimpleGraph.IsTree.distMatrix_mulVec_treeDegreeVec`: `Δ τ = (n - 1) 𝟙`.
* `SimpleGraph.IsTree.inv_distMatrix`: the Graham–Lovász inverse.
* `SimpleGraph.IsTree.det_distMatrix`: the Graham–Pollak determinant.
* `SimpleGraph.IsTree.inertia_distMatrix`: one positive and `n - 1` negative eigenvalues, for
  `n ≥ 2`.

The definitions and proofs are adapted from the file
`ASGT/SpanningTreesAndResistance/TreeDistance.lean` of the project lean-ASGT
(https://github.com/bjbraams/lean-ASGT).

## References

* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Universitext, Springer, 2014, Lemmas 9.6–9.8,
  Theorems 9.2 and 9.9 and Lemma 9.15, pp. 116–125.
* R. L. Graham and L. Lovász, *Distance matrix polynomials of trees*, Adv. Math. 29 (1978),
  60–88.
* R. L. Graham and H. O. Pollak, *On the addressing problem for loop switching*, Bell System
  Tech. J. 50 (1971), 2495–2519.
-/

public section

open Finset Matrix

namespace SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The distance matrix of a graph: the real matrix of the graph distances `dist x y`, with the
junk value `0` between vertices in different components. -/
noncomputable def distMatrix : Matrix V V ℝ := of fun x y ↦ (G.dist x y : ℝ)

omit [DecidableEq V] in
/-- The vector `τ = (2 - d(x))_x` of a finite graph, `d(x)` the degree of `x`. -/
def treeDegreeVec : V → ℝ := fun x ↦ 2 - G.degree x

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp]
theorem distMatrix_apply (x y : V) : G.distMatrix x y = (G.dist x y : ℝ) := (rfl)

omit [DecidableEq V] in
@[simp]
theorem treeDegreeVec_apply (x : V) : G.treeDegreeVec x = 2 - G.degree x := (rfl)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The distance matrix is symmetric, so it is Hermitian and has real eigenvalues
`G.isHermitian_distMatrix.eigenvalues`. -/
theorem isHermitian_distMatrix : G.distMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (Matrix.IsSymm.ext fun _ _ ↦ congrArg Nat.cast G.dist_comm)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The diagonal of the distance matrix vanishes. -/
theorem distMatrix_apply_self (x : V) : G.distMatrix x x = 0 := by
  simp

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The distance matrix has trace `0`. -/
theorem trace_distMatrix : G.distMatrix.trace = 0 := by
  simp [Matrix.trace]

omit [DecidableEq V] in
/-- For a finite tree, `𝟙ᵀ τ = 2`: the entries of `τ = (2 - d(x))_x` sum to `2`. -/
theorem IsTree.sum_treeDegreeVec (hG : G.IsTree) : ∑ x, G.treeDegreeVec x = 2 := by
  have : Nonempty V := hG.connected.nonempty
  have h := congrArg (Nat.cast : ℕ → ℝ) hG.sum_degrees_eq
  push_cast [Nat.cast_sub Fintype.card_pos] at h
  simp only [treeDegreeVec_apply, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h]
  ring

/-- **`L Δ = τ 𝟙ᵀ - 2 I`** for a finite tree: the Laplacian times the distance matrix is
`τ 𝟙ᵀ - 2 I`, with `τ = (2 - d(x))_x`. -/
theorem IsTree.lapMatrix_mul_distMatrix (hG : G.IsTree) :
    G.lapMatrix ℝ * G.distMatrix =
      vecMulVec G.treeDegreeVec 1 - (2 : ℝ) • (1 : Matrix V V ℝ) := by
  ext x r
  -- The entry `(x, r)` of `L Δ` is the entry `x` of `L` applied to column `r` of `Δ`.
  change (G.lapMatrix ℝ *ᵥ fun y ↦ (G.dist y r : ℝ)) x = _
  rw [G.lapMatrix_mulVec_apply']
  have hswap (y : V) : G.dist y r = G.dist r y := dist_comm
  simp_rw [hswap]
  have hterm (y : V) (hy : y ∈ G.neighborFinset x) :
      ((G.dist r x : ℕ) : ℝ) - G.dist r y =
        (if G.dist r y < G.dist r x then (2 : ℝ) else 0) - 1 := by
    rcases hG.dist_eq_dist_add_one_of_adj r ((mem_neighborFinset G x y).mp hy) with hh | hh
    · rw [ite_eq_left (by omega), hh, Nat.cast_add, Nat.cast_one]
      ring
    · rw [ite_eq_right (by omega), hh, Nat.cast_add, Nat.cast_one]
      ring
  rw [sum_congr rfl hterm, sum_sub_distrib, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul, hG.card_filter_neighborFinset_dist_lt,
    card_neighborFinset_eq_degree, mul_one, Matrix.sub_apply, vecMulVec_apply,
    treeDegreeVec, Pi.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hxr : x = r <;> simp [hxr]

omit [DecidableEq V] in
/-- Counting each edge of a finite tree at its end farther from a root `r`: the sum over `x` of
`dist r x + 1` times the number of neighbours of `x` farther from `r` is `∑ y, dist r y`. -/
private theorem sum_dist_add_one_mul_card_farther (hG : G.IsTree) (r : V) :
    ∑ x, ((G.dist r x : ℝ) + 1) * #{y ∈ G.neighborFinset x | G.dist r x < G.dist r y} =
      ∑ y, (G.dist r y : ℝ) := by
  classical
  let M (x y : V) : ℝ := if G.Adj x y ∧ G.dist r x < G.dist r y then (G.dist r y : ℝ) else 0
  have hrow (x : V) : ∑ y, M x y =
      ((G.dist r x : ℝ) + 1) * #{y ∈ G.neighborFinset x | G.dist r x < G.dist r y} := by
    have hs : ({y | G.Adj x y ∧ G.dist r x < G.dist r y} : Finset V) =
        {y ∈ G.neighborFinset x | G.dist r x < G.dist r y} := by
      ext y
      simp
    rw [← sum_filter, hs, sum_congr rfl (g := fun _ ↦ (G.dist r x : ℝ) + 1) fun y hy ↦ ?_,
      sum_const, nsmul_eq_mul, mul_comm]
    obtain ⟨hadj, hlt⟩ := mem_filter.1 hy
    have h := hG.dist_eq_dist_add_one_of_adj r ((mem_neighborFinset G x y).1 hadj)
    have h' : G.dist r y = G.dist r x + 1 := by omega
    exact_mod_cast h'
  have hcol (y : V) : ∑ x, M x y = G.dist r y := by
    have hs : ({x | G.Adj x y ∧ G.dist r x < G.dist r y} : Finset V) =
        {x ∈ G.neighborFinset y | G.dist r x < G.dist r y} := by
      ext x
      simp [adj_comm]
    rw [← sum_filter, hs, sum_const, nsmul_eq_mul, hG.card_filter_neighborFinset_dist_lt]
    by_cases hy : y = r <;> simp [hy]
  rw [← sum_congr rfl fun x _ ↦ hrow x, sum_comm]
  exact sum_congr rfl fun y _ ↦ hcol y

omit [DecidableEq V] in
/-- **`Δ τ = (n - 1) 𝟙`** for a finite tree on `n` vertices. -/
theorem IsTree.distMatrix_mulVec_treeDegreeVec (hG : G.IsTree) :
    G.distMatrix *ᵥ G.treeDegreeVec = fun _ ↦ (Fintype.card V : ℝ) - 1 := by
  classical
  funext r
  have hfar (x : V) : (#{y ∈ G.neighborFinset x | G.dist r x < G.dist r y} : ℝ) =
      G.degree x - if x = r then 0 else 1 := by
    have h := hG.card_filter_dist_lt_add_card_filter_dist_gt r x
    rw [hG.card_filter_neighborFinset_dist_lt] at h
    split_ifs at h ⊢ <;> rw [← h] <;> push_cast <;> ring
  have key := sum_dist_add_one_mul_card_farther G hG r
  simp only [hfar, mul_sub, add_mul, one_mul, sum_add_distrib, sum_sub_distrib] at key
  have hdc : ∑ x, (G.dist r x : ℝ) * (if x = r then 0 else 1) = ∑ x, (G.dist r x : ℝ) :=
    sum_congr rfl fun x _ ↦ by split_ifs with h <;> simp [h]
  have hc : ∑ x : V, (if x = r then (0 : ℝ) else 1) = Fintype.card V - 1 := by
    simp [sum_ite, filter_ne', Nat.cast_sub (Fintype.card_pos_iff.2 ⟨r⟩)]
  have hdeg : ∑ x, (G.degree x : ℝ) = 2 * ((Fintype.card V : ℝ) - 1) := by
    have := hG.sum_treeDegreeVec
    simp only [treeDegreeVec_apply, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at this
    linarith
  simp only [mulVec, dotProduct, distMatrix_apply, treeDegreeVec_apply, mul_sub,
    sum_sub_distrib, ← sum_mul]
  linarith

private theorem distMatrix_mul_inverseFormula (hG : G.IsTree) (h : 2 ≤ Fintype.card V) :
    G.distMatrix * (-(1 / 2 : ℝ) • G.lapMatrix ℝ +
      (1 / (2 * ((Fintype.card V : ℝ) - 1))) • vecMulVec G.treeDegreeVec G.treeDegreeVec) = 1 := by
  have hm : (0 : ℝ) < Fintype.card V - 1 := sub_pos.2 (by exact_mod_cast h)
  have hDL : G.distMatrix * G.lapMatrix ℝ =
      vecMulVec 1 G.treeDegreeVec - (2 : ℝ) • (1 : Matrix V V ℝ) := by
    simpa only [transpose_mul, transpose_sub, transpose_vecMulVec, transpose_smul, transpose_one,
      (isHermitian_iff_isSymm.1 G.isHermitian_distMatrix).eq, (G.isSymm_lapMatrix ℝ).eq] using
      congrArg transpose hG.lapMatrix_mul_distMatrix
  rw [mul_add, Matrix.mul_smul, hDL, Matrix.mul_smul, mul_vecMulVec,
    hG.distMatrix_mulVec_treeDegreeVec]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    vecMulVec_apply, Pi.one_apply, one_mul]
  field_simp [hm.ne']
  ring

/-- **The Graham–Lovász inverse.** For a finite tree on `n` vertices,
`Δ⁻¹ = -½ L + τ τᵀ / (2 (n - 1))`. For `n ≥ 2` this is a genuine inverse; on one vertex both
sides are `0` (with `1 / 0 = 0`). -/
theorem IsTree.inv_distMatrix (hG : G.IsTree) :
    G.distMatrix⁻¹ = -(1 / 2 : ℝ) • G.lapMatrix ℝ +
      (1 / (2 * ((Fintype.card V : ℝ) - 1))) • vecMulVec G.treeDegreeVec G.treeDegreeVec := by
  obtain h | h := Nat.lt_or_ge (Fintype.card V) 2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have hn : Fintype.card V = 1 := by have := Fintype.card_pos_iff.2 hG.connected.nonempty; omega
    have hD : G.distMatrix = 0 := by
      ext i j
      simp [Subsingleton.elim i j]
    have hL : G.lapMatrix ℝ = 0 := by
      ext i j
      simp [lapMatrix, degMatrix, Subsingleton.elim i j, degree]
    simp [hD, hL, hn]
  exact Matrix.inv_eq_right_inv (distMatrix_mul_inverseFormula G hG h)

/-- If the inverse `A` of a real symmetric matrix `D` satisfies `uᵀ A u ≤ 0` for every `u`
orthogonal to a vector `τ`, then `D` has at most one positive eigenvalue, counted with
multiplicity: any two indices of positive eigenvalues coincide. -/
theorem _root_.Matrix.IsHermitian.eq_of_eigenvalues_pos {n : Type*} [Fintype n] [DecidableEq n]
    {D A : Matrix n n ℝ} (hD : D.IsHermitian) (hAD : A * D = 1) {τ : n → ℝ}
    (hA : ∀ u, τ ⬝ᵥ u = 0 → u ⬝ᵥ (A *ᵥ u) ≤ 0) {i j : n} (hi : 0 < hD.eigenvalues i)
    (hj : 0 < hD.eigenvalues j) : i = j := by
  let v (k : n) : n → ℝ := hD.eigenvectorBasis k
  have hv (k : n) (hk : 0 < hD.eigenvalues k) : A *ᵥ v k = (hD.eigenvalues k)⁻¹ • v k := by
    rw [eq_inv_smul_iff₀ hk.ne', ← mulVec_smul, ← hD.mulVec_eigenvectorBasis k, mulVec_mulVec, hAD,
      one_mulVec]
  have hord (k l : n) : v k ⬝ᵥ v l = if k = l then 1 else 0 := by
    rw [dotProduct_comm]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, v] using
      (orthonormal_iff_ite.mp hD.eigenvectorBasis.orthonormal k l)
  have hτv (k : n) (hk : 0 < hD.eigenvalues k) : τ ⬝ᵥ v k ≠ 0 := fun hzero ↦ by
    have hnonpos := hA (v k) hzero
    rw [hv k hk, dotProduct_smul, smul_eq_mul, hord k k] at hnonpos
    simp only [↓reduceIte, mul_one] at hnonpos
    exact (inv_pos.2 hk).not_ge hnonpos
  by_contra hij
  set a := τ ⬝ᵥ v j
  set b := -(τ ⬝ᵥ v i)
  have ho : τ ⬝ᵥ (a • v i + b • v j) = 0 := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, a, b]
    ring
  have henergy : (a • v i + b • v j) ⬝ᵥ (A *ᵥ (a • v i + b • v j)) =
      (hD.eigenvalues i)⁻¹ * a ^ 2 + (hD.eigenvalues j)⁻¹ * b ^ 2 := by
    simp only [mulVec_add, mulVec_smul, hv i hi, hv j hj, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hord, hij, Ne.symm hij, ↓reduceIte]
    ring
  have hp := mul_pos (inv_pos.2 hi) (sq_pos_of_ne_zero (hτv j hj))
  have hq := mul_nonneg (inv_nonneg.2 hj.le) (sq_nonneg b)
  exact (add_pos_of_pos_of_nonneg hp hq).not_ge (henergy ▸ hA _ ho)

omit [DecidableRel G.Adj] in
/-- **The inertia of the distance matrix.** For a finite tree on `n ≥ 2` vertices, `Δ` has one
positive and `n - 1` negative eigenvalues. -/
theorem IsTree.inertia_distMatrix (hG : G.IsTree) (h : 2 ≤ Fintype.card V) :
    #{i | 0 < (G.isHermitian_distMatrix).eigenvalues i} = 1 ∧
      #{i | (G.isHermitian_distMatrix).eigenvalues i < 0} = Fintype.card V - 1 := by
  classical
  set hD := G.isHermitian_distMatrix
  have hDA := distMatrix_mul_inverseFormula G hG h
  have hμ (i : V) : hD.eigenvalues i ≠ 0 := fun hi ↦ by
    have hd := hD.det_eq_prod_eigenvalues
    rw [prod_eq_zero (mem_univ i) (by simp [hi])] at hd
    exact det_ne_zero_of_right_inverse hDA hd
  have hQ (u : V → ℝ) (hu : G.treeDegreeVec ⬝ᵥ u = 0) :
      u ⬝ᵥ ((-(1 / 2 : ℝ) • G.lapMatrix ℝ + (1 / (2 * ((Fintype.card V : ℝ) - 1))) •
        vecMulVec G.treeDegreeVec G.treeDegreeVec) *ᵥ u) ≤ 0 := by
    have hP : 0 ≤ u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
      simpa only [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg u
    rw [add_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec, hu, MulOpposite.op_zero,
      zero_smul, smul_zero, add_zero, dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hP
  have huniq {i j : V} (hi : 0 < hD.eigenvalues i) (hj : 0 < hD.eigenvalues j) : i = j :=
    hD.eq_of_eigenvalues_pos (mul_eq_one_comm.1 hDA) hQ hi hj
  have htr : ∑ i, hD.eigenvalues i = 0 := by
    have h := hD.trace_eq_sum_eigenvalues
    rw [trace_distMatrix] at h
    exact_mod_cast h.symm
  obtain ⟨i, hi⟩ : ∃ i : V, 0 < hD.eigenvalues i := by
    by_contra! hnone
    have : Nonempty V := hG.connected.nonempty
    exact (sum_neg (fun i _ ↦ lt_of_le_of_ne (hnone i) (hμ i)) univ_nonempty).ne htr
  have hpos : ({j | 0 < hD.eigenvalues j} : Finset V) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hj ↦ huniq hj hi, fun he ↦ he ▸ hi⟩
  refine ⟨by rw [hpos, card_singleton], ?_⟩
  have hneg : filter (fun j ↦ ¬ 0 < hD.eigenvalues j) univ =
      filter (fun j ↦ hD.eigenvalues j < 0) univ :=
    filter_congr fun j _ ↦ ⟨fun hle ↦ lt_of_le_of_ne (not_lt.1 hle) (hμ j), fun h ↦ not_lt.2 h.le⟩
  have hc := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun j ↦ 0 < hD.eigenvalues j)
  rw [hpos, hneg, card_singleton, card_univ] at hc
  omega

private theorem det_distMatrix_eq_det_border (hG : G.Preconnected) {x y : V} (hxy : G.Adj x y)
    (hx : G.degree x = 1) :
    G.distMatrix.det =
      (fromBlocks (Matrix.of fun _ _ : {z : V // z = x} ↦ (-2 : ℝ))
        (replicateRow {z : V // z = x} 1) (replicateCol {z : V // z = x} 1)
        (distMatrix (G.induce ({x}ᶜ : Set V)))).det := by
  let U := ({x}ᶜ : Set V)
  let H := G.induce U
  let D := G.distMatrix
  have hx' : ∀ z, G.Adj x z → z = y := by
    obtain ⟨y', -, hy'⟩ := degree_eq_one_iff_existsUnique_adj.1 hx
    exact fun z hz ↦ (hy' z hz).trans (hy' y hxy).symm
  -- a shortest path avoids the leaf `x`, so removing it keeps the distances
  have hval (a b : U) : G.dist a.val b.val = H.dist a b := by
    obtain ⟨p, hp, hlen⟩ := (hG a.val b.val).exists_path_of_dist
    have hsub : ∀ w ∈ p.support, w ∈ U := fun w hw hwx ↦
      hp.isTrail.notMem_support_of_subsingleton_neighborSet (fun h ↦ a.property h.symm)
        (fun h ↦ b.property h.symm) (fun z hz w hw ↦ (hx' z hz).trans (hx' w hw).symm)
        (Set.mem_singleton_iff.1 hwx ▸ hw)
    obtain ⟨r, hr⟩ := (p.induce U hsub).reachable.exists_walk_length_eq_dist
    refine le_antisymm ?_ ?_
    · exact (G.dist_le (r.map (Embedding.induce U).toHom)).trans_eq ((r.length_map _).trans hr)
    · exact (H.dist_le (p.induce U hsub)).trans_eq ((Walk.length_induce hsub).trans hlen)
  have hleaf (b : U) : G.dist x b.val = G.dist y b.val + 1 :=
    (hG x b.val).dist_eq_dist_add_one_of_forall_adj_eq hx' b.property
  let D₁ := D.updateRow x (D x + (-1 : ℝ) • D y)
  let D₂ := D₁.updateCol x fun i ↦ D₁ i x + (-1 : ℝ) • D₁ i y
  have h₁ : D₁.det = D.det := det_updateRow_add_smul_self D hxy.ne (-1)
  have h₂ : D₂.det = D₁.det := det_updateCol_add_smul_self D₁ hxy.ne (-1)
  let e : {z : V // z = x} ⊕ U ≃ V := Equiv.sumCompl (fun z : V ↦ z = x)
  have hblock : D₂.submatrix e e =
      fromBlocks (Matrix.of fun _ _ : {z : V // z = x} ↦ (-2 : ℝ))
        (replicateRow {z : V // z = x} 1) (replicateCol {z : V // z = x} 1) (distMatrix H) := by
    have hinl (i : {z : V // z = x}) : e (.inl i) = i.val := rfl
    have hinr (i : U) : e (.inr i) = i.val := rfl
    ext (a | a) (b | b)
    · have hxy₁ := dist_eq_one_iff_adj.mpr hxy
      have hyx₁ := dist_eq_one_iff_adj.mpr hxy.symm
      norm_num [D₂, D₁, D, hinl, updateRow_apply, distMatrix_apply, hxy₁, hyx₁,
        a.property, b.property]
    · have hb : b.val ≠ x := b.property
      simp [D₂, D₁, D, hinl, hinr, updateRow_apply, distMatrix_apply, a.property, hb, hleaf b]
    · have ha : a.val ≠ x := a.property
      have hleaf' : G.dist a.val x = G.dist y a.val + 1 :=
        (SimpleGraph.dist_comm (u := a.val) (v := x)).trans (hleaf a)
      simp [D₂, D₁, D, hinl, hinr, updateRow_apply, distMatrix_apply, ha, b.property, hleaf',
        SimpleGraph.dist_comm (u := a.val) (v := y)]
    · have ha : a.val ≠ x := a.property
      have hb : b.val ≠ x := b.property
      simp [D₂, D₁, D, hinr, updateRow_apply, distMatrix_apply, ha, hb, hval a b]
  calc
    D.det = D₂.det := (h₂.trans h₁).symm
    _ = (D₂.submatrix e e).det := (det_submatrix_equiv_self e D₂).symm
    _ = _ := congrArg Matrix.det hblock

omit [DecidableRel G.Adj] in
private theorem det_border_distMatrix_of_card_eq_one {S : Type u} [Fintype S] [DecidableEq S]
    [Unique S] (hV : Fintype.card V = 1) :
    (fromBlocks (Matrix.of fun _ _ : S ↦ (-2 : ℝ))
      (replicateRow S 1) (replicateCol S 1) G.distMatrix).det = -1 := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV.le
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let : Unique V := ⟨⟨Classical.choice hne⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let P : Matrix S S ℝ := Matrix.of fun _ _ ↦ -2
  have hP : P.det = -2 := by rw [det_unique]; rfl
  let : Invertible P := invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr (by rw [hP]; norm_num))
  have hd : G.distMatrix = 0 := by
    ext i j
    rw [Subsingleton.elim j i]
    simp [distMatrix_apply]
  have hQ : (replicateCol S (1 : V → ℝ)) * P⁻¹ * replicateRow S (1 : V → ℝ) =
      Matrix.of fun _ _ : V ↦ -(1 / 2 : ℝ) := by
    ext i j
    simp [Matrix.mul_apply, P, inv_subsingleton, Ring.inverse_eq_inv', diagonal_unique]
  -- Name the corner block `P` to use its inverse.
  change (fromBlocks P _ _ _).det = -1
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, hP, hQ, hd, det_unique]
  norm_num

omit [DecidableRel G.Adj] in
private theorem det_border_distMatrix_of_two_le_card {S : Type u} [Fintype S] [DecidableEq S]
    [Unique S] (hG : G.IsTree) (hV : 2 ≤ Fintype.card V) :
    (fromBlocks (Matrix.of fun _ _ : S ↦ (-2 : ℝ))
      (replicateRow S 1) (replicateCol S 1) G.distMatrix).det =
        G.distMatrix.det * (-2 - 2 / ((Fintype.card V : ℝ) - 1)) := by
  classical
  let D := G.distMatrix
  let m : ℝ := Fintype.card V - 1
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card V from hV))
  have hu := isUnit_det_of_right_inverse (distMatrix_mul_inverseFormula G hG hV)
  let : Invertible D := invertibleOfIsUnitDet D hu
  have hsum : ∑ i, G.treeDegreeVec i = 2 := hG.sum_treeDegreeVec
  have hDτ : D *ᵥ G.treeDegreeVec = m • (1 : V → ℝ) := by
    funext i
    have hval : (D *ᵥ G.treeDegreeVec) i = m :=
      congrFun hG.distMatrix_mulVec_treeDegreeVec i
    simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using hval
  have hvol := congrArg (D⁻¹ *ᵥ ·) hDτ
  rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, mulVec_smul] at hvol
  have hQ : (1 : V → ℝ) ⬝ᵥ (D⁻¹ *ᵥ (1 : V → ℝ)) = 2 / m := by
    rw [eq_div_iff hm.ne', mul_comm, ← smul_eq_mul, ← dotProduct_smul, ← hvol, one_dotProduct, hsum]
  -- Fold the abbreviations `D` and `m` to apply the Schur complement in the lower block.
  change (fromBlocks _ _ _ D).det = D.det * (-2 - 2 / m)
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, Matrix.mul_assoc, ← replicateCol_mulVec,
    replicateRow_mul_replicateCol]
  congr 1
  rw [det_unique]
  simp [hQ]

/-- The step of the Graham–Pollak recursion:
`(-1)^(m-1) (m - 1) 2^(m-2) (-2 - 2 / (m - 1)) = (-1)^m m 2^(m-1)` for `m ≥ 2`. -/
private theorem graham_pollak_step {m : ℕ} (hm : 2 ≤ m) :
    (-1 : ℝ) ^ (m - 1) * ((m : ℝ) - 1) * 2 ^ (m - 2) * (-2 - 2 / ((m : ℝ) - 1)) =
      (-1) ^ m * (m : ℝ) * 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, (by omega : k + 2 - 1 = k + 1)]
  push_cast
  rw [(by ring : (k : ℝ) + 2 - 1 = k + 1)]
  field_simp
  ring

omit [DecidableRel G.Adj] in
/-- **The Graham–Pollak determinant.** For a finite tree on `n` vertices,
`det Δ = (-1)^(n-1) (n - 1) 2^(n-2)`; on one vertex both sides are `0`. -/
theorem IsTree.det_distMatrix (hG : G.IsTree) :
    G.distMatrix.det =
      (-1) ^ (Fintype.card V - 1) * ((Fintype.card V : ℝ) - 1) * 2 ^ (Fintype.card V - 2) := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], H.IsTree → Fintype.card W = n →
      H.distMatrix.det = (-1 : ℝ) ^ (n - 1) * ((n : ℝ) - 1) * 2 ^ (n - 2) from
    hmain _ V G hG rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ ht hcard
    classical
    have : Nonempty W := ht.connected.nonempty
    have hpos : 0 < n := hcard ▸ Fintype.card_pos
    by_cases hn : n = 1
    · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hD : H.distMatrix = 0 := by
        ext i j
        rw [Subsingleton.elim j i]
        simp [distMatrix_apply]
      simp [hD, hn]
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, hx⟩ := ht.exists_vert_degree_one_of_nontrivial
    obtain ⟨y, hxy, -⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
    let U := ({x}ᶜ : Set W)
    let S := {z : W // z = x}
    let H' := H.induce U
    let m := Fintype.card U
    have ht' : H'.IsTree := ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hx,
      ht.isAcyclic.induce U⟩
    have : Nonempty U := ht'.connected.nonempty
    have hmpos : 0 < m := Fintype.card_pos
    have hcardU : m + 1 = n := by
      let e : S ⊕ U ≃ W := Equiv.sumCompl (fun z : W ↦ z = x)
      have he := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_unique] at he
      omega
    have hborder : H.distMatrix.det =
        (fromBlocks (Matrix.of fun _ _ : S ↦ (-2 : ℝ))
          (replicateRow S 1) (replicateCol S 1) H'.distMatrix).det :=
      det_distMatrix_eq_det_border H ht.connected.preconnected hxy hx
    rw [hborder]
    by_cases hm : m = 1
    · rw [det_border_distMatrix_of_card_eq_one H' hm, show n = 2 by omega]
      norm_num
    have hm₂ : 2 ≤ m := by omega
    rw [det_border_distMatrix_of_two_le_card H' ht' hm₂, ih m (by omega) U H' ht' rfl,
      graham_pollak_step hm₂, (by omega : n - 1 = m), (by omega : n - 2 = m - 1), ← hcardU]
    push_cast
    ring

end SimpleGraph
