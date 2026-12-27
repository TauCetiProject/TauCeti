/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Semiregular
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Complement
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm

/-!
# Degree bounds on the largest Laplacian eigenvalue

For a finite simple graph `G` with at least one edge, the largest Laplacian eigenvalue
`ν₁ = SimpleGraph.largestLapEigenvalue G` is controlled by the degrees on both sides.

* **Anderson–Morley.** Every Laplacian eigenvalue `μ` satisfies `μ ≤ d(x) + d(y)` for some edge
  `xy` (`SimpleGraph.exists_adj_le_degree_add_degree_of_lapMatrix_mulVec_eq_smul`); in
  particular `ν₁ ≤ d(x) + d(y)` for some edge `xy`
  (`SimpleGraph.exists_adj_largestLapEigenvalue_le`).
* **Grone–Merris.** Every vertex `v` that is not isolated has `d(v) + 1 ≤ ν₁`
  (`SimpleGraph.degree_add_one_le_largestLapEigenvalue`), so `Δ + 1 ≤ ν₁` for the maximum
  degree `Δ` (`SimpleGraph.maxDegree_add_one_le`). The inequality is strict when a neighbour of
  `v` has a neighbour outside the closed neighbourhood of `v`
  (`SimpleGraph.degree_add_one_lt_largestLapEigenvalue`).

Together with `ν₁ ≤ n` and `max_{xy ∈ E} (d(x) + d(y)) ≤ 2Δ` this gives the chain
`Δ + 1 ≤ ν₁ ≤ max_{xy ∈ E} (d(x) + d(y)) ≤ 2Δ`, with `ν₁ ≤ maxEdgeDegreeSum`
(`SimpleGraph.largestLapEigenvalue_le_maxEdgeDegreeSum`) for every graph. Its equality cases, for
a connected graph on at least two vertices, are collected in
`SimpleGraph.largestLapEigenvalue_eq_iff`:

* `ν₁ = Δ + 1` exactly when `Δ = n - 1`, that is when some vertex is adjacent to all others
  (`SimpleGraph.Connected.largestLapEigenvalue_eq_maxDegree_add_one_iff`);
* `ν₁ = max_{xy ∈ E} (d(x) + d(y))` exactly when the graph is bipartite semiregular
  (`SimpleGraph.Connected.largestLapEigenvalue_eq_maxEdgeDegreeSum_iff`); the reverse implication
  needs no connectivity (`SimpleGraph.IsBipartiteSemiregular.largestLapEigenvalue_eq`);
* `ν₁ = 2Δ` exactly when the graph is bipartite and regular
  (`SimpleGraph.Connected.largestLapEigenvalue_eq_two_mul_maxDegree_iff`); the reverse
  implication needs no connectivity
  (`SimpleGraph.IsRegularOfDegree.largestLapEigenvalue_eq_two_mul`).

Connectivity is needed in all three: the disjoint union of the star `K_{1,3}` and an edge has
`ν₁ = 4 = Δ + 1` with `Δ = 3 < n - 1`, the disjoint union of the path on three vertices and an
edge has `ν₁ = 3 = max_{xy ∈ E} (d(x) + d(y))` and is not bipartite semiregular, and the disjoint
union of the `4`-cycle and the triangle has `ν₁ = 4 = 2Δ` and is not bipartite.

## Proof outline

For the upper bound, let `Lψ = μψ` with `ψ ≠ 0`, and let the edge `xy` maximize
`M = |ψ(x) - ψ(y)|` among the edges. The rows of `Lψ = μψ` at `x` and `y` give
`μ (ψ(x) - ψ(y)) = ∑_{w ~ x} (ψ(x) - ψ(w)) - ∑_{w ~ y} (ψ(y) - ψ(w))`, a sum of `d(x) + d(y)`
terms of absolute value at most `M`, so `μ M ≤ (d(x) + d(y)) M`. If `M = 0`, then `ψ` is
constant along the edges, `Lψ = 0` and `μ = 0`. This replaces the passage of Brouwer and
Haemers through the line graph and the signless Laplacian by the same row estimate applied
directly to the edge differences of `ψ`.

For the lower bound, the vector `x` equal to `d(v)` at `v`, to `-1` at the neighbours of `v` and to
`0` elsewhere has `xᵀx = d(v) (d(v) + 1)` and, from the `d(v)` edges at `v` alone,
`xᵀLx ≥ d(v) (d(v) + 1)²`; the Rayleigh bound `xᵀLx ≤ ν₁ xᵀx` concludes.

Both bounds need an edge: the graph without edges has `ν₁ = 0` and no edge to choose, and on a
single vertex `ν₁ = 0 < 1 = Δ + 1`. The star `K_{1,Δ}` attains both, with `ν₁ = Δ + 1`.

For the equality cases, an edge `wz` from a neighbour `w` of `v` to a vertex `z` outside the
closed neighbourhood of `v` adds `1` to `xᵀLx`, which makes the Grone–Merris bound strict. If
`Δ < n - 1`, connectivity provides such an edge at a vertex of maximum degree; if `Δ = n - 1`,
then `Δ + 1 ≤ ν₁ ≤ n` (`SimpleGraph.largestLapEigenvalue_le_card`).

If `ν₁ = max_{xy ∈ E} (d(x) + d(y))`, all the inequalities in the Anderson–Morley estimate at
an edge `xy` attaining `M = ψ(x) - ψ(y)` are equalities: every edge at `x` and every edge at `y`
attains `M`, in the direction away from `x` and towards `y`, and `d(x) + d(y)` is the maximum. On a
connected graph this spreads to every edge, so that the tails of the edges attaining `M` form one
side of a bipartition and every edge has the maximal degree sum; such a graph is bipartite
semiregular (`SimpleGraph.Preconnected.isBipartiteSemiregular_iff`). Conversely, for a bipartite
semiregular graph with degree sum `s` on its edges, the vector equal to `d(x)` on one colour class
and to `-d(x)` on the other is an eigenvector of the Laplacian for `s`. The case `2Δ` follows,
since if `max_{xy ∈ E} (d(x) + d(y)) = 2Δ` is attained on every edge, every vertex that is not
isolated has degree `Δ`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Corollary 3.9.2 (Anderson and Morley) and Proposition 3.9.3 (Grone and Merris), p. 58.
* W. N. Anderson and T. D. Morley, *Eigenvalues of the Laplacian of a graph*, Linear and
  Multilinear Algebra 18 (1985), 141–145.
* R. Grone and R. Merris, *The Laplacian spectrum of a graph II*, SIAM J. Discrete Math. 7
  (1994), 221–229.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The Anderson–Morley bound -/

/-- If every edge difference of `ψ` at `u` is at most `M` in absolute value, then
`|(Lψ)(u)| ≤ d(u) M`. -/
private theorem abs_lapMatrix_mulVec_apply_le {ψ : V → ℝ} {M : ℝ} {u : V}
    (hM : ∀ w, G.Adj u w → |ψ u - ψ w| ≤ M) :
    |(G.lapMatrix ℝ *ᵥ ψ) u| ≤ G.degree u * M := by
  rw [lapMatrix_mulVec_apply', ← card_neighborFinset_eq_degree, ← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul _ _ _ fun w hw ↦ hM w ((mem_neighborFinset G u w).mp hw))

/-- A graph with an edge has an edge `xy` maximizing `f x y` among the edges. -/
private theorem exists_adj_forall_adj_le {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H ≠ ⊥) (f : W → W → ℝ) : ∃ x y, H.Adj x y ∧ ∀ a b, H.Adj a b → f a b ≤ f x y := by
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hH
  have : Nonempty {p : W × W // H.Adj p.1 p.2} := ⟨⟨(a, b), hab⟩⟩
  obtain ⟨⟨⟨x, y⟩, hxy⟩, hmax⟩ :=
    Finite.exists_max fun p : {p : W × W // H.Adj p.1 p.2} ↦ f p.val.1 p.val.2
  exact ⟨x, y, hxy, fun a b hab ↦ hmax ⟨(a, b), hab⟩⟩

/-- **The Anderson–Morley bound for every Laplacian eigenvalue.** If `Lψ = μψ` for a nonzero
`ψ` and `G` has an edge, then `μ ≤ d(x) + d(y)` for some edge `xy`. -/
theorem exists_adj_le_degree_add_degree_of_lapMatrix_mulVec_eq_smul (hG : G ≠ ⊥) {μ : ℝ}
    {ψ : V → ℝ} (hψ : ψ ≠ 0) (hLψ : G.lapMatrix ℝ *ᵥ ψ = μ • ψ) :
    ∃ x y, G.Adj x y ∧ μ ≤ G.degree x + G.degree y := by
  -- Choose an edge `xy` maximizing the edge difference `M = |ψ x - ψ y|`.
  obtain ⟨x, y, hxy, hmax⟩ := exists_adj_forall_adj_le hG fun a b ↦ |ψ a - ψ b|
  refine ⟨x, y, hxy, ?_⟩
  have hdeg : (0 : ℝ) ≤ G.degree x + G.degree y := by positivity
  rcases (abs_nonneg (ψ x - ψ y)).eq_or_lt with hM | hM
  · -- `ψ` is constant along the edges, so `Lψ = 0` and `μ = 0`.
    have hL : G.lapMatrix ℝ *ᵥ ψ = 0 := by
      ext u
      simpa [← hM] using G.abs_lapMatrix_mulVec_apply_le (u := u) fun w hw ↦ hmax u w hw
    rw [hL, eq_comm, smul_eq_zero] at hLψ
    exact (hLψ.resolve_right hψ).symm ▸ hdeg
  · -- Otherwise the rows of `Lψ = μψ` at `x` and `y` give `|μ| M ≤ (d(x) + d(y)) M`.
    have hrow : μ * (ψ x - ψ y) = (G.lapMatrix ℝ *ᵥ ψ) x - (G.lapMatrix ℝ *ᵥ ψ) y := by
      simp [hLψ, mul_sub]
    have hx := G.abs_lapMatrix_mulVec_apply_le (u := x) fun w hw ↦ hmax x w hw
    have hy := G.abs_lapMatrix_mulVec_apply_le (u := y) fun w hw ↦ hmax y w hw
    have hμ : |μ| * |ψ x - ψ y| ≤ (G.degree x + G.degree y) * |ψ x - ψ y| := by
      rw [← abs_mul, hrow, add_mul]
      exact (abs_sub _ _).trans (add_le_add hx hy)
    exact (le_abs_self μ).trans (le_of_mul_le_mul_right hμ hM)

/-- **The Anderson–Morley bound** (Brouwer–Haemers, Corollary 3.9.2): a graph with an edge has
an edge `xy` with `ν₁ ≤ d(x) + d(y)`. -/
theorem exists_adj_largestLapEigenvalue_le [Nonempty V] (hG : G ≠ ⊥) :
    ∃ x y, G.Adj x y ∧ G.largestLapEigenvalue ≤ G.degree x + G.degree y := by
  obtain ⟨u, hu0, hu⟩ :=
    G.exists_lapMatrix_mulVec_eq_lapEigenvalues_smul ⟨0, Fintype.card_pos⟩
  rw [← largestLapEigenvalue_def] at hu
  exact G.exists_adj_le_degree_add_degree_of_lapMatrix_mulVec_eq_smul hG hu0 hu

/-! ### The Grone–Merris bound -/

/-- The test vector of the Grone–Merris bound at `v`: `d(v)` at `v`, `-1` at the neighbours of
`v` and `0` elsewhere. -/
private noncomputable def starVector (v : V) : V → ℝ :=
  fun w ↦ (if w = v then (G.degree v : ℝ) else 0) - if G.Adj v w then 1 else 0

/-- The test vector of the Grone–Merris bound at `v` has squared norm `d(v) (d(v) + 1)`. -/
private theorem starVector_dotProduct_self (v : V) :
    G.starVector v ⬝ᵥ G.starVector v = G.degree v * (G.degree v + 1) := by
  have (w : V) : G.starVector v w * G.starVector v w =
      (if w = v then (G.degree v : ℝ) ^ 2 else 0) + if G.Adj v w then 1 else 0 := by
    by_cases h : w = v
    · subst h; simp [starVector, sq]
    · by_cases hw : G.Adj v w <;> simp [starVector, h, hw]
  simp only [dotProduct, this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_boole,
    ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  ring

/-- **The Rayleigh quotient of the Grone–Merris test vector.** For the test vector `x` at `v`,
with `xᵀx = d(v) (d(v) + 1)`, the `d(v)` edges at `v` contribute `(d(v) + 1)²` each to `xᵀLx`,
and each edge of `T`, joining a neighbour of `v` to a vertex outside the closed neighbourhood of
`v`, contributes `1`; the Rayleigh bound `xᵀLx ≤ ν₁ xᵀx` concludes. -/
private theorem degree_mul_sq_add_card_le [Nonempty V] (v : V) {T : Finset (Sym2 V)}
    (hT : ∀ e ∈ T, ∃ w z, e = s(w, z) ∧ G.Adj v w ∧ G.Adj w z ∧ z ≠ v ∧ ¬ G.Adj v z) :
    (G.degree v : ℝ) * (G.degree v + 1) ^ 2 + #T ≤
      G.largestLapEigenvalue * (G.degree v * (G.degree v + 1)) := by
  set d : ℝ := (G.degree v : ℝ)
  set x : V → ℝ := G.starVector v
  have hxv : x v = d := by simp [x, starVector, d]
  have hxw (w : V) (hw : G.Adj v w) : x w = -1 := by simp [x, starVector, hw, hw.ne']
  have hxz (z : V) (hz : z ≠ v) (hvz : ¬ G.Adj v z) : x z = 0 := by
    simp [x, starVector, hz, hvz]
  -- The quadratic form is at least the sum over the edges at `v` and the edges of `T`.
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ (x a - x b) ^ 2, fun a b ↦ by
    dsimp only; rw [← neg_sub, neg_sq]⟩
  set S := (G.neighborFinset v).image (fun w ↦ s(v, w))
  have hS : ∑ e ∈ S, f e = d * (d + 1) ^ 2 := by
    have hinj : Set.InjOn (fun w ↦ s(v, w)) (G.neighborFinset v) := fun _ _ _ _ h ↦
      Sym2.congr_right.mp h
    have hstar : ∀ w ∈ G.neighborFinset v, f s(v, w) = (d + 1) ^ 2 := fun w hw ↦ by
      simp only [f, Sym2.lift_mk]
      rw [hxv, hxw w ((mem_neighborFinset G v w).mp hw), sub_neg_eq_add]
    rw [sum_image hinj, sum_congr rfl hstar, sum_const, card_neighborFinset_eq_degree,
      nsmul_eq_mul]
  have hT1 : ∑ e ∈ T, f e = #T := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_congr rfl fun e he ↦ ?_
    obtain ⟨w, z, rfl, hvw, -, hzv, hvz⟩ := hT e he
    simp [f, hxw w hvw, hxz z hzv hvz]
  have hdisj : Disjoint S T := Finset.disjoint_left.2 fun e heS heT ↦ by
    obtain ⟨w, -, rfl⟩ := mem_image.mp heS
    obtain ⟨w', z, he, hvw', -, hzv, -⟩ := hT _ heT
    have hv : v ∈ s(w', z) := he ▸ Sym2.mem_mk_left v w
    rcases Sym2.mem_iff.mp hv with h | h
    · exact hvw'.ne h
    · exact hzv h.symm
  have hsub : S ∪ T ⊆ G.edgeFinset := union_subset
    (fun e he ↦ by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp he
      simpa using hw)
    (fun e he ↦ by
      obtain ⟨w, z, rfl, -, hwz, -, -⟩ := hT e he
      simpa using hwz)
  have hxLx : d * (d + 1) ^ 2 + #T ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    rw [dotProduct_mulVec_lapMatrix_self, ← hS, ← hT1, ← sum_union hdisj]
    refine sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ ?_
    induction e using Sym2.ind with | _ a b => exact sq_nonneg _
  -- The Rayleigh bound `xᵀLx ≤ ν₁ xᵀx`.
  exact hxLx.trans (G.starVector_dotProduct_self v ▸ G.dotProduct_mulVec_lapMatrix_le x)

/-- **The Grone–Merris bound at a vertex**: a vertex `v` that is not isolated has
`d(v) + 1 ≤ ν₁`. -/
theorem degree_add_one_le_largestLapEigenvalue [Nonempty V] {v : V} (hv : 0 < G.degree v) :
    (G.degree v : ℝ) + 1 ≤ G.largestLapEigenvalue := by
  have h := G.degree_mul_sq_add_card_le v (T := ∅) (by simp)
  have hd : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr hv
  rw [card_empty, Nat.cast_zero, add_zero] at h
  nlinarith [mul_pos hd (by positivity : (0 : ℝ) < G.degree v + 1)]

/-- **The strict Grone–Merris bound at a vertex**: if a neighbour `w` of `v` is adjacent to a
vertex `z` outside the closed neighbourhood of `v`, then `d(v) + 1 < ν₁`. -/
theorem degree_add_one_lt_largestLapEigenvalue [Nonempty V] {v w z : V} (hvw : G.Adj v w)
    (hwz : G.Adj w z) (hzv : z ≠ v) (hvz : ¬ G.Adj v z) :
    (G.degree v : ℝ) + 1 < G.largestLapEigenvalue := by
  have h := G.degree_mul_sq_add_card_le v (T := {s(w, z)})
    fun e he ↦ ⟨w, z, mem_singleton.1 he, hvw, hwz, hzv, hvz⟩
  have hd : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr ((G.degree_pos_iff_exists_adj v).2 ⟨w, hvw⟩)
  rw [card_singleton, Nat.cast_one] at h
  nlinarith [mul_pos hd (by positivity : (0 : ℝ) < G.degree v + 1)]

/-- **The Grone–Merris bound** (Brouwer–Haemers, Proposition 3.9.3): a graph with an edge and
maximum degree `Δ` has `Δ + 1 ≤ ν₁`. -/
theorem maxDegree_add_one_le [Nonempty V] (hG : G ≠ ⊥) :
    (G.maxDegree : ℝ) + 1 ≤ G.largestLapEigenvalue := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hG
  have ha : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩
  rw [hv]
  exact G.degree_add_one_le_largestLapEigenvalue (ha.trans_le (hv ▸ G.degree_le_maxDegree a))

/-! ### Equality cases -/

/-- **The Anderson–Morley bound by the largest degree sum**: `ν₁ ≤ max_{xy ∈ E} (d(x) + d(y))`. -/
theorem largestLapEigenvalue_le_maxEdgeDegreeSum [Nonempty V] :
    G.largestLapEigenvalue ≤ G.maxEdgeDegreeSum := by
  by_cases hG : G = ⊥
  · have h := G.lapEigenvalues_le_two_mul_maxDegree ⟨0, Fintype.card_pos⟩
    rw [maxDegree_eq_zero_iff.2 hG, Nat.cast_zero, mul_zero] at h
    exact (largestLapEigenvalue_def G ▸ h).trans (Nat.cast_nonneg _)
  · obtain ⟨x, y, hxy, h⟩ := G.exists_adj_largestLapEigenvalue_le hG
    exact h.trans (by exact_mod_cast G.degree_add_degree_le_maxEdgeDegreeSum hxy)

variable {G}

/-- **`ν₁ = Δ + 1` exactly for a dominating vertex.** A connected graph on at least two vertices
has `ν₁ = Δ + 1` exactly when its maximum degree is `n - 1`. -/
theorem Connected.largestLapEigenvalue_eq_maxDegree_add_one_iff [Nonempty V] (hG : G.Connected)
    (h : 2 ≤ Fintype.card V) :
    G.largestLapEigenvalue = G.maxDegree + 1 ↔ G.maxDegree = Fintype.card V - 1 := by
  refine ⟨fun hν ↦ ?_, fun hΔ ↦ ?_⟩
  · -- Otherwise a vertex `v` of maximum degree misses some vertex, and connectivity gives an
    -- edge from a neighbour of `v` out of the closed neighbourhood of `v`.
    by_contra hΔ
    have hlt := G.maxDegree_lt_card_verts
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨b, hb⟩ := (Gᶜ.degree_pos_iff_exists_adj v).1 (by rw [degree_compl]; omega)
    rw [compl_adj] at hb
    obtain ⟨w, hw, z, hz, hwz⟩ := hG.preconnected.exists_adj_of_mem_of_notMem
      (s := {z | z = v ∨ G.Adj v z}) (Or.inl rfl) (by simpa [eq_comm] using hb)
    simp only [Set.mem_ofPred_eq, not_or] at hw hz
    obtain rfl | hvw := hw
    · exact hz.2 hwz
    · have := G.degree_add_one_lt_largestLapEigenvalue hvw hwz hz.1 hz.2
      rw [← hv] at this
      exact this.ne' hν
  · have hbot : G ≠ ⊥ := fun hbot ↦ by
      rw [maxDegree_eq_zero_iff.2 hbot] at hΔ
      omega
    have hn : (G.maxDegree : ℝ) + 1 = Fintype.card V := by exact_mod_cast (by omega)
    exact le_antisymm (hn ▸ G.largestLapEigenvalue_le_card) (G.maxDegree_add_one_le hbot)

/-- A bipartite semiregular graph attains the Anderson–Morley bound: `ν₁` is the largest degree
sum along an edge. The signed degree vector, `d(x)` on one colour class and `-d(x)` on the other,
is an eigenvector of the Laplacian for that degree sum. -/
theorem IsBipartiteSemiregular.largestLapEigenvalue_eq [Nonempty V]
    (h : G.IsBipartiteSemiregular) : G.largestLapEigenvalue = G.maxEdgeDegreeSum := by
  refine le_antisymm G.largestLapEigenvalue_le_maxEdgeDegreeSum ?_
  by_cases hG : G = ⊥
  · rw [(maxEdgeDegreeSum_eq_zero_iff G).2 hG, Nat.cast_zero]
    exact G.largestLapEigenvalue_nonneg
  obtain ⟨c, -⟩ := isBipartiteSemiregular_iff.1 h
  set s : ℝ := (G.maxEdgeDegreeSum : ℝ) with hs_def
  let f : V → ℝ := fun x ↦ if c x then (G.degree x : ℝ) else -G.degree x
  have hf : G.lapMatrix ℝ *ᵥ f = s • f := by
    ext x
    rw [lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
    have hterm (w : V) (hw : w ∈ G.neighborFinset x) :
        f x - f w = if c x then s else -s := by
      have hxw := (mem_neighborFinset G x w).1 hw
      have hcw : c w = !c x := Bool.eq_not_iff.2 (c.valid hxw).symm
      have hs : (G.degree x : ℝ) + G.degree w = s := by
        rw [hs_def]
        exact_mod_cast h.degree_add_degree_eq_maxEdgeDegreeSum hxw
      cases hcx : c x <;> simp only [f, hcx, hcw] <;> simp <;> linarith
    rw [sum_congr rfl hterm, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    cases hcx : c x <;> simp [f, hcx] <;> ring
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.1 hG
  have hfa : f a ≠ 0 := by
    have : (0 : ℝ) < G.degree a := Nat.cast_pos.2 ((G.degree_pos_iff_exists_adj a).2 ⟨b, hab⟩)
    by_cases hca : c a <;> simp [f, hca, this.ne']
  have hff : 0 < f ⬝ᵥ f := by
    refine lt_of_le_of_ne (by rw [dotProduct]; exact sum_nonneg fun i _ ↦ mul_self_nonneg (f i))
      (Ne.symm fun h0 ↦ hfa ?_)
    exact congrFun (dotProduct_self_eq_zero.1 h0) a
  have hR := G.dotProduct_mulVec_lapMatrix_le f
  rw [hf, dotProduct_smul, smul_eq_mul] at hR
  exact le_of_mul_le_mul_right hR hff

/-- **The equality step of the Anderson–Morley bound.** Let `Lu = μu` with
`maxEdgeDegreeSum ≤ μ`, and let `M > 0` bound every edge difference `u a - u b`. If an edge `xy`
attains `u x - u y = M`, then so do all edges at `x` directed away from `x` and all edges at `y`
directed towards `y`, and `d(x) + d(y) = maxEdgeDegreeSum`. -/
private theorem eq_of_lapMatrix_mulVec_eq_smul {u : V → ℝ} {μ M : ℝ}
    (hu : G.lapMatrix ℝ *ᵥ u = μ • u) (hμ : (G.maxEdgeDegreeSum : ℝ) ≤ μ) (hM0 : 0 < M)
    (hM : ∀ a b, G.Adj a b → u a - u b ≤ M) {x y : V} (hxy : G.Adj x y) (hP : u x - u y = M) :
    (∀ w, G.Adj x w → u x - u w = M) ∧ (∀ w, G.Adj y w → u w - u y = M) ∧
      G.degree x + G.degree y = G.maxEdgeDegreeSum := by
  -- The rows of `Lu = μu` at `x` and `y`.
  have hrow : μ * M = ∑ w ∈ G.neighborFinset x, (u x - u w) +
      ∑ w ∈ G.neighborFinset y, (u w - u y) := by
    have hx := congrFun hu x
    have hy := congrFun hu y
    rw [lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul] at hx hy
    have : ∑ w ∈ G.neighborFinset y, (u w - u y) = -∑ w ∈ G.neighborFinset y, (u y - u w) := by
      rw [← sum_neg_distrib]
      simp
    rw [this, hx, hy, ← hP]
    ring
  -- Both sums are sums of `d(x)`, respectively `d(y)`, terms at most `M`.
  have hA : ∀ w ∈ G.neighborFinset x, 0 ≤ M - (u x - u w) := fun w hw ↦
    sub_nonneg.2 (hM x w ((mem_neighborFinset G x w).1 hw))
  have hB : ∀ w ∈ G.neighborFinset y, 0 ≤ M - (u w - u y) := fun w hw ↦
    sub_nonneg.2 (hM w y ((mem_neighborFinset G y w).1 hw).symm)
  have hsA : ∑ w ∈ G.neighborFinset x, (M - (u x - u w)) =
      G.degree x * M - ∑ w ∈ G.neighborFinset x, (u x - u w) := by
    rw [sum_sub_distrib, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hsB : ∑ w ∈ G.neighborFinset y, (M - (u w - u y)) =
      G.degree y * M - ∑ w ∈ G.neighborFinset y, (u w - u y) := by
    rw [sum_sub_distrib, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hdeg : (G.degree x : ℝ) + G.degree y ≤ G.maxEdgeDegreeSum := by
    exact_mod_cast G.degree_add_degree_le_maxEdgeDegreeSum hxy
  have hA0 := sum_nonneg hA
  have hB0 := sum_nonneg hB
  have hle : ((G.degree x : ℝ) + G.degree y - μ) * M ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hM0.le
  have hsA0 : ∑ w ∈ G.neighborFinset x, (M - (u x - u w)) = 0 := by linarith
  have hsB0 : ∑ w ∈ G.neighborFinset y, (M - (u w - u y)) = 0 := by linarith
  have hμeq : (G.degree x : ℝ) + G.degree y = μ := by
    have : ((G.degree x : ℝ) + G.degree y - μ) * M = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right hM0.ne']
  have hsum : (G.degree x : ℝ) + G.degree y = G.maxEdgeDegreeSum := le_antisymm hdeg (hμeq ▸ hμ)
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, by exact_mod_cast hsum⟩
  · have := (sum_eq_zero_iff_of_nonneg hA).1 hsA0 w ((mem_neighborFinset G x w).2 hw)
    linarith
  · have := (sum_eq_zero_iff_of_nonneg hB).1 hsB0 w ((mem_neighborFinset G y w).2 hw)
    linarith

/-- **Propagating the equality step.** In the setting of the equality step, on a preconnected
graph one edge attaining the maximal difference `M` forces every edge to attain it in one of its
two directions. The tails of these directed edges and the remaining vertices then form a
bipartition, and every edge has degree sum `maxEdgeDegreeSum`. -/
private theorem isBipartiteSemiregular_of_lapMatrix_mulVec_eq_smul (hG : G.Preconnected)
    {u : V → ℝ} {μ M : ℝ} (hu : G.lapMatrix ℝ *ᵥ u = μ • u)
    (hμ : (G.maxEdgeDegreeSum : ℝ) ≤ μ) (hM0 : 0 < M) (hM : ∀ a b, G.Adj a b → u a - u b ≤ M)
    {x₀ y₀ : V} (hxy₀ : G.Adj x₀ y₀) (hP₀ : u x₀ - u y₀ = M) : G.IsBipartiteSemiregular := by
  have key {x y : V} (hxy : G.Adj x y) (hP : u x - u y = M) :=
    eq_of_lapMatrix_mulVec_eq_smul hu hμ hM0 hM hxy hP
  -- Every vertex is the tail or the head of an edge attaining `M`.
  have hcover (z : V) :
      (∃ b, G.Adj z b ∧ u z - u b = M) ∨ ∃ a, G.Adj a z ∧ u a - u z = M := by
    refine (hG x₀ z).imp_of_adj
      (p := fun z ↦ (∃ b, G.Adj z b ∧ u z - u b = M) ∨ ∃ a, G.Adj a z ∧ u a - u z = M)
      (fun a b hab ha ↦ ?_) (Or.inl ⟨y₀, hxy₀, hP₀⟩)
    rcases ha with ⟨b', hab', hP⟩ | ⟨a', ha'a, hP⟩
    · exact .inr ⟨a, hab, (key hab' hP).1 b hab⟩
    · exact .inl ⟨a, hab.symm, (key ha'a hP).2.1 b hab⟩
  -- So every edge attains `M` in one of its two directions.
  have hedge {x y : V} (hxy : G.Adj x y) : u x - u y = M ∨ u y - u x = M := by
    rcases hcover x with ⟨b, hxb, hP⟩ | ⟨a, hax, hP⟩
    · exact .inl ((key hxb hP).1 y hxy)
    · exact .inr ((key hax hP).2.1 y hxy)
  -- The tails of these edges and the remaining vertices form a bipartition.
  have hbip : G.IsBipartiteWith {z | ∃ b, G.Adj z b ∧ u z - u b = M}
      {z | ¬ ∃ b, G.Adj z b ∧ u z - u b = M} := by
    refine ⟨Set.disjoint_left.2 fun _ h h' ↦ h' h, fun x y hxy ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    rcases hedge hxy with hP | hP
    · refine .inl ⟨⟨y, hxy, hP⟩, fun ⟨b, hyb, hP'⟩ ↦ ?_⟩
      linarith [(key hyb hP').1 x hxy.symm]
    · refine .inr ⟨fun ⟨b, hxb, hP'⟩ ↦ ?_, ⟨x, hxy.symm, hP⟩⟩
      linarith [(key hxb hP').1 y hxy]
  refine hG.isBipartiteSemiregular_iff.2 ⟨hbip.isBipartite, fun x y hxy ↦ ?_⟩
  rcases hedge hxy with hP | hP
  · exact (key hxy hP).2.2
  · rw [add_comm]
    exact (key hxy.symm hP).2.2

/-- **The equality case of the Anderson–Morley bound.** A connected graph with
`ν₁ = max_{xy ∈ E} (d(x) + d(y))` is bipartite semiregular. -/
theorem Connected.isBipartiteSemiregular_of_largestLapEigenvalue_eq [Nonempty V]
    (hG : G.Connected) (h : G.largestLapEigenvalue = G.maxEdgeDegreeSum) :
    G.IsBipartiteSemiregular := by
  by_cases hbot : G = ⊥
  · have : Subsingleton V := hG.preconnected.subsingleton_of_edgeSet_eq_empty (by simp [hbot])
    exact isBipartiteSemiregular_iff.2
      ⟨Coloring.mk (fun _ ↦ true) fun hab ↦ (hab.ne (Subsingleton.elim _ _)).elim,
        fun x y _ ↦ by rw [Subsingleton.elim x y]⟩
  obtain ⟨u, hu0, hu⟩ := G.exists_lapMatrix_mulVec_eq_lapEigenvalues_smul ⟨0, Fintype.card_pos⟩
  rw [← largestLapEigenvalue_def] at hu
  -- Choose an edge `x₀ y₀` maximizing the edge difference `M = u x₀ - u y₀`.
  obtain ⟨x₀, y₀, hxy₀, hmax⟩ := exists_adj_forall_adj_le hbot fun a b ↦ u a - u b
  -- `M > 0`: otherwise `u` is constant along the edges, so `Lu = 0` and `ν₁ = 0`, while the
  -- graph has an edge.
  have hM0 : 0 < u x₀ - u y₀ := by
    by_contra hM
    have hL : G.lapMatrix ℝ *ᵥ u = 0 := by
      ext a
      simpa using G.abs_lapMatrix_mulVec_apply_le (M := 0) (u := a) fun b hab ↦
        abs_sub_le_iff.2 ⟨by linarith [hmax a b hab], by linarith [hmax b a hab.symm]⟩
    rw [hL, eq_comm, smul_eq_zero] at hu
    have : (0 : ℝ) < G.maxEdgeDegreeSum := by exact_mod_cast (maxEdgeDegreeSum_pos_iff G).2 hbot
    exact hu0 (hu.resolve_left (by linarith))
  exact isBipartiteSemiregular_of_lapMatrix_mulVec_eq_smul hG.preconnected hu h.ge hM0 hmax hxy₀
    rfl

/-- **`ν₁ = max (d(x) + d(y))` exactly for bipartite semiregular graphs.** A connected graph has
`ν₁ = max_{xy ∈ E} (d(x) + d(y))` exactly when it is bipartite semiregular (Brouwer–Haemers,
Corollary 3.9.2). -/
theorem Connected.largestLapEigenvalue_eq_maxEdgeDegreeSum_iff [Nonempty V] (hG : G.Connected) :
    G.largestLapEigenvalue = G.maxEdgeDegreeSum ↔ G.IsBipartiteSemiregular :=
  ⟨hG.isBipartiteSemiregular_of_largestLapEigenvalue_eq, (·.largestLapEigenvalue_eq)⟩

/-- A `k`-regular bipartite graph has `ν₁ = 2k`. -/
theorem IsRegularOfDegree.largestLapEigenvalue_eq_two_mul [Nonempty V] {k : ℕ}
    (hr : G.IsRegularOfDegree k) (hb : G.IsBipartite) : G.largestLapEigenvalue = 2 * k := by
  rw [(hr.isBipartiteSemiregular hb).largestLapEigenvalue_eq]
  by_cases hbot : G = ⊥
  · obtain ⟨v⟩ := ‹Nonempty V›
    have hk : k ≤ G.maxDegree := hr.degree_eq v ▸ G.degree_le_maxDegree v
    rw [maxDegree_eq_zero_iff.2 hbot, Nat.le_zero] at hk
    simp [(maxEdgeDegreeSum_eq_zero_iff G).2 hbot, hk]
  obtain ⟨x, y, -, hsum⟩ := G.exists_adj_degree_add_degree_eq_maxEdgeDegreeSum hbot
  rw [← hsum, hr.degree_eq x, hr.degree_eq y]
  push_cast
  ring

/-- **`ν₁ = 2Δ` exactly for regular bipartite graphs.** A connected graph with maximum degree `Δ`
has `ν₁ = 2Δ` exactly when it is bipartite and `Δ`-regular. -/
theorem Connected.largestLapEigenvalue_eq_two_mul_maxDegree_iff [Nonempty V] (hG : G.Connected) :
    G.largestLapEigenvalue = 2 * G.maxDegree ↔
      G.IsBipartite ∧ G.IsRegularOfDegree G.maxDegree := by
  have hle : (G.maxEdgeDegreeSum : ℝ) ≤ 2 * G.maxDegree := by
    exact_mod_cast G.maxEdgeDegreeSum_le_two_mul_maxDegree
  refine ⟨fun hν ↦ ?_, fun ⟨hb, hr⟩ ↦ ?_⟩
  · -- `ν₁ ≤ max (d(x) + d(y)) ≤ 2Δ` forces both equalities.
    have hmax : (G.maxEdgeDegreeSum : ℝ) = 2 * G.maxDegree :=
      le_antisymm hle (hν ▸ G.largestLapEigenvalue_le_maxEdgeDegreeSum)
    have hsr := hG.isBipartiteSemiregular_of_largestLapEigenvalue_eq (hν.trans hmax.symm)
    refine ⟨hsr.isBipartite, fun z ↦ le_antisymm (G.degree_le_maxDegree z) ?_⟩
    by_cases hbot : G = ⊥
    · simp [maxDegree_eq_zero_iff.2 hbot]
    -- `z` has a neighbour `w`, and `d(z) + d(w) = 2Δ` with `d(w) ≤ Δ`.
    obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.1 hbot
    have : Nontrivial V := ⟨a, b, hab.ne⟩
    obtain ⟨w, hzw⟩ := hG.preconnected.exists_adj_of_nontrivial z
    have hsum := hsr.degree_add_degree_eq_maxEdgeDegreeSum hzw
    have hmax' : G.maxEdgeDegreeSum = 2 * G.maxDegree := by exact_mod_cast hmax
    have := G.degree_le_maxDegree w
    omega
  · exact hr.largestLapEigenvalue_eq_two_mul hb

/-- **The equality cases of the degree bounds on `ν₁`** (Brouwer–Haemers, Corollary 3.9.2 and
Proposition 3.9.3). For a connected graph on at least two vertices with maximum degree `Δ`:
`ν₁ = Δ + 1` exactly when `Δ = n - 1`; `ν₁ = max_{xy ∈ E} (d(x) + d(y))` exactly when the graph is
bipartite semiregular; and `ν₁ = 2Δ` exactly when it is bipartite and regular. -/
theorem largestLapEigenvalue_eq_iff [Nonempty V] (hG : G.Connected) (h : 2 ≤ Fintype.card V) :
    (G.largestLapEigenvalue = G.maxDegree + 1 ↔ G.maxDegree = Fintype.card V - 1) ∧
      (G.largestLapEigenvalue = G.maxEdgeDegreeSum ↔ G.IsBipartiteSemiregular) ∧
      (G.largestLapEigenvalue = 2 * G.maxDegree ↔
        G.IsBipartite ∧ G.IsRegularOfDegree G.maxDegree) :=
  ⟨hG.largestLapEigenvalue_eq_maxDegree_add_one_iff h,
    hG.largestLapEigenvalue_eq_maxEdgeDegreeSum_iff,
    hG.largestLapEigenvalue_eq_two_mul_maxDegree_iff⟩

end SimpleGraph
