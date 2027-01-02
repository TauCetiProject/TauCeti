/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Data.Matrix.DotProduct

/-!
# Weighted adjacency matrices and coclique bounds

A *weighted adjacency matrix* of a simple graph `G` (`SimpleGraph.IsWeightedAdjMatrix`) is a real
symmetric matrix `B` with zero diagonal such that `B x y = 0` whenever `x ≠ y` are not adjacent.
The adjacency matrix is one, and so is every real combination of weighted adjacency matrices; a
weighted adjacency matrix of `G` is one of every graph containing `G`. A coclique `s` of `G`
indexes a zero principal submatrix of every weighted adjacency matrix `B`, so the quadratic form
of `B` vanishes on the vectors supported on `s`.

This gives eigenvalue bounds for the independence number `α` of `G` that only see the support
of `B`, and so can be optimised over the weights:

* the **weighted inertia bound**: `α` is at most the number of nonnegative eigenvalues of `B`,
  and at most the number of nonpositive ones;
* the **positive semidefinite bound**: if `I + B - c⁻¹ J` is positive semidefinite for some
  `c > 0`, where `J` is the all-ones matrix, then `α ≤ c`;
* the **weighted ratio bound**: if `B` has constant row sums `b` and least eigenvalue `s < b`,
  then `α ≤ n (-s) / (b - s)`, where `n` is the number of vertices.

The ratio bound holds for each coclique `S` in the multiplied-out form `|S| (b - θ) ≤ n (-θ)`,
for every lower bound `θ` of the Rayleigh quotient of `B`. A coclique attaining it gives an
eigenvector `n 𝟙_S - |S| 𝟙` of `B` for `θ`, so every vertex outside `S` has `B`-weight exactly
`-θ` into `S`.

For `B` the adjacency matrix, the first bound is Cvetković's inertia bound, and for a regular graph
the third is Hoffman's ratio bound.

## Main definitions

* `SimpleGraph.IsWeightedAdjMatrix`: weighted adjacency matrices of a graph;
* `SimpleGraph.weightedAdjMatrixSubmodule`: the subspace of weighted adjacency matrices.

## Main results

* `SimpleGraph.IsWeightedAdjMatrix.indepNum_le`: the weighted inertia bound;
* `SimpleGraph.IsWeightedAdjMatrix.indepNum_le_of_posSemidef`: the positive semidefinite bound;
* `SimpleGraph.IsWeightedAdjMatrix.indepNum_le_of_rowSum`: the weighted ratio bound;
* `SimpleGraph.IsWeightedAdjMatrix.card_mul_le_of_rowSum`,
  `SimpleGraph.IsWeightedAdjMatrix.mulVec_eq_smul_of_card_mul_eq`,
  `SimpleGraph.IsWeightedAdjMatrix.sum_apply_eq_of_card_mul_eq`: the ratio bound for a single
  coclique, and its equality case, as an eigenvector and as the weights into the coclique.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §3.5.1,
  Theorems 3.5.2, 3.5.4 and 3.5.5, pp. 39–40.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A *weighted adjacency matrix* of `G`: a real symmetric matrix with zero diagonal that vanishes
at distinct nonadjacent pairs of vertices. -/
structure IsWeightedAdjMatrix (B : Matrix V V ℝ) : Prop where
  /-- A weighted adjacency matrix is symmetric. -/
  isHermitian : B.IsHermitian
  /-- A weighted adjacency matrix has zero diagonal. -/
  diag_eq_zero : ∀ x, B x x = 0
  /-- A weighted adjacency matrix vanishes at distinct nonadjacent pairs. -/
  eq_zero_of_not_adj : ∀ x y, x ≠ y → ¬G.Adj x y → B x y = 0

variable {G} {H : SimpleGraph V} {B C : Matrix V V ℝ}

namespace IsWeightedAdjMatrix

/-- A weighted adjacency matrix vanishes at every nonadjacent pair, equal or not. -/
theorem apply_eq_zero_of_not_adj (hB : G.IsWeightedAdjMatrix B) {x y : V} (h : ¬G.Adj x y) :
    B x y = 0 := by
  obtain rfl | hxy := eq_or_ne x y
  · exact hB.diag_eq_zero x
  · exact hB.eq_zero_of_not_adj x y hxy h

end IsWeightedAdjMatrix

/-- A matrix is a weighted adjacency matrix of `G` exactly when it is symmetric and vanishes at
the nonadjacent pairs; the diagonal is covered since no vertex is adjacent to itself. -/
theorem isWeightedAdjMatrix_iff_forall_not_adj :
    G.IsWeightedAdjMatrix B ↔ B.IsHermitian ∧ ∀ x y, ¬G.Adj x y → B x y = 0 :=
  ⟨fun hB => ⟨hB.isHermitian, fun _ _ => hB.apply_eq_zero_of_not_adj⟩, fun h =>
    ⟨h.1, fun x => h.2 x x (G.loopless.irrefl x), fun x y _ hxy => h.2 x y hxy⟩⟩

variable (G) in
/-- The real adjacency matrix of `G` is a weighted adjacency matrix of `G`. -/
@[simp]
theorem isWeightedAdjMatrix_adjMatrix [DecidableRel G.Adj] :
    G.IsWeightedAdjMatrix (G.adjMatrix ℝ) :=
  isWeightedAdjMatrix_iff_forall_not_adj.2
    ⟨G.isHermitian_adjMatrix ℝ, fun x y h => by simp [adjMatrix_apply, h]⟩

variable (G) in
/-- The zero matrix is a weighted adjacency matrix of every graph. -/
@[simp]
theorem isWeightedAdjMatrix_zero : G.IsWeightedAdjMatrix 0 :=
  ⟨isHermitian_zero, fun _ => rfl, fun _ _ _ _ => rfl⟩

variable (G) in
/-- On a nonempty vertex type the identity matrix is not a weighted adjacency matrix, since its
diagonal does not vanish. -/
theorem not_isWeightedAdjMatrix_one [DecidableEq V] [Nonempty V] :
    ¬G.IsWeightedAdjMatrix 1 := fun h => by
  simpa using h.diag_eq_zero (Classical.arbitrary V)

namespace IsWeightedAdjMatrix

/-- A sum of weighted adjacency matrices is a weighted adjacency matrix. -/
theorem add (hB : G.IsWeightedAdjMatrix B) (hC : G.IsWeightedAdjMatrix C) :
    G.IsWeightedAdjMatrix (B + C) :=
  isWeightedAdjMatrix_iff_forall_not_adj.2 ⟨hB.isHermitian.add hC.isHermitian, fun _ _ h => by
    simp [hB.apply_eq_zero_of_not_adj h, hC.apply_eq_zero_of_not_adj h]⟩

/-- A real multiple of a weighted adjacency matrix is a weighted adjacency matrix. -/
theorem smul (hB : G.IsWeightedAdjMatrix B) (c : ℝ) : G.IsWeightedAdjMatrix (c • B) :=
  isWeightedAdjMatrix_iff_forall_not_adj.2 ⟨hB.isHermitian.smul (IsSelfAdjoint.all c),
    fun _ _ h => by simp [hB.apply_eq_zero_of_not_adj h]⟩

/-- The negative of a weighted adjacency matrix is a weighted adjacency matrix. -/
theorem neg (hB : G.IsWeightedAdjMatrix B) : G.IsWeightedAdjMatrix (-B) := by
  simpa using hB.smul (-1)

/-- A difference of weighted adjacency matrices is a weighted adjacency matrix. -/
theorem sub (hB : G.IsWeightedAdjMatrix B) (hC : G.IsWeightedAdjMatrix C) :
    G.IsWeightedAdjMatrix (B - C) := by
  simpa [sub_eq_add_neg] using hB.add hC.neg

/-- A weighted adjacency matrix of `G` is a weighted adjacency matrix of every graph containing
`G`. -/
theorem mono (hB : G.IsWeightedAdjMatrix B) (hGH : G ≤ H) : H.IsWeightedAdjMatrix B :=
  isWeightedAdjMatrix_iff_forall_not_adj.2
    ⟨hB.isHermitian, fun _ _ h => hB.apply_eq_zero_of_not_adj fun h' => h (hGH h')⟩

/-- A weighted adjacency matrix vanishes on pairs of vertices of a coclique. -/
theorem apply_eq_zero_of_isIndepSet (hB : G.IsWeightedAdjMatrix B) {s : Set V}
    (hs : G.IsIndepSet s) {x y : V} (hx : x ∈ s) (hy : y ∈ s) : B x y = 0 :=
  hB.apply_eq_zero_of_not_adj fun h => hs hx hy h.ne h

end IsWeightedAdjMatrix

variable (G) in
/-- The weighted adjacency matrices of `G`, as a real subspace of the real matrices. -/
def weightedAdjMatrixSubmodule : Submodule ℝ (Matrix V V ℝ) where
  carrier := {B | G.IsWeightedAdjMatrix B}
  add_mem' := IsWeightedAdjMatrix.add
  zero_mem' := isWeightedAdjMatrix_zero G
  smul_mem' c _ hB := IsWeightedAdjMatrix.smul hB c

@[simp]
theorem mem_weightedAdjMatrixSubmodule :
    B ∈ G.weightedAdjMatrixSubmodule ↔ G.IsWeightedAdjMatrix B :=
  Iff.rfl

section Bounds

variable [Fintype V]

namespace IsWeightedAdjMatrix

/-- The quadratic form of a weighted adjacency matrix vanishes at every vector supported on a
coclique. -/
theorem dotProduct_mulVec_eq_zero_of_isIndepSet (hB : G.IsWeightedAdjMatrix B) {s : Set V}
    (hs : G.IsIndepSet s) {v : V → ℝ} (hv : ∀ x ∉ s, v x = 0) : v ⬝ᵥ B *ᵥ v = 0 := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · simp [hB.apply_eq_zero_of_isIndepSet hs hx hy]
    · simp [hv y hy]
  · simp [hv x hx]

/-- The quadratic form of a weighted adjacency matrix vanishes at the characteristic vector of a
coclique. -/
theorem dotProduct_mulVec_indicator_eq_zero_of_isIndepSet (hB : G.IsWeightedAdjMatrix B)
    {s : Set V} (hs : G.IsIndepSet s) : s.indicator (1 : V → ℝ) ⬝ᵥ B *ᵥ s.indicator 1 = 0 :=
  hB.dotProduct_mulVec_eq_zero_of_isIndepSet hs fun _ hx => Set.indicator_of_notMem hx 1

/-- For a coclique `s` of `G`, a weighted adjacency matrix `B` with row sums `b`, and the vector
`y = n 𝟙_s - |s| 𝟙`, where `n` is the number of vertices and `𝟙_s` the characteristic vector of
`s`: `‖y‖² = n |s| (n - |s|)`, `yᵀ B y = -n |s|² b`, and `(B y) v = n ∑_{u ∈ s} B v u - |s| b`. -/
private theorem dotProduct_ratioVector (hB : G.IsWeightedAdjMatrix B) {b : ℝ}
    (hrow : ∀ x, ∑ y, B x y = b) {s : Finset V} (hs : G.IsIndepSet (s : Set V)) :
    let y : V → ℝ := (Fintype.card V : ℝ) • (s : Set V).indicator 1 - (#s : ℝ) • 1
    y ⬝ᵥ y = Fintype.card V * #s * (Fintype.card V - #s) ∧
      y ⬝ᵥ B *ᵥ y = -(Fintype.card V * #s ^ 2 * b) ∧
      ∀ v, (B *ᵥ y) v = Fintype.card V * ∑ u ∈ s, B v u - #s * b := by
  intro y
  -- The all-ones vector `𝟙` is an eigenvector of `B` and of its transpose, with eigenvalue `b`.
  have hB1 : B *ᵥ 1 = b • 1 := funext fun x => by simp [mulVec, dotProduct, hrow]
  have h1B : 1 ᵥ* B = b • 1 := by rw [← mulVec_transpose, hB.isHermitian.isSymm.eq, hB1]
  have hχB := hB.dotProduct_mulVec_indicator_eq_zero_of_isIndepSet hs
  have hχ : (s : Set V).indicator 1 ⬝ᵥ (s : Set V).indicator 1 = (#s : ℝ) :=
    indicator_one_dotProduct_self s
  have hχ1 : (s : Set V).indicator 1 ⬝ᵥ 1 = (#s : ℝ) := indicator_one_dotProduct_one s
  have h1χ : 1 ⬝ᵥ (s : Set V).indicator 1 = (#s : ℝ) := by rw [dotProduct_comm, hχ1]
  have h11 : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by simp [dotProduct_one]
  refine ⟨?_, ?_, fun v => ?_⟩
  · simp only [y, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hχ, hχ1, h1χ,
      h11, smul_eq_mul]
    ring
  · simp only [y, mulVec_sub, mulVec_smul, hB1, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, dotProduct_mulVec 1, h1B, hχB, hχ1, h1χ, h11, smul_eq_mul]
    ring
  · have hBχ : (B *ᵥ (s : Set V).indicator 1) v = ∑ u ∈ s, B v u := by
      rw [mulVec, dotProduct_comm, indicator_one_dotProduct]
    simp only [y, mulVec_sub, mulVec_smul, hB1, Pi.sub_apply, Pi.smul_apply, hBχ, Pi.one_apply,
      smul_eq_mul, mul_one]

/-- **Ratio bound for a coclique.** Let `B` be a weighted adjacency matrix of `G` with constant
row sums `b`, and let `θ` be a lower bound for its Rayleigh quotient, `θ ‖x‖² ≤ xᵀ B x` for every
`x` (for instance its least eigenvalue). Then every coclique `s` of `G` satisfies
`|s| (b - θ) ≤ n (-θ)`, where `n` is the number of vertices (Brouwer–Haemers, Theorem 3.5.2). -/
theorem card_mul_le_of_rowSum (hB : G.IsWeightedAdjMatrix B) {b θ : ℝ}
    (hrow : ∀ x, ∑ y, B x y = b) (hθ : ∀ x : V → ℝ, θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x)
    {s : Finset V} (hs : G.IsIndepSet (s : Set V)) :
    (#s : ℝ) * (b - θ) ≤ Fintype.card V * -θ := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Finset.eq_empty_of_isEmpty s]
  -- The form vanishes at a standard basis vector, since the diagonal of `B` does, so `θ ≤ 0`.
  have hθ0 : θ ≤ 0 := by
    simpa [hB.diag_eq_zero] using hθ (Pi.single (Classical.arbitrary V) 1)
  obtain ⟨hyy, hyB, -⟩ := hB.dotProduct_ratioVector hrow hs
  have hR := hθ ((Fintype.card V : ℝ) • (s : Set V).indicator 1 - (#s : ℝ) • 1)
  rw [hyy, hyB] at hR
  -- `hR` reads `θ n a (n - a) ≤ -n a² b` for `a = |s|`; divide by `n a` when `a > 0`.
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rcases (Nat.cast_nonneg (α := ℝ) #s).eq_or_lt with ha | ha
  · rw [← ha]
    nlinarith
  · have key : (Fintype.card V : ℝ) * #s * (θ * (Fintype.card V - #s) + #s * b) ≤ 0 := by
      linarith
    have := nonpos_of_mul_nonpos_right key (mul_pos hn ha)
    linarith

/-- **Eigenvector of a coclique attaining the ratio bound.** Under the hypotheses of
`SimpleGraph.IsWeightedAdjMatrix.card_mul_le_of_rowSum`, if the coclique `s` attains the bound,
`|s| (b - θ) = n (-θ)`, then `n 𝟙_s - |s| 𝟙` is an eigenvector of `B` for `θ`, or zero. -/
theorem mulVec_eq_smul_of_card_mul_eq (hB : G.IsWeightedAdjMatrix B) {b θ : ℝ}
    (hrow : ∀ x, ∑ y, B x y = b) (hθ : ∀ x : V → ℝ, θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x)
    {s : Finset V} (hs : G.IsIndepSet (s : Set V))
    (heq : (#s : ℝ) * (b - θ) = Fintype.card V * -θ) :
    B *ᵥ ((Fintype.card V : ℝ) • (s : Set V).indicator 1 - (#s : ℝ) • 1) =
      θ • ((Fintype.card V : ℝ) • (s : Set V).indicator 1 - (#s : ℝ) • 1) := by
  obtain ⟨hyy, hyB, -⟩ := hB.dotProduct_ratioVector hrow hs
  -- Equality in the ratio bound is equality in the Rayleigh bound at this vector.
  refine (hB.isHermitian.re_star_dotProduct_mulVec_eq_mul_iff_of_forall_ge (c := θ)
    (by simpa using hθ) _).1 ?_
  simp only [star_trivial, RCLike.re_to_real, hyy, hyB]
  linear_combination (-((Fintype.card V : ℝ) * #s)) * heq

/-- **Equality in the ratio bound for a coclique.** Under the hypotheses of
`SimpleGraph.IsWeightedAdjMatrix.card_mul_le_of_rowSum`, if the coclique `s` attains the bound,
`|s| (b - θ) = n (-θ)`, then every vertex `v` outside `s` satisfies `∑_{u ∈ s} B v u = -θ`
(Brouwer–Haemers, Theorem 3.5.2). -/
theorem sum_apply_eq_of_card_mul_eq (hB : G.IsWeightedAdjMatrix B) {b θ : ℝ}
    (hrow : ∀ x, ∑ y, B x y = b) (hθ : ∀ x : V → ℝ, θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x)
    {s : Finset V} (hs : G.IsIndepSet (s : Set V))
    (heq : (#s : ℝ) * (b - θ) = Fintype.card V * -θ) {v : V} (hv : v ∉ s) :
    ∑ u ∈ s, B v u = -θ := by
  have : Nonempty V := ⟨v⟩
  -- Read the eigenvector equation at `v`, where the vector has the value `-|s|`.
  have hv' := congrFun (hB.mulVec_eq_smul_of_card_mul_eq hrow hθ hs heq) v
  rw [(hB.dotProduct_ratioVector hrow hs).2.2 v] at hv'
  simp only [Pi.smul_apply, Pi.sub_apply, Set.indicator_of_notMem (Finset.mem_coe.not.2 hv),
    Pi.one_apply, smul_eq_mul, mul_zero, mul_one, zero_sub] at hv'
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := V))
  refine mul_left_cancel₀ hn ?_
  linear_combination hv' + heq

variable [DecidableEq V]

/-- **Weighted inertia bound.** The independence number of `G` is at most the number of
nonnegative eigenvalues and at most the number of nonpositive eigenvalues of a weighted adjacency
matrix of `G` (Brouwer–Haemers, Theorem 3.5.4). -/
theorem indepNum_le (hB : G.IsWeightedAdjMatrix B) :
    G.indepNum ≤ #{i | 0 ≤ hB.isHermitian.eigenvalues₀ i} ∧
      G.indepNum ≤ #{i | hB.isHermitian.eigenvalues₀ i ≤ 0} := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  -- The form of `B` vanishes on the space `W` of vectors supported on the coclique `s`.
  let f := Function.ExtendByZero.linearMap ℝ ℝ ((↑) : s → V)
  have hf : Function.Injective f := fun g₁ g₂ h =>
    Function.extend_injective Subtype.val_injective (0 : V → ℝ) <| funext fun x => by
      simpa only [f, Function.ExtendByZero.linearMap_apply] using congrFun h x
  have hW : Module.finrank ℝ (LinearMap.range f) = G.indepNum := by
    rw [LinearMap.finrank_range_of_inj hf, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      hs.card_eq]
  have hform : ∀ v ∈ LinearMap.range f, v ⬝ᵥ B *ᵥ v = 0 := by
    rintro _ ⟨g, rfl⟩
    refine hB.dotProduct_mulVec_eq_zero_of_isIndepSet hs.isIndepSet fun x hx => ?_
    refine (Function.ExtendByZero.linearMap_apply ℝ ℝ _ g x).trans <|
      Function.extend_apply' _ _ _ ?_
    rintro ⟨y, rfl⟩
    exact hx y.property
  have hpos := hB.isHermitian.card_pos_eigenvalues_add_finrank_le
    (W := LinearMap.range f) fun v hv => by simp [hform v hv]
  have hneg := hB.isHermitian.card_neg_eigenvalues_add_finrank_le
    (W := LinearMap.range f) fun v hv => by simp [hform v hv]
  rw [hB.isHermitian.card_eigenvalues_eq_card_eigenvalues₀ (0 < ·), hW] at hpos
  rw [hB.isHermitian.card_eigenvalues_eq_card_eigenvalues₀ (· < 0), hW] at hneg
  have h₁ := Finset.card_filter_add_card_filter_not (s := univ)
    fun i => 0 < hB.isHermitian.eigenvalues₀ i
  have h₂ := Finset.card_filter_add_card_filter_not (s := univ)
    fun i => hB.isHermitian.eigenvalues₀ i < 0
  simp only [not_lt, card_univ, Fintype.card_fin] at h₁ h₂
  omega

omit [Fintype V] in
/-- **Positive semidefinite coclique bound.** If `B` is a weighted adjacency matrix of `G` and
`I + B - c⁻¹ J` is positive semidefinite for some `c > 0`, where `J` is the all-ones matrix, then
the independence number of `G` is at most `c` (Brouwer–Haemers, Theorem 3.5.5). -/
theorem indepNum_le_of_posSemidef [Finite V] (hB : G.IsWeightedAdjMatrix B) {c : ℝ} (hc : 0 < c)
    (h : (1 + B - c⁻¹ • Matrix.of fun _ _ => (1 : ℝ)).PosSemidef) :
    (G.indepNum : ℝ) ≤ c := by
  cases nonempty_fintype V
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  -- Evaluate the form at the characteristic vector `χ` of a maximum coclique `s`.
  set χ : V → ℝ := (s : Set V).indicator 1
  have hχB : χ ⬝ᵥ B *ᵥ χ = 0 := hB.dotProduct_mulVec_indicator_eq_zero_of_isIndepSet hs.isIndepSet
  have hχ : χ ⬝ᵥ χ = #s := indicator_one_dotProduct_self s
  have hsum : ∑ i, χ i = #s := by
    simpa only [dotProduct_one] using indicator_one_dotProduct_one s (R := ℝ)
  have hχJ : χ ⬝ᵥ (Matrix.of fun _ _ => (1 : ℝ)) *ᵥ χ = #s ^ 2 := by
    rw [of_const_mulVec, TauCeti.dotProduct_const, hsum, one_mul, sq]
  have hform := h.dotProduct_mulVec_nonneg χ
  simp only [star_trivial, sub_mulVec, add_mulVec, one_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, hχB, hχ, hχJ, hs.card_eq, smul_eq_mul] at hform
  -- `0 ≤ α - c⁻¹ α²` forces `α ≤ c`.
  have hα : (G.indepNum : ℝ) ^ 2 ≤ c * G.indepNum := by
    have := mul_le_mul_of_nonneg_left (sub_nonneg.1 (by simpa using hform)) hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  nlinarith [Nat.cast_nonneg (α := ℝ) G.indepNum]

/-- **Weighted ratio bound.** If a weighted adjacency matrix `B` of `G` has constant row sums `b`
and least eigenvalue `θ < b`, then the independence number of `G` is at most `n (-θ) / (b - θ)`,
where `n` is the number of vertices (Brouwer–Haemers, Theorem 3.5.5). -/
theorem indepNum_le_of_rowSum [Nonempty V] (hB : G.IsWeightedAdjMatrix B) {b : ℝ}
    (hrow : ∀ x, ∑ y, B x y = b)
    (hθb : hB.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < b) :
    (G.indepNum : ℝ) ≤ Fintype.card V *
        (-hB.isHermitian.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
      (b - hB.isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [le_div_iff₀ (sub_pos.2 hθb), ← hs.card_eq]
  exact hB.card_mul_le_of_rowSum hrow
    (fun x => by simpa using (hB.isHermitian.re_star_dotProduct_mulVec_mem_Icc x).1)
    hs.isIndepSet

end IsWeightedAdjMatrix

end Bounds

end SimpleGraph
