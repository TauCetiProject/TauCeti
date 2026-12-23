/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.AssociationScheme

/-!
# The intersection matrix of a distance-regular graph

The *intersection matrix* `T` of a finite graph of diameter `d` is the square matrix of order
`d + 1` whose entry at `(i, j)` is the intersection number `intersectionCount i j`: the largest
number, over the pairs `x`, `y` at distance `i`, of neighbours of `y` at distance `j` from `x`
(`0` if there is no such pair). On a distance-regular graph this number does not depend on the
pair. Since a neighbour of `y` is at distance `i - 1`, `i` or `i + 1` from `x`, the matrix is
tridiagonal, with subdiagonal `c_i`, diagonal `a_i` and superdiagonal `b_i`:

  `T = [[a_0, b_0, 0, …], [c_1, a_1, b_1, …], [0, c_2, a_2, …], …]`.

On a distance-regular graph the distance recurrence says that left multiplication by the
adjacency matrix `A` acts on the distance matrices `A_0, …, A_d` through `T`:
`A A_j = ∑_i T_(ij) A_i`. In the language of association schemes, `T` is the intersection matrix
`L_1` of the distance scheme, with entries `(L_1)_(ij) = p^i_(1j)`. This is what ties the
spectrum of a distance-regular graph to the eigenvalues of `T`.

## Main definitions

* `SimpleGraph.intersectionMatrix`: the tridiagonal intersection matrix `T`.

## Main results

* `SimpleGraph.intersectionMatrix_apply_self`,
  `SimpleGraph.intersectionMatrix_apply_of_eq_add_one`,
  `SimpleGraph.intersectionMatrix_apply_of_add_one_eq`,
  `SimpleGraph.intersectionMatrix_apply_eq_zero`: `T` has diagonal `a_i`,
  superdiagonal `b_i` and subdiagonal `c_i`, and vanishes elsewhere.
* `SimpleGraph.eq_zero_of_vecMul_intersectionMatrix_eq_smul`: a vector `v` with `v T = θ v` and
  `v_0 = 0` vanishes, over an additively torsion-free semiring.
* `SimpleGraph.IsDistanceRegular.intersectionMatrix_apply_eq_intersectionNumber`: on a
  distance-regular graph of diameter at least `1`, `T_(ij)` is the intersection number `p^i_(j1)`
  of the distance scheme, so `T` is the matrix `L_1` of that scheme.
* `SimpleGraph.IsDistanceRegular.adjMatrix_mul_distAdjMatrix_eq_sum`: `A A_j = ∑_i T_(ij) A_i`.
* `SimpleGraph.IsDistanceRegular.sphereCount_mul_vecMul_intersectionMatrix_eq_smul`: if
  `T u = θ u`, then `ℓ_j = k_j u_j` satisfies `ℓ T = θ ℓ`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.2,
  p. 178.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, §1.2, p. 18.
-/

public section

open Finset Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **intersection matrix** `T` of a finite graph, of order `diam + 1`: its entry at `(i, j)`
is `intersectionCount i j`, the largest number, over the pairs `(x, y)` at distance `i`, of
neighbours of `y` at distance `j` from `x` (`0` if there is no such pair); on a distance-regular
graph it does not depend on the pair. It is tridiagonal, with subdiagonal `c_i`, diagonal `a_i`
and superdiagonal `b_i` (`SimpleGraph.intersectionMatrix_apply_eq_zero`). -/
noncomputable def intersectionMatrix (R : Type*) [NatCast R] :
    Matrix (Fin (G.diam + 1)) (Fin (G.diam + 1)) R :=
  Matrix.of fun i j ↦ (G.intersectionCount i j : R)

variable {G} {R : Type*}

/-- The entry of the intersection matrix at `(i, j)` is `intersectionCount i j`. -/
@[simp]
theorem intersectionMatrix_apply [NatCast R] (i j : Fin (G.diam + 1)) :
    G.intersectionMatrix R i j = G.intersectionCount i j := (rfl)

/-- The diagonal of the intersection matrix is `a_i`. -/
theorem intersectionMatrix_apply_self [NatCast R] (i : Fin (G.diam + 1)) :
    G.intersectionMatrix R i i = G.intersectionA i := by
  rw [intersectionMatrix_apply, intersectionA_def]

/-- The superdiagonal of the intersection matrix is `b_i`. -/
theorem intersectionMatrix_apply_of_eq_add_one [NatCast R] {i j : Fin (G.diam + 1)}
    (h : (j : ℕ) = i + 1) : G.intersectionMatrix R i j = G.intersectionB i := by
  rw [intersectionMatrix_apply, intersectionB_def, h]

/-- The subdiagonal of the intersection matrix is `c_i`. -/
theorem intersectionMatrix_apply_of_add_one_eq [NatCast R] {i j : Fin (G.diam + 1)}
    (h : (j : ℕ) + 1 = i) : G.intersectionMatrix R i j = G.intersectionC i := by
  rw [intersectionMatrix_apply, intersectionC_def, ← h, Nat.add_sub_cancel]

/-- The intersection matrix is tridiagonal: its entries vanish off the three central diagonals. -/
theorem intersectionMatrix_apply_eq_zero [AddMonoidWithOne R] {i j : Fin (G.diam + 1)}
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) : G.intersectionMatrix R i j = 0 := by
  rw [intersectionMatrix_apply, intersectionCount_eq_zero h, Nat.cast_zero]

/-- **A left eigenvector of `T` with first entry zero vanishes.** On every finite graph, a
vector `v` with `v T = θ v` for the intersection matrix `T` and `v_0 = 0` vanishes: the entry of
`v T` at `i < diam` is `v_(i+1) c_(i+1)` plus terms in `v_0, …, v_i`, and `c_(i+1)` is a positive
natural number. Over a ring, applied to a difference, this says that a solution of `v T = θ v` is
determined by `v_0`. -/
theorem eq_zero_of_vecMul_intersectionMatrix_eq_smul [NonAssocSemiring R] [IsAddTorsionFree R]
    {v : Fin (G.diam + 1) → R} {θ : R}
    (hv : v ᵥ* G.intersectionMatrix R = θ • v) (h0 : v 0 = 0) : v = 0 := by
  suffices h : ∀ n : ℕ, ∀ j : Fin (G.diam + 1), (j : ℕ) ≤ n → v j = 0 from
    funext fun j ↦ h j j le_rfl
  intro n
  induction n with
  | zero => exact fun j hj ↦ (show j = 0 from Fin.ext (by rw [Fin.val_zero]; omega)) ▸ h0
  | succ n ih =>
    intro j hj
    obtain hjn | hjn := Nat.lt_or_ge j (n + 1)
    · exact ih j (by omega)
    have := j.isLt
    -- The entry of `v T` at `i = n` is `v_j c_j`, since `v_l = 0` for `l ≤ n` and `T` vanishes
    -- below the subdiagonal.
    let i : Fin (G.diam + 1) := ⟨n, by omega⟩
    have h := congrFun hv i
    rw [Pi.smul_apply, ih i le_rfl, smul_zero, vecMul, dotProduct, Finset.sum_eq_single j] at h
    · rw [intersectionMatrix_apply_of_add_one_eq (by simp only [i]; omega)] at h
      rw [← nsmul_eq_mul'] at h
      exact (nsmul_eq_zero_iff_right (intersectionC_pos (by omega) (by omega)).ne').1 h
    · intro l _ hl
      have := Fin.val_ne_iff.2 hl
      obtain hln | hln := Nat.lt_or_ge l (n + 1)
      · rw [ih l (by omega), zero_mul]
      · rw [intersectionMatrix_apply_eq_zero (Or.inr (by simp only [i]; omega)), mul_zero]
    · exact fun h ↦ absurd (mem_univ j) h

namespace IsDistanceRegular

variable (hG : G.IsDistanceRegular)
include hG

/-- **The intersection matrix is `L_1` of the distance scheme.** On a distance-regular graph of
diameter at least `1`, the entry `T_(ij)` of the intersection matrix is the intersection number
`p^i_(j1)` of the distance scheme, which is the entry `(i, j)` of its intersection matrix
`L_1`. -/
theorem intersectionMatrix_apply_eq_intersectionNumber (h1 : 1 ≤ G.diam)
    (i j : Fin (G.diam + 1)) :
    G.intersectionMatrix ℝ i j = intersectionNumber G.distRel j 1 i := by
  rw [hG.intersectionNumber_distRel_one h1, intersectionMatrix_apply]

/-- **The distance recurrence in matrix form.** On a distance-regular graph,
`A A_j = ∑_i T_(ij) A_i` for every distance matrix `A_j` with `j ≤ diam`. -/
theorem adjMatrix_mul_distAdjMatrix_eq_sum [NonAssocSemiring R] (j : Fin (G.diam + 1)) :
    G.adjMatrix R * G.distAdjMatrix R j =
      ∑ i, G.intersectionMatrix R i j • G.distAdjMatrix R i := by
  ext x y
  rw [hG.adjMatrix_mul_distAdjMatrix_apply, sum_smul_distAdjMatrix_apply hG.ediam_ne_top
    (fun i ↦ G.intersectionMatrix R i j), intersectionMatrix_apply,
    val_distRel_of_ediam_ne_top hG.ediam_ne_top]

/-- If `T u = θ u` for the intersection matrix `T`, then `ℓ_j = k_j u_j` satisfies `ℓ T = θ ℓ`:
weighting by the sphere sizes turns solutions of the right eigenvector equation of `T` into
solutions of the left one (the weighted vector `ℓ` vanishes when `u` does). -/
theorem sphereCount_mul_vecMul_intersectionMatrix_eq_smul [NonAssocSemiring R]
    {u : Fin (G.diam + 1) → R} {θ : R} (hu : G.intersectionMatrix R *ᵥ u = θ • u) :
    (fun j : Fin (G.diam + 1) ↦ (G.sphereCount j : R) * u j) ᵥ* G.intersectionMatrix R =
      θ • fun j : Fin (G.diam + 1) ↦ (G.sphereCount j : R) * u j := by
  ext j
  have h := congrFun hu j
  -- Products with natural numbers are written as `ℕ`-multiples, which associate and commute.
  simp only [mulVec, vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, intersectionMatrix_apply,
    ← nsmul_eq_mul, ← nsmul_eq_mul'] at h ⊢
  rw [mul_smul_comm, ← h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm, hG.sphereCount_mul_intersectionCount_comm]

end IsDistanceRegular

end SimpleGraph
