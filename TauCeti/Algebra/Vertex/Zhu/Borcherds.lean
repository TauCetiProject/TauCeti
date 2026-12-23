/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Residue
public import TauCeti.Algebra.Vertex.Borcherds.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Zhu's residues and the Borcherds identity

Let `A` be a formal vertex algebra and `u, v, w` states. For integers `α, β` and natural numbers
`k, l`, the Borcherds identity integrated against the test function
`(1 + z)^α (1 + w)^β (z - w)^{-k} w^{-l}` reads, after the substitution `z = w + z₀`,

```text
Res_w Res_{z₀} (1 + w + z₀)^α (1 + w)^β z₀^{-k} w^{-l} Y(Y(u, z₀) v, w) w
  = Res_z Res_w (1 + z)^α (1 + w)^β (z - w)^{-k} w^{-l} Y(u, z) Y(v, w) w
    - Res_w Res_z (1 + z)^α (1 + w)^β (-w + z)^{-k} w^{-l} Y(v, w) Y(u, z) w,
```

where `(z - w)^{-k}` is expanded in nonnegative powers of `w` and `(-w + z)^{-k}` in nonnegative
powers of `z`. Expanding `(1 + w + z₀)^α = ∑_j (α choose j) z₀^j (1 + w)^{α - j}` turns the left
side into a sum of Zhu's residues of the fields of the states `u₍ⱼ₋ₖ₎ v`, and the right side into
Zhu's residues of `Y(u, z)` with pole orders `k + j` and of `Y(v, w)` with pole orders `k + j + l`
(`TauCeti.FormalVertexAxioms.zhuResidue_borcherds`).

In a vertex operator algebra, where `α` and `β` are weights, this identity is the source of the
ideal laws and the associativity of Zhu's product modulo `O(V)`: apart from the term with `j = 0`
when `k = 1`, every residue on the right has pole order at least two relative to its weight, and
such residues lie in `O(V)`.

## Main results

* `TauCeti.FormalVertexAxioms.zhuResidue_borcherds`: the Borcherds identity in Zhu's residues.

## References

* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), 237–302, proofs of Lemma 2.1.3 and Theorem 2.1.1.
* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), 67–96, proof of Lemma 2.2.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The Chu–Vandermonde identity for Zhu's residues: if `Y₍ₙ₎ w = 0` for `n ≥ T`, then
`Res((1+z)^{γ+β} Y(z) w / z^l) = ∑_{p < P} ∑_{s < S} (γ choose p) (β choose s) Y₍ₚ₊ₛ₋ₗ₎ w` for all
`P, S ≥ T + l`. -/
private theorem zhuResidue_add_eq_sum_range_sum_range (γ β : ℤ) (l : ℕ) (Y : VertexOperator R V)
    (w : V) {T P S : ℕ} (hT : ∀ n : ℤ, (T : ℤ) ≤ n → (Y[[n]]) w = 0) (hP : T + l ≤ P)
    (hS : T + l ≤ S) :
    zhuResidue (γ + β) l Y w = ∑ p ∈ range P, ∑ s ∈ range S,
      (Ring.choose γ p * Ring.choose β s) • (Y[[(p : ℤ) + s - l]]) w := by
  set g : ℕ → ℕ → V := fun p s ↦ (Ring.choose γ p * Ring.choose β s) • (Y[[(p : ℤ) + s - l]]) w
  rw [Finset.Nat.sum_range_sum_range_eq_add g hP hS]
  have hzero : ∑ p ∈ range P, ∑ i ∈ range (S - (T + l - p)), g p (T + l - p + i) = 0 :=
    sum_eq_zero fun p _ ↦ sum_eq_zero fun i _ ↦ by
      simp only [g]
      rw [hT _ (by omega), smul_zero]
  rw [hzero, add_zero, ← Finset.Nat.sum_range_sum_antidiagonal g,
    zhuResidue_eq_sum_range (fun n hn ↦ hT n hn) le_rfl]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Ring.add_choose_eq t (Commute.all γ β), sum_smul]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  simp only [g]
  rw [← hij, Nat.cast_add]

/-- The left side of the Borcherds identity, summed against `(α choose m) (β choose s)`. -/
private theorem sum_range_sum_range_choose_smul_iterate (α β : ℤ) (l : ℕ) (Y : VertexOperator R V)
    (w : V) {T M j : ℕ} (hT : ∀ n : ℤ, (T : ℤ) ≤ n → (Y[[n]]) w = 0) (hM : T + l + j ≤ M) :
    ∑ m ∈ range M, ∑ s ∈ range M, (Ring.choose α m * Ring.choose β s * Ring.choose (m : ℤ) j) •
        (Y[[(m : ℤ) + ((s : ℤ) - l) - j]]) w =
      Ring.choose α j • zhuResidue (α + β - j) l Y w := by
  -- Reindex by `m = j + p`, using `(α choose m) (m choose j) = (α choose j) (α - j choose m - j)`.
  have hre (f : ℕ → V) : ∑ m ∈ range M, (Ring.choose α m * Ring.choose (m : ℤ) j) • f m =
      Ring.choose α j • ∑ p ∈ range (M - j), Ring.choose (α - j) p • f (j + p) := by
    rw [← Nat.add_sub_cancel' (by omega : j ≤ M), sum_range_add, Nat.add_sub_cancel_left]
    have hlow : ∑ m ∈ range j, (Ring.choose α m * Ring.choose (m : ℤ) j) • f m = 0 :=
      sum_eq_zero fun m hm ↦ by
        rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (mem_range.1 hm), Nat.cast_zero,
          mul_zero, zero_smul]
    rw [hlow, zero_add, smul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    have h := Ring.choose_smul_choose α (n := j + p) (k := j) (Nat.le_add_right j p)
    rw [Nat.add_sub_cancel_left, nsmul_eq_mul, mul_comm] at h
    rw [smul_smul, ← h, Ring.choose_natCast]
  calc ∑ m ∈ range M, ∑ s ∈ range M,
        (Ring.choose α m * Ring.choose β s * Ring.choose (m : ℤ) j) •
          (Y[[(m : ℤ) + ((s : ℤ) - l) - j]]) w
      = ∑ s ∈ range M, ∑ m ∈ range M, (Ring.choose α m * Ring.choose (m : ℤ) j) •
          (Ring.choose β s • (Y[[(m : ℤ) + ((s : ℤ) - l) - j]]) w) := by
        rw [sum_comm]
        exact sum_congr rfl fun s _ ↦ sum_congr rfl fun m _ ↦ by rw [smul_smul, mul_right_comm]
    _ = ∑ s ∈ range M, Ring.choose α j • ∑ p ∈ range (M - j), Ring.choose (α - j) p •
          (Ring.choose β s • (Y[[((j + p : ℕ) : ℤ) + ((s : ℤ) - l) - j]]) w) :=
        sum_congr rfl fun s _ ↦ hre _
    _ = Ring.choose α j • zhuResidue (α + β - j) l Y w := by
        rw [← smul_sum, sum_comm, show α + β - j = (α - j) + β by ring,
          zhuResidue_add_eq_sum_range_sum_range (α - j) β l Y w hT (P := M - j) (S := M)
            (by omega) (by omega)]
        refine congrArg _ (sum_congr rfl fun p _ ↦ sum_congr rfl fun s _ ↦ ?_)
        rw [smul_smul, show ((j + p : ℕ) : ℤ) + ((s : ℤ) - l) - j = p + s - l by push_cast; ring]

/-- The left side of the Borcherds identity, summed against `(α choose m) (β choose s)` and over
the states `j < J`. -/
private theorem sum_range_sum_range_choose_smul_sum_range (α β : ℤ) (l : ℕ)
    (Y : ℕ → VertexOperator R V) (w : V) {T M J : ℕ}
    (hT : ∀ j < J, ∀ n : ℤ, (T : ℤ) ≤ n → ((Y j)[[n]]) w = 0) (hM : T + l + J ≤ M) :
    ∑ m ∈ range M, ∑ s ∈ range M, (Ring.choose α m * Ring.choose β s) •
        ∑ j ∈ range J, Ring.choose (m : ℤ) j • ((Y j)[[(m : ℤ) + ((s : ℤ) - l) - j]]) w =
      ∑ j ∈ range J, Ring.choose α j • zhuResidue (α + β - j) l (Y j) w := by
  simp only [smul_sum, smul_smul]
  rw [sum_congr rfl fun m _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  exact sum_range_sum_range_choose_smul_iterate α β l (Y j) w (hT j (mem_range.1 hj))
    (by simp only [mem_range] at hj; omega)

/-- The right side of the Borcherds identity in Zhu's residues, expanded into modes and summed
over the exponents `m, s < M` first. -/
private theorem sum_range_smul_sub_eq_sum_range_sum_range (Yu Yv : VertexOperator R V) (w : V)
    (α β : ℤ) (k l K M : ℕ) :
    ∑ j ∈ range K, ((-1 : ℤ) ^ j * Ring.choose (-(k : ℤ)) j) •
      (∑ m ∈ range M, Ring.choose α m • (Yu[[(m : ℤ) - (k + j : ℕ)]])
          (∑ s ∈ range M, Ring.choose β s • (Yv[[(s : ℤ) + j - l]]) w) -
        (-1 : ℤ) ^ k • ∑ s ∈ range M, Ring.choose β s • (Yv[[(s : ℤ) - (k + j + l : ℕ)]])
            (∑ m ∈ range M, Ring.choose α m • (Yu[[(m : ℤ) + j]]) w)) =
      ∑ m ∈ range M, ∑ s ∈ range M, (Ring.choose α m * Ring.choose β s) •
        ∑ j ∈ range K, (-1 : ℤ) ^ j • Ring.choose (-(k : ℤ)) j •
          ((Yu[[(m : ℤ) + -(k : ℤ) - j]]) ((Yv[[(s : ℤ) - l + j]]) w) -
            Int.negOnePow (-(k : ℤ)) • (Yv[[-(k : ℤ) + ((s : ℤ) - l) - j]])
              ((Yu[[(m : ℤ) + j]]) w)) := by
  simp only [map_sum, map_zsmul, smul_sum, smul_sub, sum_sub_distrib, smul_smul]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [show (m : ℤ) - (k + j : ℕ) = (m : ℤ) + -(k : ℤ) - j by push_cast; ring,
      show (s : ℤ) + j - l = (s : ℤ) - l + j by ring]
    congr 1
    ring
  · rw [sum_comm, sum_congr rfl fun s _ ↦ sum_comm, sum_comm]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [Units.smul_def, Int.negOnePow_neg, Int.coe_negOnePow_natCast, smul_smul,
      show (s : ℤ) - (k + j + l : ℕ) = -(k : ℤ) + ((s : ℤ) - l) - j by push_cast; ring]
    congr 1
    ring

variable (A : FormalVertexAxioms R V)

/-- **The Borcherds identity in Zhu's residues.** For states `u, v, w`, integers `α, β` and natural
numbers `k, l`,
`∑_j (α choose j) Res_w ((1 + w)^{α + β - j} Y(u₍ⱼ₋ₖ₎ v, w) w / w^l)` equals
`∑_j (-1)^j (-k choose j) (Res_z ((1 + z)^α Y(u, z) X_j / z^{k + j}) -
(-1)^k Res_w ((1 + w)^β Y(v, w) Z_j / w^{k + j + l}))`, where
`X_j = ∑_s (β choose s) v₍ₛ₊ⱼ₋ₗ₎ w = Res_w ((1 + w)^β w^{j - l} Y(v, w) w)` and
`Z_j = ∑_m (α choose m) u₍ₘ₊ⱼ₎ w = Res_z ((1 + z)^α z^j Y(u, z) w)`. All sums are finite by
truncation. -/
theorem zhuResidue_borcherds [HasUniqueDiv V] (u v w : V) (α β : ℤ) (k l : ℕ) :
    ∑ᶠ j : ℕ, Ring.choose α j •
        zhuResidue (α + β - j) l (A.field (((A.field u)[[(j : ℤ) - k]]) v)) w =
      ∑ᶠ j : ℕ, ((-1 : ℤ) ^ j * Ring.choose (-(k : ℤ)) j) •
        (zhuResidue α (k + j) (A.field u)
            (∑ᶠ s : ℕ, Ring.choose β s • ((A.field v)[[(s : ℤ) + j - l]]) w) -
          (-1 : ℤ) ^ k • zhuResidue β (k + j + l) (A.field v)
            (∑ᶠ m : ℕ, Ring.choose α m • ((A.field u)[[(m : ℤ) + j]]) w)) := by
  -- Truncation bounds.
  obtain ⟨J, hJ⟩ := (A.field u).exists_forall_ncoeff_add_apply_eq_zero v (-k)
  obtain ⟨N₁, hN₁⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero w
  obtain ⟨N₂, hN₂⟩ := (A.field v).exists_forall_ncoeff_apply_eq_zero w
  set K₀ := N₁ + N₂ + l
  set X : ℕ → V := fun j ↦ ∑ᶠ s : ℕ, Ring.choose β s • ((A.field v)[[(s : ℤ) + j - l]]) w
  set Z : ℕ → V := fun j ↦ ∑ᶠ m : ℕ, Ring.choose α m • ((A.field u)[[(m : ℤ) + j]]) w
  obtain ⟨T, hT⟩ := VertexOperator.exists_forall_lt_ncoeff_apply_eq_zero
    (fun j ↦ A.field (((A.field u)[[-(k : ℤ) + j]]) v)) (fun _ ↦ w) J
  obtain ⟨B₁, hB₁⟩ := VertexOperator.exists_forall_lt_ncoeff_apply_eq_zero (fun _ ↦ A.field u) X K₀
  obtain ⟨B₂, hB₂⟩ := VertexOperator.exists_forall_lt_ncoeff_apply_eq_zero (fun _ ↦ A.field v) Z K₀
  set M := T + B₁ + B₂ + N₁ + N₂ + J + K₀ + k + l
  -- The inner residues as finite sums.
  have hX (j : ℕ) : X j = ∑ s ∈ range M, Ring.choose β s • ((A.field v)[[(s : ℤ) + j - l]]) w :=
    finsum_eq_sum_range_of_forall_eq_zero fun s hs ↦ by rw [hN₂ _ (by omega), smul_zero]
  have hZ (j : ℕ) : Z j = ∑ m ∈ range M, Ring.choose α m • ((A.field u)[[(m : ℤ) + j]]) w :=
    finsum_eq_sum_range_of_forall_eq_zero fun m hm ↦ by rw [hN₁ _ (by omega), smul_zero]
  -- Both sides as finite sums.
  have hL : ∑ᶠ j : ℕ, Ring.choose α j •
      zhuResidue (α + β - j) l (A.field (((A.field u)[[(j : ℤ) - k]]) v)) w =
      ∑ j ∈ range J, Ring.choose α j •
        zhuResidue (α + β - j) l (A.field (((A.field u)[[-(k : ℤ) + j]]) v)) w := by
    simp only [sub_eq_neg_add (_ : ℤ) (k : ℤ)]
    exact finsum_eq_sum_range_of_forall_eq_zero fun j hj ↦ by
      rw [hJ j hj, map_zero, map_zero, LinearMap.zero_apply, smul_zero]
  have hR : ∑ᶠ j : ℕ, ((-1 : ℤ) ^ j * Ring.choose (-(k : ℤ)) j) •
      (zhuResidue α (k + j) (A.field u) (X j) -
        (-1 : ℤ) ^ k • zhuResidue β (k + j + l) (A.field v) (Z j)) =
      ∑ j ∈ range K₀, ((-1 : ℤ) ^ j * Ring.choose (-(k : ℤ)) j) •
        (∑ m ∈ range M, Ring.choose α m • ((A.field u)[[(m : ℤ) - (k + j : ℕ)]])
            (∑ s ∈ range M, Ring.choose β s • ((A.field v)[[(s : ℤ) + j - l]]) w) -
          (-1 : ℤ) ^ k • ∑ s ∈ range M, Ring.choose β s •
            ((A.field v)[[(s : ℤ) - (k + j + l : ℕ)]])
              (∑ m ∈ range M, Ring.choose α m • ((A.field u)[[(m : ℤ) + j]]) w)) := by
    rw [finsum_eq_sum_range_of_forall_eq_zero (K := K₀) fun j hj ↦ ?_]
    · refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hj
      rw [zhuResidue_eq_sum_range (hB₁ j hj) (M := M) (by omega),
        zhuResidue_eq_sum_range (hB₂ j hj) (M := M) (by omega), hX, hZ]
    · have hXj : X j = 0 := finsum_eq_zero_of_forall_eq_zero fun s ↦ by
        rw [hN₂ _ (by omega), smul_zero]
      have hZj : Z j = 0 := finsum_eq_zero_of_forall_eq_zero fun m ↦ by
        rw [hN₁ _ (by omega), smul_zero]
      rw [hXj, hZj, map_zero, map_zero, smul_zero, sub_zero, smul_zero]
  -- Expand into modes and apply the Borcherds identity for each pair of exponents `(m, s - l)`.
  have hB (m s : ℕ) := A.borcherds u v w (m : ℤ) (-(k : ℤ)) ((s : ℤ) - l) (K := K₀) (L := J)
    (fun j hj ↦ hN₁ _ (by omega)) (fun j hj ↦ hN₂ _ (by omega)) (fun j hj ↦ hJ j hj)
  rw [hL, hR, sum_range_smul_sub_eq_sum_range_sum_range]
  simp only [hB]
  exact (sum_range_sum_range_choose_smul_sum_range α β l _ w hT (M := M) (by omega)).symm

end TauCeti.FormalVertexAxioms
