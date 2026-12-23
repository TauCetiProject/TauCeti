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
import TauCeti.Algebra.Vertex.Truncation
import TauCeti.RingTheory.Binomial.Convolution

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

In a vertex operator algebra this identity, applied with `α = wt u` and `β = wt v + k - 1`, is the
source of the ideal laws and the associativity of Zhu's product modulo `O(V)`. There the residue
of a homogeneous state of weight `d` with exponent `d + n` and pole order `m + 2` lies in `O(V)`
whenever `n ≤ m`. For `k, l ≥ 1` this covers every residue on the right except the `Y(u, z)`
residue with `j = 0` when `k = 1`.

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

/-- The left side of the Borcherds identity, summed against `(α choose m) (β choose s)`. -/
private theorem sum_range_sum_range_choose_smul_iterate (α β : ℤ) (l : ℕ) (Y : VertexOperator R V)
    (w : V) {T M j : ℕ} (hT : ∀ n : ℤ, (T : ℤ) ≤ n → (Y[[n]]) w = 0) (hM : T + l + j ≤ M) :
    ∑ m ∈ range M, ∑ s ∈ range M, (Ring.choose α m * Ring.choose β s * Ring.choose (m : ℤ) j) •
        (Y[[(m : ℤ) + ((s : ℤ) - l) - j]]) w =
      Ring.choose α j • zhuResidue (α + β - j) l Y w := by
  set g : ℕ → ℕ → V := fun m s ↦ (Ring.choose α m * Ring.choose β s * Ring.choose (m : ℤ) j) •
    (Y[[(m : ℤ) + ((s : ℤ) - l) - j]]) w
  -- By truncation, only the antidiagonals `m + s < j + (T + l)` contribute.
  rw [Finset.Nat.sum_range_sum_range_eq_add g (L := j + (T + l)) (by omega) (by omega)]
  have hzero : ∑ m ∈ range M, ∑ i ∈ range (M - (j + (T + l) - m)), g m (j + (T + l) - m + i) = 0 :=
    sum_eq_zero fun m _ ↦ sum_eq_zero fun i _ ↦ by
      simp only [g]
      rw [hT _ (by omega), smul_zero]
  rw [hzero, add_zero, ← Finset.Nat.sum_range_sum_antidiagonal g, sum_range_add,
    zhuResidue_eq_sum_range hT le_rfl, smul_sum]
  -- On each antidiagonal `m + s = n` the mode is constant, and the coefficients add up by the
  -- subset-weighted Vandermonde identity.
  have hdiag (n : ℕ) : ∑ p ∈ antidiagonal n, g p.1 p.2 =
      (∑ p ∈ antidiagonal n, Ring.choose α p.1 * Ring.choose β p.2 * Ring.choose (p.1 : ℤ) j) •
        (Y[[(n : ℤ) - l - j]]) w := by
    rw [sum_smul]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    simp only [g]
    rw [show (p.1 : ℤ) + ((p.2 : ℤ) - l) - j = (n : ℤ) - l - j by rw [← hp]; push_cast; ring]
  rw [sum_eq_zero fun n hn ↦ ?_, zero_add]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [hdiag, TauCeti.Ring.sum_antidiagonal_choose_mul_choose_mul_choose α β _ j (by omega),
      Nat.add_sub_cancel_left, smul_smul,
      show ((j + i : ℕ) : ℤ) - l - j = (i : ℤ) - l by push_cast; ring]
  · rw [hdiag, sum_eq_zero fun p hp ↦ ?_, zero_smul]
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by rw [mem_range] at hn; omega),
      Nat.cast_zero, mul_zero]

/-- The left side of the Borcherds identity, summed against `(α choose m) (β choose s)` and over
the states `j < J`. -/
private theorem sum_range_sum_range_choose_smul_sum_range (α β : ℤ) (l : ℕ)
    (Y : ℕ → VertexOperator R V) (w : V) {T M J : ℕ}
    (hT : ∀ j ∈ range J, ∀ n : ℤ, (T : ℤ) ≤ n → ((Y j)[[n]]) w = 0) (hM : T + l + J ≤ M) :
    ∑ m ∈ range M, ∑ s ∈ range M, (Ring.choose α m * Ring.choose β s) •
        ∑ j ∈ range J, Ring.choose (m : ℤ) j • ((Y j)[[(m : ℤ) + ((s : ℤ) - l) - j]]) w =
      ∑ j ∈ range J, Ring.choose α j • zhuResidue (α + β - j) l (Y j) w := by
  simp only [smul_sum, smul_smul]
  rw [sum_congr rfl fun m _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  exact sum_range_sum_range_choose_smul_iterate α β l (Y j) w (hT j hj)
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

end TauCeti.FormalVertexAxioms

namespace VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The `j`-th summand on the right side of the Borcherds identity in Zhu's residues
(`TauCeti.FormalVertexAxioms.zhuResidue_borcherds`) vanishes once `j ≥ N₁` and `j ≥ N₂ + l`,
where `Yu` and `Yv` kill `w` in all modes from `N₁` and `N₂` on: then both inner residues are
`0`. -/
theorem zhuResidue_borcherds_summand_eq_zero {Yu Yv : VertexOperator R V} {w : V} {N₁ N₂ : ℕ}
    (hN₁ : ∀ n : ℤ, (N₁ : ℤ) ≤ n → (Yu[[n]]) w = 0)
    (hN₂ : ∀ n : ℤ, (N₂ : ℤ) ≤ n → (Yv[[n]]) w = 0) (α β : ℤ) (k l : ℕ) {j : ℕ}
    (hj₁ : N₁ ≤ j) (hj₂ : N₂ + l ≤ j) :
    ((-1 : ℤ) ^ j * Ring.choose (-(k : ℤ)) j) •
      (zhuResidue α (k + j) Yu (∑ᶠ s : ℕ, Ring.choose β s • (Yv[[(s : ℤ) + j - l]]) w) -
        (-1 : ℤ) ^ k • zhuResidue β (k + j + l) Yv
          (∑ᶠ m : ℕ, Ring.choose α m • (Yu[[(m : ℤ) + j]]) w)) = 0 := by
  have hX : ∑ᶠ s : ℕ, Ring.choose β s • (Yv[[(s : ℤ) + j - l]]) w = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun s ↦ by rw [hN₂ _ (by omega), smul_zero]
  have hZ : ∑ᶠ m : ℕ, Ring.choose α m • (Yu[[(m : ℤ) + j]]) w = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun m ↦ by rw [hN₁ _ (by omega), smul_zero]
  rw [hX, hZ, map_zero, map_zero, smul_zero, sub_zero, smul_zero]

end VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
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
  obtain ⟨T, hT⟩ := A.exists_product_cutoff_finset (range J)
    (fun j ↦ ((A.field u)[[-(k : ℤ) + j]]) v) (fun _ ↦ w)
  obtain ⟨B₁, hB₁⟩ := A.exists_product_cutoff_finset (range K₀) (fun _ ↦ u) X
  obtain ⟨B₂, hB₂⟩ := A.exists_product_cutoff_finset (range K₀) (fun _ ↦ v) Z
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
      have hj' := mem_range.1 hj
      rw [zhuResidue_eq_sum_range (hB₁ j hj) (M := M) (by omega),
        zhuResidue_eq_sum_range (hB₂ j hj) (M := M) (by omega), hX, hZ]
    · exact zhuResidue_borcherds_summand_eq_zero hN₁ hN₂ α β k l (by omega) (by omega)
  -- Expand into modes and apply the Borcherds identity for each pair of exponents `(m, s - l)`.
  have hB (m s : ℕ) := A.borcherds u v w (m : ℤ) (-(k : ℤ)) ((s : ℤ) - l) (K := K₀) (L := J)
    (fun j hj ↦ hN₁ _ (by omega)) (fun j hj ↦ hN₂ _ (by omega)) (fun j hj ↦ hJ j hj)
  rw [hL, hR, sum_range_smul_sub_eq_sum_range_sum_range]
  simp only [hB]
  exact (sum_range_sum_range_choose_smul_sum_range α β l _ w hT (M := M) (by omega)).symm

end TauCeti.FormalVertexAxioms
