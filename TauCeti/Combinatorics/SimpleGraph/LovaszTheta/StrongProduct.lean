/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
public import TauCeti.Combinatorics.SimpleGraph.StrongProduct

import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Matrix.Order
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThreeForms

/-!
# The Lovász theta function of a strong product

The Lovász theta function is multiplicative for the strong product of finite simple graphs:
`ϑ(G ⊠ H) = ϑ(G) ϑ(H)`, and so `ϑ(G^⊠k) = ϑ(G)^k` for the strong powers.

The lower bound comes from the semidefinite form of `ϑ`: for maximizers `B` of `G` and `B'` of
`H`, the Kronecker product `B ⊗ₖ B'` is positive semidefinite, has trace `1` and entry sum
`ϑ(G) ϑ(H)`, and vanishes on the edges of `G ⊠ H`. The upper bound comes from the orthonormal
representation form: the tensor products `u i ⊗ₜ v k` of optimal orthonormal representations of
`G` and `H`, with the handle `c ⊗ₜ d`, form an orthonormal representation of `G ⊠ H` that
certifies the bound `ϑ(G) ϑ(H)`. If a vertex type is empty, both sides are `0`.

## Main statements

* `SimpleGraph.lovaszTheta_strongProd_le`, `SimpleGraph.lovaszTheta_mul_le_lovaszTheta_strongProd`:
  the upper and the lower bound.
* `SimpleGraph.lovaszTheta_strongProd`: `ϑ(G ⊠ H) = ϑ(G) ϑ(H)`.
* `SimpleGraph.lovaszTheta_strongPow`: `ϑ(G^⊠k) = ϑ(G)^k` for every `k`, including `k = 0`.

## References

* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §20, Lemma (20.5)
  and (20.6) to (20.8), p. 22.
-/

public section

open Matrix
open scoped InnerProductSpace TensorProduct Kronecker

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- **Upper bound for the strong product**: `ϑ(G ⊠ H) ≤ ϑ(G) ϑ(H)`. The tensor products
`u i ⊗ₜ v k` of optimal orthonormal representations of `G` and `H`, with the handle `c ⊗ₜ d`,
form an orthonormal representation of `G ⊠ H` that certifies the bound. -/
theorem lovaszTheta_strongProd_le (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).lovaszTheta ≤ G.lovaszTheta * H.lovaszTheta := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  rcases isEmpty_or_nonempty W with hW | hW
  · simp
  obtain ⟨N, u, c, hc, hu, huG, hcu⟩ := G.exists_orthonormalRepresentation_lovaszTheta
  obtain ⟨M, v, d, hd, hv, hvH, hdv⟩ := H.exists_orthonormalRepresentation_lovaszTheta
  refine (G ⊠ H).lovaszTheta_le_of_orthonormalRepresentation
    (u := fun x ↦ u x.1 ⊗ₜ[ℝ] v x.2) (c := c ⊗ₜ[ℝ] d) (fun x ↦ by simp [hu, hv]) ?_
    (by simp [hc, hd]) fun x ↦ le_of_eq ?_
  · rintro ⟨i, k⟩ ⟨j, l⟩ hne hadj
    rw [TensorProduct.inner_tmul]
    by_cases hij : i = j ∨ G.Adj i j
    · -- The first coordinates are equal or adjacent, so the second ones are neither.
      have hkl : ¬(k = l ∨ H.Adj k l) := fun hkl ↦ hadj (strongProd_adj.2 ⟨hne, hij, hkl⟩)
      rw [not_or] at hkl
      rw [hvH k l hkl.1 hkl.2, mul_zero]
    · rw [not_or] at hij
      rw [huG i j hij.1 hij.2, zero_mul]
  · rw [TensorProduct.inner_tmul, mul_pow, mul_mul_mul_comm, hcu, hdv, one_mul]

/-- **Lower bound for the strong product**: `ϑ(G) ϑ(H) ≤ ϑ(G ⊠ H)`. The Kronecker product of
maximizers `B` of `G` and `B'` of `H` of the semidefinite form is admissible for `G ⊠ H`, and its
entry sum is `ϑ(G) ϑ(H)`. -/
theorem lovaszTheta_mul_le_lovaszTheta_strongProd (G : SimpleGraph V) (H : SimpleGraph W) :
    G.lovaszTheta * H.lovaszTheta ≤ (G ⊠ H).lovaszTheta := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  rcases isEmpty_or_nonempty W with hW | hW
  · simp
  obtain ⟨B, hB, htr, hBG, hsum⟩ := (isGreatest_lovaszTheta G).1
  obtain ⟨B', hB', htr', hBH, hsum'⟩ := (isGreatest_lovaszTheta H).1
  have hK : ∑ x : V × W, ∑ y : V × W, (B ⊗ₖ B') x y =
      (∑ i, ∑ j, B i j) * ∑ k, ∑ l, B' k l := by
    simp only [Fintype.sum_prod_type, kronecker_apply, Finset.sum_mul_sum]
  rw [← hsum, ← hsum', ← hK]
  refine sum_le_lovaszTheta (hB.kronecker hB') (by rw [trace_kronecker, htr, htr', mul_one]) ?_
  rintro ⟨i, k⟩ ⟨j, l⟩ hadj
  obtain ⟨hne, hij, hkl⟩ := strongProd_adj.1 hadj
  rw [kronecker_apply]
  by_cases hG : G.Adj i j
  · rw [hBG i j hG, zero_mul]
  · -- The first coordinates are equal, so the second ones are distinct and adjacent.
    have hij : i = j := hij.resolve_right hG
    subst hij
    rw [hBH k l (hkl.resolve_left fun h ↦ hne (congrArg (Prod.mk i) h)), mul_zero]

/-- **Lovász's multiplicativity.** The Lovász theta function of the strong product is the
product of the theta functions: `ϑ(G ⊠ H) = ϑ(G) ϑ(H)`. -/
theorem lovaszTheta_strongProd (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).lovaszTheta = G.lovaszTheta * H.lovaszTheta :=
  (lovaszTheta_strongProd_le G H).antisymm (lovaszTheta_mul_le_lovaszTheta_strongProd G H)

/-- The Lovász theta function of the `k`-th strong power is the `k`-th power:
`ϑ(G^⊠k) = ϑ(G)^k`, for every `k` including `0`. -/
theorem lovaszTheta_strongPow (G : SimpleGraph V) (k : ℕ) :
    (G.strongPow k).lovaszTheta = G.lovaszTheta ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(G.strongPowSuccIso k).lovaszTheta_eq, lovaszTheta_strongProd, ih, pow_succ]

end SimpleGraph
