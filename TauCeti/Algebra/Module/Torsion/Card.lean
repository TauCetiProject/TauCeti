/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.GroupTheory.Index.Comap

/-!
# Counting torsion in a quotient

Let `H` be a subgroup of an additive commutative group `G`. The class of `x` in `G ⧸ H` is killed
by `n` exactly when `n • x ∈ H`, so the preimage in `G` of the `n`-torsion of `G ⧸ H` has
`#H · #(G ⧸ H)[n]` elements. If `H` is killed by `m`, that preimage lies in `G[m n]`, and if `H` is
the whole `m`-torsion `G[m]` it is equal to `G[m n]`.

## Main results

* `QuotientAddGroup.mk_mem_torsionBy_iff`: the class of `x` in `G ⧸ H` is `n`-torsion if and only if
  `n • x ∈ H`.
* `AddSubgroup.natCard_mul_natCard_torsionBy_quotient_le`: `#H · #(G ⧸ H)[n] ≤ #G[m n]` for
  `H ≤ G[m]`, when `G[m n]` is finite.
* `AddSubgroup.natCard_torsionBy_mul_natCard_torsionBy_quotient`:
  `#G[m] · #(G ⧸ G[m])[n] = #G[m n]`.
-/

public section

variable {G : Type*} [AddCommGroup G]

namespace QuotientAddGroup

/-- The class of `x` in `G ⧸ H` is killed by `n` if and only if `n • x ∈ H`. -/
theorem mk_mem_torsionBy_iff {H : AddSubgroup G} {n : ℤ} {x : G} :
    (x : G ⧸ H) ∈ AddSubgroup.torsionBy (G ⧸ H) n ↔ n • x ∈ H :=
  (Submodule.mem_torsionBy_iff _ _).trans <| by
    rw [← mk_zsmul, eq_zero_iff]

end QuotientAddGroup

namespace AddSubgroup

/-- If `H` is killed by `m`, an element killed by `n` modulo `H` is killed by `m * n`:
`#H · #(G ⧸ H)[n] ≤ #G[m n]`. -/
theorem natCard_mul_natCard_torsionBy_quotient_le {H : AddSubgroup G} {m n : ℤ}
    [Finite (torsionBy G (m * n))] (hH : H ≤ torsionBy G m) :
    Nat.card H * Nat.card (torsionBy (G ⧸ H) n) ≤ Nat.card (torsionBy G (m * n)) := by
  rw [← natCard_comap_mk']
  refine card_le_of_le fun x hx ↦ (Submodule.mem_torsionBy_iff _ _).2 ?_
  rw [mul_smul]
  exact (Submodule.mem_torsionBy_iff _ _).1 (hH (QuotientAddGroup.mk_mem_torsionBy_iff.1 hx))

/-- Modulo the whole `m`-torsion, the elements killed by `n` are the classes of the elements killed
by `m * n`: `#G[m] · #(G ⧸ G[m])[n] = #G[m n]`. -/
theorem natCard_torsionBy_mul_natCard_torsionBy_quotient (m n : ℤ) :
    Nat.card (torsionBy G m) * Nat.card (torsionBy (G ⧸ torsionBy G m) n) =
      Nat.card (torsionBy G (m * n)) := by
  rw [← natCard_comap_mk']
  congr 2
  ext x
  rw [mem_comap, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk_mem_torsionBy_iff]
  exact (Submodule.mem_torsionBy_iff _ _).trans <| by
    rw [← mul_smul]
    exact (Submodule.mem_torsionBy_iff _ _).symm

end AddSubgroup
