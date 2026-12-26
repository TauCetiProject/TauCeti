/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Counting torsion in a quotient

Let `N` be a submodule of a module `M` over a commutative ring. The class of `x` in `M ⧸ N` is
killed by `b` exactly when `b • x ∈ N`, so the preimage in `M` of the `b`-torsion of `M ⧸ N` has
`#N · #(M ⧸ N)[b]` elements (`Submodule.natCard_comap_mkQ`). If `N` is killed by `a`, that
preimage lies in `M[a b]`, and if `N` is the whole `a`-torsion `M[a]` it is equal to `M[a b]`.
The case of the ring `ℤ` is also stated for subgroups of an additive commutative group.

## Main results

* `Submodule.natCard_mul_natCard_torsionBy_quotient_le`: `#N · #(M ⧸ N)[b] ≤ #M[a b]` for
  `N ≤ M[a]`, when `M[a b]` is finite.
* `Submodule.natCard_torsionBy_mul_natCard_torsionBy_quotient`:
  `#M[a] · #(M ⧸ M[a])[b] = #M[a b]`.
* `AddSubgroup.natCard_mul_natCard_torsionBy_quotient_le`,
  `AddSubgroup.natCard_torsionBy_mul_natCard_torsionBy_quotient`: the same for subgroups of an
  additive commutative group and integers.
-/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `N` is killed by `a`, an element killed by `b` modulo `N` is killed by `a * b`:
`#N · #(M ⧸ N)[b] ≤ #M[a b]`. -/
theorem natCard_mul_natCard_torsionBy_quotient_le {N : Submodule R M} {a b : R}
    [Finite (torsionBy R M (a * b))] (hN : N ≤ torsionBy R M a) :
    Nat.card N * Nat.card (torsionBy R (M ⧸ N) b) ≤ Nat.card (torsionBy R M (a * b)) := by
  rw [← natCard_comap_mkQ]
  refine Nat.card_mono (Set.toFinite (torsionBy R M (a * b) : Set M)) fun x hx ↦
    (mem_torsionBy_iff _ _).2 ?_
  rw [mul_smul]
  exact (mem_torsionBy_iff _ _).1 (hN (Quotient.mk_mem_torsionBy_iff.1 hx))

/-- Modulo the whole `a`-torsion, the elements killed by `b` are the classes of the elements killed
by `a * b`: `#M[a] · #(M ⧸ M[a])[b] = #M[a b]`. -/
theorem natCard_torsionBy_mul_natCard_torsionBy_quotient (a b : R) :
    Nat.card (torsionBy R M a) * Nat.card (torsionBy R (M ⧸ torsionBy R M a) b) =
      Nat.card (torsionBy R M (a * b)) := by
  rw [← natCard_comap_mkQ]
  congr 2
  ext x
  rw [mem_comap, mkQ_apply, Quotient.mk_mem_torsionBy_iff, mem_torsionBy_iff, mem_torsionBy_iff,
    mul_smul]

end Submodule

namespace AddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- If `H` is killed by `m`, an element killed by `n` modulo `H` is killed by `m * n`:
`#H · #(G ⧸ H)[n] ≤ #G[m n]`. -/
theorem natCard_mul_natCard_torsionBy_quotient_le {H : AddSubgroup G} {m n : ℤ}
    [Finite (torsionBy G (m * n))] (hH : H ≤ torsionBy G m) :
    Nat.card H * Nat.card (torsionBy (G ⧸ H) n) ≤ Nat.card (torsionBy G (m * n)) :=
  -- This is the submodule statement for `R = ℤ` and `N = H.toIntSubmodule`, by definitional
  -- unfolding. `AddSubgroup.torsionBy G k` is defined as
  -- `(Submodule.torsionBy ℤ G k).toAddSubgroup`, which has the same elements; this is also what
  -- lets the `Finite` instance below be reused as is. `G ⧸ H.toIntSubmodule` is defined as the
  -- quotient `G ⧸ H`, and on it the `ℤ`-action of `Submodule.Quotient.module` agrees
  -- definitionally with that of `AddCommGroup.toIntModule`, so the two `n`-torsion subgroups of
  -- the quotient coincide.
  have : Finite (Submodule.torsionBy ℤ G (m * n)) := ‹Finite (torsionBy G (m * n))›
  Submodule.natCard_mul_natCard_torsionBy_quotient_le (N := H.toIntSubmodule) hH

/-- Modulo the whole `m`-torsion, the elements killed by `n` are the classes of the elements killed
by `m * n`: `#G[m] · #(G ⧸ G[m])[n] = #G[m n]`. -/
theorem natCard_torsionBy_mul_natCard_torsionBy_quotient (m n : ℤ) :
    Nat.card (torsionBy G m) * Nat.card (torsionBy (G ⧸ torsionBy G m) n) =
      Nat.card (torsionBy G (m * n)) :=
  -- The submodule statement for `R = ℤ`, by the definitional unfoldings explained in the proof of
  -- `natCard_mul_natCard_torsionBy_quotient_le`, with `N = Submodule.torsionBy ℤ G m`.
  Submodule.natCard_torsionBy_mul_natCard_torsionBy_quotient (R := ℤ) (M := G) m n

end AddSubgroup
