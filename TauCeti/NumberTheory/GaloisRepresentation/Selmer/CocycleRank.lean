/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
import TauCeti.Algebra.BigOperators.Finset.DoubleCount
import TauCeti.LinearAlgebra.Dimension.Free

/-!
# From a rank formula over `ℤ_ℓ` to a rank formula over the coefficient ring

For a crystalline lattice over a coefficient ring `O`, the rank formula for the crystalline cocycles
of the underlying `ℤ_ℓ`-lattice counts negative Hodge–Tate jumps at the embeddings of `O`.
`TauCeti.finrank_eq_add_sum_of_bijective` turns such a formula into one for the `O`-rank, which
counts the negative jumps at the embeddings of a CM field `E` instead. The statement is
module-theoretic, over any extension `R → O` of commutative rings with `O` free over `R`.

In the motivating case the data have the following meaning.

* `R = ℤ_ℓ`, `M` is the lattice and `Z` is its module of crystalline cocycles.
* `G` is the Galois group of `ℚ_ℓ`, `Φ_O` is the set of embeddings of `O`, and `Φ_E` is the set of
  embeddings of `E` seen by the place at which the lattice lives.
* `u : G → Φ_O` and `v : G → Φ_E` move fixed embeddings by the elements of `G`, and `s` and `r`
  choose Galois elements for the embeddings. The bijectivity conditions say that translating
  these choices by any `g` runs again through every embedding exactly once.
* `K φ` and `J σ` are the numbers of negative jumps of the lattice at the embeddings `φ` and `σ`.
  The condition `K (u g) = J (v g)` says that the jumps at the embedding of `O` given by `g` are
  those prescribed at the embedding of `E` given by `g`.

## Provenance

Adapted from `New.Selmer.finrank_crysCocycles_eq_add_neg_jumps` in
`grh/src/New/Congruences/LocalLoss/CrystallineCocycles.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from the extension `ℤ_ℓ → O` and the
crystalline cocycle module to an arbitrary free extension `R → O` of commutative rings and free
`O`-modules, and from counts of negative jumps to arbitrary families of natural numbers.
-/

public section

namespace TauCeti

/-- **Dividing a rank formula by the rank of the coefficient ring.** Let `O` be free over `R`, and
let `M` and `Z` be free `O`-modules. Suppose maps `u : G → Φ_O` and `v : G → Φ_E` admit
`s : Φ_O → G` and `r : Φ_E → G` such that `φ ↦ u (g * s φ)` and `σ ↦ v (r σ * g)` are bijective for
every `g`, and let `K : Φ_O → ℕ` and `J : Φ_E → ℕ` satisfy `K (u g) = J (v g)` for every `g`. If
`Φ_O` has cardinality `finrank R O` and `finrank R Z = finrank R M + card Φ_E * ∑ φ, K φ`, then
`finrank O Z = finrank O M + ∑ σ, J σ`. -/
theorem finrank_eq_add_sum_of_bijective
    {R O M Z G Φ_O Φ_E : Type*} [CommRing R] [CommRing O] [Module R O] [Module.Free R O]
    [AddCommGroup M] [Module R M] [Module O M] [IsScalarTower R O M] [Module.Free O M]
    [AddCommGroup Z] [Module R Z] [Module O Z] [IsScalarTower R O Z] [Module.Free O Z]
    [Mul G] [Nonempty G] [Fintype Φ_O] [Fintype Φ_E]
    (hcard : Fintype.card Φ_O = Module.finrank R O)
    {u : G → Φ_O} {v : G → Φ_E} {s : Φ_O → G} {r : Φ_E → G}
    (hu : ∀ g, Function.Bijective fun φ ↦ u (g * s φ))
    (hv : ∀ g, Function.Bijective fun σ ↦ v (r σ * g))
    {K : Φ_O → ℕ} {J : Φ_E → ℕ} (hKJ : ∀ g, K (u g) = J (v g))
    (hZ : Module.finrank R Z = Module.finrank R M + Fintype.card Φ_E * ∑ φ, K φ) :
    Module.finrank O Z = Module.finrank O M + ∑ σ, J σ := by
  have hpos : 0 < Module.finrank R O :=
    hcard ▸ Fintype.card_pos_iff.2 ⟨u (Classical.arbitrary G)⟩
  have hsum : Fintype.card Φ_E * ∑ φ, K φ = Fintype.card Φ_O * ∑ σ, J σ :=
    Fintype.card_nsmul_sum_eq_card_nsmul_sum_of_bijective (fun σ ↦ hu (r σ)) (fun φ ↦ hv (s φ))
      fun σ φ ↦ hKJ (r σ * s φ)
  refine Nat.mul_left_cancel hpos ?_
  rw [mul_add, Module.finrank_mul_finrank_of_commRing R O Z,
    Module.finrank_mul_finrank_of_commRing R O M, hZ, hsum, hcard]

end TauCeti
