/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FermatFiber.SkeletonJoin
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Connectivity
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Connectivity of Fermat fibres and of their loop spaces

For a family of positive exponents `k : Fin n → ℕ`, the Fermat fibre
`X = {z ∈ ℂⁿ | ∑ᵢ zᵢ ^ kᵢ = 1}` is homotopy equivalent to the join of the finite groups `μ_{kᵢ}`
of roots of unity (`TauCeti.fermatFiberHomotopyEquivJoin`), and the join of `n` nonempty finite
sets is `(n - 2)`-connected. Hence `X` is `(n - 2)`-connected: it is path connected for `n ≥ 2`,
and `πⱼ(X, x)` vanishes for `j + 2 ≤ n` at every base point `x`.

Through the loop-space shift `π_i(Ω^ m X) ≅ π_(i + m)(X)`, this makes the space `Ω^ m X` of
`m`-dimensional generalized loops simply connected as soon as `m + 3 ≤ n`, since then both
`π_m(X)` and `π_(m + 1)(X)` vanish. For `m = 2` and `n ≥ 5` this is the simple connectivity of
the double loop space of a Fermat fibre, whose rational cohomology is computed by the double-loop
Betti series of a bouquet of spheres of dimension `n - 1 ≥ 4`. The bound is sharp: for `n = 4`
and every `kᵢ = 2` the fibre is homotopy equivalent to `S³`, so the fundamental group of its
double loop space is `π₃(S³) ≅ ℤ`.

## Main results

* `TauCeti.pathConnectedSpace_fermatFiber`: a Fermat fibre in at least two variables is path
  connected.
* `TauCeti.subsingleton_homotopyGroup_fermatFiber`: a Fermat fibre in `n` variables has trivial
  `πⱼ` for `j + 2 ≤ n`, at every base point.
* `TauCeti.simplyConnectedSpace_genLoop_fermatFiber`: the space of `m`-dimensional generalized
  loops in a Fermat fibre in `n ≥ m + 3` variables is simply connected, at every base point; in
  particular its double loop space is simply connected for `n ≥ 5`.

## References

* F. Pham, *Formules de Picard–Lefschetz généralisées et ramification des intégrales*,
  Bull. Soc. Math. France **93** (1965), 333–367, Part I, §2.
-/

public section

open scoped Topology Topology.Homotopy

namespace TauCeti

variable {n : ℕ} {k : Fin n → ℕ}

/-- **A Fermat fibre in at least two variables is path connected.** For positive exponents
`kᵢ` and `n ≥ 2`, the fibre `{z ∈ ℂⁿ | ∑ᵢ zᵢ ^ kᵢ = 1}` is path connected, being homotopy
equivalent to the join of the `n` nonempty finite groups `μ_{kᵢ}`. -/
theorem pathConnectedSpace_fermatFiber (hk : ∀ i, k i ≠ 0) (hn : 2 ≤ n) :
    PathConnectedSpace (fermatFiber k) :=
  have (i : Fin n) : NeZero (k i) := ⟨hk i⟩
  have := pathConnectedSpace_realization_indexedJoin_of_two_le_card
    (A := fun i : Fin n => rootsOfUnity (k i) ℂ) (hn.trans_eq (Nat.card_fin n).symm)
  (fermatFiberHomotopyEquivJoin k hk).symm.pathConnectedSpace

/-- **A Fermat fibre in `n` variables is `(n - 2)`-connected.** For positive exponents `kᵢ`, the
homotopy group `πⱼ(X, x)` of the fibre `X = {z ∈ ℂⁿ | ∑ᵢ zᵢ ^ kᵢ = 1}` is trivial at every base
point `x`, where `j = Nat.card N` satisfies `j + 2 ≤ n`. For an infinite index type `N` the
cardinality `Nat.card N` is `0`, and the homotopy set is trivial anyway. -/
theorem subsingleton_homotopyGroup_fermatFiber (hk : ∀ i, k i ≠ 0) {N : Type*}
    (hN : Nat.card N + 2 ≤ n) (x : fermatFiber k) :
    Subsingleton (HomotopyGroup N (fermatFiber k) x) := by
  by_cases hfin : Finite N
  · have (i : Fin n) : NeZero (k i) := ⟨hk i⟩
    have := subsingleton_homotopyGroup_realization_indexedJoin_of_card_add_two_le
      (A := fun i : Fin n => rootsOfUnity (k i) ℂ) (hN.trans_eq (Nat.card_fin n).symm)
      ((fermatFiberHomotopyEquivJoin k hk).toFun x)
    exact (HomotopyGroup.equivOfHomotopyEquiv (fermatFiberHomotopyEquivJoin k hk) x).subsingleton
  · -- for an infinite index type every homotopy set is trivial
    have := not_finite_iff_infinite.1 hfin
    infer_instance

/-- **Loop spaces of Fermat fibres are simply connected in a range.** For positive exponents
`kᵢ` and `m + 3 ≤ n`, the space `Ω^ m X` of `m`-dimensional generalized loops in the Fermat fibre
`X = {z ∈ ℂⁿ | ∑ᵢ zᵢ ^ kᵢ = 1}`, based at any point `y` of `X`, is simply connected: its path
components and its fundamental group are `π_m(X, y)` and `π_(m + 1)(X, y)`, which vanish because
`X` is `(n - 2)`-connected.

For `m = 2` this says that for `n ≥ 5` the double loop space `Ω² X` is connected and simply
connected. The bound `m + 3 ≤ n` cannot be weakened: for `n = 4` and every `kᵢ = 2` the fibre is
homotopy equivalent to `S³`, and the fundamental group of `Ω² S³` is `π₃(S³) ≅ ℤ`. -/
theorem simplyConnectedSpace_genLoop_fermatFiber (hk : ∀ i, k i ≠ 0) {m : ℕ} (hmn : m + 3 ≤ n)
    (y : fermatFiber k) :
    SimplyConnectedSpace (Ω^ (Fin m) (fermatFiber k) y) :=
  (simplyConnectedSpace_genLoop_iff m y).2
    ⟨subsingleton_homotopyGroup_fermatFiber hk (by rw [Nat.card_fin]; omega) y,
      subsingleton_homotopyGroup_fermatFiber hk (by rw [Nat.card_fin]; omega) y⟩

end TauCeti
