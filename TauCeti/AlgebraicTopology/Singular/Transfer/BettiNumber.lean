/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree

/-!
# Betti numbers of finite covers

If every fibre of a covering map `p : X → Y` has `d` points and `d` is nonzero in a division ring `k`,
then the homological transfer is injective (`IsCoveringMap.injective_homologyMap_singularTransfer`).
Consequently the `n`-th Betti number of the base is at most that of the cover whenever the latter
is finite-dimensional. Vanishing Betti numbers descend under the same finite-dimensionality
hypothesis on the degree-`n` homology of the cover. No
connectedness, regularity or deck action is assumed.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.G, pp. 321–322.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

universe u

namespace IsCoveringMap

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
  {k : Type u} [DivisionRing k]

/-- **A finite cover has at least the Betti numbers of its base.** If every fibre of the covering
has `d` points with `d` nonzero in `k`, and the degree-`n` homology of the cover is
finite-dimensional, then `bₙ(Y; k) ≤ bₙ(X; k)`. -/
theorem bettiNumber_le (hp : IsCoveringMap p) {d : ℕ} (hd : ∀ y, Nat.card ↥(p ⁻¹' {y}) = d)
    (hdne : (d : k) ≠ 0) (n : ℕ)
    [hX : Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj (TopCat.of X))] :
    bettiNumber k Y n ≤ bettiNumber k X n := by
  let q : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom ⟨p, hp.continuous⟩
  have hq : IsCoveringMap q := hp
  rw [singularHomologyFunctor_obj_obj_eq_toSSet_homology] at hX
  rw [bettiNumber_def, bettiNumber_def, singularHomologyFunctor_obj_obj_eq_toSSet_homology,
    singularHomologyFunctor_obj_obj_eq_toSSet_homology]
  exact LinearMap.finrank_le_finrank_of_injective
    (hq.injective_homologyMap_singularTransfer hd hdne n)

/-- **Vanishing Betti numbers descend through a finite cover.** If every fibre of the covering has
`d` points with `d` nonzero in `k`, and `Hₙ(X; k)` is finite-dimensional, then
`bₙ(X; k) = 0` implies `bₙ(Y; k) = 0`. -/
theorem bettiNumber_eq_zero (hp : IsCoveringMap p) {d : ℕ} (hd : ∀ y, Nat.card ↥(p ⁻¹' {y}) = d)
    (hdne : (d : k) ≠ 0) {n : ℕ}
    [Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj (TopCat.of X))]
    (hX : bettiNumber k X n = 0) : bettiNumber k Y n = 0 :=
  Nat.eq_zero_of_le_zero (hX ▸ hp.bettiNumber_le hd hdne n)

end IsCoveringMap
