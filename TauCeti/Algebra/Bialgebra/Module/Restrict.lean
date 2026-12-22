/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Hom
public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.TensorProduct.Module.PairAction

/-!
# Restriction of the coproduct action along a coalgebra map

Let `H` and `K` be bialgebras that act on `M` and on `N`, and let `π : H → K` be a coalgebra map
such that `h` acts on both modules as `π h` does. Then `h` acts on `M ⊗ N` through the coproduct of
`H` as `π h` does through the coproduct of `K`. The map `π` need not be multiplicative.

## Main results

* `CoalgHom.tensorAction_map`: restriction of the coproduct action along a coalgebra map.
-/

public section

namespace TauCeti.BialgebraModule

variable {R H K M N : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring K] [Bialgebra R K]
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M] [Module K M]
  [IsScalarTower R K M]
  [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N] [Module K N]
  [IsScalarTower R K N]

/-- If `H` acts on `M` and on `N` through a coalgebra map `π : H → K`, then `h : H` acts on `M ⊗ N`
as `π h` does. -/
theorem _root_.CoalgHom.tensorAction_map (π : H →ₗc[R] K)
    (hM : ∀ (h : H) (m : M), π h • m = h • m) (hN : ∀ (h : H) (n : N), π h • n = h • n) (h : H) :
    tensorAction R K M N (π h) = tensorAction R H M N h := by
  refine LinearMap.ext fun x => ?_
  rw [tensorAction_apply, tensorAction_apply, ← CoalgHomClass.map_comp_comul_apply π h,
    tensorPairAction_map R (f := (π : H →ₗ[R] K)) (g := (π : H →ₗ[R] K)) hM hN]

end TauCeti.BialgebraModule
