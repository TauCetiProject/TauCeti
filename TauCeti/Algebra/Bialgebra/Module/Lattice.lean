/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct.Bilinear
import TauCeti.Algebra.Module.Submodule.Bilinear

/-!
# Lattices in tensor products of modules over a bialgebra

Let `H` be a bialgebra over a commutative semiring `R`, and let `O` be a commutative semiring with
an algebra map `O → R`. For `H`-modules `M` and `N` with `O`-submodules `L` and `L'`, the `O`-span
of the vectors `x ⊗ y` with `x ∈ L` and `y ∈ L'` is an `O`-submodule of the `H`-module `M ⊗ N`. It
is `Submodule.map₂ f L L'`, where `f` is the bilinear map `TauCeti.BialgebraModule.Tensor.mk` with
scalars restricted to `O`; the action of `O` on `M ⊗ N` is the one along `O → R`, from the scope
`TauCeti.BialgebraModule.Tensor.RestrictScalars`. This file shows that the associativity equivalence
of `H`-modules respects these submodules. No submodule has to be stable under `H`.

For the quantized enveloping algebra and a local ring `O`, this is the lattice of the tensor product
of two crystal bases.

## Main results

* `TauCeti.BialgebraModule.assoc_image_image2_tmul`: the associativity equivalence sends the vectors
  `(x ⊗ y) ⊗ z` to the vectors `x ⊗ (y ⊗ z)`.
* `TauCeti.BialgebraModule.map_assoc_map₂_mk`: the associativity equivalence sends
  `(L ⊗ L') ⊗ L''` onto `L ⊗ (L' ⊗ L'')`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4 and §7.
-/

public section

open Submodule
open scoped TauCeti.BialgebraModule.Tensor.RestrictScalars

namespace TauCeti.BialgebraModule

variable (R H : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]
  {M N P : Type*} [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]
  [AddCommMonoid P] [Module R P] [Module H P] [IsScalarTower R H P]

/-- The associativity equivalence sends the vectors `(x ⊗ y) ⊗ z` with `x ∈ s`, `y ∈ t` and `z ∈ u`
to the vectors `x ⊗ (y ⊗ z)`. -/
theorem assoc_image_image2_tmul (s : Set M) (t : Set N) (u : Set P) :
    assoc R H M N P '' Set.image2 (tmul R H) (Set.image2 (tmul R H) s t) u =
      Set.image2 (tmul R H) s (Set.image2 (tmul R H) t u) := by
  rw [Set.image_image2]
  exact Set.image2_assoc fun x y z => assoc_tmul R H x y z

variable {O : Type*} [CommSemiring O] [Algebra O R] [Module O M] [IsScalarTower O R M]
  [Module O N] [IsScalarTower O R N] [Module O P] [IsScalarTower O R P]

/-- The associativity equivalence sends `(L ⊗ L') ⊗ L''` onto `L ⊗ (L' ⊗ L'')`, where the tensor
product of two `O`-submodules is the `O`-span of the `x ⊗ y`, for `x` in the first and `y` in the
second. -/
theorem map_assoc_map₂_mk (L : Submodule O M) (L' : Submodule O N) (L'' : Submodule O P) :
    (map₂ ((Tensor.mk R H (Tensor R H M N) P).restrictScalars₁₂ O O)
        (map₂ ((Tensor.mk R H M N).restrictScalars₁₂ O O) L L') L'').map
        (((assoc R H M N P).toLinearMap.restrictScalars R).restrictScalars O) =
      map₂ ((Tensor.mk R H M (Tensor R H N P)).restrictScalars₁₂ O O) L
        (map₂ ((Tensor.mk R H N P).restrictScalars₁₂ O O) L' L'') := by
  rw [map_map₂]
  exact map₂_assoc (fun x y z => by simp) L L' L''

end TauCeti.BialgebraModule
