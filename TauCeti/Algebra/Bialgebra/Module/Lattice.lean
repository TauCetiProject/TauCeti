/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct

/-!
# Lattices in tensor products of modules over a bialgebra

Let `H` be a bialgebra over a commutative semiring `R`, and let `O` be a commutative semiring with
an algebra map `O → R`. For `H`-modules `M` and `N` with `O`-submodules `L` and `L'`, the `O`-span
of the vectors `x ⊗ y` with `x ∈ L` and `y ∈ L'` is an `O`-submodule of the `H`-module `M ⊗ N`.
This file shows that spanning sets of `L` and `L'` give a spanning set of it, and that the
associativity equivalence of `H`-modules respects these submodules. No submodule has to be stable
under `H`.

For the quantized enveloping algebra and a local ring `O`, this is the lattice of the tensor product
of two crystal bases.

## Main results

* `TauCeti.BialgebraModule.span_image2_tmul_span`: spanning sets of tensor products.
* `TauCeti.BialgebraModule.assoc_image_image2_tmul`: the associativity equivalence sends the vectors
  `(x ⊗ y) ⊗ z` to the vectors `x ⊗ (y ⊗ z)`.
* `TauCeti.BialgebraModule.map_assoc_span_image2_tmul`: the associativity equivalence sends
  `(L ⊗ L') ⊗ L''` onto `L ⊗ (L' ⊗ L'')`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4 and §7.
-/

public section

open Submodule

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
  [Module O N] [IsScalarTower O R N]
  [Module O (Tensor R H M N)] [IsScalarTower O R (Tensor R H M N)]

/-- The `O`-span of the `x ⊗ y`, for `x` and `y` in the `O`-spans of `s` and `t`, is spanned by the
`x ⊗ y` with `x ∈ s` and `y ∈ t`. -/
theorem span_image2_tmul_span (s : Set M) (t : Set N) :
    span O (Set.image2 (tmul R H) (span O s : Set M) (span O t : Set N)) =
      span O (Set.image2 (tmul R H) s t) := by
  let f := ((TensorProduct.mk R M N).compr₂
    (tensorEquiv R H M N).symm.toLinearMap).restrictScalars₁₂ O O
  have hf (x : M) (y : N) : f x y = tmul R H x y := tensorEquiv_symm_tmul R H x y
  have h := map₂_span_span O f s t
  rw [map₂_eq_span_image2] at h
  simpa only [hf] using h

variable [Module O P] [IsScalarTower O R P]
  [Module O (Tensor R H N P)] [IsScalarTower O R (Tensor R H N P)]
  [Module O (Tensor R H (Tensor R H M N) P)] [IsScalarTower O R (Tensor R H (Tensor R H M N) P)]
  [Module O (Tensor R H M (Tensor R H N P))] [IsScalarTower O R (Tensor R H M (Tensor R H N P))]

omit [IsScalarTower O R N] in
/-- The associativity equivalence sends the span of the `(x ⊗ y) ⊗ z`, for `x ∈ L`, `y ∈ L'` and
`z ∈ L''`, onto the span of the `x ⊗ (y ⊗ z)`. -/
theorem map_assoc_span_image2_tmul (L : Submodule O M) (L' : Submodule O N) (L'' : Submodule O P) :
    (span O (Set.image2 (tmul R H)
        (span O (Set.image2 (tmul R H) (L : Set M) (L' : Set N)) : Set (Tensor R H M N))
        (L'' : Set P))).map
        (((assoc R H M N P).toLinearMap.restrictScalars R).restrictScalars O) =
      span O (Set.image2 (tmul R H) (L : Set M)
        (span O (Set.image2 (tmul R H) (L' : Set N) (L'' : Set P)) : Set (Tensor R H N P))) := by
  have h1 := span_image2_tmul_span R H (O := O)
    (Set.image2 (tmul R H) (L : Set M) (L' : Set N)) (L'' : Set P)
  have h2 := span_image2_tmul_span R H (O := O)
    (L : Set M) (Set.image2 (tmul R H) (L' : Set N) (L'' : Set P))
  rw [span_eq] at h1 h2
  rw [h1, h2, ← assoc_image_image2_tmul, map_span]
  rfl

end TauCeti.BialgebraModule
