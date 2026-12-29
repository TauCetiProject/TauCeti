/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# The block embedding of `Sₖ ≀ Sₘ` in `S_(mk)`

The imprimitive action embeds `Sₖ ≀ Sₘ` in the permutations of `Fin m × Fin k`: the base group
permutes the points inside each block `{i} × Fin k`, and the top group permutes the blocks.
Mathlib's `finProdFinEquiv` numbers `Fin m × Fin k` by sending `(i, b)` to `k * i + b`, so the
blocks become the `m` consecutive intervals of length `k` in `Fin (m * k)`. This file defines the
resulting homomorphism to `Equiv.Perm (Fin (m * k))`, along which characters of `Sₖ ≀ Sₘ` are
induced to the symmetric group. Its image is the normalizer of a Young subgroup, by
`TauCeti.range_wreathEmbedding` in
`TauCeti/RepresentationTheory/Symmetric/YoungSubgroup/WreathProduct.lean`.

## Main definitions

* `TauCeti.wreathEmbedding k m`: the block embedding `Sₖ ≀ Sₘ →* S_(mk)`.

## Main results

* `TauCeti.wreathEmbedding_apply_finProdFinEquiv`: the element `(f, v)` sends the point `b` of
  block `i` to the point `f (v i) b` of block `v i`.
* `TauCeti.wreathEmbedding_injective`: the block embedding is injective for `k ≠ 0`.

## References

* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia of
  Mathematics and its Applications 16, Addison–Wesley, 1981, Chapter 4.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, Chapter 7,
  Appendix 2.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file `EnumerativeCombinatorics/Definitions.lean`, for
  another formalization of this homomorphism, `EnumerativeCombinatorics.wreathToPerm`; it is proved
  injective in `EnumerativeCombinatorics/SymmetricGroupCharacter/WreathNormalizer.lean`.
-/

public section

namespace TauCeti

open Equiv

/-- **The block embedding** `Sₖ ≀ Sₘ →* S_(mk)`: the imprimitive action on `Fin m × Fin k`,
transported along the numbering `(i, b) ↦ k * i + b` of `finProdFinEquiv`. -/
def wreathEmbedding (k m : ℕ) : WreathProduct (Perm (Fin k)) (Fin m) →* Perm (Fin (m * k)) :=
  (finProdFinEquiv.permCongrHom.toMonoidHom).comp
    (WreathProduct.imprimitiveToPerm (Perm (Fin k)) (Fin m) (Fin k))

variable (k m : ℕ)

/-- The block embedding is the imprimitive action followed by the relabelling isomorphism. -/
theorem wreathEmbedding_def :
    wreathEmbedding k m = finProdFinEquiv.permCongrHom.toMonoidHom.comp
      (WreathProduct.imprimitiveToPerm (Perm (Fin k)) (Fin m) (Fin k)) := by
  rw [wreathEmbedding]

variable {k m} in
/-- The block embedding relabels the permutation of `Fin m × Fin k` given by the imprimitive
action. -/
theorem wreathEmbedding_apply (w : WreathProduct (Perm (Fin k)) (Fin m)) :
    wreathEmbedding k m w =
      finProdFinEquiv.permCongr (WreathProduct.imprimitiveToPerm _ (Fin m) (Fin k) w) := by
  simp [wreathEmbedding]

variable {k m} in
/-- The block embedding of `w = (f, v)` sends the point `b` of block `i` to the point `f (v i) b`
of block `v i`. -/
@[simp]
theorem wreathEmbedding_apply_finProdFinEquiv (w : WreathProduct (Perm (Fin k)) (Fin m))
    (x : Fin m × Fin k) :
    wreathEmbedding k m w (finProdFinEquiv x) =
      finProdFinEquiv (w.right x.1, w.left (w.right x.1) x.2) := by
  simp [wreathEmbedding_apply]

/-- **The block embedding is injective** when the blocks are nonempty. For `k = 0` the group
`S_(mk)` is trivial, while the wreath product is `Sₘ`. -/
theorem wreathEmbedding_injective [NeZero k] : Function.Injective (wreathEmbedding k m) := by
  rw [wreathEmbedding_def, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact finProdFinEquiv.permCongrHom.injective.comp
    (WreathProduct.imprimitiveToPerm_injective _ _ _)

end TauCeti
