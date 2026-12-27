/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# The imprimitive wreath product as a normalizer

The imprimitive action `TauCeti.WreathProduct.imprimitiveToPerm` maps `Sym(κ) ≀ Sym(ι)` to the
permutations of `ι × κ`, viewed as the disjoint union of the blocks `{i} × κ`. The permutations
preserving every block form the subgroup `TauCeti.fiberSubgroup Prod.fst`, which is
`∏ i, Sym({i} × κ)`. This file identifies two images in terms of that subgroup, for arbitrary types
`ι` and `κ`: the base group `ι → Sym(κ)` maps onto it, and the whole wreath product maps onto its
normalizer.

## Main results

* `TauCeti.WreathProduct.range_imprimitiveToPerm_comp_inl`: the image of the base group is
  `fiberSubgroup Prod.fst`.
* `TauCeti.WreathProduct.range_imprimitiveToPerm_eq_normalizer`: the image of the wreath product is
  the normalizer of `fiberSubgroup Prod.fst`.

## References

* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia of
  Mathematics and its Applications 16, Addison–Wesley, 1981, Chapter 4.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, Chapter 7,
  Appendix 2, p. 449.
* AxiomMath, *EnumerativeCombinatorics*,
  `EnumerativeCombinatorics/SymmetricGroupCharacter/WreathNormalizer.lean` at commit `21382f1`
  (Apache 2.0), for another formalization of these results, over `Fin m × Fin k`.
-/

public section

namespace TauCeti.WreathProduct

variable (ι κ : Type*)

/-- The image of the base group `ι → Sym(κ)` under the imprimitive action on `ι × κ` is the group
of the permutations preserving every block `{i} × κ`. -/
theorem range_imprimitiveToPerm_comp_inl :
    ((imprimitiveToPerm (Equiv.Perm κ) ι κ).comp SemidirectProduct.inl).range =
      fiberSubgroup (Prod.fst : ι × κ → ι) := by
  ext σ
  refine ⟨?_, fun hσ ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    simp
  · obtain ⟨f, rfl⟩ := σ.exists_prodCongrRight_eq (mem_fiberSubgroup.mp hσ)
    exact ⟨f, by ext x <;> simp⟩

/-- **The imprimitive wreath product is a normalizer.** The image of `Sym(κ) ≀ Sym(ι)` in the
permutations of `ι × κ` is the normalizer of the group of the permutations preserving every block
`{i} × κ`. -/
theorem range_imprimitiveToPerm_eq_normalizer :
    (imprimitiveToPerm (Equiv.Perm κ) ι κ).range =
      Subgroup.normalizer (fiberSubgroup (Prod.fst : ι × κ → ι) : Set (Equiv.Perm (ι × κ))) := by
  ext σ
  simp only [mem_range_imprimitiveToPerm_iff, mem_normalizer_fiberSubgroup_iff_exists_semiconj,
    Function.Semiconj]

end TauCeti.WreathProduct
