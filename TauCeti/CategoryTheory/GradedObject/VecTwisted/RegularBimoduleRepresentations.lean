/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.RegularBimoduleRepresentations.Applications
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.RegularBimoduleRepresentations.Equivalence
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.RegularBimoduleRepresentations.Monoidal
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.RegularBimoduleRepresentations.OneSided

/-!
# Regular graded bimodules and finite-dimensional representations

For a finite group `G` and a field `k`, let `A = k[G]` be the regular algebra object in the
trivially twisted category `VecTwisted k G 1`. This file identifies internal `A`-`A` bimodules
with finite-dimensional representations of `G` through their neutral component.

The equivalence is compatible with the native relative tensor product. On homogeneous
representatives its tensorator is
`(u ⊗ e_g) ⊗ₐ (v ⊗ e_h) ↦ (u ⊗ ρ_V(g) v) ⊗ e_(gh)`.

No semisimplicity assumption is used, so the construction also applies when the characteristic
divides the order of `G`.

## References

* C. Douglas, C. Schommer-Pries, N. Snyder, *The balanced tensor product of module categories*,
  Example 3.6 and Remarks 3.5, 3.7.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Examples 9.7.2 and 9.7.4.
-/

