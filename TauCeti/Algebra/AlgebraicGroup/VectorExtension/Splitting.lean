/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.VectorExtension.KernelAction
import TauCeti.Algebra.AlgebraicGroup.VectorExtension.Section
import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Averaging

/-!
# Splitting extensions of linearly reductive groups by vector groups

Let `1 → N → E → D → 1` be a short exact sequence of affine groups in which `N = Spec (Sym P)` is
the vector group of a finite-dimensional space `P`. This file proves that over a field of
characteristic zero it splits if `D` is linearly reductive: there is a homomorphism of affine groups
`D → E` that is a section of `E → D`.

The argument is the one for abstract groups. As `N` is commutative, conjugation in `E` defines an
action of `D` on `N`. In characteristic zero every homomorphism of vector groups is linear, so this
action is a representation of `D` on the space `P*` of points of `N`
(`TauCeti.CommHopfAlgCat.IsShortExact.kernelComodule`). A regular section of the map
of schemes `E → D` exists (`TauCeti.CommHopfAlgCat.IsShortExact.regularVectorSection`), and its
factor set is a 2-cocycle of `D` with values in `P*`. Averaging over the linearly reductive group
`D` writes this cocycle as a coboundary, and correcting the section by it gives a homomorphism.

## Main declarations

In the `TauCeti.CommHopfAlgCat.IsShortExact` namespace:

* `exists_comp_eq_id_of_linearlyReductive`: an extension of a linearly reductive group by a vector
  group splits in characteristic zero.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 15.31 and Theorem 16.26.
* G. Hochschild, *Cohomology of algebraic linear groups*, Illinois J. Math. 5 (1961), 492–519.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u

variable {k : Type u} [Field k] [CharZero k] {D E : _root_.CommHopfAlgCat.{u} k}
  {P : Type u} [AddCommGroup P] [Module k P] [Module.Finite k P]
  {p : D ⟶ E} {i : E ⟶ _root_.CommHopfAlgCat.of k (SymmetricAlgebra k P)}

/-- **An extension of a linearly reductive group by a vector group splits** in characteristic
zero. If `1 → N → E → D → 1` is a short exact sequence of affine groups over a field of
characteristic zero, `D` is linearly reductive, and `N` is the vector group of a finite-dimensional
space `P`, then `E → D` has a section that is a homomorphism of affine groups, in coordinates a
morphism `q` with `p ≫ q = 𝟙 D`. -/
theorem exists_comp_eq_id_of_linearlyReductive (h : IsShortExact p i)
    (hD : linearlyReductiveCommHopfAlgProperty k D) : ∃ q : E ⟶ D, p ≫ q = 𝟙 D := by
  let := h.kernelComodule
  let s := h.regularVectorSection
  have hs := h.regularVectorSection_comp
  have hact := h.conjAct_eq_endOfPoint_kernelComodule s hs
  have hb := ((linearlyReductiveCommHopfAlgProperty_iff k D).mp
    hD).d_signedContractLast_sweedlerIntegral_of_cocycle (Module.Dual k P) 1
      (h.d_vectorFactorSet s hs hact)
  exact ⟨_, h.comp_correctedVectorSection s hs hact _ hb⟩

end TauCeti.CommHopfAlgCat.IsShortExact
