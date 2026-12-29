/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber

/-!
# Geometric points of a finite étale kernel

Let `f : G ⟶ H` be a homomorphism of group schemes over `S` whose kernel is finite étale over `S`,
and let `x` be a point of `S` with values in a separably closed field `Ω`. The points of `G` over
`x` which `f` kills are as many as the rank of the kernel at the image of `x`
(`TauCeti.GroupScheme.natCard_ker_eq_finrank_kernel`). For an étale isogeny this counts the
geometric points of its kernel by its degree.

The statement and its proof generalize
`TauCeti.GroupScheme.natCard_ker_zpowGroupHom_of_isSepClosed`, which is deduced from it as the case
of multiplication by an integer `n` on a commutative group scheme.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj

universe u

namespace TauCeti.GroupScheme

/-- **The geometric points of a finite étale kernel.** If the kernel of `f : G ⟶ H` is finite étale
over `S`, then for every point `x` of `S` with values in a separably closed field, the kernel of
`G(x) → H(x)` has as many elements as the rank of the kernel of `f` at the image of `x`. -/
theorem natCard_ker_eq_finrank_kernel {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)
    [IsFinite (kernel f).X.hom] [Etale (kernel f).X.hom] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ S) :
    Nat.card (IsMonHom.monoidHom f.hom.hom (Over.mk x)).ker =
      (kernel f).X.hom.finrank (x default) := by
  let Y := FiniteEtaleScheme.ofOver (kernel f).X
  refine (Nat.card_congr ?_).trans (Y.natCard_fiber_obj x)
  exact (kernelPointsMulEquiv f (Over.mk x)).symm.toEquiv.trans
    ((FiniteEtaleScheme.fiberCompInclIso x).app Y).toEquiv.symm

end TauCeti.GroupScheme
