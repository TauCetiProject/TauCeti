/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Center
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.AlgebraicGroup.Semisimple.AbsoluteRoot
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Criterion
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.AbsoluteRoot
import TauCeti.LinearAlgebra.RootSystem.Base.CorootBasis
import TauCeti.LinearAlgebra.RootSystem.RootSpan

/-!
# Semisimplicity of a split reductive group in terms of its root datum

Let `G = Spec H` be a reductive group over a field with a split maximal torus, and let a root model
identify the character lattice and the roots of the torus with those of a root datum with character
lattice `X` and root lattice `ℤΦ`. This file proves that `G` is semisimple exactly when `X ⧸ ℤΦ` is
finite, in every characteristic. So the scheme-theoretic centre of `G` is finite exactly when
`X ⧸ ℤΦ` is. In contrast to `TauCeti.SplitMaximalTorus.RootModel.moduleFinite_centerCoordinate_iff`,
which does not need `G` to be reductive, it is not assumed that the maximal torus contains the
centre.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.semisimple_iff_finite_quotient_rootSpan`: the group is
  semisimple exactly when `X ⧸ ℤΦ` is finite.
* `TauCeti.SplitMaximalTorus.RootModel.semisimple_iff_card_support_eq`: the group is semisimple
  exactly when its rank is the number of simple roots.
* `TauCeti.SplitMaximalTorus.RootModel.moduleFinite_centerCoordinate_iff_of_reductive`: the centre
  is finite exactly when `X ⧸ ℤΦ` is.

## References

* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., §8.1.
-/

public section

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)
  (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
include M hH

/-- **A split reductive group is semisimple exactly when its root lattice has finite index in its
character lattice**, in every characteristic. -/
theorem semisimple_iff_finite_quotient_rootSpan :
    semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H) ↔
      Finite (X ⧸ P.rootSpan ℤ) := by
  -- The group underlying `FiniteTypeCommHopfAlgCat.of k H` is `H` by definition, and `T'` is `T`,
  -- restated so that the results on groups in `FiniteTypeCommHopfAlgCat` apply to it.
  let T' : SplitMaximalTorus k (FiniteTypeCommHopfAlgCat.of k H).obj r := T
  refine hH.semisimple_iff_finite_quotient_span
    (T'.isMaximalTorus_geometricFiber (AlgebraicClosure k))
    (M.characterEquiv.trans T'.characterEquiv) ?_
  ext χ
  obtain ⟨x, rfl⟩ := T'.characterEquiv.surjective χ
  refine Iff.trans ?_ ((T'.characterEquiv_mem_absoluteRoots_iff _).trans
    (M.mem_nontrivialAdjointWeights_iff _)).symm
  simp

/-- **The centre of a split reductive group is finite exactly when its root lattice has finite index
in its character lattice**, in every characteristic. It is not assumed that the maximal torus
contains the centre. -/
theorem moduleFinite_centerCoordinate_iff_of_reductive :
    Module.Finite k (CommHopfAlgCat.centerCoordinateHopfAlgebra H) ↔
      Finite (X ⧸ P.rootSpan ℤ) :=
  Iff.trans ⟨hH.semisimple_of_moduleFinite_centerCoordinate,
    fun h ↦ h.moduleFinite_centerCoordinate⟩ (M.semisimple_iff_finite_quotient_rootSpan hH)

/-- **A split reductive group is semisimple exactly when its rank is the number of simple roots**,
in every characteristic. -/
theorem semisimple_iff_card_support_eq :
    semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H) ↔ b.support.card = r := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : Module.Finite ℤ X := .equiv M.characterEquiv.symm
  have h := P.flip.rootSpan_flip ℤ
  rw [RootPairing.flip_flip] at h
  rw [M.semisimple_iff_finite_quotient_rootSpan hH, Submodule.finiteQuotient_iff, M.finrank_eq, h,
    Module.finrank_eq_card_basis b.flip.corootSpanBasis, Fintype.card_coe,
    RootPairing.Base.flip_support]

end TauCeti.SplitMaximalTorus.RootModel
