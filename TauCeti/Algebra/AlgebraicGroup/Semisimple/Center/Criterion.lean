/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
import TauCeti.Algebra.AlgebraicGroup.Center.Descent
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Reductive
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Semisimple

/-!
# Semisimplicity and finiteness of the center

Over any field and in every characteristic, an affine group of finite type is semisimple if
and only if it is reductive and its scheme-theoretic center is finite. In particular, this
criterion distinguishes the semisimple part of reductive structure theory from central
torus factors. No splitting or algebraic-closedness assumption is imposed on the field.

For the converse, the geometric solvable radical of a reductive group is central. If the
center is finite, the radical is finite as well; being smooth and connected, it is trivial. This
last step is `TauCeti.semisimpleCommHopfAlgProperty_of_moduleFinite_solvableRadical_baseChange`,
which does not need the group to be reductive.
The proof uses the centrality theorem in `Solvable.Radical.Reductive`. The forward implication is
the finite-center theorem in `Semisimple.Center.Finite`.

## References

* A. Borel, *Linear Algebraic Groups*, §14.2.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 19 and 21.
-/

public section

namespace TauCeti

universe u

variable {k : Type u} [Field k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- A reductive affine group with finite scheme-theoretic center is semisimple, over an arbitrary
ground field and in every characteristic. -/
theorem reductiveCommHopfAlgProperty.semisimple_of_moduleFinite_centerCoordinate
    (hH : reductiveCommHopfAlgProperty k H)
    (hfinite : Module.Finite k (CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj)) :
    semisimpleCommHopfAlgProperty k H := by
  let G := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H
  -- The radical of `G` is central, so its coordinate ring is a quotient of that of the center.
  have hcentral : CommHopfAlgCat.centerDefiningIdeal G.obj ≤
      FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G :=
    (CommHopfAlgCat.centerDefiningIdeal_le_iff G.obj _).mpr
      (hH.baseChange (K := AlgebraicClosure k)).isCentral_solvableRadicalDefiningIdeal
  have := (CommHopfAlgCat.moduleFinite_centerCoordinate_baseChange_iff
    (K := AlgebraicClosure k) H.obj).mpr hfinite
  exact semisimpleCommHopfAlgProperty_of_moduleFinite_solvableRadical_baseChange hH.smooth
    hH.geometricallyConnected <| Module.Finite.of_surjective
      (CommHopfAlgCat.quotientMapOfLe G.obj hcentral).hom.toAlgHom.toLinearMap
      (CommHopfAlgCat.quotientMapOfLe_surjective G.obj hcentral)

/-- Semisimplicity is equivalent to reductivity together with finiteness of the full
scheme-theoretic center, in every characteristic. -/
theorem semisimpleCommHopfAlgProperty_iff_reductive_and_moduleFinite_centerCoordinate
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    semisimpleCommHopfAlgProperty k H ↔
      reductiveCommHopfAlgProperty k H ∧
        Module.Finite k (CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj) :=
  ⟨fun hH ↦ ⟨hH.reductive, hH.moduleFinite_centerCoordinate⟩,
    fun ⟨hH, hfinite⟩ ↦ hH.semisimple_of_moduleFinite_centerCoordinate hfinite⟩

end TauCeti
