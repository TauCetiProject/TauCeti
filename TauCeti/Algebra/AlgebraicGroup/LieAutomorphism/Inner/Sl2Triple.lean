/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
import TauCeti.Algebra.AlgebraicGroup.LieAutomorphism.Inner.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.GradeTwoOrbit

/-!
# Inner conjugacy of `sl₂` triples

In a finite-dimensional Lie algebra with nondegenerate Killing form over an algebraically closed
field of characteristic zero, the inner conjugacy class of a zero-inclusive `sl₂` triple is
determined by the inner conjugacy class of its neutral element
(`TauCeti.exists_innerAut_iff_neutral_conjugate`). This lets recognition arguments on neutral
elements, such as comparisons of their weighted Dynkin diagrams, recover conjugacy of triples.

For a fixed nonzero neutral element, we use the grade-two centralizer orbit theorem
`IsSl2Triple.exists_mem_quotientPointsSubgroup_centralizerHopfIdeal_basePointsRepresentation_eq`
on the inner automorphism group scheme, whose rational adjoint action is the action of `Int(L)`.

## References

* W. A. de Graaf, *Computing with nilpotent orbits in simple Lie algebras of exceptional type*,
  LMS J. Comput. Math. 11 (2008), §3, Lemmas 2–3.
-/

public section

namespace TauCeti

open _root_.LieAlgebra LieAutomorphism

variable {K L : Type*} [Field K] [IsAlgClosed K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra ℚ L] [FiniteDimensional K L] [IsKilling K L]

private theorem exists_innerAut_of_same_neutral {h e f e' f' : L}
    (t : IsSl2Triple h e f) (t' : IsSl2Triple h e' f') :
    ∃ g ∈ intLieAlgebra K L, g • h = h ∧ g • e = e' ∧ g • f = f' := by
  let b := Module.finBasis K L
  let H := CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra K (Module.finrank K L))
    (innerHopfIdeal b)
  let _ := Derivation.adjointComodule (R := K) (H := H)
  let ι := innerTangentLieEquiv b
  have t₁ := t.mapLieEquiv ι
  obtain ⟨p, -, hh, he, hf⟩ :=
    t₁.exists_mem_quotientPointsSubgroup_centralizerHopfIdeal_basePointsRepresentation_eq
      (t'.mapLieEquiv ι)
  let g := innerPointsMulEquiv b p
  exact ⟨g, g.property,
    ι.injective ((basePointsRepresentation_innerTangentLieEquiv b p h).symm.trans hh),
    ι.injective ((basePointsRepresentation_innerTangentLieEquiv b p e).symm.trans he),
    ι.injective ((basePointsRepresentation_innerTangentLieEquiv b p f).symm.trans hf)⟩

/-- Two zero-inclusive `sl₂` triples are conjugate under `Int(L)` if and only if their neutral
elements are conjugate under `Int(L)`. -/
theorem exists_innerAut_iff_neutral_conjugate {h e f h' e' f' : L}
    (t : IsSl2TripleOrZero h e f) (t' : IsSl2TripleOrZero h' e' f') :
    (∃ g ∈ intLieAlgebra K L, g • h = h' ∧ g • e = e' ∧ g • f = f') ↔
      ∃ g ∈ intLieAlgebra K L, g • h = h' := by
  refine ⟨fun ⟨g, hg, hh, _, _⟩ ↦ ⟨g, hg, hh⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩
  have tg := t.smul_of_mem_intLieAlgebra hg
  by_cases hh : g • h = 0
  · have := HasUniqueDiv.of_module_rat L
    exact ⟨g, hg, rfl, (tg.e_eq_zero_iff.mpr hh).trans (t'.e_eq_zero_iff.mpr hh).symm,
      (tg.f_eq_zero_iff.mpr hh).trans (t'.f_eq_zero_iff.mpr hh).symm⟩
  · obtain ⟨p, hp, hfix, he, hf⟩ :=
      exists_innerAut_of_same_neutral (K := K) (tg.isSl2Triple hh) (t'.isSl2Triple hh)
    exact ⟨p * g, Subgroup.mul_mem _ hp hg, by simpa only [mul_smul] using hfix,
      by simpa only [mul_smul] using he, by simpa only [mul_smul] using hf⟩

end TauCeti
