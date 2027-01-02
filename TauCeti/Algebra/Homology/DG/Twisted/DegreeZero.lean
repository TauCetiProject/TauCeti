/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.PiDegree
public import TauCeti.Algebra.Homology.DG.Twisted.Complex

/-!
# Twisted complexes with coefficients in degree zero

Let `P` be a finite set of generators graded by `ind`, and let `V` be a module concentrated in
degree zero. In the twisted complex `V ⊗ ⟨P⟩`, the module of functions `P → V`, a function supported
at `x` has degree `-ind x`. Classical complexes with local coefficients, such as those of Morse and
Floer theory, are modules of families `∀ x, W x` whose modules `W x` vary with the generator, each
identified with `V`. This file shows that the identifications `e x : V ≃ W x` carry the total
grading of `P → V` onto the grading of the families by `-ind`
(`TauCeti.map_piCongrRight_twistedTotalGrading_trivialGrading`). So whenever they also carry the
twisted differential to an endomorphism `D` of `∀ x, W x`, the twisted complex is isomorphic to the
complex of `D` graded by `-ind` (`TauCeti.twistedCochainComplexIsoOfLinearEquiv`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

namespace TauCeti

universe uR uM uP

variable {R : Type uR} {V : Type uM} [CommRing R] [AddCommGroup V] [Module R V]
  {P : Type uP} {ind : P → ℤ} {W : P → Type uM} [∀ x, AddCommGroup (W x)] [∀ x, Module R (W x)]
  (e : ∀ x, V ≃ₗ[R] W x)

/-- **The gradings agree.** Identifications `e x : V ≃ W x` carry the functions `P → V` of total
degree `n`, for `V` concentrated in degree zero, onto the families supported on the generators of
index `-n`. -/
theorem map_piCongrRight_twistedTotalGrading_trivialGrading (n : ℤ) :
    (twistedTotalGrading (trivialGrading R V) ind n).map
        (LinearEquiv.piCongrRight e : (P → V) →ₗ[R] ∀ x, W x) =
      piDegreePiece R W (fun x ↦ -ind x) n := by
  ext c
  rw [Submodule.mem_map_equiv, mem_twistedTotalGrading_iff, mem_piDegreePiece_iff]
  refine forall_congr' fun x ↦ ?_
  rw [mem_trivialGrading_iff, LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply,
    LinearEquiv.map_eq_zero_iff, or_iff_not_imp_left]
  exact imp_congr_left (not_congr (by omega))

end TauCeti
