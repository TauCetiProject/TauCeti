/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Weight
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange

/-!
# Base change of extensions of a finite group by a diagonalizable group

Let `L` be a split extension of a finite group `Γ` by the diagonalizable group `D(G)`, over a
commutative semiring `R`, and let `A` be a commutative `R`-algebra. This file shows that the base
change of `L` to `A` is a split extension of `Γ` by `D(G)`, and that the vectors whose `Γ`-orbit is
split off a representation freely are compatible with this base change. The restriction of functions
from the base change of `L` to `D(G)` is `BialgHom.monoidAlgebraBaseChange`.

## Main results

* `TauCeti.ConstantGroup.IsSplitExtension.monoidAlgebraBaseChange`: the base change of a split
  extension of `Γ` by `D(G)` is a split extension of `Γ` by `D(G)`.
* `TauCeti.ConstantGroup.HasSplitOrbitWeight.monoidAlgebraBaseChange`: base change preserves split
  free orbits and their weights.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.6 and I.2.11.
-/

public section

open TensorProduct WithConv TauCeti.Comodule

namespace TauCeti.ConstantGroup

variable {R C G Γ : Type*} [CommSemiring R] [CommSemiring C] [CommMonoid G] [Monoid Γ]
  (A : Type*) [CommSemiring A] [Algebra R A]

/-- The base change of a split extension of `Γ` by `D(G)` is a split extension of `Γ` by `D(G)`. -/
theorem IsSplitExtension.monoidAlgebraBaseChange [HopfAlgebra R C] {f : C →ₐc[R] MonoidAlgebra R G}
    {s : Γ →* WithConv (C →ₐ[R] R)} [Finite Γ] [MulAction Γ G]
    (h : IsSplitExtension f s (.ofMulAction R Γ G)) :
    IsSplitExtension (f.monoidAlgebraBaseChange A) ((AlgHom.pointsBaseChange A).comp s)
      (.ofMulAction A Γ G) := by
  rw [BialgHom.monoidAlgebraBaseChange_def]
  refine h.baseChange _ _ fun γ d ↦ ?_
  induction d using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | single g r => simp

/-- Base change preserves split free orbits and their weights. -/
theorem HasSplitOrbitWeight.monoidAlgebraBaseChange [HopfAlgebra R C]
    {f : C →ₐc[R] MonoidAlgebra R G} {s : Γ →* WithConv (C →ₐ[R] R)} {M : Type*} [AddCommMonoid M]
    [Module R M] [Comodule R C M] {g : G} (hM : HasSplitOrbitWeight f s M g) :
    letI := Comodule.baseChange (R := R) (H := C) (M := M) A
    HasSplitOrbitWeight (f.monoidAlgebraBaseChange A) ((AlgHom.pointsBaseChange A).comp s)
      (A ⊗[R] M) g := by
  let := Comodule.baseChange (R := R) (H := C) (M := M) A
  obtain ⟨v, hv, φ, hφ, hφ'⟩ := hasSplitOrbitWeight_iff.mp hM
  refine hasSplitOrbitWeight_iff.mpr ⟨1 ⊗ₜ v, ?_, φ.baseChange A, by simp [hφ], fun γ hγ ↦ ?_⟩
  · rw [DiagonalizableGroup.weightSpace_baseChange M f.toCoalgHom _ fun c x ↦ by simp]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hv
  · have hσ : basePointsRepresentation (H := A ⊗[R] C) (A ⊗[R] M) (AlgHom.pointsBaseChange A (s γ))
        (1 ⊗ₜ v) = 1 ⊗ₜ basePointsRepresentation (H := C) M (s γ) v := by
      rw [AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        basePointsRepresentation_baseChangePointsMulEquiv, endOfPoint_mapValue_algebraOfId_tmul]
    rw [MonoidHom.comp_apply, hσ]
    simp [hφ' γ hγ]

end TauCeti.ConstantGroup
