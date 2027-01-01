/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Invariants
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ScalarTorus
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Conjugation
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Quotient
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Reduced

/-!
# `PGLₙ` as the quotient of `GLₙ` by the scalar matrices

Let `R` be a commutative ring. The scalar matrices form a central homomorphism from the
diagonalizable group `D(ℤ) = 𝔾ₘ` to `GLₙ`, and the conjugation homomorphism `GLₙ → PGLₙ` is the
quotient by its image, in the sense of `TauCeti.DiagonalizableGroup.IsCentralQuotient`. So
representations of `PGLₙ` are the representations of `GLₙ` on which scalar matrices act trivially,
and the functor of invariants under scalar matrices relates the two.

The corresponding statement for the fppf sheaves of points is in
`TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Quotient`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.mapDomain_conjugationMap_eq_one_iff`: the kernel of
  `GLₙ → PGLₙ` consists of the scalar matrices.
* `TauCeti.ProjectiveGeneralLinear.isCentralQuotient_conjugationMap`: `PGLₙ` is the quotient of
  `GLₙ` by the scalar matrices.

## References

* J. S. Milne, *Algebraic Groups* (2017), where `PGLₙ` is the quotient of `GLₙ` by its center `𝔾ₘ`.
-/

public section

open CategoryTheory WithConv TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace TauCeti.ProjectiveGeneralLinear

universe u

variable (n : ℕ) (R : Type u) [CommRing R]

/-- Descent along the coordinate map of `GLₙ → PGLₙ` is effective, because the universal point of
`PGLₙ` lifts to `GLₙ` after a faithfully flat extension. -/
theorem isEffective_conjugationMap :
    letI := (conjugationMap n R).hom.toAlgHom.toAlgebra
    Algebra.IsEffective (coordinateHopfAlgebra n R) (GeneralLinear.coordinateHopfAlgebra R n) := by
  let := (conjugationMap n R).hom.toAlgHom.toAlgebra
  obtain ⟨S, φ, z, hφ, -, hz⟩ := exists_lift_conjugationMap n
    (CommAlgCat.of R (coordinateHopfAlgebra n R)) (AlgHom.id R _)
  let : Algebra (coordinateHopfAlgebra n R) S := φ.hom.toRingHom.toAlgebra
  have : Module.FaithfullyFlat (coordinateHopfAlgebra n R) S := hφ
  let z' : GeneralLinear.coordinateHopfAlgebra R n →ₐ[coordinateHopfAlgebra n R] S :=
    { z.toRingHom with commutes' := fun x ↦ DFunLike.congr_fun hz x }
  exact .of_isEffective_tensorProduct_of_faithfullyFlat _ _ S
    (.of_section (Algebra.TensorProduct.lift (.id S S) z' fun _ _ ↦ .all _ _))

/-- The kernel of `GLₙ → PGLₙ` consists of the scalar matrices, on points over every algebra. -/
theorem mapDomain_conjugationMap_eq_one_iff {A : Type*} [CommRing A] [Algebra R A]
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] A)) :
    BialgHom.mapDomain (conjugationMap n R).hom g = 1 ↔
      ∃ t, BialgHom.mapDomain (GeneralLinear.scalarCoordinateMap R n) t = g := by
  rw [← pointOfMatrix_pointsMulEquiv, pointOfMatrix_eq_one_iff,
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨MultiplicativeGroup.pointsMulEquiv
    (BialgHom.mapDomain e.toBialgHom t), ?_⟩⟩
  · refine ⟨BialgHom.mapDomain e.symm.toBialgHom (MultiplicativeGroup.pointsMulEquiv.symm a), ?_⟩
    have he : BialgHom.mapDomain e.toBialgHom (BialgHom.mapDomain e.symm.toBialgHom
        ((MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).symm a)) =
          (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).symm a :=
      ofConv_injective <| AlgHom.ext fun x ↦ by simp [BialgHom.mapDomain_apply]
    rw [GeneralLinear.mapDomain_scalarCoordinateMap, he]
    exact (GeneralLinear.pointsMulEquiv n).injective <| by
      rw [GeneralLinear.pointsMulEquiv_scalarTorusPoints, MulEquiv.apply_symm_apply, ha]
  · rw [← ht, GeneralLinear.mapDomain_scalarCoordinateMap,
      GeneralLinear.pointsMulEquiv_scalarTorusPoints]

/-- **`PGLₙ` is the quotient of `GLₙ` by the central subgroup of scalar matrices**, over every
commutative ring: the coordinate map of `GLₙ → PGLₙ` identifies the functions on `PGLₙ` with the
functions on `GLₙ` which are invariant under scalar matrices. -/
theorem isCentralQuotient_conjugationMap :
    IsCentralQuotient (GeneralLinear.scalarCoordinateMap R n) (conjugationMap n R).hom :=
  .of_isEffective (GeneralLinear.isCentralPoint_scalarCoordinateMap R n)
    (conjugationMap_injective n R) (isEffective_conjugationMap n R)
    (fun _ _ _ g hg ↦ (mapDomain_conjugationMap_eq_one_iff n R g).mp hg) <| by
    -- The composite is trivial because the kernel contains the universal scalar matrix.
    have h := (mapDomain_conjugationMap_eq_one_iff n R _).mpr
      ⟨toConv (AlgHom.id R (MonoidAlgebra R (Multiplicative ℤ))), rfl⟩
    refine DFunLike.ext _ _ fun b ↦ ?_
    have hb := DFunLike.congr_fun (congrArg WithConv.ofConv h) b
    simpa [BialgHom.mapDomain_apply, AlgHom.convOne_apply] using hb

end TauCeti.ProjectiveGeneralLinear
