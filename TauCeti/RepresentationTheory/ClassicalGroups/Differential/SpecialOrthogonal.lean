/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.OfPoints.Differential
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Smooth
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Tangent
public import TauCeti.LinearAlgebra.Matrix.Polynomial.Functions
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.PointFunctions
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointsDifferential
import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Connected

/-!
# Rational representations of the special orthogonal group and of its Lie algebra

Let `k` be an algebraically closed field of characteristic zero. A representation `ρ` of the matrix
group `SOₙ(k)` is rational when it is finite-dimensional and its matrix entries are polynomials in
the entries of `g`, that is, when
`ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions`. The polynomial
functions on `SOₙ(k)` are the coordinate functions of the algebraic group `SOₙ`, which is connected
and has as tangent Lie algebra the skew-symmetric matrices `𝔰𝔬ₙ(k)`. So `ρ` has a differential

`dρ : 𝔰𝔬ₙ(k) →ₗ⁅k⁆ End W`,

`Representation.HasCoefficientsIn.soDifferential`, and `ρ` and `dρ` have the same stable subspaces,
the same fixed vectors and the same intertwiners. On column vectors `kⁿ`, where a matrix acts by
multiplication, the differential is matrix multiplication.

The differential is a case of `Representation.HasCoefficientsIn.differential`. Through
`Representation.HasCoefficientsIn.soDifferential_eq_differential` the general results apply to it:
the formulas for tensor products, duals and spaces of linear maps, and the bijections of
subrepresentations with Lie submodules and of intertwiners with Lie module morphisms.

## Main definitions

* `Representation.HasCoefficientsIn.soDifferential`: the differential of a rational representation
  of `SOₙ(k)`.

## Main results

* `TauCeti.SpecialOrthogonal.pointFunctions_pointsMulEquiv_symm`: the coordinate functions on
  `SOₙ(k)` are the polynomials in the matrix entries.
* `TauCeti.SpecialOrthogonal.hasCoefficientsIn_of_apply_eq_mulVecLin`: matrix multiplication on
  column vectors is rational.
* `Representation.HasCoefficientsIn.soDifferential_of_apply_eq_mulVecLin`: matrix multiplication
  differentiates to matrix multiplication.
* `Representation.HasCoefficientsIn.mem_invtSubmodule_iff_soDifferential`,
  `Representation.HasCoefficientsIn.mem_invariants_iff_soDifferential`,
  `Representation.HasCoefficientsIn.isIntertwiningMap_iff_soDifferential` and
  `Representation.HasCoefficientsIn.isIrreducible_iff_soDifferential`: the comparison of stable
  subspaces, fixed vectors, intertwiners and irreducibility.

## References

* J. S. Milne, *Algebraic Groups* (2022), Proposition 10.31.
* R. Goodman, N. R. Wallach, *Symmetry, Representations, and Invariants*, §§1.4–1.5 and 2.2.
-/

public section

open Matrix TauCeti WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

-- `Matrix.specialOrthogonalGroup` reads the transpose as a `star`, through the trivial star
-- structure on the commutative coefficient ring, as in `Mathlib.LinearAlgebra.UnitaryGroup`.
attribute [local instance] starRingOfComm

namespace TauCeti.SpecialOrthogonal

section Points

variable (k : Type*) [Field k] (n : ℕ)

variable {n}

/-- The point named by a special orthogonal matrix `g` takes the generic matrix to `g`. -/
theorem ofConv_pointsMulEquiv_symm_genericMatrix
    (g : Matrix.specialOrthogonalGroup (Fin n) k) (i j : Fin n) :
    ((pointsMulEquiv k n (A := k)).symm g).ofConv
      ((coordinateMap k n).hom (GeneralLinear.genericMatrix k n i j)) =
        (g : Matrix (Fin n) (Fin n) k) i j := by
  obtain ⟨p, rfl⟩ := (pointsMulEquiv k n (A := k)).surjective g
  rw [MulEquiv.symm_apply_apply, ← pointsMulEquiv_coe k n p, GeneralLinear.pointsMulEquiv_apply,
    GeneralLinear.pointToGeneralLinear_apply, coordinateMap_def, CommHopfAlgCat.mkQuotient_apply,
    GeneralLinear.genericMatrix_apply]
  exact (CommHopfAlgCat.quotientPointsHom_apply_apply (GeneralLinear.coordinateHopfAlgebra k n)
    (definingHopfIdeal k n) (CommAlgCat.of k k) p _).symm

variable (n)

/-- **The coordinate functions on the special orthogonal group are the polynomials in the matrix
entries.** -/
theorem pointFunctions_pointsMulEquiv_symm :
    HopfAlgebra.pointFunctions (pointsMulEquiv k n (A := k)).symm =
      (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions := by
  ext a
  rw [Submonoid.mem_polynomialFunctions]
  refine GeneralLinear.mem_pointFunctions_iff_exists_eval_eq
    (G := Matrix.specialOrthogonalGroup (Fin n) k)
    ((coordinateMap k n).hom :
      GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] coordinateHopfAlgebra k n)
    ?_ (.refl _) (fun g ↦ (g : Matrix (Fin n) (Fin n) k))
    (ofConv_pointsMulEquiv_symm_genericMatrix k) fun g ↦ ?_
  · rw [coordinateMap_def]
    exact CommHopfAlgCat.mkQuotient_surjective _ _
  · exact (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2

/-- A representation of the special orthogonal group on column vectors by matrix multiplication is
rational. -/
theorem hasCoefficientsIn_of_apply_eq_mulVecLin
    {ρ : Representation k (Matrix.specialOrthogonalGroup (Fin n) k) (Fin n → k)}
    (h : ∀ g, ρ g = Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) k)) :
    ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions :=
  (Representation.hasCoefficientsIn_iff_toMatrix_mem (Pi.basisFun k _)).mpr fun i j ↦ by simp [h]

end Points

end TauCeti.SpecialOrthogonal

namespace Representation.HasCoefficientsIn

open TauCeti.SpecialOrthogonal

variable {k : Type*} [Field k] {n : ℕ} {W V : Type*} [AddCommGroup W] [Module k W]
  [AddCommGroup V] [Module k V]
  {ρ : Representation k (Matrix.specialOrthogonalGroup (Fin n) k) W}
  {σ : Representation k (Matrix.specialOrthogonalGroup (Fin n) k) V}

/-- A rational representation of the special orthogonal group has coefficients in the coordinate
functions of `SOₙ`. -/
theorem pointFunctions_specialOrthogonalGroup
    (hρ : ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions) :
    ρ.HasCoefficientsIn
      (HopfAlgebra.pointFunctions (pointsMulEquiv k n (A := k)).symm) :=
  pointFunctions_pointsMulEquiv_symm k n ▸ hρ

variable [IsAlgClosed k] [Invertible (2 : k)]

/-- **The differential of a rational representation of the special orthogonal group**: the
representation of the Lie algebra of skew-symmetric matrices on the same space whose matrix entries
are the derivatives at the identity of the matrix entries of `ρ`. -/
noncomputable def soDifferential
    (hρ : ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions) :
    LieAlgebra.Orthogonal.so (Fin n) k →ₗ⁅k⁆ Module.End k W :=
  hρ.pointFunctions_specialOrthogonalGroup.differential (tangentLieEquivSo n).symm

/-- The differential of a rational representation of the special orthogonal group is its
differential as a representation of the points of `SOₙ`. -/
theorem soDifferential_eq_differential
    (hρ : ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions) :
    hρ.soDifferential =
      hρ.pointFunctions_specialOrthogonalGroup.differential (tangentLieEquivSo n).symm :=
  (rfl)

/-- **Matrix multiplication differentiates to matrix multiplication**: if each `g` acts on column
vectors by `v ↦ g *ᵥ v`, then each skew-symmetric `X` acts by `v ↦ X *ᵥ v`. -/
theorem soDifferential_of_apply_eq_mulVecLin
    {ρ : Representation k (Matrix.specialOrthogonalGroup (Fin n) k) (Fin n → k)}
    (hρ : ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions)
    (h : ∀ g, ρ g = Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) k))
    (X : LieAlgebra.Orthogonal.so (Fin n) k) :
    hρ.soDifferential X = Matrix.mulVecLin (X : Matrix (Fin n) (Fin n) k) := by
  have hX : X = tangentMatrix n ((tangentLieEquivSo (R := k) (B := k) n).symm X) := by
    rw [← tangentLieEquivSo_apply, LieEquiv.apply_symm_apply]
  rw [soDifferential_eq_differential]
  refine (GeneralLinear.differential_eq_mulVecLin_tangentMatrix (definingHopfIdeal k n) (.refl _)
    (fun g i j ↦ ?_) hρ.pointFunctions_specialOrthogonalGroup h (tangentLieEquivSo n).symm X).trans
    ?_
  · simpa [coordinateMap_def] using ofConv_pointsMulEquiv_symm_genericMatrix k g i j
  · conv_rhs => rw [hX, tangentMatrix_apply_coe]
    rfl

variable [CharZero k]
  (hρ : ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions)
include hρ

/-- **Stable subspaces**: a subspace is preserved by `SOₙ(k)` exactly when it is preserved by
`𝔰𝔬ₙ(k)`. -/
theorem mem_invtSubmodule_iff_soDifferential (S : Submodule k W) :
    S ∈ ρ.invtSubmodule ↔ ∀ X, S ∈ Module.End.invtSubmodule (hρ.soDifferential X) :=
  hρ.pointFunctions_specialOrthogonalGroup
    |>.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) S

/-- **Fixed vectors**: a vector is fixed by `SOₙ(k)` exactly when `𝔰𝔬ₙ(k)` kills it. -/
theorem mem_invariants_iff_soDifferential (w : W) :
    w ∈ ρ.invariants ↔ ∀ X, hρ.soDifferential X w = 0 :=
  hρ.pointFunctions_specialOrthogonalGroup.mem_invariants_iff_forall_differential_apply_eq_zero _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) w

/-- **Intertwiners**: a linear map between rational representations commutes with `SOₙ(k)` exactly
when it commutes with `𝔰𝔬ₙ(k)`. -/
theorem isIntertwiningMap_iff_soDifferential
    (hσ : σ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions)
    (f : W →ₗ[k] V) :
    IsIntertwiningMap ρ σ f ↔ ∀ X w, f (hρ.soDifferential X w) = hσ.soDifferential X (f w) :=
  hρ.pointFunctions_specialOrthogonalGroup.isIntertwiningMap_iff_forall_map_differential
    hσ.pointFunctions_specialOrthogonalGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) f

/-- **Irreducibility**: a rational representation of `SOₙ(k)` is irreducible exactly when it is
irreducible for `𝔰𝔬ₙ(k)`. -/
theorem isIrreducible_iff_soDifferential :
    letI := LieRingModule.compLieHom W hρ.soDifferential
    ρ.IsIrreducible ↔ LieModule.IsIrreducible k (LieAlgebra.Orthogonal.so (Fin n) k) W :=
  hρ.pointFunctions_specialOrthogonalGroup.isIrreducible_iff_isIrreducible_differential _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n)

end Representation.HasCoefficientsIn
