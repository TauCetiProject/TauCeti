/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.OfPoints.Differential
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.PointFunctions
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Smooth
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Tangent
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointsDifferential
import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Connected

/-!
# Rational representations of the special orthogonal group and of its Lie algebra

Let `k` be an algebraically closed field of characteristic zero. A representation `ρ` of the matrix
group `SOₙ(k)` is rational when it is finite-dimensional and its matrix entries are polynomials in
the entries of `g`, that is, when
`ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions`. The polynomial
functions on `SOₙ(k)` are the coordinate functions of the algebraic group `SOₙ`
(`TauCeti.SpecialOrthogonal.pointFunctions_pointsMulEquiv_symm`), which is connected and has as
tangent Lie algebra the skew-symmetric matrices `𝔰𝔬ₙ(k)`. So `ρ` has a differential

`dρ : 𝔰𝔬ₙ(k) →ₗ⁅k⁆ End W`,

`Representation.HasCoefficientsIn.soDifferential`, and `ρ` and `dρ` have the same stable subspaces,
the same fixed vectors and the same intertwiners. On column vectors `kⁿ`, where a matrix acts by
multiplication, the differential is matrix multiplication.

The differential is a case of `Representation.HasCoefficientsIn.differential`
(`Representation.HasCoefficientsIn.soDifferential_eq_differential`), so it obeys the usual formulas
on tensor products, duals and spaces of linear maps. Subrepresentations correspond to Lie
submodules, intertwiners to Lie module morphisms, and equivalences to Lie module isomorphisms.

## Main definitions

* `Representation.HasCoefficientsIn.soDifferential`: the differential of a rational representation
  of `SOₙ(k)`.
* `Representation.HasCoefficientsIn.soSubrepresentationOrderIso`,
  `Representation.HasCoefficientsIn.soIntertwiningMapEquiv` and
  `Representation.HasCoefficientsIn.soEquivLieModuleEquiv`: the bijections with Lie submodules, Lie
  module morphisms and Lie module isomorphisms.

## Main results

* `Representation.HasCoefficientsIn.soDifferential_of_apply_eq_mulVecLin`: matrix multiplication on
  column vectors, which is rational by
  `Representation.hasCoefficientsIn_polynomialFunctions_of_apply_eq_mulVecLin`, differentiates to
  matrix multiplication.
* `Representation.HasCoefficientsIn.soDifferential_tprod_tmul`,
  `Representation.HasCoefficientsIn.soDifferential_dual_apply` and
  `Representation.HasCoefficientsIn.soDifferential_linHom_apply`: the differentials of tensor
  products, duals and spaces of linear maps.
* `Representation.HasCoefficientsIn.mem_invtSubmodule_iff_forall_mem_invtSubmodule_soDifferential`,
  `Representation.HasCoefficientsIn.mem_invariants_iff_forall_soDifferential_apply_eq_zero`,
  `Representation.HasCoefficientsIn.isIntertwiningMap_iff_forall_map_soDifferential` and
  `Representation.HasCoefficientsIn.isIrreducible_iff_isIrreducible_soDifferential`: the comparison
  of stable subspaces, fixed vectors, intertwiners and irreducibility.

## References

* J. S. Milne, *Algebraic Groups* (2022), Proposition 10.31.
* R. Goodman, N. R. Wallach, *Symmetry, Representations, and Invariants*, §§1.4–1.5 and 2.2.
-/

public section

open Matrix TauCeti TensorProduct WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

-- `Matrix.specialOrthogonalGroup` reads the transpose as a `star`, through the trivial star
-- structure on the commutative coefficient ring, as in `Mathlib.LinearAlgebra.UnitaryGroup`.
attribute [local instance] starRingOfComm

namespace Representation.HasCoefficientsIn

open TauCeti.SpecialOrthogonal

section PointFunctions

variable {k : Type*} [CommRing k] {n : ℕ} {W : Type*} [AddCommMonoid W] [Module k W]
  {ρ : Representation k (Matrix.specialOrthogonalGroup (Fin n) k) W}

/-- A rational representation of the special orthogonal group has coefficients in the coordinate
functions of `SOₙ`. -/
theorem pointFunctions_specialOrthogonalGroup
    (hρ : ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions) :
    ρ.HasCoefficientsIn
      (HopfAlgebra.pointFunctions (pointsMulEquiv k n (A := k)).symm) :=
  pointFunctions_pointsMulEquiv_symm k n ▸ hρ

end PointFunctions

variable {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ} {W V : Type*} [AddCommGroup W]
  [Module k W] [AddCommGroup V] [Module k V]
  {ρ : Representation k (Matrix.specialOrthogonalGroup (Fin n) k) W}
  {σ : Representation k (Matrix.specialOrthogonalGroup (Fin n) k) V}
  [Invertible (2 : k)]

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
    rw [Equiv.coe_refl, Matrix.submatrix_id_id]

/-- **The Leibniz rule**: `d(ρ ⊗ σ) X (w ⊗ v) = dρ X w ⊗ v + w ⊗ dσ X v`. -/
@[simp]
theorem soDifferential_tprod_tmul
    (hρ : ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions)
    (hσ : σ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions)
    (X : LieAlgebra.Orthogonal.so (Fin n) k) (w : W) (v : V) :
    (hρ.tprod hσ).soDifferential X (w ⊗ₜ v) =
      hρ.soDifferential X w ⊗ₜ v + w ⊗ₜ hσ.soDifferential X v :=
  hρ.pointFunctions_specialOrthogonalGroup.differential_tprod_tmul
    hσ.pointFunctions_specialOrthogonalGroup _ X w v

/-- **The differential of a dual representation** is `(dρ* X φ)(w) = -φ(dρ X w)`. -/
@[simp]
theorem soDifferential_dual_apply
    (hρ : ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions)
    (X : LieAlgebra.Orthogonal.so (Fin n) k) (φ : Module.Dual k W) (w : W) :
    (hρ.dual fun _ ↦ comp_inv_mem_polynomialFunctions).soDifferential X φ w =
      -φ (hρ.soDifferential X w) :=
  hρ.pointFunctions_specialOrthogonalGroup.differential_dual_apply _ X φ w

/-- **The differential of a space of linear maps** is `T ↦ dσ X ∘ T - T ∘ dρ X`. -/
@[simp]
theorem soDifferential_linHom_apply
    (hρ : ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions)
    (hσ : σ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions)
    (X : LieAlgebra.Orthogonal.so (Fin n) k) (T : W →ₗ[k] V) :
    (hρ.linHom hσ fun _ ↦ comp_inv_mem_polynomialFunctions).soDifferential X T =
      hσ.soDifferential X ∘ₗ T - T ∘ₗ hρ.soDifferential X :=
  hρ.pointFunctions_specialOrthogonalGroup.differential_linHom_apply
    hσ.pointFunctions_specialOrthogonalGroup _ X T

variable [CharZero k]
  (hρ : ρ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions)
include hρ

/-- **Stable subspaces**: a subspace is preserved by `SOₙ(k)` exactly when it is preserved by
`𝔰𝔬ₙ(k)`. -/
theorem mem_invtSubmodule_iff_forall_mem_invtSubmodule_soDifferential (S : Submodule k W) :
    S ∈ ρ.invtSubmodule ↔ ∀ X, S ∈ Module.End.invtSubmodule (hρ.soDifferential X) :=
  hρ.pointFunctions_specialOrthogonalGroup
    |>.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) S

/-- **Fixed vectors**: a vector is fixed by `SOₙ(k)` exactly when `𝔰𝔬ₙ(k)` kills it. -/
theorem mem_invariants_iff_forall_soDifferential_apply_eq_zero (w : W) :
    w ∈ ρ.invariants ↔ ∀ X, hρ.soDifferential X w = 0 :=
  hρ.pointFunctions_specialOrthogonalGroup.mem_invariants_iff_forall_differential_apply_eq_zero _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) w

/-- **Intertwiners**: a linear map between rational representations commutes with `SOₙ(k)` exactly
when it commutes with `𝔰𝔬ₙ(k)`. -/
theorem isIntertwiningMap_iff_forall_map_soDifferential
    (hσ : σ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions)
    (f : W →ₗ[k] V) :
    IsIntertwiningMap ρ σ f ↔ ∀ X w, f (hρ.soDifferential X w) = hσ.soDifferential X (f w) :=
  hρ.pointFunctions_specialOrthogonalGroup.isIntertwiningMap_iff_forall_map_differential
    hσ.pointFunctions_specialOrthogonalGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) f

/-- **Irreducibility**: a rational representation of `SOₙ(k)` is irreducible exactly when it is
irreducible for `𝔰𝔬ₙ(k)`. -/
theorem isIrreducible_iff_isIrreducible_soDifferential :
    letI := LieRingModule.compLieHom W hρ.soDifferential
    ρ.IsIrreducible ↔ LieModule.IsIrreducible k (LieAlgebra.Orthogonal.so (Fin n) k) W :=
  hρ.pointFunctions_specialOrthogonalGroup.isIrreducible_iff_isIrreducible_differential _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n)

/-- **Subrepresentations are Lie submodules**: a subrepresentation of a rational representation of
`SOₙ(k)` and the `𝔰𝔬ₙ(k)`-submodule with the same underlying subspace correspond. -/
noncomputable def soSubrepresentationOrderIso :
    letI := LieRingModule.compLieHom W hρ.soDifferential
    Subrepresentation ρ ≃o LieSubmodule k (LieAlgebra.Orthogonal.so (Fin n) k) W :=
  hρ.pointFunctions_specialOrthogonalGroup.subrepresentationOrderIso _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n)

/-- The Lie submodule of a subrepresentation has the same underlying subspace. -/
@[simp]
theorem soSubrepresentationOrderIso_toSubmodule (S : Subrepresentation ρ) :
    letI := LieRingModule.compLieHom W hρ.soDifferential
    (hρ.soSubrepresentationOrderIso S).toSubmodule = S.toSubmodule :=
  hρ.pointFunctions_specialOrthogonalGroup.subrepresentationOrderIso_toSubmodule _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) S

/-- The subrepresentation of a Lie submodule has the same underlying subspace. -/
@[simp]
theorem soSubrepresentationOrderIso_symm_toSubmodule
    (N : letI := LieRingModule.compLieHom W hρ.soDifferential
      LieSubmodule k (LieAlgebra.Orthogonal.so (Fin n) k) W) :
    letI := LieRingModule.compLieHom W hρ.soDifferential
    (hρ.soSubrepresentationOrderIso.symm N).toSubmodule = N.toSubmodule :=
  hρ.pointFunctions_specialOrthogonalGroup.subrepresentationOrderIso_symm_toSubmodule _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) N

variable (hσ : σ.HasCoefficientsIn (Matrix.specialOrthogonalGroup (Fin n) k).polynomialFunctions)
include hσ

/-- **Intertwiners are morphisms of Lie modules**: the linear equivalence between the intertwiners
of two rational representations of `SOₙ(k)` and the morphisms of the `𝔰𝔬ₙ(k)`-modules given by
their differentials. It retains the underlying linear map. -/
noncomputable def soIntertwiningMapEquiv :
    letI := LieRingModule.compLieHom W hρ.soDifferential
    letI := LieRingModule.compLieHom V hσ.soDifferential
    haveI := LieModule.compLieHom V hσ.soDifferential
    IntertwiningMap ρ σ ≃ₗ[k] (W →ₗ⁅k,LieAlgebra.Orthogonal.so (Fin n) k⁆ V) :=
  hρ.pointFunctions_specialOrthogonalGroup.intertwiningMapEquiv
    hσ.pointFunctions_specialOrthogonalGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n)

/-- The Lie module morphism of an intertwiner is the same linear map. -/
@[simp]
theorem soIntertwiningMapEquiv_apply (f : IntertwiningMap ρ σ) (w : W) :
    letI := LieRingModule.compLieHom W hρ.soDifferential
    letI := LieRingModule.compLieHom V hσ.soDifferential
    hρ.soIntertwiningMapEquiv hσ f w = f w :=
  hρ.pointFunctions_specialOrthogonalGroup.intertwiningMapEquiv_apply
    hσ.pointFunctions_specialOrthogonalGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) f w

/-- The intertwiner of a Lie module morphism is the same linear map. -/
@[simp]
theorem soIntertwiningMapEquiv_symm_apply
    (f : letI := LieRingModule.compLieHom W hρ.soDifferential
      letI := LieRingModule.compLieHom V hσ.soDifferential
      W →ₗ⁅k,LieAlgebra.Orthogonal.so (Fin n) k⁆ V) (w : W) :
    (hρ.soIntertwiningMapEquiv hσ).symm f w = f w :=
  hρ.pointFunctions_specialOrthogonalGroup.intertwiningMapEquiv_symm_apply
    hσ.pointFunctions_specialOrthogonalGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) f w

/-- **Equivalences of representations are isomorphisms of Lie modules**: the equivalences between
two rational representations of `SOₙ(k)` correspond to the isomorphisms of the `𝔰𝔬ₙ(k)`-modules
given by their differentials, with the same underlying linear map. -/
noncomputable def soEquivLieModuleEquiv :
    letI := LieRingModule.compLieHom W hρ.soDifferential
    letI := LieRingModule.compLieHom V hσ.soDifferential
    ρ.Equiv σ ≃ (W ≃ₗ⁅k,LieAlgebra.Orthogonal.so (Fin n) k⁆ V) :=
  hρ.pointFunctions_specialOrthogonalGroup.equivLieModuleEquiv
    hσ.pointFunctions_specialOrthogonalGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n)

/-- The Lie module isomorphism of an equivalence of representations is the same map. -/
@[simp]
theorem soEquivLieModuleEquiv_apply (φ : ρ.Equiv σ) (w : W) :
    letI := LieRingModule.compLieHom W hρ.soDifferential
    letI := LieRingModule.compLieHom V hσ.soDifferential
    hρ.soEquivLieModuleEquiv hσ φ w = φ w :=
  hρ.pointFunctions_specialOrthogonalGroup.equivLieModuleEquiv_apply
    hσ.pointFunctions_specialOrthogonalGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) φ w

/-- The equivalence of representations of a Lie module isomorphism is the same map. -/
@[simp]
theorem soEquivLieModuleEquiv_symm_apply
    (φ : letI := LieRingModule.compLieHom W hρ.soDifferential
      letI := LieRingModule.compLieHom V hσ.soDifferential
      W ≃ₗ⁅k,LieAlgebra.Orthogonal.so (Fin n) k⁆ V) (w : W) :
    (hρ.soEquivLieModuleEquiv hσ).symm φ w = φ w :=
  hρ.pointFunctions_specialOrthogonalGroup.equivLieModuleEquiv_symm_apply
    hσ.pointFunctions_specialOrthogonalGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n) φ w

end Representation.HasCoefficientsIn
