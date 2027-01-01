/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.OfPoints.Differential
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.PointFunctions
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Tangent.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Symplectic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointsDifferential
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Connected

/-!
# Rational representations of the symplectic group and of its Lie algebra

Let `k` be an algebraically closed field of characteristic zero. A representation `ρ` of the matrix
group `Sp₂ᵣ(k)` is rational when it is finite-dimensional and its matrix entries are polynomials in
the entries of `g`: `ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions`.
The polynomial functions on `Sp₂ᵣ(k)` are the coordinate functions of the algebraic group `Sp₂ᵣ`
(`TauCeti.Symplectic.pointFunctions_symplecticGroupMulEquivPoints`), which is connected and has
tangent Lie algebra `𝔰𝔭₂ᵣ(k)`. So `ρ` has a differential

`dρ : 𝔰𝔭₂ᵣ(k) →ₗ⁅k⁆ End W`,

`Representation.HasCoefficientsIn.spDifferential`, and `ρ` and `dρ` have the same stable subspaces,
the same fixed vectors and the same intertwiners. On the standard representation `k²ʳ` the
differential is matrix multiplication.

The differential is a case of `Representation.HasCoefficientsIn.differential`
(`Representation.HasCoefficientsIn.spDifferential_eq_differential`), so it obeys the usual formulas
on tensor products, duals and spaces of linear maps. Subrepresentations correspond to Lie
submodules, intertwiners to Lie module morphisms, and equivalences to Lie module isomorphisms.

## Main definitions

* `Representation.HasCoefficientsIn.spDifferential`: the differential of a rational representation
  of `Sp₂ᵣ(k)`.
* `Representation.HasCoefficientsIn.spSubrepresentationOrderIso`,
  `Representation.HasCoefficientsIn.spIntertwiningMapEquiv` and
  `Representation.HasCoefficientsIn.spEquivLieModuleEquiv`: the bijections with Lie submodules, Lie
  module morphisms and Lie module isomorphisms.

## Main results

* `TauCeti.Symplectic.hasCoefficientsIn_stdSymplecticRep`: the standard representation is rational.
* `Representation.HasCoefficientsIn.spDifferential_stdSymplecticRep`: the standard representation
  differentiates to matrix multiplication.
* `Representation.HasCoefficientsIn.spDifferential_tprod_tmul`,
  `Representation.HasCoefficientsIn.spDifferential_dual_apply` and
  `Representation.HasCoefficientsIn.spDifferential_linHom_apply`: the differentials of tensor
  products, duals and spaces of linear maps.
* `Representation.HasCoefficientsIn.mem_invtSubmodule_iff_forall_mem_invtSubmodule_spDifferential`,
  `Representation.HasCoefficientsIn.mem_invariants_iff_forall_spDifferential_apply_eq_zero`,
  `Representation.HasCoefficientsIn.isIntertwiningMap_iff_forall_map_spDifferential` and
  `Representation.HasCoefficientsIn.isIrreducible_iff_isIrreducible_spDifferential`: the comparison
  of stable subspaces, fixed vectors, intertwiners and irreducibility.

## References

* J. S. Milne, *Algebraic Groups* (2022), Proposition 10.31.
* R. Goodman, N. R. Wallach, *Symmetry, Representations, and Invariants*, §§1.4–1.5 and 2.2.
-/

public section

open Matrix TauCeti TensorProduct WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Symplectic

/-- The standard representation of the symplectic group is rational. -/
theorem hasCoefficientsIn_stdSymplecticRep (k : Type*) [CommRing k] (r : ℕ) :
    (stdSymplecticRep k r).HasCoefficientsIn
      (Matrix.symplecticGroup (Fin r) k).polynomialFunctions :=
  Representation.hasCoefficientsIn_polynomialFunctions_of_apply_eq_mulVecLin fun g ↦ by ext; simp

end TauCeti.Symplectic

namespace Representation.HasCoefficientsIn

open TauCeti.Symplectic

section PointFunctions

variable {k : Type*} [CommRing k] {r : ℕ} {W : Type*} [AddCommMonoid W] [Module k W]
  {ρ : Representation k (Matrix.symplecticGroup (Fin r) k) W}

/-- A rational representation of the symplectic group has coefficients in the coordinate functions
of `Sp₂ᵣ`. -/
theorem pointFunctions_symplecticGroup
    (hρ : ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions) :
    ρ.HasCoefficientsIn
      (HopfAlgebra.pointFunctions (symplecticGroupMulEquivPoints k r)) :=
  pointFunctions_symplecticGroupMulEquivPoints k r ▸ hρ

end PointFunctions

variable {k : Type*} [Field k] [IsAlgClosed k] {r : ℕ} {W V : Type*} [AddCommGroup W]
  [Module k W] [AddCommGroup V] [Module k V]
  {ρ : Representation k (Matrix.symplecticGroup (Fin r) k) W}
  {σ : Representation k (Matrix.symplecticGroup (Fin r) k) V}

/-- **The differential of a rational representation of the symplectic group**: the representation
of the symplectic Lie algebra on the same space whose matrix entries are the derivatives at the
identity of the matrix entries of `ρ`. -/
noncomputable def spDifferential
    (hρ : ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions) :
    LieAlgebra.Symplectic.sp (Fin r) k →ₗ⁅k⁆ Module.End k W :=
  hρ.pointFunctions_symplecticGroup.differential (tangentLieEquivSp r).symm

/-- The differential of a rational representation of the symplectic group is its differential as a
representation of the points of `Sp₂ᵣ`. -/
theorem spDifferential_eq_differential
    (hρ : ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions) :
    hρ.spDifferential =
      hρ.pointFunctions_symplecticGroup.differential (tangentLieEquivSp r).symm :=
  (rfl)

/-- **The standard representation differentiates to matrix multiplication.** -/
@[simp]
theorem spDifferential_stdSymplecticRep (h : (stdSymplecticRep k r).HasCoefficientsIn
      (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
    (X : LieAlgebra.Symplectic.sp (Fin r) k) :
    h.spDifferential X = Matrix.mulVecLin (X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) k) := by
  have hX : X = tangentMatrix r ((tangentLieEquivSp (R := k) (B := k) r).symm X) := by
    rw [← tangentLieEquivSp_apply, LieEquiv.apply_symm_apply]
  rw [spDifferential_eq_differential]
  refine (GeneralLinear.differential_eq_mulVecLin_tangentMatrix (definingHopfIdeal k r)
    finSumFinEquiv (M := fun g : Matrix.symplecticGroup (Fin r) k ↦ g.val) (fun g i j ↦ ?_)
    h.pointFunctions_symplecticGroup (fun g ↦ by ext; simp) (tangentLieEquivSp r).symm X).trans ?_
  · simpa [coordinateMap_def] using symplecticGroupMulEquivPoints_apply_genericMatrix k g i j
  · conv_rhs => rw [hX, tangentMatrix_apply_coe]

/-- **The Leibniz rule**: `d(ρ ⊗ σ) X (w ⊗ v) = dρ X w ⊗ v + w ⊗ dσ X v`. -/
@[simp]
theorem spDifferential_tprod_tmul
    (hρ : ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
    (hσ : σ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
    (X : LieAlgebra.Symplectic.sp (Fin r) k) (w : W) (v : V) :
    (hρ.tprod hσ).spDifferential X (w ⊗ₜ v) =
      hρ.spDifferential X w ⊗ₜ v + w ⊗ₜ hσ.spDifferential X v :=
  hρ.pointFunctions_symplecticGroup.differential_tprod_tmul
    hσ.pointFunctions_symplecticGroup _ X w v

/-- **The differential of a dual representation** is `(dρ* X φ)(w) = -φ(dρ X w)`. -/
@[simp]
theorem spDifferential_dual_apply
    (hρ : ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
    (X : LieAlgebra.Symplectic.sp (Fin r) k) (φ : Module.Dual k W) (w : W) :
    (hρ.dual fun _ ↦ comp_inv_mem_polynomialFunctions).spDifferential X φ w =
      -φ (hρ.spDifferential X w) :=
  hρ.pointFunctions_symplecticGroup.differential_dual_apply _ X φ w

/-- **The differential of a space of linear maps** is `T ↦ dσ X ∘ T - T ∘ dρ X`. -/
@[simp]
theorem spDifferential_linHom_apply
    (hρ : ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
    (hσ : σ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
    (X : LieAlgebra.Symplectic.sp (Fin r) k) (T : W →ₗ[k] V) :
    (hρ.linHom hσ fun _ ↦ comp_inv_mem_polynomialFunctions).spDifferential X T =
      hσ.spDifferential X ∘ₗ T - T ∘ₗ hρ.spDifferential X :=
  hρ.pointFunctions_symplecticGroup.differential_linHom_apply
    hσ.pointFunctions_symplecticGroup _ X T

variable [CharZero k]
  (hρ : ρ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
include hρ

/-- **Stable subspaces**: a subspace is preserved by `Sp₂ᵣ(k)` exactly when it is preserved by
`𝔰𝔭₂ᵣ(k)`. -/
theorem mem_invtSubmodule_iff_forall_mem_invtSubmodule_spDifferential (S : Submodule k W) :
    S ∈ ρ.invtSubmodule ↔ ∀ X, S ∈ Module.End.invtSubmodule (hρ.spDifferential X) :=
  hρ.pointFunctions_symplecticGroup.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) S

/-- **Fixed vectors**: a vector is fixed by `Sp₂ᵣ(k)` exactly when `𝔰𝔭₂ᵣ(k)` kills it. -/
theorem mem_invariants_iff_forall_spDifferential_apply_eq_zero (w : W) :
    w ∈ ρ.invariants ↔ ∀ X, hρ.spDifferential X w = 0 :=
  hρ.pointFunctions_symplecticGroup.mem_invariants_iff_forall_differential_apply_eq_zero _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) w

/-- **Intertwiners**: a linear map between rational representations commutes with `Sp₂ᵣ(k)` exactly
when it commutes with `𝔰𝔭₂ᵣ(k)`. -/
theorem isIntertwiningMap_iff_forall_map_spDifferential
    (hσ : σ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
    (f : W →ₗ[k] V) :
    IsIntertwiningMap ρ σ f ↔ ∀ X w, f (hρ.spDifferential X w) = hσ.spDifferential X (f w) :=
  hρ.pointFunctions_symplecticGroup.isIntertwiningMap_iff_forall_map_differential
    hσ.pointFunctions_symplecticGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) f

/-- **Irreducibility**: a rational representation of `Sp₂ᵣ(k)` is irreducible exactly when it is
irreducible for `𝔰𝔭₂ᵣ(k)`. -/
theorem isIrreducible_iff_isIrreducible_spDifferential :
    letI := LieRingModule.compLieHom W hρ.spDifferential
    ρ.IsIrreducible ↔ LieModule.IsIrreducible k (LieAlgebra.Symplectic.sp (Fin r) k) W :=
  hρ.pointFunctions_symplecticGroup.isIrreducible_iff_isIrreducible_differential _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r)

/-- **Subrepresentations are Lie submodules**: a subrepresentation of a rational representation of
`Sp₂ᵣ(k)` and the `𝔰𝔭₂ᵣ(k)`-submodule with the same underlying subspace correspond. -/
noncomputable def spSubrepresentationOrderIso :
    letI := LieRingModule.compLieHom W hρ.spDifferential
    Subrepresentation ρ ≃o LieSubmodule k (LieAlgebra.Symplectic.sp (Fin r) k) W :=
  hρ.pointFunctions_symplecticGroup.subrepresentationOrderIso _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r)

/-- The Lie submodule of a subrepresentation has the same underlying subspace. -/
@[simp]
theorem spSubrepresentationOrderIso_toSubmodule (S : Subrepresentation ρ) :
    letI := LieRingModule.compLieHom W hρ.spDifferential
    (hρ.spSubrepresentationOrderIso S).toSubmodule = S.toSubmodule :=
  hρ.pointFunctions_symplecticGroup.subrepresentationOrderIso_toSubmodule _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) S

/-- The subrepresentation of a Lie submodule has the same underlying subspace. -/
@[simp]
theorem spSubrepresentationOrderIso_symm_toSubmodule
    (N : letI := LieRingModule.compLieHom W hρ.spDifferential
      LieSubmodule k (LieAlgebra.Symplectic.sp (Fin r) k) W) :
    letI := LieRingModule.compLieHom W hρ.spDifferential
    (hρ.spSubrepresentationOrderIso.symm N).toSubmodule = N.toSubmodule :=
  hρ.pointFunctions_symplecticGroup.subrepresentationOrderIso_symm_toSubmodule _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) N

variable (hσ : σ.HasCoefficientsIn (Matrix.symplecticGroup (Fin r) k).polynomialFunctions)
include hσ

/-- **Intertwiners are morphisms of Lie modules**: the linear equivalence between the intertwiners
of two rational representations of `Sp₂ᵣ(k)` and the morphisms of the `𝔰𝔭₂ᵣ(k)`-modules given by
their differentials. It retains the underlying linear map. -/
noncomputable def spIntertwiningMapEquiv :
    letI := LieRingModule.compLieHom W hρ.spDifferential
    letI := LieRingModule.compLieHom V hσ.spDifferential
    haveI := LieModule.compLieHom V hσ.spDifferential
    IntertwiningMap ρ σ ≃ₗ[k] (W →ₗ⁅k,LieAlgebra.Symplectic.sp (Fin r) k⁆ V) :=
  hρ.pointFunctions_symplecticGroup.intertwiningMapEquiv hσ.pointFunctions_symplecticGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r)

/-- The Lie module morphism of an intertwiner is the same linear map. -/
@[simp]
theorem spIntertwiningMapEquiv_apply (f : IntertwiningMap ρ σ) (w : W) :
    letI := LieRingModule.compLieHom W hρ.spDifferential
    letI := LieRingModule.compLieHom V hσ.spDifferential
    hρ.spIntertwiningMapEquiv hσ f w = f w :=
  hρ.pointFunctions_symplecticGroup.intertwiningMapEquiv_apply hσ.pointFunctions_symplecticGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) f w

/-- The intertwiner of a Lie module morphism is the same linear map. -/
@[simp]
theorem spIntertwiningMapEquiv_symm_apply
    (f : letI := LieRingModule.compLieHom W hρ.spDifferential
      letI := LieRingModule.compLieHom V hσ.spDifferential
      W →ₗ⁅k,LieAlgebra.Symplectic.sp (Fin r) k⁆ V) (w : W) :
    (hρ.spIntertwiningMapEquiv hσ).symm f w = f w :=
  hρ.pointFunctions_symplecticGroup.intertwiningMapEquiv_symm_apply
    hσ.pointFunctions_symplecticGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) f w

/-- **Equivalences of representations are isomorphisms of Lie modules**: the equivalences between
two rational representations of `Sp₂ᵣ(k)` correspond to the isomorphisms of the `𝔰𝔭₂ᵣ(k)`-modules
given by their differentials, with the same underlying linear map. -/
noncomputable def spEquivLieModuleEquiv :
    letI := LieRingModule.compLieHom W hρ.spDifferential
    letI := LieRingModule.compLieHom V hσ.spDifferential
    ρ.Equiv σ ≃ (W ≃ₗ⁅k,LieAlgebra.Symplectic.sp (Fin r) k⁆ V) :=
  hρ.pointFunctions_symplecticGroup.equivLieModuleEquiv hσ.pointFunctions_symplecticGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r)

/-- The Lie module isomorphism of an equivalence of representations is the same map. -/
@[simp]
theorem spEquivLieModuleEquiv_apply (φ : ρ.Equiv σ) (w : W) :
    letI := LieRingModule.compLieHom W hρ.spDifferential
    letI := LieRingModule.compLieHom V hσ.spDifferential
    hρ.spEquivLieModuleEquiv hσ φ w = φ w :=
  hρ.pointFunctions_symplecticGroup.equivLieModuleEquiv_apply hσ.pointFunctions_symplecticGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) φ w

/-- The equivalence of representations of a Lie module isomorphism is the same map. -/
@[simp]
theorem spEquivLieModuleEquiv_symm_apply
    (φ : letI := LieRingModule.compLieHom W hρ.spDifferential
      letI := LieRingModule.compLieHom V hσ.spDifferential
      W ≃ₗ⁅k,LieAlgebra.Symplectic.sp (Fin r) k⁆ V) (w : W) :
    (hρ.spEquivLieModuleEquiv hσ).symm φ w = φ w :=
  hρ.pointFunctions_symplecticGroup.equivLieModuleEquiv_symm_apply
    hσ.pointFunctions_symplecticGroup _
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k r) φ w

end Representation.HasCoefficientsIn
