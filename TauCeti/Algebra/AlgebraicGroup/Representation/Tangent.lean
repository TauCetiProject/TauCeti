/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.LinearAlgebra.Eigenspace.AlgHom

/-!
# Tangent matrices of representations

Differentiating a representation's coordinate morphism differentiates its coefficient matrix
entrywise. For an upper-unitriangular coefficient matrix, the tangent matrix is strictly upper
triangular and hence nilpotent. If the coordinate morphism is also surjective, local nilpotence
of the invariant derivation descends from the general-linear coordinate algebra, whether nilpotence
comes from an upper-unitriangular coefficient matrix or directly from nilpotence of the
differentiated comodule action.

Suppose a point of an affine group over a domain scales a tangent vector by a scalar
that is not a root of unity. The vector acts nilpotently on each representation on a
finite torsion-free module. Over a field, the invariant derivation is locally nilpotent.

The differentiated action is also the infinitesimal part of the action of the dual-number point of a
tangent vector, and a morphism from a representation to its twist by an endomorphism of the group
intertwines the differentiated actions up to the differential of that endomorphism.

The other statements work over arbitrary commutative base rings. Tangent matrix entries may take
values in any commutative coefficient algebra. No reducedness or characteristic assumption is
needed.

## Main declarations

* `Derivation.tangentMatrix_derivationComp_coordinateBialgHom_apply`: tangent matrix entries
  are derivatives of coefficient-matrix entries.
* `tangentMatrix_derivationComp_coordinateBialgHom_apply_eq_zero_of_isUpperUnitriangular` in
  `Derivation`: the tangent matrix of an upper-unitriangular representation is strictly upper
  triangular.
* `Derivation.isNilpotent_tangentMatrix_derivationComp_coordinateBialgHom_of_isUpperUnitriangular`:
  that tangent matrix is nilpotent.
* `Derivation.exists_iterate_leftInvariantDerivation_eq_zero_of_isUpperUnitriangular`:
  a faithful upper-unitriangular representation gives locally nilpotent invariant derivations.
* `Derivation.exists_iterate_leftInvariantDerivation_eq_zero_of_isNilpotent_differential`:
  a surjective coordinate representation with nilpotent differentiated action makes the invariant
  derivation locally nilpotent.
* `Derivation.endOfPoint_dualNumberPoint_one_tmul`: the action of a tangent dual-number point.
* `TauCeti.Comodule.comp_differential_eq_derivationComp`: the differentiated form of `F g = σ(g) F`.
* `Derivation.isNilpotent_differential_of_adDerivation_eq_smul`,
  `Derivation.exists_iterate_leftInvariantDerivation_eq_zero_of_adDerivation_eq_smul`: a point
  that scales a tangent vector by a scalar that is not a root of unity gives these
  nilpotence results.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §17.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 14.
-/

public section

namespace Derivation

open TauCeti

section Monoid

variable {R H M B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M] [CommRing B] [Algebra R B] {n : ℕ}

/-- Differentiating a representation's coordinate morphism differentiates each entry of its
coefficient matrix, with values in any commutative coefficient algebra. -/
-- The generic tangent-matrix and derivation computation rules already simplify its left side.
theorem tangentMatrix_derivationComp_coordinateBialgHom_apply
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) (b : Module.Basis (Fin n) R M)
    (i j : Fin n) :
    GeneralLinear.tangentMatrix n
        (derivationComp (Comodule.coordinateBialgHom (H := H) b) d) i j =
      Bialgebra.CounitAlgebra.algEquivSelf R H B (d (Comodule.coefficientMatrix b i j)) := by
  rw [GeneralLinear.tangentMatrix_apply, algEquivSelf_derivationComp_apply]
  -- The coordinate formula uses the bialgebra-hom coercion rather than its algebra-hom coercion.
  exact congrArg (fun h ↦ Bialgebra.CounitAlgebra.algEquivSelf R H B (d h))
    (Comodule.coordinateBialgHom_X b i j)

/-- Differentiating an upper-unitriangular representation gives zero entries on and below the
matrix diagonal, over any commutative coefficient algebra. -/
theorem tangentMatrix_derivationComp_coordinateBialgHom_apply_eq_zero_of_isUpperUnitriangular
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) (b : Module.Basis (Fin n) R M)
    (hb : (Comodule.coefficientMatrix (C := H) b).IsUpperUnitriangular)
    (i j : Fin n) (hji : j ≤ i) :
    GeneralLinear.tangentMatrix n
      (derivationComp (Comodule.coordinateBialgHom (H := H) b) d) i j = 0 := by
  rw [d.tangentMatrix_derivationComp_coordinateBialgHom_apply b]
  rcases eq_or_lt_of_le hji with rfl | hji
  · rw [hb.apply_diag, d.map_one_eq_zero, map_zero]
  · rw [hb.isUpperTriangular hji, map_zero, map_zero]

/-- Differentiating an upper-unitriangular representation gives a nilpotent matrix over
any commutative coefficient algebra. No characteristic or reducedness assumption is needed. -/
theorem isNilpotent_tangentMatrix_derivationComp_coordinateBialgHom_of_isUpperUnitriangular
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) (b : Module.Basis (Fin n) R M)
    (hb : (Comodule.coefficientMatrix (C := H) b).IsUpperUnitriangular) :
    IsNilpotent (GeneralLinear.tangentMatrix n
      (derivationComp (Comodule.coordinateBialgHom (H := H) b) d)) := by
  have hzero :=
    d.tangentMatrix_derivationComp_coordinateBialgHom_apply_eq_zero_of_isUpperUnitriangular b hb
  exact Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero
    (fun _ _ hji ↦ hzero _ _ hji.le) (fun i ↦ hzero i i le_rfl)

/-- A faithful upper-unitriangular representation makes every invariant tangent derivation
locally nilpotent on the coordinate ring, over any commutative base ring. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_of_isUpperUnitriangular
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (b : Module.Basis (Fin n) R M)
    (hb : (Comodule.coefficientMatrix (C := H) b).IsUpperUnitriangular)
    (hf : Function.Surjective (Comodule.coordinateBialgHom (H := H) b)) :
    ∀ h, ∃ m, (Bialgebra.leftInvariantDerivation d)^[m] h = 0 :=
  BialgHom.exists_iterate_leftInvariantDerivation_eq_zero_of_surjective
    (Comodule.coordinateBialgHom (H := H) b) hf d
    (GeneralLinear.exists_iterate_leftInvariantDerivation_eq_zero n _
      (d.isNilpotent_tangentMatrix_derivationComp_coordinateBialgHom_of_isUpperUnitriangular b hb))

end Monoid

section Differential

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M] {n : ℕ}

/-- **Nilpotence in a faithful representation forces local nilpotence of the invariant derivation.**
If the coordinate map of a finite basis `b` is surjective and `Comodule.differential d` is
nilpotent on `M`, then `Bialgebra.leftInvariantDerivation d` is locally nilpotent on `H`. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_of_isNilpotent_differential
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (b : Module.Basis (Fin n) R M)
    (hf : Function.Surjective (Comodule.coordinateBialgHom (H := H) b))
    (hd : IsNilpotent (Comodule.differential (R := R) (H := H) (M := M) d)) :
    ∀ h, ∃ m, (Bialgebra.leftInvariantDerivation d)^[m] h = 0 := by
  refine BialgHom.exists_iterate_leftInvariantDerivation_eq_zero_of_surjective
    (Comodule.coordinateBialgHom (H := H) b) hf d
    (GeneralLinear.exists_iterate_leftInvariantDerivation_eq_zero n _ ?_)
  rw [d.tangentMatrix_comp_coordinateBialgHom b]
  exact hd.map (LinearMap.toMatrixAlgEquiv b).toRingHom

end Differential

section Action

open Comodule DualNumber TensorProduct WithConv

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M]

/-- **The action of a tangent dual-number point.** The `R[ε]`-point `1 + ε d` given by a tangent
vector `d` takes `m` to `m + ε d(m)`, where `d(m)` is the differentiated action. -/
theorem endOfPoint_dualNumberPoint_one_tmul (d : Derivation R H (Bialgebra.CounitAlgebra R H R))
    (m : M) : endOfPoint M d.dualNumberPoint.ofConv (1 ⊗ₜ[R] m) =
      1 ⊗ₜ m + (DualNumber.eps : R[ε]) ⊗ₜ differential (R := R) (H := H) (M := M) d m := by
  have h1 : m = TensorProduct.rid R M ((Coalgebra.counit (R := R) (A := H)).lTensor M
      (coact (R := R) (C := H) m)) := by
    rw [Comodule.lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]
  rw [endOfPoint_tmul, one_smul, differential_apply]
  nth_rw 2 [h1]
  induction coact (R := R) (C := H) m with
  | add a b ha hb => simp only [map_add, tmul_add, ha, hb]; abel
  | tmul n h =>
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.comm_tmul,
      LinearMap.tensorComponent_tmul, TensorProduct.rid_tmul, Derivation.dualNumberPoint_apply,
      LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe, tmul_smul,
      add_tmul, Algebra.algebraMap_self_apply]
    congr 1
    · rw [smul_tmul']; congr 1; ext <;> simp
    · rw [smul_tmul']; congr 1; ext <;> simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- Let `F` be a morphism from a representation `M` to its twist by an endomorphism `σ` of the
group, that is `F g = σ(g) F` for all points `g`. Then `F d = dσ(d) F` on `M` for each tangent
vector `d` at the identity. -/
theorem _root_.TauCeti.Comodule.comp_differential_eq_derivationComp {σ : H →ₐc[R] H}
    {F : Module.End R M} (hF : F.rTensor H ∘ₗ coact (R := R) (C := H) (M := M) =
      corestrictCoact (M := M) σ.toCoalgHom ∘ₗ F)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    F ∘ₗ differential (R := R) (H := H) (M := M) d =
      differential (R := R) (H := H) (M := M) (derivationComp σ d) ∘ₗ F := by
  refine LinearMap.ext fun m ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← differential_corestrict M σ d (F m)]
  -- `F` is a morphism to `M` with the coaction corestricted along `σ`.
  have h : TensorProduct.map F LinearMap.id ∘ₗ coact (R := R) (C := H) (M := M) =
      (Corestrict (M := M) σ.toCoalgHom).coact ∘ₗ F := by
    rw [corestrict_coact, ← hF, LinearMap.rTensor_def]
  exact @Hom.map_differential R H M M _ _ _ _ _ _ _ _ (Corestrict σ.toCoalgHom)
    (@Hom.mk R H M M _ _ _ _ _ _ _ _ _ (Corestrict σ.toCoalgHom) F h) d m

end Action

section Scaled

variable {k H M : Type*} [CommRing k] [IsDomain k] [CommRing H] [HopfAlgebra k H] [AddCommGroup M]
  [Module k M] [Comodule k H M] {d : Derivation k H (Bialgebra.CounitAlgebra k H k)}
  {g : WithConv (H →ₐ[k] k)} {c : k}

/-- Let `g` be a point of an affine group over a domain. Suppose `Ad(g) d = c • d`
and `c` is not a root of unity. Then `d` acts nilpotently on each representation
on a finite torsion-free module. -/
theorem isNilpotent_differential_of_adDerivation_eq_smul [Module.Finite k M]
    [Module.IsTorsionFree k M] (hc : ¬IsOfFinOrder c)
    (h : adDerivation k ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k).symm g) d = c • d) :
    IsNilpotent (Comodule.differential (R := k) (H := H) (M := M) d) := by
  refine (Algebra.IsIntegral.isIntegral (R := k) _).isAlgebraic.isNilpotent_of_mul_eq_smul_mul
    ((Group.isUnit g).map (Comodule.basePointsRepresentation (H := H) M)) hc ?_
  rw [Comodule.basePointsRepresentation_mul_differential, h, _root_.map_smul, smul_mul_assoc]

end Scaled

section ScaledField

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  {d : Derivation k H (Bialgebra.CounitAlgebra k H k)}
  {g : WithConv (H →ₐ[k] k)} {c : k}

/-- **A tangent vector scaled by a rational point is nilpotent.** Let `Ad(g) d = c • d` for a point
`g` of an affine group over a field, where `c` is not a root of unity. Then the invariant derivation
of `d` is locally nilpotent. For the monodromy operator of a Weil–Deligne parameter, `g` is the
image of a Frobenius element and `c` is a power of `q`. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_of_adDerivation_eq_smul
    (hc : ¬IsOfFinOrder c)
    (h : adDerivation k ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k).symm g) d = c • d)
    (x : H) : ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] x = 0 := by
  refine Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isNilpotent
    (fun N hN ↦ ?_) x
  have : Module.Finite k N := hN
  exact isNilpotent_differential_of_adDerivation_eq_smul hc h

end ScaledField

end Derivation
