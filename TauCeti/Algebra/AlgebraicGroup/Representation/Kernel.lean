/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient

/-!
# The Lie algebra of a representation kernel

For a finite free representation of an affine group, the differential of its coordinate
morphism is the differentiated comodule action. Consequently the Lie algebra of its
scheme-theoretic kernel consists exactly of the tangent vectors acting by zero. In particular
the differential of a faithful representation over a field is injective
(`TauCeti.Comodule.IsFaithful.differential_injective`), so a faithful representation is a faithful
module over the Lie algebra (`TauCeti.Comodule.IsFaithful.isFaithful_differentialLieModule`).
Without a faithful representation, a tangent
vector is still zero as soon as it acts by zero on every finite-dimensional representation
(`Derivation.eq_zero_iff_forall_differential_eq_zero`).

The statements work over an arbitrary commutative base ring. A basis describes the coordinate
morphism to the general linear group; the vanishing criterion is intrinsic to the comodule.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 10.

The proof combines `Derivation.apply_matrixCoefficient`, the tangent-matrix equivalence for
the general linear group, and `TauCeti.CommHopfAlgCat.lieSubalgebra_kernelHopfIdeal`.
-/

public section

namespace Derivation

open TauCeti TauCeti.Comodule

universe u v w

section Matrix

variable {R : Type u} {H : Type v} {M : Type w}
variable [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M] {n : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In a finite basis, differentiating the coordinate morphism of a representation gives
the matrix of the differentiated comodule action. -/
theorem tangentMatrix_comp_coordinateBialgHom
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (b : Module.Basis (Fin n) R M) :
    GeneralLinear.tangentMatrix n (derivationComp (coordinateBialgHom (H := H) b) d) =
      LinearMap.toMatrix b b (differential (R := R) (H := H) (M := M) d) := by
  ext i j
  rw [GeneralLinear.tangentMatrix_apply, algEquivSelf_derivationComp_apply,
    LinearMap.toMatrix_apply]
  erw [coordinateBialgHom_X, coefficientMatrix_apply]
  exact d.apply_matrixCoefficient (b.coord i) (b j)

end Matrix

section Kernel

variable {R H : Type u} {M : Type w}
variable [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M] {n : ℕ}

/-- A tangent vector lies in the Lie algebra of a representation's scheme-theoretic kernel
exactly when its differentiated action is zero. -/
@[simp↓]
theorem mem_lieSubalgebra_kernel_coordinateBialgHom_iff
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (b : Module.Basis (Fin n) R M) :
    d ∈ (CommHopfAlgCat.kernelHopfIdeal
      (CommHopfAlgCat.ofHom (coordinateBialgHom (H := H) b))).lieSubalgebra (B := R) ↔
      differential (R := R) (H := H) (M := M) d = 0 := by
  rw [CommHopfAlgCat.lieSubalgebra_kernelHopfIdeal,
    LieIdeal.mem_toLieSubalgebra, LieHom.mem_ker, derivationCompLieHom_apply]
  rw [← (GeneralLinear.tangentLinearEquivMatrix (R := R) (B := R) n).map_eq_zero_iff,
    GeneralLinear.tangentLinearEquivMatrix_apply,
    CommHopfAlgCat.hom_ofHom, tangentMatrix_comp_coordinateBialgHom]
  exact (LinearMap.toMatrix b b).map_eq_zero_iff

end Kernel

/-- **The finite-dimensional representations separate tangent vectors.** A tangent vector at the
identity of an affine group over a field is zero exactly when it acts by zero on every
finite-dimensional representation. The group need not be of finite type, so it need not have a
faithful finite-dimensional representation. -/
theorem eq_zero_iff_forall_differential_eq_zero {k : Type u} {H : Type v} [Field k] [CommRing H]
    [HopfAlgebra k H] (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    d = 0 ↔ ∀ (V : Type v) [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Finite k V],
      differential (R := k) (H := H) (M := V) d = 0 := by
  refine ⟨fun h _ ↦ by simp [h], fun h ↦ ext fun a ↦ ?_⟩
  obtain ⟨M, ξ, m, rfl⟩ := FGComoduleCat.exists_matrixCoefficient_eq (K := k) a
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  apply (Bialgebra.CounitAlgebra.algEquivSelf k H k).injective
  rw [d.apply_matrixCoefficient ξ m, h M, LinearMap.zero_apply, map_zero, zero_apply, map_zero]

end Derivation

namespace TauCeti.Comodule

universe u

variable {k H V : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V] [Comodule k H V]

/-- **The differential of a faithful representation is injective.** -/
theorem IsFaithful.differential_injective (hV : IsFaithful (k := k) (H := H) (V := V)) :
    Function.Injective (differential (R := k) (H := H) (M := V)) := by
  have := hV.finite
  let b := Module.finBasis k V
  refine (injective_iff_map_eq_zero _).mpr fun d hd ↦ ?_
  refine (injective_iff_map_eq_zero _).mp (derivationCompLieHom_injective_of_surjective _
    ((coordinateBialgHom_surjective_iff_isFaithful b).mpr hV)) d ?_
  rwa [← Derivation.mem_lieSubalgebra_kernel_coordinateBialgHom_iff d b,
    CommHopfAlgCat.lieSubalgebra_kernelHopfIdeal, LieIdeal.mem_toLieSubalgebra,
    LieHom.mem_ker] at hd

attribute [local instance 100] LieRing.ofAssociativeRing in
attribute [local instance] differentialLieRingModule differentialLieModule in
/-- A faithful representation of an affine group is a faithful module over its Lie algebra, for the
Lie module structure `differentialLieRingModule`. -/
theorem IsFaithful.isFaithful_differentialLieModule
    (hV : IsFaithful (k := k) (H := H) (V := V)) :
    LieModule.IsFaithful k (Derivation k H (Bialgebra.CounitAlgebra k H k)) V := by
  rw [LieModule.isFaithful_iff, toEnd_eq_differential]
  exact hV.differential_injective

end TauCeti.Comodule
