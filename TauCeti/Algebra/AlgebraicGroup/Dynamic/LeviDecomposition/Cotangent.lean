/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Lie
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent

/-!
# The differential kernel of the dynamic Levi projection

The modulus in normalized induction uses the determinant on the Lie algebra of the
unipotent radical. The adjoint representation acts on the dual of the cotangent space.
For the dynamic projection from a parabolic to its Levi, the kernel of the differential
in these coordinates identifies with the unipotent Lie ideal inside the parabolic.
-/

public section

open TauCeti TauCeti.Cocharacter Derivation

namespace BialgHom

universe u

/-- The cotangent space at the identity of the dynamic Levi is finitely generated
over the base ring if that of the parabolic is. -/
theorem finite_cotangentSpace_leviGroup {R H : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R)
    [Module.Finite R (Bialgebra.CotangentSpace R l.parabolicGroup)] :
    Module.Finite R (Bialgebra.CotangentSpace R l.leviGroup) :=
  Module.Finite.of_surjective _
    (Bialgebra.cotangentSpaceMap_surjective (CommHopfAlgCat.quotientMapOfLe_surjective
      (_root_.CommHopfAlgCat.of R H) (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)))

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- The Levi projection kills a tangent vector exactly when the corresponding derivation
of the parabolic belongs to the unipotent Lie ideal. -/
theorem dualCotangentMap_parabolicLimitToLevi_eq_zero_iff
    (x : Module.Dual R (Bialgebra.CotangentSpace R
      (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal))) :
    dualCotangentMap (parabolicLimitToLeviCoordinateMap l).hom x = 0 ↔
      HopfIdeal.quotientLieEquiv (parabolicDefiningHopfIdeal l)
        (cotangentLinearEquiv x) ∈ unipotentLieIdeal (B := R) l := by
  rw [← (cotangentLinearEquiv (R := R) (B := R) (A :=
    H ⧸ (leviDefiningHopfIdeal l).toIdeal)).map_eq_zero_iff,
    cotangentLinearEquiv_dualCotangentMap,
    CommHopfAlgCat.derivationComp_eq_zero_iff_vanishes_kernelHopfIdeal,
    ← HopfIdeal.mem_lieSubalgebra_iff]
  rw [kernelHopfIdeal_parabolicLimitToLeviCoordinateMap, CommHopfAlgCat.hom_mkQuotient,
    mem_unipotentLieIdeal, ← HopfIdeal.quotientLieEquiv_symm_mem_lieSubalgebra_map_iff,
    LieEquiv.symm_apply_apply]

/-- The kernel on cotangent duals identifies linearly with the unipotent Lie ideal. -/
noncomputable def parabolicLimitKerEquivUnipotentLieIdeal :
    LinearMap.ker (dualCotangentMap (parabolicLimitToLeviCoordinateMap l).hom) ≃ₗ[R]
      unipotentLieIdeal (B := R) l := by
  let e := (cotangentLinearEquiv (B := R)).trans
    (HopfIdeal.quotientLieEquiv (B := R) (parabolicDefiningHopfIdeal l)).toLinearEquiv
  refine e.ofSubmodules _ (unipotentLieIdeal (B := R) l).toSubmodule ?_
  refine Submodule.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker]
  exact dualCotangentMap_parabolicLimitToLevi_eq_zero_iff l y

/-- The forward map sends a tangent vector to the corresponding ambient derivation
in the Lie algebra of the parabolic. -/
@[simp↓]
theorem coe_parabolicLimitKerEquivUnipotentLieIdeal_apply
    (x : LinearMap.ker (dualCotangentMap (parabolicLimitToLeviCoordinateMap l).hom)) :
    (l.parabolicLimitKerEquivUnipotentLieIdeal x).val =
      HopfIdeal.quotientLieEquiv (parabolicDefiningHopfIdeal l)
        (cotangentLinearEquiv x.val) := by
  unfold parabolicLimitKerEquivUnipotentLieIdeal
  rw [LinearEquiv.ofSubmodules_apply, LinearEquiv.trans_apply]
  exact (rfl)

/-- The inverse first factors a derivation through the parabolic coordinate ring,
then reads it as a functional on the cotangent space. -/
@[simp↓]
theorem coe_parabolicLimitKerEquivUnipotentLieIdeal_symm_apply
    (x : unipotentLieIdeal (B := R) l) :
    (l.parabolicLimitKerEquivUnipotentLieIdeal.symm x).val =
      (cotangentLinearEquiv (B := R)).symm
        ((HopfIdeal.quotientLieEquiv (parabolicDefiningHopfIdeal l)).symm x.val) := by
  unfold parabolicLimitKerEquivUnipotentLieIdeal
  rw [LinearEquiv.ofSubmodules_symm_apply, LinearEquiv.symm_trans_apply]
  exact (rfl)

end BialgHom
