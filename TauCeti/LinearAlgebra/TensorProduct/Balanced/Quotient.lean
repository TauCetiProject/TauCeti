/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension

/-!
# Inducing a quotient of the regular module

For a homomorphism `f : R →+* S` of arbitrary rings and a left ideal `N` of `R`,
extending the regular quotient `R ⧸ N` gives `S ⧸ S f(N)`. Here `S f(N)` denotes the
left span of the image of `N`, without requiring it to be a two-sided ideal.
The equivalence sends `s ⊗ [r]` to `[s * f r]`, and its inverse sends `[s]` to `s ⊗ [1]`.
This describes induced modules presented by relations without a flatness assumption.
-/

public section

noncomputable section

namespace TauCeti.BalancedExtension

variable {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (N : Submodule R R)

/-- The left relations obtained by placing a left ideal along a ring homomorphism. -/
def quotientRelations : Submodule S S := Submodule.span S (f '' (N : Set R))

/-- The induced relations are exactly the left span of the image of the original ones. -/
theorem quotientRelations_def : quotientRelations f N = Submodule.span S (f '' (N : Set R)) :=
  (rfl)

private def quotientGenerator : R ⧸ N →ₛₗ[f] S ⧸ quotientRelations f N :=
  N.liftQ (((quotientRelations f N).mkQ).comp f.toSemilinearMap)
    (fun r hr ↦ Submodule.Quotient.mk_eq_zero _ |>.mpr
      (Submodule.subset_span ⟨r, hr, rfl⟩))

@[simp]
private theorem quotientGenerator_mk (r : R) :
    quotientGenerator f N (Submodule.Quotient.mk r) = (quotientRelations f N).mkQ (f r) :=
  (rfl)

private def quotientForward : BalancedExtension f (R ⧸ N) →ₗ[S] S ⧸ quotientRelations f N :=
  lift (quotientGenerator f N)

@[simp]
private theorem quotientForward_tmul (s : S) (r : R) :
    quotientForward f N (tmul f s (Submodule.Quotient.mk r)) =
      (quotientRelations f N).mkQ (s * f r) := by
  rw [quotientForward, lift_tmul, quotientGenerator_mk, ← map_smul, smul_eq_mul]

private def quotientBackward : S ⧸ quotientRelations f N →ₗ[S] BalancedExtension f (R ⧸ N) :=
  (quotientRelations f N).liftQ
    ((LinearMap.ringLmapEquivSelf S ℤ _).symm (tmul f 1 (N.mkQ 1))) (by
      rw [quotientRelations_def, Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.ringLmapEquivSelf_symm_apply,
        LinearMap.smulRight_apply, one_apply_eq_self,
        ← one_tmul_smul]
      rw [← map_smul, smul_eq_mul, mul_one,
        Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hr, tmul_zero])

@[simp]
private theorem quotientBackward_mk (s : S) :
    quotientBackward f N (Submodule.Quotient.mk s) =
      tmul f s (N.mkQ 1) := by
  simp only [quotientBackward, Submodule.mkQ_apply, Submodule.liftQ_apply,
    LinearMap.ringLmapEquivSelf_symm_apply, LinearMap.smulRight_apply,
    one_apply_eq_self, smul_tmul, mul_one]

/-- Inducing a quotient of the regular module identifies it with the quotient by the left
span of the placed relations. No injectivity or flatness assumption on `f` is needed. -/
def quotientEquiv : BalancedExtension f (R ⧸ N) ≃ₗ[S] S ⧸ quotientRelations f N :=
  LinearEquiv.ofLinearMap (quotientForward f N) (quotientBackward f N)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨s, rfl⟩ := (quotientRelations f N).mkQ_surjective x
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, quotientBackward_mk,
        quotientForward_tmul, map_one, mul_one, LinearMap.id_apply])
    (by
      apply hom_ext
      intro r
      obtain ⟨r, rfl⟩ := N.mkQ_surjective r
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, quotientForward_tmul,
        quotientBackward_mk,
        LinearMap.id_apply]
      rw [← tmul_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one])

/-- The induced equivalence multiplies a scalar by a representative of the regular quotient. -/
@[simp]
theorem quotientEquiv_tmul (s : S) (r : R) :
    quotientEquiv f N (tmul f s (Submodule.Quotient.mk r)) =
      (quotientRelations f N).mkQ (s * f r) := by
  simpa only [quotientEquiv, LinearEquiv.coe_ofLinearMap, Submodule.mkQ_apply] using
    quotientForward_tmul f N s r

/-- The inverse inserts the class of the unit as the right tensor factor. -/
@[simp]
theorem quotientEquiv_symm_mk (s : S) :
    (quotientEquiv f N).symm (Submodule.Quotient.mk s) =
      tmul f s (N.mkQ 1) :=
  quotientBackward_mk f N s

end TauCeti.BalancedExtension
