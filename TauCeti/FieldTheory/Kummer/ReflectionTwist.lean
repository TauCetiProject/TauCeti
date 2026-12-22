/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Kummer.Dihedral
public import TauCeti.NumberTheory.Cyclotomic.Sign
public import TauCeti.RingTheory.TensorProduct.QuadraticTwist
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Rotation symmetry of a reflection twist

Let `L = K(y)` have degree `m` with `y ^ m = a` in `K`, and let `F` be a subfield of `K`.
The roots of unity for the rotations of the cover need not lie in `K`. We construct the rotations
on `L ⊗[F] M` for `m`-th roots of unity in the new constants `M`, using `TauCeti.kummerLift`.

Suppose an involution of `K` over `F` inverts `a`, so `TauCeti.kummerReflection` extends it to
an involution `w` inverting `y`. If `M` contains a primitive `n`-th root `ξ` with `ξ + ξ⁻¹` in
`F`, `n > 2` and `m ∣ n`, the cyclotomic sign twists the coefficient action by `w`. Every rotation
commutes with this twisted action, even when the corresponding root of unity is not in `F`.
Thus rotations preserve the invariant algebra of the twist.

For the cyclic covers of an elliptic curve, `K` is its function field, the involution is pullback
by negation and `a` is the normalized cover function. This is the descent calculation of
B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
https://hexagonmath.org/pdf/2610.00156v1), §3.2, equation (9) and Lemma 3.2.
-/

public section

open TensorProduct Algebra.TensorProduct Module
open scoped IntermediateField

namespace TauCeti

variable (F : Type*) {K L : Type*} [Field K] [Field L] [Algebra K L]
  {m : ℕ} [NeZero m] {a : K} {y : L} (hy : y ^ m = algebraMap K L a)
  (hgen : K⟮y⟯ = ⊤) (hm : finrank K L = m)

section Rotation

variable [CommSemiring F] [Algebra F K] [Algebra F L] [IsScalarTower F K L]
  {M : Type*} [CommRing M] [Algebra F M]

/-- The rotation with coefficient `ζ`, before upgrading it to an automorphism. -/
private noncomputable def rotationHom (ζ : rootsOfUnity m M) : L ⊗[F] M →ₐ[K] L ⊗[F] M :=
  Algebra.TensorProduct.lift
    (kummerLift hy hgen hm (y ⊗ₜ[F] ((ζ : Mˣ) : M)) (by
      rw [tmul_pow, hy, (mem_rootsOfUnity' _ _).mp ζ.property, algebraMap_apply]))
    includeRight (fun _ _ ↦ Commute.all _ _)

@[simp]
private theorem rotationHom_gen_tmul (ζ : rootsOfUnity m M) (c : M) :
    rotationHom F hy hgen hm ζ (y ⊗ₜ[F] c) = y ⊗ₜ[F] (((ζ : Mˣ) : M) * c) := by
  simp [rotationHom]

/-- Rotating by a product is the composition of the rotations. -/
private noncomputable def rotationEnd : rootsOfUnity m M →* (L ⊗[F] M →ₐ[K] L ⊗[F] M) where
  toFun := rotationHom F hy hgen hm
  map_one' := by
    apply Algebra.TensorProduct.ext
    · exact IntermediateField.algHom_ext_of_adjoin_eq_top hgen (by simp)
    · ext c
      simp [rotationHom]
  map_mul' ζ η := by
    apply Algebra.TensorProduct.ext
    · exact IntermediateField.algHom_ext_of_adjoin_eq_top hgen (by simp)
    · ext c
      simp [rotationHom]

/-- Rotations of a Kummer extension by roots of unity in an algebra of new constants `M`.
The rotation by `ζ` fixes the images of `K` and `M` and sends `y ⊗ 1` to `y ⊗ ζ`. -/
noncomputable def kummerRotationBaseChange : rootsOfUnity m M →* (L ⊗[F] M ≃ₐ[K] L ⊗[F] M) :=
  (AlgEquiv.algHomUnitsEquiv K _).toMonoidHom.comp (rotationEnd F hy hgen hm).toHomUnits

/-- Rotations fix the scalar-extended base. -/
@[simp]
theorem kummerRotationBaseChange_algebraMap_tmul (ζ : rootsOfUnity m M) (x : K) (c : M) :
    kummerRotationBaseChange F hy hgen hm ζ (algebraMap K L x ⊗ₜ[F] c) =
      algebraMap K L x ⊗ₜ[F] c := by
  rw [kummerRotationBaseChange, AlgEquiv.algHomUnitsEquiv_comp_toHomUnits_apply]
  simp [rotationEnd, rotationHom]

/-- Rotations fix the new constants. -/
@[simp]
theorem kummerRotationBaseChange_one_tmul (ζ : rootsOfUnity m M) (c : M) :
    kummerRotationBaseChange F hy hgen hm ζ (1 ⊗ₜ[F] c) = 1 ⊗ₜ[F] c := by
  simpa only [map_one] using kummerRotationBaseChange_algebraMap_tmul F hy hgen hm ζ 1 c

/-- On the generator a rotation multiplies the coefficient by `ζ`. -/
@[simp]
theorem kummerRotationBaseChange_gen_tmul (ζ : rootsOfUnity m M) (c : M) :
    kummerRotationBaseChange F hy hgen hm ζ (y ⊗ₜ[F] c) = y ⊗ₜ[F] (((ζ : Mˣ) : M) * c) := by
  rw [kummerRotationBaseChange, AlgEquiv.algHomUnitsEquiv_comp_toHomUnits_apply]
  exact rotationHom_gen_tmul F hy hgen hm ζ c

/-- The inverse generator has the inverse rotation character. -/
@[simp]
theorem kummerRotationBaseChange_inv_gen_tmul (ζ : rootsOfUnity m M) (c : M) :
    kummerRotationBaseChange F hy hgen hm ζ (y⁻¹ ⊗ₜ[F] c) =
      y⁻¹ ⊗ₜ[F] (((ζ⁻¹ : Mˣ) : M) * c) := by
  by_cases h : y = 0
  · simp [h]
  let u := kummerRotationBaseChange F hy hgen hm ζ
  have hu : IsUnit (u (y ⊗ₜ[F] 1)) :=
    ((isUnit_iff_ne_zero.mpr h).map (includeLeft : L →ₐ[K] L ⊗[F] M)).map u
  apply hu.mul_left_cancel
  rw [← map_mul, tmul_mul_tmul, mul_inv_cancel₀ h]
  simp [u, mul_inv_cancel₀ h]

/-- The images of the new constants and of the generator characterize the rotation. -/
theorem eq_kummerRotationBaseChange_iff (τ : L ⊗[F] M ≃ₐ[K] L ⊗[F] M) (ζ : rootsOfUnity m M) :
    τ = kummerRotationBaseChange F hy hgen hm ζ ↔
      (∀ c : M, τ (1 ⊗ₜ[F] c) = 1 ⊗ₜ[F] c) ∧ τ (y ⊗ₜ[F] 1) = y ⊗ₜ[F] ((ζ : Mˣ) : M) := by
  refine ⟨by rintro rfl; simp, fun ⟨hM, hτ⟩ ↦ ?_⟩
  apply AlgEquiv.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext
  · exact IntermediateField.algHom_ext_of_adjoin_eq_top hgen (by simp [hτ])
  · ext c
    simp [hM]

/-- To compare the two composites it suffices to check their values on the Kummer generator:
the rotations fix both the base and the new constants. -/
private theorem congr_mul_rotation_of_gen (w : L ≃ₐ[F] L) (σ : K ≃ₐ[F] K)
    (hw : ∀ x, w (algebraMap K L x) = algebraMap K L (σ x))
    (g : M ≃ₐ[F] M) (ζ η : rootsOfUnity m M)
    (h : w y ⊗ₜ[F] g ((ζ : Mˣ) : M) = kummerRotationBaseChange F hy hgen hm η (w y ⊗ₜ[F] 1)) :
    Algebra.TensorProduct.congr w g * (kummerRotationBaseChange F hy hgen hm ζ).restrictScalars F =
      (kummerRotationBaseChange F hy hgen hm η).restrictScalars F *
        Algebra.TensorProduct.congr w g := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext
  · apply AlgHom.toRingHom_injective
    exact IntermediateField.ringHom_ext_of_adjoin_eq_top hgen
      (RingHom.ext fun x ↦ by simp [congr_apply, hw]) (by simp [congr_apply, h])
  · ext c
    simp [congr_apply]

/-- The untwisted coefficient action carries each rotation to the rotation by the conjugate
root of unity. -/
theorem tensorProductCongr_one_mul_kummerRotationBaseChange
    (g : M ≃ₐ[F] M) (ζ : rootsOfUnity m M) :
    Algebra.TensorProduct.congr (1 : L ≃ₐ[F] L) g *
        (kummerRotationBaseChange F hy hgen hm ζ).restrictScalars F =
      (kummerRotationBaseChange F hy hgen hm (restrictRootsOfUnity g m ζ)).restrictScalars F *
        Algebra.TensorProduct.congr (1 : L ≃ₐ[F] L) g := by
  exact congr_mul_rotation_of_gen F hy hgen hm 1 1 (by simp) g ζ _ (by simp)

end Rotation

variable [Field F] [Algebra F K] [Algebra F L] [IsScalarTower F K L] {M : Type*}

/-- Different roots of unity still give different rotations after extending constants. -/
theorem kummerRotationBaseChange_injective [CommRing M] [Algebra F M] :
    Function.Injective (kummerRotationBaseChange F hy hgen hm (M := M)) := by
  intro ζ η he
  by_cases h : y = 0
  · have hm1 := hm.symm.trans (IntermediateField.finrank_eq_one_of_adjoin_eq_top_of_mem_bot
      hgen (h ▸ zero_mem _))
    subst hm1
    exact Subsingleton.elim _ _
  have he' := DFunLike.congr_fun he (y ⊗ₜ[F] 1)
  simp only [kummerRotationBaseChange_gen_tmul, mul_one] at he'
  apply rootsOfUnity.coe_injective
  apply includeRight_injective (algebraMap F L).injective
  simpa [inv_mul_cancel₀ h] using congrArg (fun z ↦ (y⁻¹ ⊗ₜ[F] (1 : M)) * z) he'

variable {F} (σ : K ≃ₐ[F] K) (hσ : σ a = a⁻¹)

/-- Acting by the reflection and by `g` on constants conjugates a rotation by `ζ` to the
rotation by `g(ζ)⁻¹`. Taking `g = 1` recovers the dihedral relation. -/
theorem tensorProductCongr_kummerReflection_mul_kummerRotationBaseChange
    [CommRing M] [Algebra F M] (g : M ≃ₐ[F] M) (ζ : rootsOfUnity m M) :
    Algebra.TensorProduct.congr (kummerReflection hy hgen hm σ hσ) g *
        (kummerRotationBaseChange F hy hgen hm ζ).restrictScalars F =
      (kummerRotationBaseChange F hy hgen hm (restrictRootsOfUnity g m ζ)⁻¹).restrictScalars F *
        Algebra.TensorProduct.congr (kummerReflection hy hgen hm σ hσ) g := by
  exact congr_mul_rotation_of_gen F hy hgen hm _ σ
    (kummerReflection_algebraMap hy hgen hm σ hσ) g ζ _ (by simp [-map_inv])

/-- The rotation by `ζ` commutes with the twisted action of `g` if `g` acts on `ζ` by the
sign `δ g`. For negative sign the reflection cancels inversion of the root of unity. -/
theorem commute_quadraticTwistAction_kummerRotationBaseChange_of_restrictRootsOfUnity_eq_zpow
    [CommRing M] [Algebra F M] (hσσ : Function.Involutive σ) (δ : (M ≃ₐ[F] M) →* ℤˣ)
    (g : M ≃ₐ[F] M) (ζ : rootsOfUnity m M) (hδ : restrictRootsOfUnity g m ζ = ζ ^ (δ g : ℤ)) :
    Commute ((kummerReflection hy hgen hm σ hσ).quadraticTwistAction
      (kummerReflection_mul_self hy hgen hm σ hσ hσσ) δ g)
      ((kummerRotationBaseChange F hy hgen hm ζ).restrictScalars F) := by
  rw [Commute, SemiconjBy, AlgEquiv.quadraticTwistAction_apply]
  rcases Int.units_eq_one_or (δ g) with s | s
  · simpa [s, hδ] using tensorProductCongr_one_mul_kummerRotationBaseChange F hy hgen hm g ζ
  · simpa [s, hδ] using
      tensorProductCongr_kummerReflection_mul_kummerRotationBaseChange hy hgen hm σ hσ g ζ

variable [Field M] [Algebra F M]

/-- After twisting by the cyclotomic sign, every rotation is equivariant for the coefficient
extension. -/
theorem commute_quadraticTwistAction_kummerRotationBaseChange (hσσ : Function.Involutive σ)
    {n : ℕ} {ξ : M} (hξ : IsPrimitiveRoot ξ n) (hn : 2 < n)
    (ht : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M)) (hd : m ∣ n)
    (g : M ≃ₐ[F] M) (ζ : rootsOfUnity m M) :
    Commute ((kummerReflection hy hgen hm σ hσ).quadraticTwistAction
      (kummerReflection_mul_self hy hgen hm σ hσ hσσ)
      (hξ.cyclotomicQuadraticCharacter hn ht).toMonoidHom g)
      ((kummerRotationBaseChange F hy hgen hm ζ).restrictScalars F) := by
  refine commute_quadraticTwistAction_kummerRotationBaseChange_of_restrictRootsOfUnity_eq_zpow
    hy hgen hm σ hσ hσσ _ g ζ ?_
  ext
  rw [restrictRootsOfUnity_coe_apply, Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val]
  exact hξ.apply_eq_zpow_cyclotomicQuadraticCharacter hn ht g
    ((mem_rootsOfUnity' _ _).mp (rootsOfUnity_le_of_dvd hd ζ.property))

end TauCeti
