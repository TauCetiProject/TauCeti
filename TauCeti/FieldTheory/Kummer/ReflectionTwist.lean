/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.FieldTheory.Kummer.Quotient
public import TauCeti.NumberTheory.Cyclotomic.Sign
public import TauCeti.RingTheory.TensorProduct.QuadraticTwist
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The reflection twist of a Kummer extension

Let `L = K(y)` have degree `m` with `y ^ m = a` in `K`, and let `F` be a subfield of `K`.
The roots of unity for the rotations of the cover need not lie in `K`. We construct the rotations
on `L ⊗[F] M` for `m`-th roots of unity in the new constants `M`, using `TauCeti.kummerLift`.

Suppose an involution of `K` over `F` inverts `a`, so `TauCeti.kummerReflection` extends it to
an involution `w` inverting `y`. If `M` contains a primitive `n`-th root `ξ` with `ξ + ξ⁻¹` in
`F`, `n > 2` and `m ∣ n`, the cyclotomic sign twists the coefficient action by `w`. Every rotation
commutes with this twisted action, even when the corresponding root of unity is not in `F`.

The *reflection twist* of `L` is the `F`-algebra of invariants of the twisted action. The rotations
and the reflection restrict to it and satisfy the dihedral relation there, although the rotations
need not be defined on `L`. For `d ∣ m` and `L' = K(z)` with `z ^ d = a`, the quotient map
`z ↦ y ^ (m / d)` induces a map from the reflection twist of `L'` to that of `L`, and its image is
the algebra of invariants of a rotation of order `m / d`. The inclusion of `K` induces a map from
the quadratic twist of `K` by its involution to the reflection twist, whose image is the algebra of
invariants of all the rotations.

For the cyclic covers of an elliptic curve, `K` is its function field, the involution is pullback
by negation and `a` is the normalized cover function. This is the descent calculation of
B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
https://hexagonmath.org/pdf/2610.00156v1), §3.2, equation (9) and Lemma 3.2.

## Main definitions

* `TauCeti.kummerRotationBaseChange`: the rotations of `L ⊗[F] M`.
* `TauCeti.kummerReflectionTwist`: the reflection twist.
* `TauCeti.kummerTwistRotation`: the rotations of the reflection twist.
* `TauCeti.kummerTwistQuotient`: the quotient maps between reflection twists.
* `TauCeti.kummerTwistBase`: the map from the twist of the base.
* `TauCeti.kummerTwistRotationEquiv`: the rotations, as an isomorphism from the group of `m`-th
  roots of unity of `M` onto the automorphism group of the reflection twist over the twist of the
  base.

## Main results

* `TauCeti.commute_quadraticTwistAction_kummerRotationBaseChange`: the rotations commute with the
  twisted action.
* `TauCeti.quadraticTwistInvolution_mul_kummerTwistRotation_mul_quadraticTwistInvolution`: the
  dihedral relation on the reflection twist.
* `TauCeti.kummerTwistRotation_injective`: different roots of unity give different rotations,
  if `a ≠ -1`.
* `TauCeti.kummerTwistRotation_comp_kummerTwistQuotient`: the quotient maps intertwine the
  rotations.
* `TauCeti.mem_range_kummerTwistQuotient_iff`: the smaller reflection twist is the algebra of
  invariants of a rotation of the larger one.
* `TauCeti.isGalois_of_algebraMap_eq_kummerTwistBase` and
  `TauCeti.finrank_eq_of_algebraMap_eq_kummerTwistBase`: the reflection twist is Galois of degree
  `m` over the twist of the base, if `M` contains a primitive `m`-th root of unity and, for the
  degree, `a ≠ -1`.
* `TauCeti.kummerTwistRotation_kummerTwistBase`: the rotations are automorphisms over the twist of
  the base.
* `TauCeti.quadraticTwistInvolution_comp_kummerTwistBase`: the reflection of the twist restricts
  to the involution of the twist of the base.
* `TauCeti.mem_range_kummerTwistBase_iff`: the twist of the base is the algebra of invariants of
  a primitive rotation.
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

/-- On a power of the generator a rotation multiplies the coefficient by the power of `ζ`. -/
@[simp]
theorem kummerRotationBaseChange_gen_pow_tmul (ζ : rootsOfUnity m M) (i : ℕ) (c : M) :
    kummerRotationBaseChange F hy hgen hm ζ ((y ^ i) ⊗ₜ[F] c) =
      (y ^ i) ⊗ₜ[F] (((ζ : Mˣ) : M) ^ i * c) := by
  have h (b : M) : (y ^ i) ⊗ₜ[F] (b ^ i * c) = (y ⊗ₜ[F] b) ^ i * (1 ⊗ₜ[F] c) := by
    simp [tmul_pow]
  have h1 := h 1
  rw [one_pow, one_mul] at h1
  rw [h1, map_mul, map_pow, kummerRotationBaseChange_gen_tmul, mul_one,
    kummerRotationBaseChange_one_tmul, h]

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

/-- Extending constants, the quotient map between Kummer extensions intertwines the rotation by
`ζ` with the rotation by `ζ ^ (m / d)`. -/
theorem kummerRotationBaseChange_map_kummerQuotient {L' : Type*} [Field L'] [Algebra K L']
    [Algebra F L'] [IsScalarTower F K L'] {d : ℕ} [NeZero d] {z : L'}
    (hz : z ^ d = algebraMap K L' a) (hgen' : K⟮z⟯ = ⊤) (hd : finrank K L' = d) (hdm : d ∣ m)
    (ζ : rootsOfUnity m M) (η : rootsOfUnity d M)
    (hη : ((η : Mˣ) : M) = ((ζ : Mˣ) : M) ^ (m / d)) (x : L' ⊗[F] M) :
    kummerRotationBaseChange F hy hgen hm ζ (Algebra.TensorProduct.map
        ((kummerQuotient hz hgen' hd hy hdm).restrictScalars F) (AlgHom.id F M) x) =
      Algebra.TensorProduct.map ((kummerQuotient hz hgen' hd hy hdm).restrictScalars F)
        (AlgHom.id F M) (kummerRotationBaseChange F hz hgen' hd η x) := by
  let q := Algebra.TensorProduct.map (kummerQuotient hz hgen' hd hy hdm) (AlgHom.id F M)
  have h : (kummerRotationBaseChange F hy hgen hm ζ).toAlgHom.comp q =
      q.comp (kummerRotationBaseChange F hz hgen' hd η).toAlgHom := by
    apply Algebra.TensorProduct.ext
    · exact IntermediateField.algHom_ext_of_adjoin_eq_top hgen' (by simp [q, hη])
    · ext c
      simp [q]
  exact DFunLike.congr_fun h x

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

section Field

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
      ((kummerRotationBaseChange F hy hgen hm ζ).restrictScalars F) :=
  commute_quadraticTwistAction_kummerRotationBaseChange_of_restrictRootsOfUnity_eq_zpow
    hy hgen hm σ hσ hσσ _ g ζ
    (hξ.restrictRootsOfUnity_eq_zpow_cyclotomicQuadraticCharacter hn ht g hd ζ)

end Field

section Twist

omit [NeZero m] in
include hy hgen hm hσ in
/-- If `a ≠ -1` and `m ≠ 1`, then `y` is not a multiple of `y⁻¹` by a constant of `F`. -/
private theorem gen_notMem_span_inv_gen (ha : a ≠ -1) (hm1 : m ≠ 1) :
    y ∉ Submodule.span F {y⁻¹} := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have hyK (x : K) : algebraMap K L x ≠ y := by
    rintro rfl
    exact hm1 (hm.symm.trans (IntermediateField.finrank_eq_one_of_adjoin_eq_top_of_mem_bot hgen
      (IntermediateField.algebraMap_mem _ x)))
  have hy0 : y ≠ 0 := fun h ↦ hyK 0 (by rw [map_zero, h])
  have hy2 : y ^ 2 = algebraMap K L (algebraMap F K c) := by
    rw [← IsScalarTower.algebraMap_apply, sq]
    nth_rw 1 [← hc]
    rw [Algebra.smul_def, inv_mul_cancel_right₀ hy0]
  -- In particular `L / K` is finite, so `m ≠ 0`.
  have := finiteDimensional_of_pow_eq_of_adjoin_eq_top two_ne_zero hy2 hgen
  have : NeZero m := ⟨hm ▸ Module.finrank_pos.ne'⟩
  -- So `m = 2`, and `a` is a constant, which `σ` both fixes and inverts.
  have hm2 : m = 2 := by
    have hdvd := minpoly.dvd K y (p := .X ^ 2 - .C (algebraMap F K c)) (by simp [hy2])
    have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_pow_sub_C_ne_zero two_pos _)
    rw [minpoly_eq_X_pow_sub_C_of_finrank_eq hy hgen hm, Polynomial.natDegree_X_pow_sub_C,
      Polynomial.natDegree_X_pow_sub_C] at hle
    have := NeZero.ne m
    omega
  subst hm2
  obtain rfl : a = algebraMap F K c := (algebraMap K L).injective (hy.symm.trans hy2)
  rw [AlgEquiv.commutes] at hσ
  have ha0 : algebraMap F K c ≠ 0 := fun h ↦ hy0 (by simpa [h] using hy2)
  rcases mul_self_eq_one_iff.1 ((mul_eq_one_iff_eq_inv₀ ha0).2 hσ) with h1 | h1
  · rw [h1, map_one, sq, mul_self_eq_one_iff] at hy2
    exact hy2.elim (fun h ↦ hyK 1 (by rw [map_one, h])) fun h ↦ hyK (-1) (by simp [h])
  · exact ha h1

variable [CommRing M] [Algebra F M] (hσσ : Function.Involutive σ) (δ : (M ≃ₐ[F] M) →* ℤˣ)

/-- **The reflection twist** of a Kummer extension `L = K(y)`, `y ^ m = a`, along a sign character
`δ` of `M / F`: the quadratic twist of `L` by the reflection that extends `σ` and inverts `y`. For
the cyclic cover `Y ^ m = f` of a curve on which an involution inverts `f`, it is the algebra of
functions on the twist of the cover by the cocycle with values in `{1, w}`. -/
noncomputable abbrev kummerReflectionTwist : Subalgebra F (L ⊗[F] M) :=
  (kummerReflection hy hgen hm σ hσ).quadraticTwist
    (kummerReflection_mul_self hy hgen hm σ hσ hσσ) δ

/-- **The rotations of the reflection twist.** If the automorphisms of `M / F` act on the `m`-th
roots of unity of `M` through the sign `δ`, the rotation of `L ⊗[F] M` by any of these roots of
unity restricts to an `F`-automorphism of the reflection twist. -/
noncomputable def kummerTwistRotation
    (hδ : ∀ (g : M ≃ₐ[F] M) (ζ : rootsOfUnity m M), restrictRootsOfUnity g m ζ = ζ ^ (δ g : ℤ)) :
    rootsOfUnity m M →* (kummerReflectionTwist hy hgen hm σ hσ hσσ δ ≃ₐ[F]
      kummerReflectionTwist hy hgen hm σ hσ hσσ δ) :=
  (AlgEquiv.quadraticTwistAut _ _ δ).comp <|
    ((AlgEquiv.restrictScalarsHom F).comp (kummerRotationBaseChange F hy hgen hm)).codRestrict _
      fun ζ ↦ Subgroup.mem_centralizer_iff.mpr <| by
        rintro _ ⟨g, rfl⟩
        exact commute_quadraticTwistAction_kummerRotationBaseChange_of_restrictRootsOfUnity_eq_zpow
          hy hgen hm σ hσ hσσ δ g ζ (hδ g ζ)

variable (hδ : ∀ (g : M ≃ₐ[F] M) (ζ : rootsOfUnity m M),
  restrictRootsOfUnity g m ζ = ζ ^ (δ g : ℤ))

/-- The rotation of the reflection twist is the restriction of the rotation of `L ⊗[F] M`. -/
@[simp]
theorem coe_kummerTwistRotation_apply (ζ : rootsOfUnity m M)
    (x : kummerReflectionTwist hy hgen hm σ hσ hσσ δ) :
    (kummerTwistRotation hy hgen hm σ hσ hσσ δ hδ ζ x : L ⊗[F] M) =
      kummerRotationBaseChange F hy hgen hm ζ x := by
  rw [kummerTwistRotation, MonoidHom.comp_apply, AlgEquiv.coe_quadraticTwistAut_apply,
    MonoidHom.codRestrict_apply]
  simp

/-- **The dihedral relation on the reflection twist**: the reflection conjugates each rotation to
its inverse. -/
theorem quadraticTwistInvolution_mul_kummerTwistRotation_mul_quadraticTwistInvolution
    (ζ : rootsOfUnity m M) :
    (kummerReflection hy hgen hm σ hσ).quadraticTwistInvolution
          (kummerReflection_mul_self hy hgen hm σ hσ hσσ) δ *
        kummerTwistRotation hy hgen hm σ hσ hσσ δ hδ ζ *
        (kummerReflection hy hgen hm σ hσ).quadraticTwistInvolution
          (kummerReflection_mul_self hy hgen hm σ hσ hσσ) δ =
      kummerTwistRotation hy hgen hm σ hσ hσσ δ hδ ζ⁻¹ := by
  rw [← eq_mul_inv_iff_mul_eq, inv_eq_of_mul_eq_one_left
    ((kummerReflection hy hgen hm σ hσ).quadraticTwistInvolution_mul_self _ δ)]
  ext x
  have h := DFunLike.congr_fun
    (tensorProductCongr_kummerReflection_mul_kummerRotationBaseChange hy hgen hm σ hσ
      (1 : M ≃ₐ[F] M) ζ) (x : L ⊗[F] M)
  have h1 : restrictRootsOfUnity (1 : M ≃ₐ[F] M) m ζ = ζ := by ext; simp
  rw [h1] at h
  simpa only [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply,
    AlgEquiv.coe_quadraticTwistInvolution_apply, coe_kummerTwistRotation_apply] using h

/-- **Different roots of unity give different rotations of the reflection twist**, if `a ≠ -1`.
For `a = -1` this can fail: let `F = K = ℝ`, `L = ℂ`, `m = 2`, `y = i`, `M = ℝ(t)`, and `δ` the sign
of the determinant on `PGL₂(ℝ)`, the automorphism group of `M / F`. The twist is then `ℝ`. -/
theorem kummerTwistRotation_injective (ha : a ≠ -1) :
    Function.Injective (kummerTwistRotation hy hgen hm σ hσ hσσ δ hδ) := by
  intro ζ η h
  rcases eq_or_ne m 1 with rfl | hm1
  · exact Subsingleton.elim ζ η
  -- Some linear form on `L` vanishes at `y⁻¹` but not at `y`.
  obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_notMem
    (gen_notMem_span_inv_gen hy hgen hm σ hσ ha hm1)
  have hφy : φ y⁻¹ = 0 := hφ' (Submodule.mem_span_singleton_self _)
  -- Compare the images of the invariant element `(y + y⁻¹) ⊗ 1` under the two rotations.
  have hw : kummerReflection hy hgen hm σ hσ (y + y⁻¹) = y + y⁻¹ := by
    rw [map_add, map_inv₀, kummerReflection_apply_gen, inv_inv, add_comm]
  have hu := congr(φ.rTensor M ($h ⟨_, AlgEquiv.tmul_one_mem_quadraticTwist _
    (kummerReflection_mul_self hy hgen hm σ hσ hσσ) δ hw⟩ : L ⊗[F] M))
  simp only [coe_kummerTwistRotation_apply, add_tmul, map_add,
    kummerRotationBaseChange_gen_tmul, kummerRotationBaseChange_inv_gen_tmul,
    LinearMap.rTensor_tmul, hφy, zero_tmul, add_zero, mul_one] at hu
  have := congr(TensorProduct.lid F M $hu)
  simp only [TensorProduct.lid_tmul] at this
  exact Subtype.ext (Units.ext (smul_right_injective M hφ this))

end Twist

section Quotient

variable {L' : Type*} [Field L'] [Algebra K L'] [Algebra F L'] [IsScalarTower F K L']
  {d : ℕ} [NeZero d] {z : L'} (hz : z ^ d = algebraMap K L' a) (hgen' : K⟮z⟯ = ⊤)
  (hd : finrank K L' = d) (hdm : d ∣ m)

/-- Averaging over the powers of a rotation of order `m / d` lands in the scalar extension of the
smaller Kummer extension: a monomial `y ^ i` survives only when `m / d` divides `i`. -/
private theorem sum_kummerRotationBaseChange_mem_range [CommRing M] [IsDomain M] [Algebra F M]
    {ζ : rootsOfUnity m M} (hζ : IsPrimitiveRoot ((ζ : Mˣ) : M) (m / d)) (x : L ⊗[F] M) :
    ∑ j ∈ Finset.range (m / d), kummerRotationBaseChange F hy hgen hm (ζ ^ j) x ∈
      (Algebra.TensorProduct.map ((kummerQuotient hz hgen' hd hy hdm).restrictScalars F)
        (AlgHom.id F M)).range := by
  have hfin : FiniteDimensional K L := .of_finrank_pos (hm ▸ NeZero.pos m)
  induction x with
  | add s t hs ht => simpa only [map_add, Finset.sum_add_distrib] using add_mem hs ht
  | tmul b c =>
    -- Write `b` as a polynomial in the generator and treat each monomial separately.
    obtain ⟨p, rfl⟩ : ∃ p : Polynomial K, Polynomial.aeval y p = b := by
      have hb : b ∈ K⟮y⟯.toSubalgebra := by simp [hgen]
      rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic y), Algebra.adjoin_singleton_eq_range_aeval] at hb
    simp only [Polynomial.aeval_eq_sum_range, sum_tmul, map_sum]
    rw [Finset.sum_comm]
    refine sum_mem fun i _ ↦ ?_
    simp only [← smul_tmul', map_smul, kummerRotationBaseChange_gen_pow_tmul]
    have hpow (j : ℕ) : (((ζ ^ j : rootsOfUnity m M) : Mˣ) : M) ^ i = (((ζ : Mˣ) : M) ^ i) ^ j := by
      rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, pow_right_comm]
    simp only [hpow]
    by_cases hi : m / d ∣ i
    · obtain ⟨i, rfl⟩ := hi
      refine sum_mem fun j _ ↦ ⟨(p.coeff (m / d * i) • z ^ i) ⊗ₜ[F] c, ?_⟩
      simp [pow_mul, hζ.pow_eq_one, smul_tmul']
    · -- The coefficient is a sum over the powers of a nontrivial root of unity, hence zero.
      have hsum : ∑ j ∈ Finset.range (m / d), (((ζ : Mˣ) : M) ^ i) ^ j = 0 :=
        (geom_sum_eq_zero_iff_pow_eq_one (mt (hζ.dvd_of_pow_eq_one i) hi) _).mpr <| by
          rw [pow_right_comm, hζ.pow_eq_one, one_pow]
      rw [← Finset.smul_sum, ← tmul_sum, ← Finset.sum_mul, hsum, zero_mul, tmul_zero, smul_zero]
      exact zero_mem _

/-- **Rotation invariants after extending constants.** If `ζ` is a primitive `(m / d)`-th root of
unity in `M`, the elements of `L ⊗[F] M` fixed by the rotation by `ζ` are those coming from the
smaller Kummer extension `L' = K(z)`, `z ^ d = a`, embedded by `z ↦ y ^ (m / d)`. -/
theorem mem_range_map_kummerQuotient_iff [CommRing M] [IsDomain M] [Algebra F M]
    {ζ : rootsOfUnity m M} (hζ : IsPrimitiveRoot ((ζ : Mˣ) : M) (m / d)) (x : L ⊗[F] M) :
    x ∈ (Algebra.TensorProduct.map ((kummerQuotient hz hgen' hd hy hdm).restrictScalars F)
        (AlgHom.id F M)).range ↔ kummerRotationBaseChange F hy hgen hm ζ x = x := by
  constructor
  · rintro ⟨x, rfl⟩
    -- The rotation by `ζ` restricts to the rotation by `ζ ^ (m / d) = 1`.
    simpa using kummerRotationBaseChange_map_kummerQuotient F hy hgen hm hz hgen' hd hdm ζ 1
      (by simp [hζ.pow_eq_one]) x
  · intro hx
    have : NeZero (m / d) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hdm) (NeZero.pos d)).ne'⟩
    have := hζ.neZero_natCast_of_algebra F
    have hinv (j : ℕ) : kummerRotationBaseChange F hy hgen hm (ζ ^ j) x = x := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, map_mul, AlgEquiv.mul_apply, hx, ih]
    -- So `m / d` times `x` is an average, and `m / d` is invertible in `F`.
    have h := sum_kummerRotationBaseChange_mem_range hy hgen hm hz hgen' hd hdm hζ x
    simp only [hinv, Finset.sum_const, Finset.card_range] at h
    rw [← Nat.cast_smul_eq_nsmul F] at h
    simpa [smul_smul, inv_mul_cancel₀ (NeZero.ne ((m / d : ℕ) : F))] using
      Subalgebra.smul_mem _ h ((m / d : ℕ) : F)⁻¹

variable (hσσ : Function.Involutive σ)

/-- **The quotient maps between reflection twists.** For `d ∣ m`, the quotient map of Kummer
extensions `z ↦ y ^ (m / d)` commutes with the reflections, so it induces a map from the reflection
twist of `K(z)` to that of `K(y)`. -/
noncomputable def kummerTwistQuotient [CommRing M] [Algebra F M] (δ : (M ≃ₐ[F] M) →* ℤˣ) :
    kummerReflectionTwist hz hgen' hd σ hσ hσσ δ →ₐ[F]
      kummerReflectionTwist hy hgen hm σ hσ hσσ δ :=
  AlgEquiv.quadraticTwistMap _ _ δ _ _ ((kummerQuotient hz hgen' hd hy hdm).restrictScalars F)
    fun x ↦ by simpa using (DFunLike.congr_fun
      (kummerReflection_comp_kummerQuotient hz hgen' hd hy hdm hgen hm σ hσ) x).symm

/-- The quotient map between reflection twists is the restriction of the scalar extension of the
quotient map. -/
@[simp]
theorem coe_kummerTwistQuotient_apply [CommRing M] [Algebra F M] (δ : (M ≃ₐ[F] M) →* ℤˣ)
    (x : kummerReflectionTwist hz hgen' hd σ hσ hσσ δ) :
    (kummerTwistQuotient hy hgen hm σ hσ hz hgen' hd hdm hσσ δ x : L ⊗[F] M) =
      Algebra.TensorProduct.map ((kummerQuotient hz hgen' hd hy hdm).restrictScalars F)
        (AlgHom.id F M) x := by
  rw [kummerTwistQuotient, AlgEquiv.coe_quadraticTwistMap_apply]

/-- **The quotient maps between reflection twists compose** along `e ∣ d ∣ m`. -/
theorem kummerTwistQuotient_comp_kummerTwistQuotient [CommRing M] [Algebra F M]
    (δ : (M ≃ₐ[F] M) →* ℤˣ) {E : Type*} [Field E] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    {e : ℕ} [NeZero e] {x : E} (hx : x ^ e = algebraMap K E a) (hgenx : K⟮x⟯ = ⊤)
    (he : finrank K E = e) (hed : e ∣ d) :
    (kummerTwistQuotient hy hgen hm σ hσ hz hgen' hd hdm hσσ δ).comp
        (kummerTwistQuotient hz hgen' hd σ hσ hx hgenx he hed hσσ δ) =
      kummerTwistQuotient hy hgen hm σ hσ hx hgenx he (hed.trans hdm) hσσ δ := by
  have h : ((kummerQuotient hz hgen' hd hy hdm).restrictScalars F).comp
      ((kummerQuotient hx hgenx he hz hed).restrictScalars F) =
        (kummerQuotient hx hgenx he hy (hed.trans hdm)).restrictScalars F := by
    ext t
    simp [← kummerQuotient_comp_kummerQuotient hz hgen' hd hy hdm hx hgenx he hed]
  simp only [kummerTwistQuotient, AlgEquiv.quadraticTwistMap_comp_quadraticTwistMap, h]

/-- The quotient maps between reflection twists commute with the reflections. -/
theorem quadraticTwistInvolution_comp_kummerTwistQuotient [CommRing M] [Algebra F M]
    (δ : (M ≃ₐ[F] M) →* ℤˣ) :
    ((kummerReflection hy hgen hm σ hσ).quadraticTwistInvolution
          (kummerReflection_mul_self hy hgen hm σ hσ hσσ) δ).toAlgHom.comp
        (kummerTwistQuotient hy hgen hm σ hσ hz hgen' hd hdm hσσ δ) =
      (kummerTwistQuotient hy hgen hm σ hσ hz hgen' hd hdm hσσ δ).comp
        ((kummerReflection hz hgen' hd σ hσ).quadraticTwistInvolution
          (kummerReflection_mul_self hz hgen' hd σ hσ hσσ) δ).toAlgHom :=
  AlgEquiv.quadraticTwistInvolution_comp_quadraticTwistMap ..

/-- **The quotient maps between reflection twists intertwine the rotations**: the rotation by `ζ`
restricts to the rotation by `η = ζ ^ (m / d)`. -/
theorem kummerTwistRotation_comp_kummerTwistQuotient [CommRing M] [Algebra F M]
    (δ : (M ≃ₐ[F] M) →* ℤˣ)
    (hδ : ∀ (g : M ≃ₐ[F] M) (ζ : rootsOfUnity m M), restrictRootsOfUnity g m ζ = ζ ^ (δ g : ℤ))
    (hδ' : ∀ (g : M ≃ₐ[F] M) (ζ : rootsOfUnity d M), restrictRootsOfUnity g d ζ = ζ ^ (δ g : ℤ))
    (ζ : rootsOfUnity m M) (η : rootsOfUnity d M)
    (hη : ((η : Mˣ) : M) = ((ζ : Mˣ) : M) ^ (m / d)) :
    (kummerTwistRotation hy hgen hm σ hσ hσσ δ hδ ζ).toAlgHom.comp
        (kummerTwistQuotient hy hgen hm σ hσ hz hgen' hd hdm hσσ δ) =
      (kummerTwistQuotient hy hgen hm σ hσ hz hgen' hd hdm hσσ δ).comp
        (kummerTwistRotation hz hgen' hd σ hσ hσσ δ hδ' η).toAlgHom := by
  ext x
  simpa using kummerRotationBaseChange_map_kummerQuotient F hy hgen hm hz hgen' hd hdm ζ η hη
    (x : L' ⊗[F] M)

/-- **The smaller reflection twist is the quotient of the larger one by rotations.** If `ζ` is a
primitive `(m / d)`-th root of unity in `M`, the invariants of the rotation by `ζ` in the
reflection twist of `K(y)` are the image of the reflection twist of `K(z)`. -/
theorem mem_range_kummerTwistQuotient_iff [CommRing M] [IsDomain M] [Algebra F M]
    (δ : (M ≃ₐ[F] M) →* ℤˣ)
    (hδ : ∀ (g : M ≃ₐ[F] M) (ζ : rootsOfUnity m M), restrictRootsOfUnity g m ζ = ζ ^ (δ g : ℤ))
    {ζ : rootsOfUnity m M} (hζ : IsPrimitiveRoot ((ζ : Mˣ) : M) (m / d))
    (x : kummerReflectionTwist hy hgen hm σ hσ hσσ δ) :
    x ∈ (kummerTwistQuotient hy hgen hm σ hσ hz hgen' hd hdm hσσ δ).range ↔
      kummerTwistRotation hy hgen hm σ hσ hσσ δ hδ ζ x = x := by
  rw [kummerTwistQuotient, AlgEquiv.mem_range_quadraticTwistMap_iff,
    mem_range_map_kummerQuotient_iff hy hgen hm hz hgen' hd hdm hζ, Subtype.ext_iff,
    coe_kummerTwistRotation_apply]
  exact Module.Flat.rTensor_preserves_injective_linearMap
    ((kummerQuotient hz hgen' hd hy hdm).restrictScalars F).toLinearMap
    (kummerQuotient hz hgen' hd hy hdm).injective

end Quotient

section Base

variable [CommRing M] [Algebra F M] (hσσ : Function.Involutive σ) (δ : (M ≃ₐ[F] M) →* ℤˣ)

/-- The inclusion of the base in a Kummer extension intertwines `σ` with the reflection. -/
private theorem toAlgHom_eq_kummerReflection_toAlgHom (x : K) :
    IsScalarTower.toAlgHom F K L (σ x) =
      kummerReflection hy hgen hm σ hσ (IsScalarTower.toAlgHom F K L x) := by
  simp

/-- **The twist of the base of a Kummer extension.** The inclusion of `K` in `L = K(y)` intertwines
`σ` with the reflection, so it induces a map from the quadratic twist of `K` by `σ` to the
reflection twist of `L`. For a cyclic cover `Y ^ m = f` of a curve on which an involution inverts
`f`, it is the map of functions induced by the projection of the twisted cover to the twisted
curve. -/
noncomputable def kummerTwistBase :
    σ.quadraticTwist (AlgEquiv.mul_self_eq_one_of_involutive hσσ) δ →ₐ[F]
      kummerReflectionTwist hy hgen hm σ hσ hσσ δ :=
  σ.quadraticTwistMap _ δ _ _ (IsScalarTower.toAlgHom F K L)
    (toAlgHom_eq_kummerReflection_toAlgHom hy hgen hm σ hσ)

/-- The map from the twist of the base is the restriction of the scalar extension of `K → L`. -/
@[simp]
theorem coe_kummerTwistBase_apply
    (x : σ.quadraticTwist (AlgEquiv.mul_self_eq_one_of_involutive hσσ) δ) :
    (kummerTwistBase hy hgen hm σ hσ hσσ δ x : L ⊗[F] M) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom F K L) (AlgHom.id F M) x := by
  rw [kummerTwistBase, AlgEquiv.coe_quadraticTwistMap_apply]

/-- **The rotations of the reflection twist are automorphisms over the twist of the base.** -/
@[simp]
theorem kummerTwistRotation_kummerTwistBase
    (hδ : ∀ (g : M ≃ₐ[F] M) (ζ : rootsOfUnity m M), restrictRootsOfUnity g m ζ = ζ ^ (δ g : ℤ))
    (ζ : rootsOfUnity m M)
    (x : σ.quadraticTwist (AlgEquiv.mul_self_eq_one_of_involutive hσσ) δ) :
    kummerTwistRotation hy hgen hm σ hσ hσσ δ hδ ζ (kummerTwistBase hy hgen hm σ hσ hσσ δ x) =
      kummerTwistBase hy hgen hm σ hσ hσσ δ x := by
  have h : ((kummerRotationBaseChange F hy hgen hm ζ).restrictScalars F).toAlgHom.comp
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F K L) (AlgHom.id F M)) =
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom F K L) (AlgHom.id F M) :=
    Algebra.TensorProduct.ext' fun x c ↦ by simp
  exact Subtype.ext (by simpa using DFunLike.congr_fun h (x : K ⊗[F] M))

/-- The reflection of the reflection twist restricts to the involution of the twist of the base. -/
theorem quadraticTwistInvolution_comp_kummerTwistBase :
    ((kummerReflection hy hgen hm σ hσ).quadraticTwistInvolution
          (kummerReflection_mul_self hy hgen hm σ hσ hσσ) δ).toAlgHom.comp
        (kummerTwistBase hy hgen hm σ hσ hσσ δ) =
      (kummerTwistBase hy hgen hm σ hσ hσσ δ).comp
        (σ.quadraticTwistInvolution (AlgEquiv.mul_self_eq_one_of_involutive hσσ) δ).toAlgHom :=
  AlgEquiv.quadraticTwistInvolution_comp_quadraticTwistMap ..

/-- The quotient maps between reflection twists are maps over the twist of the base. -/
theorem kummerTwistQuotient_comp_kummerTwistBase {L' : Type*} [Field L'] [Algebra K L']
    [Algebra F L'] [IsScalarTower F K L'] {d : ℕ} [NeZero d] {z : L'}
    (hz : z ^ d = algebraMap K L' a) (hgen' : K⟮z⟯ = ⊤) (hd : finrank K L' = d) (hdm : d ∣ m) :
    (kummerTwistQuotient hy hgen hm σ hσ hz hgen' hd hdm hσσ δ).comp
        (kummerTwistBase hz hgen' hd σ hσ hσσ δ) = kummerTwistBase hy hgen hm σ hσ hσσ δ := by
  have h : ((kummerQuotient hz hgen' hd hy hdm).restrictScalars F).comp
      (IsScalarTower.toAlgHom F K L') = IsScalarTower.toAlgHom F K L := by
    ext x
    simp
  rw [kummerTwistQuotient, kummerTwistBase, AlgEquiv.quadraticTwistMap_comp_quadraticTwistMap]
  simp only [h, kummerTwistBase]

/-- **The twist of the base is the quotient of the reflection twist by all rotations.** If `ζ` is a
primitive `m`-th root of unity in `M`, the invariants of the rotation by `ζ` in the reflection
twist of `K(y)` are the image of the quadratic twist of `K` by `σ`. -/
theorem mem_range_kummerTwistBase_iff [IsDomain M]
    (hδ : ∀ (g : M ≃ₐ[F] M) (ζ : rootsOfUnity m M), restrictRootsOfUnity g m ζ = ζ ^ (δ g : ℤ))
    {ζ : rootsOfUnity m M} (hζ : IsPrimitiveRoot ((ζ : Mˣ) : M) m)
    (x : kummerReflectionTwist hy hgen hm σ hσ hσσ δ) :
    x ∈ (kummerTwistBase hy hgen hm σ hσ hσσ δ).range ↔
      kummerTwistRotation hy hgen hm σ hσ hσσ δ hδ ζ x = x := by
  -- `K` is itself the Kummer extension of degree one, generated by `a ^ 1 = a`.
  have hz : a ^ 1 = algebraMap K K a := by simp
  have hgen' : K⟮a⟯ = ⊤ := Subsingleton.elim _ _
  have hq : (kummerQuotient hz hgen' (finrank_self K) hy (one_dvd m)).restrictScalars F =
      IsScalarTower.toAlgHom F K L := by
    ext x
    exact AlgHom.commutes _ x
  rw [kummerTwistBase, AlgEquiv.mem_range_quadraticTwistMap_iff, ← hq,
    mem_range_map_kummerQuotient_iff hy hgen hm hz hgen' (finrank_self K) (one_dvd m)
      (by rwa [Nat.div_one]), Subtype.ext_iff, coe_kummerTwistRotation_apply]
  exact Module.Flat.rTensor_preserves_injective_linearMap
    (IsScalarTower.toAlgHom F K L).toLinearMap (algebraMap K L).injective

end Base

section Galois

/-! ### The rotations as a Galois group -/

variable [CommRing M] [IsDomain M] [Algebra F M] (hσσ : Function.Involutive σ)
  (δ : (M ≃ₐ[F] M) →* ℤˣ)
  (hδ : ∀ (g : M ≃ₐ[F] M) (ζ : rootsOfUnity m M), restrictRootsOfUnity g m ζ = ζ ^ (δ g : ℤ))
  {B E : Type*} [Field B] [Algebra F B] [Field E] [Algebra F E] [Algebra B E]
  (b : B ≃ₐ[F] σ.quadraticTwist (AlgEquiv.mul_self_eq_one_of_involutive hσσ) δ)
  (e : E ≃ₐ[F] kummerReflectionTwist hy hgen hm σ hσ hσσ δ)
  (hB : ∀ f, e (algebraMap B E f) = kummerTwistBase hy hgen hm σ hσ hσσ δ (b f))
  (ha : a ≠ -1) {ζ₀ : M} (hζ₀ : IsPrimitiveRoot ζ₀ m)

/-- The action of the `m`-th roots of unity of `M` on a model `E` of the reflection twist, by the
rotations. -/
private noncomputable abbrev kummerTwistRotationAction :
    MulSemiringAction (rootsOfUnity m M) E :=
  .compHom E (e.symm.autCongr.toMonoidHom.comp (kummerTwistRotation hy hgen hm σ hσ hσσ δ hδ))

omit [IsDomain M] in
/-- The action is the rotation of the twist, carried to `E`. -/
private theorem kummerTwistRotationAction_smul (ζ : rootsOfUnity m M) (x : E) :
    letI := kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ e
    ζ • x = e.symm (kummerTwistRotation hy hgen hm σ hσ hσσ δ hδ ζ (e x)) :=
  -- `MulSemiringAction.compHom` acts through the given homomorphism by definition.
  rfl

include hB hζ₀ in
/-- The twist of the base is the fixed field of the rotations. -/
private theorem mem_range_algebraMap_iff_forall_smul_eq (x : E) :
    letI := kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ e
    x ∈ (algebraMap B E).range ↔ ∀ ζ : rootsOfUnity m M, ζ • x = x := by
  let _ := kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ e
  have hsmul := kummerTwistRotationAction_smul hy hgen hm σ hσ hσσ δ hδ e
  constructor
  · rintro ⟨f, rfl⟩ ζ
    rw [hsmul, hB, kummerTwistRotation_kummerTwistBase, ← hB, e.symm_apply_apply]
  · -- A function fixed by a rotation of order `m` comes from the twist of the base.
    intro hx
    obtain ⟨f, hf⟩ := (mem_range_kummerTwistBase_iff hy hgen hm σ hσ hσσ δ hδ
      (ζ := hζ₀.toRootsOfUnity) (by simpa using hζ₀) (e x)).2
        (e.symm_apply_eq.1 ((hsmul _ x).symm.trans (hx _)))
    exact ⟨b.symm f, e.injective ((hB _).trans (by rwa [b.apply_symm_apply]))⟩

include hB ha hζ₀ in
/-- The rotations form a Galois group of the reflection twist over the twist of the base. -/
private theorem isGaloisGroup_kummerTwistRotationAction :
    letI := kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ e
    IsGaloisGroup (rootsOfUnity m M) B E := by
  let _ := kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ e
  have hfix := mem_range_algebraMap_iff_forall_smul_eq hy hgen hm σ hσ hσσ δ hδ b e hB hζ₀
  refine ⟨⟨fun {ζ η} h ↦ ?_⟩, ⟨fun ζ f x ↦ ?_⟩, ⟨fun x hx ↦ (hfix x).2 hx⟩⟩
  · exact kummerTwistRotation_injective hy hgen hm σ hσ hσσ δ hδ ha (AlgEquiv.ext fun x ↦ by
      simpa [kummerTwistRotationAction_smul hy hgen hm σ hσ hσσ δ hδ e] using h (e.symm x))
  · rw [Algebra.smul_def, Algebra.smul_def, smul_mul', (hfix _).1 ⟨f, rfl⟩ ζ]

/-- **The Galois group of the reflection twist over the twist of the base** is the group of `m`-th
roots of unity of `M`, acting by the rotations, if `a ≠ -1` and `M` contains a primitive `m`-th root
of unity. Here `E` is a model of the reflection twist, viewed as an extension of a model `B` of the
twist of the base through `TauCeti.kummerTwistBase`. -/
noncomputable def kummerTwistRotationEquiv : rootsOfUnity m M ≃* (E ≃ₐ[B] E) :=
  letI := kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ e
  haveI := isGaloisGroup_kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ b e hB ha hζ₀
  IsGaloisGroup.mulEquivAlgEquiv _ _ _

/-- A root of unity acts on the reflection twist as the rotation. -/
@[simp]
theorem kummerTwistRotationEquiv_apply (ζ : rootsOfUnity m M) (x : E) :
    kummerTwistRotationEquiv hy hgen hm σ hσ hσσ δ hδ b e hB ha hζ₀ ζ x =
      e.symm (kummerTwistRotation hy hgen hm σ hσ hσσ δ hδ ζ (e x)) := by
  let _ := kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ e
  have := isGaloisGroup_kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ b e hB ha hζ₀
  rw [← kummerTwistRotationAction_smul]
  exact IsGaloisGroup.mulEquivAlgEquiv_apply_apply _ _ _ ζ x

include hδ hB hζ₀ in
/-- **The reflection twist is Galois over the twist of the base.** If `a ≠ -1`, its Galois group is
the group of rotations (`TauCeti.kummerTwistRotationEquiv`). -/
theorem isGalois_of_algebraMap_eq_kummerTwistBase : IsGalois B E := by
  let _ := kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ e
  have hfix := mem_range_algebraMap_iff_forall_smul_eq hy hgen hm σ hσ hσσ δ hδ b e hB hζ₀
  -- The extension is Galois over the fixed field of the finite group of rotations, which is `B`.
  have := IsGalois.of_fixed_field E (rootsOfUnity m M)
  let i : B →+* FixedPoints.subfield (rootsOfUnity m M) E :=
    (algebraMap B E).codRestrict _ fun f ↦ (hfix _).1 ⟨f, rfl⟩
  have hi : Function.Bijective i := ⟨i.injective, fun x ↦
    ((hfix x).2 x.property).imp fun _ hf ↦ Subtype.ext hf⟩
  exact .of_equiv_equiv (f := (RingEquiv.ofBijective i hi).symm) (g := .refl E) <|
    RingHom.ext fun x ↦ congrArg Subtype.val ((RingEquiv.ofBijective i hi).apply_symm_apply x)

include hδ hB ha hζ₀ in
/-- **The reflection twist has degree `m` over the twist of the base.** -/
theorem finrank_eq_of_algebraMap_eq_kummerTwistBase : finrank B E = m := by
  let _ := kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ e
  have := isGaloisGroup_kummerTwistRotationAction hy hgen hm σ hσ hσσ δ hδ b e hB ha hζ₀
  rw [← IsGaloisGroup.card_eq_finrank (rootsOfUnity m M), hζ₀.card_rootsOfUnity]

end Galois

end TauCeti
