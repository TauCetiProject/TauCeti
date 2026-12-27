/-
Copyright (c) 2026 The Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.AffinenessCriterion
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# A nilpotent thickening of an affine scheme is affine

Let `𝒥` be a nilpotent quasi-coherent ideal sheaf on a scheme `X`. Then `X` is affine if and only
if the closed subscheme `V(𝒥)` is affine.

For the nontrivial direction, the first cohomology of every quasi-coherent `𝒪_X`-module vanishes,
by induction on the power of `𝒥` that annihilates it: the image of the unit `M ⟶ i_* i^* M` is
annihilated by `𝒥`, hence comes from `V(𝒥)`, and the kernel is annihilated by a smaller power of
`𝒥`. Serre's criterion then applies.

## Main statements

* `TauCeti.FormalScheme.isAffine_iff_nilpotent_thickening`: if `𝒥 ^ n = ⊥`, then `X` is affine
  if and only if `V(𝒥)` is affine.

## References

* EGA I, Ch. I, 5.1.9.
* [Stacks, Tag 06AD](https://stacks.math.columbia.edu/tag/06AD).
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.FormalScheme

variable {X : Scheme.{u}} (𝒥 : X.IdealSheafData)

/-- A quasi-coherent module annihilated by `𝒥` has no first cohomology when `V(𝒥)` is affine,
since it is the direct image of a quasi-coherent module on `V(𝒥)`. -/
private theorem subsingleton_cohomology_one_of_le_annihilator [IsAffine 𝒥.subscheme]
    (M : X.Modules) [M.IsQuasicoherent]
    (h : ∀ U : X.affineOpens, 𝒥.ideal U ≤ Module.annihilator Γ(X, U) Γ(M, U)) :
    Subsingleton (Cohomology M 1) := by
  have := isIso_unit_app_of_ker_ideal_le_annihilator 𝒥.subschemeι M
    (by rwa [IdealSheafData.ker_subschemeι])
  have e₁ : (cohomologyFunctor X 1).obj M ≅ (cohomologyFunctor X 1).obj
      ((pushforward 𝒥.subschemeι).obj ((Scheme.Modules.pullback 𝒥.subschemeι).obj M)) :=
    (cohomologyFunctor X 1).mapIso
      (asIso ((pullbackPushforwardAdjunction 𝒥.subschemeι).unit.app M))
  have e₂ : (cohomologyFunctor X 1).obj
        ((pushforward 𝒥.subschemeι).obj ((Scheme.Modules.pullback 𝒥.subschemeι).obj M)) ≅
      (cohomologyFunctor 𝒥.subscheme 1).obj ((Scheme.Modules.pullback 𝒥.subschemeι).obj M) :=
    (cohomologyPushforwardNatIso 𝒥.subschemeι 1).app ((Scheme.Modules.pullback 𝒥.subschemeι).obj M)
  have : Subsingleton (Cohomology ((Scheme.Modules.pullback 𝒥.subschemeι).obj M) 1) := inferInstance
  have : Subsingleton ((cohomologyFunctor 𝒥.subscheme 1).obj
      ((Scheme.Modules.pullback 𝒥.subschemeι).obj M)) := this
  exact (e₁ ≪≫ e₂).addCommGroupIsoToAddEquiv.toEquiv.subsingleton

/-- A section over an affine open which the unit `M ⟶ i_* i^* M` of the closed subscheme `V(𝒥)`
kills lies in `𝒥 • M`. -/
private theorem mem_smul_top_of_unit_app_eq_zero (M : X.Modules) [M.IsQuasicoherent]
    (U : X.affineOpens) (s : Γ(M, U))
    (hs : ((pullbackPushforwardAdjunction 𝒥.subschemeι).unit.app M).app U s = 0) :
    s ∈ 𝒥.ideal U • (⊤ : Submodule Γ(X, U) Γ(M, U)) := by
  have hU : IsAffineOpen U.val := U.property
  have hV := hU.preimage 𝒥.subschemeι
  let := (𝒥.subschemeι.app U).hom.toAlgebra
  have hsurj : Function.Surjective (Algebra.ofId Γ(X, U) Γ(𝒥.subscheme, 𝒥.subschemeι ⁻¹ᵁ U)) :=
    𝒥.subschemeι.app_surjective U hU
  have hker : RingHom.ker ((Algebra.ofId Γ(X, U) Γ(𝒥.subscheme, 𝒥.subschemeι ⁻¹ᵁ U)) :
      Γ(X, U) →+* Γ(𝒥.subscheme, 𝒥.subschemeι ⁻¹ᵁ U)) =
      𝒥.ideal U := by
    conv_rhs => rw [← 𝒥.ker_subschemeι]
    exact (𝒥.subschemeι.ker_apply U).symm
  have h1 : (1 : Γ(𝒥.subscheme, 𝒥.subschemeι ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] s = 0 := by
    rw [← 𝒥.subschemeι.pullbackSectionsEquiv_symm_pullbackSections M hU hV s]
    have hs' : Scheme.Hom.pullbackSections 𝒥.subschemeι M U s = 0 :=
      (Scheme.Hom.pullbackSections_apply 𝒥.subschemeι M U s).trans hs
    rw [hs', map_zero]
    rfl
  have h2 := congrArg (TensorProduct.congr
    (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toLinearEquiv
    (LinearEquiv.refl Γ(X, U) Γ(M, U))) h1
  rw [map_zero, TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply, map_one] at h2
  have h3 := congrArg (TensorProduct.quotTensorEquivQuotSMul Γ(M, U) _) h2
  rw [map_zero, ← map_one (Ideal.Quotient.mk _), LinearEquiv.refl_apply,
    TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul,
    Submodule.Quotient.mk_eq_zero, hker] at h3
  exact h3

/-- A quasi-coherent module annihilated by a power of `𝒥` has no first cohomology when `V(𝒥)` is
affine. -/
private theorem subsingleton_cohomology_one_of_pow_le_annihilator [IsAffine 𝒥.subscheme]
    (n : ℕ) (M : X.Modules) [M.IsQuasicoherent]
    (h : ∀ U : X.affineOpens, 𝒥.ideal U ^ n ≤ Module.annihilator Γ(X, U) Γ(M, U)) :
    Subsingleton (Cohomology M 1) := by
  induction n generalizing M with
  | zero =>
    refine subsingleton_cohomology_one_of_le_annihilator 𝒥 M fun U ↦ le_trans ?_ (h U)
    rw [pow_zero, Ideal.one_eq_top]
    exact le_top
  | succ n ih =>
    let η : M ⟶ (pushforward 𝒥.subschemeι).obj ((Scheme.Modules.pullback 𝒥.subschemeι).obj M) :=
      (pullbackPushforwardAdjunction 𝒥.subschemeι).unit.app M
    have : (cokernel (C := X.Modules) η).IsQuasicoherent := isQuasicoherent_cokernel η
    have : (Abelian.image (C := X.Modules) η).IsQuasicoherent :=
      isQuasicoherent_kernel (cokernel.π (C := X.Modules) η)
    have : (kernel (C := X.Modules) (Abelian.factorThruImage η)).IsQuasicoherent :=
      isQuasicoherent_kernel (Abelian.factorThruImage (C := X.Modules) η)
    have hI : Subsingleton (Cohomology (Abelian.image η) 1) := by
      refine subsingleton_cohomology_one_of_le_annihilator 𝒥 _ fun U a ha ↦
        Module.mem_annihilator.mpr fun x ↦ ?_
      have : Mono (Abelian.image.ι (C := X.Modules) η) := equalizer.ι_mono
      apply Hom.app_injective_of_mono (Abelian.image.ι (C := X.Modules) η) U
      rw [Hom.app_smul, map_zero]
      have hP := 𝒥.subschemeι.ker_ideal_le_annihilator_pushforward
        ((Scheme.Modules.pullback 𝒥.subschemeι).obj M) U
      rw [IdealSheafData.ker_subschemeι] at hP
      exact Module.mem_annihilator.mp (hP ha) _
    have hK : Subsingleton (Cohomology (kernel (Abelian.factorThruImage η)) 1) := by
      refine ih _ fun U a ha ↦ Module.mem_annihilator.mpr fun x ↦ ?_
      have : Mono (kernel.ι (C := X.Modules) (Abelian.factorThruImage η)) := equalizer.ι_mono
      apply Hom.app_injective_of_mono (kernel.ι (C := X.Modules) (Abelian.factorThruImage η)) U
      rw [Hom.app_smul, map_zero]
      have hx : η.app U ((kernel.ι (Abelian.factorThruImage η)).app U x) = 0 := by
        have hz : kernel.ι (Abelian.factorThruImage η) ≫ η = 0 := by
          refine (congrArg (kernel.ι (C := X.Modules) (Abelian.factorThruImage η) ≫ ·)
            (Abelian.image.fac η).symm).trans ?_
          rw [kernel.condition_assoc, zero_comp]
        exact congrArg (fun f ↦ f.app U x) hz
      have hmem := mem_smul_top_of_unit_app_eq_zero 𝒥 M U _ hx
      have : a • (kernel.ι (Abelian.factorThruImage η)).app U x ∈
          𝒥.ideal U ^ (n + 1) • (⊤ : Submodule Γ(X, U) Γ(M, U)) := by
        rw [pow_succ, Submodule.mul_smul]
        exact Submodule.smul_mem_smul ha hmem
      obtain hbot : 𝒥.ideal U ^ (n + 1) • (⊤ : Submodule Γ(X, U) Γ(M, U)) = ⊥ :=
        le_bot_iff.mp (Submodule.smul_le.mpr fun b hb m _ ↦
          (Submodule.mem_bot _).mpr (Module.mem_annihilator.mp (h U hb) m))
      rwa [hbot, Submodule.mem_bot] at this
    exact subsingleton_cohomology_X₂
      (TauCeti.kernelSequence_shortExact (C := X.Modules) (Abelian.factorThruImage η)) 1 hK hI

/-- **A nilpotent thickening of an affine scheme is affine** (EGA I, Ch. I, 5.1.9): if the ideal
sheaf `𝒥` is nilpotent, then `X` is affine if and only if the closed subscheme `V(𝒥)` is. -/
theorem isAffine_iff_nilpotent_thickening (X : Scheme.{u}) (𝒥 : X.IdealSheafData) (n : ℕ)
    (h𝒥 : 𝒥 ^ n = ⊥) : IsAffine X ↔ IsAffine 𝒥.subscheme := by
  refine ⟨fun _ ↦ (IsClosedImmersion.isAffine_surjective_of_isAffine 𝒥.subschemeι).1, fun _ ↦ ?_⟩
  have hpow (U : X.affineOpens) : 𝒥.ideal U ^ (n + 1) = ⊥ := by
    refine le_bot_iff.mp ((Ideal.pow_le_pow_right n.le_succ).trans (le_of_eq ?_))
    rw [← Pi.pow_apply, ← IdealSheafData.ideal_pow, h𝒥, IdealSheafData.ideal_bot, Pi.bot_apply]
  have hsupp : (𝒥.support : Set X) = Set.univ := by
    have h1 : 𝒥 ^ (n + 1) = ⊥ := IdealSheafData.ext (funext fun U ↦ by
      rw [IdealSheafData.ideal_pow, Pi.pow_apply, hpow, IdealSheafData.ideal_bot, Pi.bot_apply])
    rw [← IdealSheafData.support_pow 𝒥 (n + 1) n.succ_ne_zero, h1, IdealSheafData.support_bot]
    rfl
  have : CompactSpace X := ⟨by
    rw [← hsupp, ← IdealSheafData.range_subschemeι]
    exact isCompact_range 𝒥.subschemeι.continuous⟩
  refine isAffine_of_subsingleton_cohomology_one_idealSheaf X fun I ↦ ?_
  exact subsingleton_cohomology_one_of_pow_le_annihilator 𝒥 (n + 1) I.sheaf fun U ↦
    (hpow U).trans_le bot_le

end TauCeti.FormalScheme
