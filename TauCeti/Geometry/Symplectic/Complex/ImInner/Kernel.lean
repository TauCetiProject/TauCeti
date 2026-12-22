/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Basic
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible

/-!
# Lagrangian kernels as images of a coordinate Lagrangian

Let `G` be a finite-dimensional complex inner product space with its symplectic form
`Im ⟪·, ·⟫_ℂ` (`TauCeti.imInnerSymplecticForm`), and `F` a finite-dimensional real inner product
space. For a continuous family `B y : G → F` of surjective real-linear maps whose kernels
`Λ y = ker B y` are Lagrangian, this file moves the coordinate Lagrangian `0 × F` of the standard
symplectic space `(F × F, ω₀)`, with `ω₀((a, b), (c, d)) = ⟪a, d⟫ - ⟪b, c⟫`
(`TauCeti.stdSymplecticForm`), onto the kernels by a continuous family of linear symplectic
isomorphisms `A y : F × F ≃ G` (`TauCeti.exists_continuous_map_range_inr_eq_ker_of_isLagrangian`).

The construction is explicit. The adjoint `B y†` for the real inner product `Re ⟪·, ·⟫_ℂ` is
injective, with range orthogonal to `Λ y`; since `Λ y` is Lagrangian, its real orthogonal complement
is `i Λ y` (`TauCeti.isLagrangian_imInnerSymplecticForm_iff_orthogonal_eq`). Normalizing `B y†` by
the metric change transport of the inner product it pulls back to `F`
(`ContinuousLinearMap.metricChangeTransport`, here `(B y B y†)^(-1/2)`) gives a real isometry
`R y : F → G` onto `i Λ y`, on whose range the imaginary part of `⟪·, ·⟫_ℂ` vanishes. Then

`A y (a, b) = R y a + i R y b`

is symplectic, and carries `0 × F` onto `i i Λ y = Λ y`. Both the adjoint and the metric change
transport depend continuously on their input, so `A` is continuous whenever `B` is. No topology on
the parameter space is needed.

This is the linear step in which a symplectic frame along a family of Lagrangian subspaces, given as
kernels, is adapted to them. For the vertical tangent spaces of a cotangent bundle, the kernels of
the differential of the projection, see
`TauCeti.CotangentBundle.exists_isSymplecticFrame_map_eq_ker_mfderiv_proj`.

## Main results

* `TauCeti.exists_continuous_map_range_inr_eq_ker_of_isLagrangian`: a continuous family of
  surjections with Lagrangian kernels has a continuous family of linear symplectic isomorphisms
  from `(F × F, ω₀)` carrying `0 × F` onto the kernels.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 2.3 (Lagrangian subspaces of `ℂⁿ` are the images of `ℝⁿ` under unitary maps).
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace

/- The real inner product `Re ⟪·, ·⟫_ℂ` of `G`, for which adjoints and metric change transports
are taken. -/
attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- In a complex inner product space, the real inner product `Re ⟪·, ·⟫_ℂ` of two vectors of `i Λ`,
for a subspace `Λ` on which `Im ⟪·, ·⟫_ℂ` vanishes, is their complex inner product. -/
private theorem inner_eq_ofReal_of_mem_smul {Λ : Submodule ℝ G}
    (hΛ : ∀ v ∈ Λ, ∀ w ∈ Λ, (⟪v, w⟫_ℂ).im = 0) {u u' : G}
    (hu : ∃ w ∈ Λ, u = Complex.I • w) (hu' : ∃ w ∈ Λ, u' = Complex.I • w) :
    ⟪u, u'⟫_ℂ = (⟪u, u'⟫_ℝ : ℂ) := by
  obtain ⟨w, hw, rfl⟩ := hu
  obtain ⟨w', hw', rfl⟩ := hu'
  refine Complex.ext ?_ ?_
  · rw [real_inner_eq_re_inner, Complex.ofReal_re, RCLike.re_to_complex]
  · simpa [inner_smul_left, inner_smul_right, ← mul_assoc] using hΛ w hw w' hw'

variable [FiniteDimensional ℂ G] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- A surjection `G → F` with Lagrangian kernel has a kernel of the dimension of `F`, half that of
`G`. -/
private theorem finrank_ker_eq_of_isLagrangian {B : G →L[ℝ] F} (hsurj : Function.Surjective B)
    (hker : (imInnerSymplecticForm G).IsLagrangian B.ker) : finrank ℝ B.ker = finrank ℝ F := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker (B : G →ₗ[ℝ] F)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h₁
  have h₂ : 2 * finrank ℝ B.ker = finrank ℝ G := hker.two_mul_finrank
  omega

variable {Y : Type*} [TopologicalSpace Y] {B : Y → G →L[ℝ] F}

/-- The normalized adjoints of a continuous family `B y : G → F` of surjections with Lagrangian
kernels `Λ y`: a continuous family of maps `R y : F → G` that preserve inner products, with
`⟪R y u, R y v⟫_ℂ = ⟪u, v⟫_ℝ`, and take values in `i Λ y`. They are `B y† (B y B y†)^(-1/2)`. -/
private theorem exists_continuous_inner_eq_of_isLagrangian (hB : Continuous B)
    (hsurj : ∀ y, Function.Surjective (B y))
    (hker : ∀ y, (imInnerSymplecticForm G).IsLagrangian (B y).ker) :
    ∃ R : Y → F →L[ℝ] G, Continuous R ∧ (∀ y u v, ⟪R y u, R y v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ)) ∧
      ∀ y u, ∃ w ∈ (B y).ker, R y u = Complex.I • w := by
  -- The adjoints `K y = B y†` for the real inner product of `G`.
  let K : Y → F →L[ℝ] G := fun y ↦ ContinuousLinearMap.adjoint (B y)
  have hK : Continuous K := ContinuousLinearMap.adjoint.continuous.comp hB
  have hKinner (y : Y) (u : F) (v : G) : ⟪K y u, v⟫_ℝ = ⟪u, B y v⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (B y) v u
  have hKinj (y : Y) : Function.Injective (K y) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    obtain ⟨v, hv⟩ := hsurj y u
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← hv, ← hKinner, hv, hu, inner_zero_left]
  -- `K y` takes values in the real orthogonal complement `i Λ y` of the Lagrangian `Λ y`.
  have hKmem (y : Y) (u : F) : ∃ w ∈ (B y).ker, K y u = Complex.I • w := by
    have hperp : K y u ∈ ((B y).ker)ᗮ := fun v hv ↦ by
      rw [real_inner_comm, hKinner, ← ContinuousLinearMap.coe_coe, LinearMap.mem_ker.1 hv,
        inner_zero_right]
    rw [isLagrangian_imInnerSymplecticForm_iff_orthogonal_eq.1 (hker y)] at hperp
    obtain ⟨w, hw, hwu⟩ := hperp
    exact ⟨w, hw, hwu.symm.trans (AlmostComplexStructure.ofComplexModule_apply w)⟩
  -- The inner product `m y` that `K y` pulls back to `F`, and its metric change transport `T y`.
  let m : Y → F →L[ℝ] F →L[ℝ] ℝ := fun y ↦ (innerSL ℝ).bilinearComp (K y) (K y)
  have hm (y : Y) (u v : F) : m y u v = ⟪K y u, K y v⟫_ℝ := by
    simp [m, ContinuousLinearMap.bilinearComp_apply]
  have hpos (y : Y) : IsStrictlyPositive (InnerProductSpace.continuousLinearMapOfBilin (m y)) :=
    InnerProductSpace.isStrictlyPositive_continuousLinearMapOfBilin_of_injective
      (K := (K y : F →ₗ[ℝ] G)) (hKinj y) (hm y)
  have hmc : Continuous m := by
    refine continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun v ↦ ?_
    simp_rw [hm]
    exact (hK.clm_apply continuous_const).inner (hK.clm_apply continuous_const)
  let T : Y → F →L[ℝ] F := fun y ↦ (m y).metricChangeTransport
  have hT : Continuous T :=
    ContinuousLinearMap.continuousOn_metricChangeTransport.comp_continuous hmc hpos
  refine ⟨fun y ↦ (K y).comp (T y), hK.clm_comp hT, fun y u v ↦ ?_, fun y u ↦ hKmem y (T y u)⟩
  -- On `i Λ y` the complex inner product is real, and `K y ∘ T y` is an isometry for it.
  simp only [ContinuousLinearMap.comp_apply]
  rw [inner_eq_ofReal_of_mem_smul ((isLagrangian_imInnerSymplecticForm_iff.1 (hker y)).1)
    (hKmem y (T y u)) (hKmem y (T y v))]
  congr 1
  rw [← hm, ContinuousLinearMap.apply_metricChangeTransport_metricChangeTransport (hpos y)]

/-- **Lagrangian kernels are images of the coordinate Lagrangian `0 × F`.** Let `B y : G → F` be a
continuous family of surjective real-linear maps from a finite-dimensional complex inner product
space to a finite-dimensional real inner product space, whose kernels are Lagrangian for
`Im ⟪·, ·⟫_ℂ`. Then there is a continuous family of linear isomorphisms `A y : F × F ≃ G`, each
carrying the standard symplectic form `ω₀((a, b), (c, d)) = ⟪a, d⟫ - ⟪b, c⟫` to `Im ⟪·, ·⟫_ℂ`, that
carries `0 × F` onto the kernel of `B y`. -/
theorem exists_continuous_map_range_inr_eq_ker_of_isLagrangian (hB : Continuous B)
    (hsurj : ∀ y, Function.Surjective (B y))
    (hker : ∀ y, (imInnerSymplecticForm G).IsLagrangian (B y).ker) :
    ∃ A : Y → (F × F) ≃L[ℝ] G, Continuous (fun y ↦ (A y : F × F →L[ℝ] G)) ∧
      (∀ y v w, imInnerSymplecticForm G (A y v) (A y w) = stdSymplecticForm v w) ∧
      ∀ y, (LinearMap.range (LinearMap.inr ℝ F F)).map (A y : F × F →ₗ[ℝ] G) = (B y).ker := by
  obtain ⟨R, hR, hRinner, hRmem⟩ := exists_continuous_inner_eq_of_isLagrangian hB hsurj hker
  -- The real-linear maps `A₀ y (a, b) = R y a + i R y b`.
  let A₀ : Y → F × F →L[ℝ] G := fun y ↦
    (R y).comp (ContinuousLinearMap.fst ℝ F F) +
      Complex.I • (R y).comp (ContinuousLinearMap.snd ℝ F F)
  have hA₀ (y : Y) (v : F × F) : A₀ y v = R y v.1 + Complex.I • R y v.2 := by simp [A₀]
  have hA₀c : Continuous A₀ := by
    have h₁ : Continuous fun y ↦ (R y).comp (ContinuousLinearMap.fst ℝ F F) :=
      hR.clm_comp continuous_const
    have h₂ : Continuous fun y ↦ (R y).comp (ContinuousLinearMap.snd ℝ F F) :=
      hR.clm_comp continuous_const
    exact h₁.add (h₂.const_smul Complex.I)
  have hA₀ω (y : Y) (v w : F × F) :
      imInnerSymplecticForm G (A₀ y v) (A₀ y w) = stdSymplecticForm v w := by
    rw [imInnerSymplecticForm_apply, hA₀, hA₀, stdSymplecticForm_apply]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hRinner,
      Complex.conj_I, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hA₀inj (y : Y) : Function.Injective (A₀ y) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ stdSymplecticForm.nondegenerate.1 v
      fun w ↦ ?_
    have h := hA₀ω y v w
    rw [hv] at h
    simpa using h.symm
  have hdim (y : Y) : finrank ℝ (F × F) = finrank ℝ G := by
    have h : 2 * finrank ℝ (B y).ker = finrank ℝ G := (hker y).two_mul_finrank
    rw [Module.finrank_prod, ← h, finrank_ker_eq_of_isLagrangian (hsurj y) (hker y)]
    ring
  let A : Y → (F × F) ≃L[ℝ] G := fun y ↦
    ((A₀ y : F × F →ₗ[ℝ] G).linearEquivOfInjective (hA₀inj y) (hdim y)).toContinuousLinearEquiv
  -- `A y` is `A₀ y`, made into an equivalence.
  have hA (y : Y) (v : F × F) : A y v = A₀ y v := by
    rw [LinearEquiv.coe_toContinuousLinearEquiv', LinearMap.linearEquivOfInjective_apply,
      ContinuousLinearMap.coe_coe]
  refine ⟨A, hA₀c.congr fun y ↦ (ContinuousLinearMap.ext (hA y)).symm,
    fun y v w ↦ by rw [hA, hA, hA₀ω], fun y ↦ ?_⟩
  -- `A y` carries `(0, b)` to `i R y b = i i w = -w` for `w ∈ Λ y`, and both sides have the
  -- dimension of `F`.
  have hle : (LinearMap.range (LinearMap.inr ℝ F F)).map (A y : F × F →ₗ[ℝ] G) ≤ (B y).ker := by
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    obtain ⟨w, hw, hwb⟩ := hRmem y b
    have h : A y (0, b) = -w := by
      rw [hA, hA₀, map_zero, zero_add, hwb, smul_smul, Complex.I_mul_I, neg_one_smul]
    exact (h ▸ neg_mem hw : A y (0, b) ∈ (B y).ker)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [LinearEquiv.finrank_map_eq, LinearMap.finrank_range_of_inj LinearMap.inr_injective,
    finrank_ker_eq_of_isLagrangian (hsurj y) (hker y)]

end TauCeti
