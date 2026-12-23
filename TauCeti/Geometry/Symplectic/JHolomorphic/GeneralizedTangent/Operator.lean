/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Compression
public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.GeneralizedTangent

/-!
# The tangential Cauchy–Riemann operator of a pseudoholomorphic curve

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold with a smooth almost complex structure `J`, and let `D_u` be its linearized
Cauchy–Riemann operator on the sections of the complex bundle `u^*(TN, J)`
(`TauCeti.linearizedCauchyRiemannOperator`). It preserves the generalized tangent bundle
`T_u ⊆ u*TN`: if `ξ` is a `C¹` section of `T_u`, then `D_u ξ` takes values in `T_u`, also at the
critical points of `u`
(`TauCeti.normalizedManifoldCauchyRiemannLinearization_apply_mem_generalizedTangentSpace`). The
*tangential operator* is its restriction

`D_u^T ξ = D_u ξ`

to the sections of the complex line bundle `(T_u, J)`
(`TauCeti.generalizedTangentCauchyRiemannOperator`,
`TauCeti.generalizedTangentInclusion_comp_generalizedTangentCauchyRiemannOperator`).

It is a smooth real Cauchy–Riemann operator
(`TauCeti.isRealCauchyRiemannOperator_generalizedTangentCauchyRiemannOperator`,
`TauCeti.contMDiffCovariantDerivativeOn_generalizedTangentCauchyRiemannOperator`). Unlike `D_u` and
the normal operator in general, whose antilinear parts are given by the Nijenhuis tensor, it is
complex linear (`TauCeti.isComplexLinearOperator_generalizedTangentCauchyRiemannOperator`): `D_u`
commutes with `J` on sections of `T_u`. No holomorphic structure on `T_u` is constructed here.

To define `D_u^T` on sections that are not `C¹`, where `D_u ξ` need not be tangent, `D_u ξ` is
composed with a complex linear projection `u^*(TN, J)_x → T_u(x)` chosen at every `x`. The choice
does not enter the values on `C¹` sections.

## Main definitions

* `TauCeti.generalizedTangentCauchyRiemannOperator`: the tangential operator `D_u^T`.

## Main results

* `TauCeti.generalizedTangentInclusion_comp_generalizedTangentCauchyRiemannOperator`:
  `D_u^T ξ = D_u ξ` for sections `ξ` of `T_u` that are `C¹` near the point;
  `TauCeti.fiberEquiv_generalizedTangentCauchyRiemannOperator_apply` states this for the underlying
  tangent vectors of `N`.
* `TauCeti.isRealCauchyRiemannOperator_generalizedTangentCauchyRiemannOperator`,
  `TauCeti.isComplexLinearOperator_generalizedTangentCauchyRiemannOperator` and
  `TauCeti.contMDiffCovariantDerivativeOn_generalizedTangentCauchyRiemannOperator`: `D_u^T` is a
  complex linear real Cauchy–Riemann operator and is smooth.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), Section 3.3.
* S. Ivashkovich and V. Shevchishin, *Structure of the moduli space in a neighborhood of a cusp
  curve and meromorphic hulls*, Invent. Math. 136 (1999), Section 1.
-/

public section

noncomputable section

open Bundle Filter FiberBundle Module Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

local notation "V" => ((u : S → N) *ᵖ (TangentSpace I))

/-- The complex structure of the generalized tangent bundle. -/
local notation "T" => generalizedTangentComplexStructure hJu hne

/-- The complex structure `x ↦ J (u x)` of the restricted tangent bundle. -/
local notation "P" => SmoothAlmostComplexStructure.pullbackComplexStructure J u

/-! ### The tangential operator -/

/-- Every fibre of `(T_u, J)` has a complex linear projection from the fibre of `u^*(TN, J)`. -/
private theorem hasLeftInverse_generalizedTangentInclusion (x : S) :
    (generalizedTangentInclusion hJu hne x).HasLeftInverse := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  have : Fact (finrank ℝ E = 2 * finrank ℂ (Fin (finrank ℝ E / 2) → ℂ)) :=
    ⟨(J.almostComplexStructureAt (u x)).finrank_eq_two_mul_finrank_fin_fun⟩
  have := VectorBundle.finiteDimensional ℂ (Fin (finrank ℝ E / 2) → ℂ) (P).Fiber x
  have := FiberBundle.t2Space (Fin (finrank ℝ E / 2) → ℂ) (P).Fiber x
  exact .of_injective_of_finiteDimensional (generalizedTangentInclusion_injective hJu hne x)

/-- **The tangential Cauchy–Riemann operator** `D_u^T ξ = D_u ξ` of a nonconstant smooth
pseudoholomorphic curve `u` on a connected Riemann surface: the restriction of the linearized
operator `D_u` to the sections of its generalized tangent bundle `(T_u, J)`. At `x` it is `D_u ξ x`
followed by a complex linear projection onto `T_u(x)`; if `ξ` is `C¹` near `x`, then `D_u ξ x`
already takes values in `T_u(x)`
(`TauCeti.generalizedTangentInclusion_comp_generalizedTangentCauchyRiemannOperator`). -/
def generalizedTangentCauchyRiemannOperator :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    (Π x, (generalizedTangentComplexStructure hJu hne).Fiber x) →
      Π x : S, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] (generalizedTangentComplexStructure hJu hne).Fiber x :=
  letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  operatorCompression (generalizedTangentInclusion hJu hne)
    (fun x ↦ (hasLeftInverse_generalizedTangentInclusion hJu hne x).leftInverse)
    (linearizedCauchyRiemannOperator u J)

section Operator

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ G)]

/-- A section of `(T_u, J)` that is `C¹` at `x` is `C¹` at `x` as a section of `u*TN`. -/
private theorem contMDiffAt_section_generalizedTangent
    {ξ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      Π x, (generalizedTangentComplexStructure hJu hne).Fiber x} {x : S}
    (hξ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1 (fun y ↦ TotalSpace.mk' G y (ξ y)) x) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1 (fun y ↦ TotalSpace.mk' E (E := V) y
      ((J.pullbackComplexStructure u).fiberEquiv y (generalizedTangentInclusion hJu hne y (ξ y))))
      x := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  have hT := hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne
  let := hT.fiberBundle
  let := hT.vectorBundle
  have h := (T).contMDiffWithinAt_section_fiberEquiv G (s := univ)
    ((contMDiff_generalizedTangentComplexStructure hJu hne x).of_le
      (mod_cast le_top)).contMDiffWithinAt (σ := ξ) hξ.contMDiffWithinAt
  refine ((hT.contMDiff_totalSpace_inclusion.of_le (mod_cast le_top)).contMDiffAt.comp x
    (contMDiffWithinAt_univ.1 h)).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  exact congrArg (TotalSpace.mk y) (fiberEquiv_generalizedTangentInclusion hJu hne y (ξ y))

/-- **`D_u` preserves the generalized tangent bundle.** If `ξ` is a section of `(T_u, J)` that is
`C¹` near `x`, then `D_u ξ x` takes values in `T_u(x)`, also at critical points of `u`. -/
theorem linearizedCauchyRiemannOperator_mem_range_generalizedTangentInclusion
    {ξ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      Π x, (generalizedTangentComplexStructure hJu hne).Fiber x} {x : S}
    (hξ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1
        (fun y ↦ TotalSpace.mk' G y (ξ y)) y) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    linearizedCauchyRiemannOperator u J (fun y ↦ generalizedTangentInclusion hJu hne y (ξ y)) x v ∈
      range (generalizedTangentInclusion hJu hne x) := by
  rw [mem_range_generalizedTangentInclusion, fiberEquiv_linearizedCauchyRiemannOperator_apply]
  exact normalizedManifoldCauchyRiemannLinearization_apply_mem_generalizedTangentSpace u J hJu hne
    (hξ.mono fun y hy ↦ contMDiffAt_section_generalizedTangent hJu hne hy)
    (.of_forall fun y ↦ (mem_range_generalizedTangentInclusion hJu hne).1 (mem_range_self _)) v

/-- **The tangential operator is the restriction of `D_u`.** For a section `ξ` of `(T_u, J)` that
is `C¹` near `x`, the inclusion of `D_u^T ξ x` into `u^*(TN, J)` is `D_u ξ x`. -/
theorem generalizedTangentInclusion_comp_generalizedTangentCauchyRiemannOperator
    {ξ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      Π x, (generalizedTangentComplexStructure hJu hne).Fiber x} {x : S}
    (hξ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1
        (fun y ↦ TotalSpace.mk' G y (ξ y)) y) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    ((generalizedTangentInclusion hJu hne x).restrictScalars ℝ).comp
        (generalizedTangentCauchyRiemannOperator hJu hne ξ x) =
      linearizedCauchyRiemannOperator u J (fun y ↦ generalizedTangentInclusion hJu hne y (ξ y)) x :=
  comp_operatorCompression
    (fun x ↦ (hasLeftInverse_generalizedTangentInclusion hJu hne x).leftInverse_leftInverse)
    (linearizedCauchyRiemannOperator_mem_range_generalizedTangentInclusion hJu hne hξ)

/-- **The values of the tangential operator.** For a section `ξ` of `(T_u, J)` that is `C¹` near
`x`, the underlying tangent vector of `D_u^T ξ x v` is the value of the normalized linearization at
the underlying section of `u*TN`. -/
theorem fiberEquiv_generalizedTangentCauchyRiemannOperator_apply
    {ξ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      Π x, (generalizedTangentComplexStructure hJu hne).Fiber x} {x : S}
    (hξ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1
        (fun y ↦ TotalSpace.mk' G y (ξ y)) y) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    ((generalizedTangentComplexStructure hJu hne).fiberEquiv x
        (generalizedTangentCauchyRiemannOperator hJu hne ξ x v) : V x) =
      normalizedManifoldCauchyRiemannLinearization u J
        (fun y ↦ ((generalizedTangentComplexStructure hJu hne).fiberEquiv y (ξ y) : V y)) x v := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  have h := congrArg ((P).fiberEquiv x) (DFunLike.congr_fun
    (generalizedTangentInclusion_comp_generalizedTangentCauchyRiemannOperator hJu hne hξ) v)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    fiberEquiv_linearizedCauchyRiemannOperator_apply,
    fiberEquiv_generalizedTangentInclusion] using h

/-- The tangential operator commutes with `J` on sections of `(T_u, J)` that are `C¹` near a
point. -/
private theorem generalizedTangentCauchyRiemannOperator_complex_I_smul
    {ξ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      Π x, (generalizedTangentComplexStructure hJu hne).Fiber x} {x : S}
    (hξ : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1
        (fun y ↦ TotalSpace.mk' G y (ξ y)) y) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    generalizedTangentCauchyRiemannOperator hJu hne (Complex.I • ξ) x =
      Complex.I • generalizedTangentCauchyRiemannOperator hJu hne ξ x := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  have hIξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1
      (fun y ↦ TotalSpace.mk' G y ((Complex.I • ξ) y)) y :=
    hξ.mono fun y hy ↦ ContMDiffAt.smul_totalSpace (a := fun _ ↦ Complex.I) contMDiffAt_const hy
  -- `D_u` commutes with `J` on the sections of `u*TN` with values in `T_u`.
  have hJ := normalizedManifoldCauchyRiemannLinearization_commutes_on_generalizedTangentSpace u J
    hJu hne (hξ.mono fun y hy ↦ contMDiffAt_section_generalizedTangent hJu hne hy)
    (.of_forall fun y ↦ (mem_range_generalizedTangentInclusion hJu hne).1 (mem_range_self _))
  simp only [fiberEquiv_generalizedTangentInclusion] at hJ
  have hsec : (fun y ↦ ((T).fiberEquiv y ((Complex.I • ξ) y) : V y)) =
      fun y ↦ J.toEndomorphism (u y) ((T).fiberEquiv y (ξ y) : V y) := by
    funext y
    rw [Pi.smul_apply, (T).fiberEquiv_I_smul, coe_generalizedTangentComplexStructure_apply]
  refine ContinuousLinearMap.ext fun v ↦ ((T).fiberEquiv x).injective (Subtype.ext ?_)
  -- Rewrite the left side as `D_u (J ξ) x v` and the right side as `J (D_u ξ x v)`.
  rw [fiberEquiv_generalizedTangentCauchyRiemannOperator_apply hJu hne hIξ, hsec, smul_apply,
    (T).fiberEquiv_I_smul, coe_generalizedTangentComplexStructure_apply,
    fiberEquiv_generalizedTangentCauchyRiemannOperator_apply hJu hne hξ]
  -- These agree by `hJ`. The composition in `hJ` is evaluated by `comp_apply` as a term because
  -- `rw` cannot match it: the fibre of `u*TN` at `x` and `T_(u x) N` are the same space only after
  -- unfolding the pullback bundle.
  exact (DFunLike.congr_fun hJ v).trans
    (ContinuousLinearMap.comp_apply (J.toEndomorphism (u x)) _ v)

variable (G)

/-- **The tangential operator is a real Cauchy–Riemann operator** on the complex line bundle
`(T_u, J)`, for any complex model fibre `G`, of dimension one. -/
theorem isRealCauchyRiemannOperator_generalizedTangentCauchyRiemannOperator :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    IsRealCauchyRiemannOperator G (ofComplexManifold ℂ S)
      (generalizedTangentCauchyRiemannOperator hJu hne) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  have : Fact (finrank ℝ E = 2 * finrank ℂ (Fin (finrank ℝ E / 2) → ℂ)) :=
    ⟨(J.almostComplexStructureAt (u hne.choose)).finrank_eq_two_mul_finrank_fin_fun⟩
  let := VectorBundle.restrictScalars ℝ ℂ G (T).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ (Fin (finrank ℝ E / 2) → ℂ) (P).Fiber
  have := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G
  exact (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J (Fin (finrank ℝ E / 2) → ℂ)
    hJu).compression (fun σ x hσ ↦ MDifferentiableAt.clm_bundle_apply
      ((contMDiff_generalizedTangentInclusion hJu hne G (Fin (finrank ℝ E / 2) → ℂ)
        x).mdifferentiableAt (by simp)) hσ)
    fun x ↦ (hasLeftInverse_generalizedTangentInclusion hJu hne x).leftInverse_leftInverse

/-- **The tangential operator is smooth**: it sends smooth sections of `(T_u, J)` to smooth
one-forms with values in `(T_u, J)`. -/
theorem contMDiffCovariantDerivativeOn_generalizedTangentCauchyRiemannOperator
    [T2Space S] [SigmaCompactSpace S] :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedTangentComplexStructure hJu hne).Fiber
    ContMDiffCovariantDerivativeOn G ∞ (generalizedTangentCauchyRiemannOperator hJu hne) univ := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  have : Fact (finrank ℝ E = 2 * finrank ℂ (Fin (finrank ℝ E / 2) → ℂ)) :=
    ⟨(J.almostComplexStructureAt (u hne.choose)).finrank_eq_two_mul_finrank_fin_fun⟩
  let := VectorBundle.restrictScalars ℝ ℂ G (T).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ (Fin (finrank ℝ E / 2) → ℂ) (P).Fiber
  have := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G
  have : FiniteDimensional ℝ G := .complexToReal G
  exact contMDiffCovariantDerivativeOn_operatorCompression (k := ⊤)
    (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J (Fin (finrank ℝ E / 2) → ℂ)
      hJu)
    ((contMDiff_generalizedTangentInclusion hJu hne G (Fin (finrank ℝ E / 2) → ℂ)).of_le (by simp))
    (fun x ↦ (hasLeftInverse_generalizedTangentInclusion hJu hne x).leftInverse_leftInverse)
    fun σ hσ x _ ↦ linearizedCauchyRiemannOperator_mem_range_generalizedTangentInclusion hJu hne
      (G := G) (.of_forall fun y ↦ (contMDiffOn_univ.1 hσ y).of_le le_add_self)

/-- **The tangential operator is complex linear**: `D_u^T (J ξ) = J D_u^T ξ`. So the antilinear
zeroth-order part of `D_u`, given by the Nijenhuis tensor of `J`, vanishes on `T_u`. -/
theorem isComplexLinearOperator_generalizedTangentCauchyRiemannOperator :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    IsComplexLinearOperator G (generalizedTangentCauchyRiemannOperator hJu hne) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (T).Fiber
  have := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G
  have : ContMDiffVectorBundle 1 G (T).Fiber 𝓘(ℝ, ℂ) := .of_le (n := ∞) (by simp)
  have : FiniteDimensional ℝ G := .complexToReal G
  have hD := isRealCauchyRiemannOperator_generalizedTangentCauchyRiemannOperator hJu hne G
  refine hD.isComplexLinearOperator fun σ x hσ ↦ ?_
  -- The antilinear part is of order zero, so it can be computed on a section `C¹` near `x`.
  obtain ⟨U, hU, hτU⟩ := exists_contMDiffOn_extend (k := 1) 𝓘(ℝ, ℂ) G (σ x)
  set τ := extend G (σ x)
  have hτ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1
      (fun y ↦ TotalSpace.mk' G y (τ y)) y := by
    filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy
    exact hτU.contMDiffAt hy
  have hτI : generalizedTangentCauchyRiemannOperator hJu hne (Complex.I • τ) x =
      Complex.I • generalizedTangentCauchyRiemannOperator hJu hne τ x :=
    generalizedTangentCauchyRiemannOperator_complex_I_smul hJu hne hτ
  have h₀ : hD.antilinearPart x (σ x) = 0 := by
    have h := hD.antilinearPart_apply (hτ.self_of_nhds.mdifferentiableAt one_ne_zero)
    rwa [hτI, Complex.I_smul_I_smul, add_neg_cancel, smul_zero,
      show τ x = σ x from extend_apply_self _ _] at h
  -- So `D σ + i • D (i • σ) = 0` at `x`; multiply by `i`.
  have h := (hD.antilinearPart_apply hσ).symm.trans h₀
  have h' := congrArg (Complex.I • ·) ((smul_eq_zero_iff_right (by norm_num)).1 h)
  simp only [smul_add, Complex.I_smul_I_smul, smul_zero] at h'
  exact (add_neg_eq_zero.1 h').symm

end Operator

end TauCeti
