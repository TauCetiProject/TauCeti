/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Compression
public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.BundleMap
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
`TauCeti.contMDiffCovariantDerivativeOn_generalizedTangentCauchyRiemannOperator`). In contrast to
`D_u` and to the normal operator, it is complex linear
(`TauCeti.isComplexLinearOperator_generalizedTangentCauchyRiemannOperator`): `D_u` commutes with `J`
on sections of `T_u`. So it is the `∂bar`-operator of a holomorphic structure on `T_u`.

To define `D_u^T` on sections that are not `C¹`, where `D_u ξ` need not be tangent, `D_u ξ` is
composed with a complex linear projection `u^*(TN, J)_x → T_u(x)` chosen at every `x`. The choice
does not enter the values on `C¹` sections.

## Main definitions

* `TauCeti.generalizedTangentInclusion`: the complex linear inclusion `(T_u, J) → u^*(TN, J)`.
* `TauCeti.generalizedTangentCauchyRiemannOperator`: the tangential operator `D_u^T`.

## Main results

* `TauCeti.generalizedTangentInclusion_comp_generalizedTangentCauchyRiemannOperator`:
  `D_u^T ξ = D_u ξ` for sections `ξ` of `T_u` that are `C¹` near the point.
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

/-! ### The inclusion `T_u → u*TN` -/

/-- The complex linear inclusion of the fibre at `x` of the complex line bundle `(T_u, J)` into the
fibre of `u^*(TN, J)`. -/
def generalizedTangentInclusion (x : S) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    (generalizedTangentComplexStructure hJu hne).Fiber x →L[ℂ]
      (J.pullbackComplexStructure u).Fiber x :=
  letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  (T).fiberMapOfIntertwines P (fun x ↦ (generalizedTangentSubbundle I u x).subtypeL)
    (fun x v ↦ (coe_generalizedTangentComplexStructure_apply hJu hne x v).trans
      (by rw [pullbackComplexStructure_apply]; rfl)) x

/-- The inclusion `(T_u, J) → u^*(TN, J)` is the inclusion of the underlying tangent vectors. -/
@[simp]
theorem fiberEquiv_generalizedTangentInclusion (x : S)
    (v : letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
      letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
      (generalizedTangentComplexStructure hJu hne).Fiber x) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    (J.pullbackComplexStructure u).fiberEquiv x (generalizedTangentInclusion hJu hne x v) =
      ((generalizedTangentComplexStructure hJu hne).fiberEquiv x v : V x) :=
  letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  (T).fiberEquiv_fiberMapOfIntertwines P _ _ x v

theorem injective_generalizedTangentInclusion (x : S) :
    Function.Injective (generalizedTangentInclusion hJu hne x) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  intro v w h
  apply ((T).fiberEquiv x).injective
  apply Subtype.ext
  rw [← fiberEquiv_generalizedTangentInclusion, h, fiberEquiv_generalizedTangentInclusion]

/-- A vector of `u^*(TN, J)` is in the image of `(T_u, J)` exactly when the underlying tangent
vector lies in the generalized tangent space. -/
theorem mem_range_generalizedTangentInclusion {x : S}
    {w : (J.pullbackComplexStructure u).Fiber x} :
    w ∈ range (generalizedTangentInclusion hJu hne x) ↔
      (J.pullbackComplexStructure u).fiberEquiv x w ∈ generalizedTangentSpace I u x := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  constructor
  · rintro ⟨v, rfl⟩
    rw [fiberEquiv_generalizedTangentInclusion]
    exact ((T).fiberEquiv x v).property
  · intro hw
    refine ⟨((T).fiberEquiv x).symm ⟨(P).fiberEquiv x w, hw⟩, ((P).fiberEquiv x).injective ?_⟩
    rw [fiberEquiv_generalizedTangentInclusion, ContinuousLinearEquiv.apply_symm_apply]

/-- The complex structure of the generalized tangent bundle is a smooth section of its endomorphism
bundle. -/
theorem contMDiff_generalizedTangentComplexStructure :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) ∞
      (fun x ↦ TotalSpace.mk' ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
        (E := fun x ↦ generalizedTangentSubbundle I u x →L[ℝ] generalizedTangentSubbundle I u x)
        x (generalizedTangentComplexStructure hJu hne x)) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  have hT := hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne
  let := hT.fiberBundle
  let := hT.vectorBundle
  refine (contMDiff_hom_bundle_iff _).2 ?_
  have h := (J.contMDiff_totalSpace_pullbackComplexStructure u).comp
    hT.contMDiff_totalSpace_inclusion
  -- `J (u x)`, read in the pullback fibre at `x`, acts as the pulled-back structure.
  have hP (x : S) (v : V x) : (P x v : TangentSpace I (u x)) = J.toEndomorphism (u x) v :=
    congrArg (fun L : TangentSpace I (u x) →L[ℝ] TangentSpace I (u x) ↦ L v)
      (pullbackComplexStructure_apply J u x)
  refine (hT.contMDiff_totalSpace_mk le_rfl h fun p ↦ ?_).congr fun p ↦ ?_
  · exact (hP p.proj p.snd).symm ▸
      toEndomorphism_apply_mem_generalizedTangentSpace u.contMDiff hJu hne p.snd.property
  · exact congrArg (TotalSpace.mk p.proj) (Subtype.ext
      ((coe_generalizedTangentComplexStructure_apply hJu hne p.proj p.snd).trans
        (hP p.proj p.snd).symm))

section Smooth

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ G)]

/-- The complex line bundle `(T_u, J)`, viewed as a real vector bundle, is smooth. -/
theorem contMDiffVectorBundle_generalizedTangentComplexStructure :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedTangentComplexStructure hJu hne).Fiber
    ContMDiffVectorBundle ∞ G (generalizedTangentComplexStructure hJu hne).Fiber 𝓘(ℝ, ℂ) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  have hT := hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne
  let := hT.fiberBundle
  let := hT.vectorBundle
  have : ContMDiffVectorBundle ∞ (Fin 2 → ℝ) (fun x ↦ generalizedTangentSubbundle I u x)
      𝓘(ℝ, ℂ) := hT.contMDiffVectorBundle
  exact (T).contMDiffVectorBundle_fiber G (contMDiff_generalizedTangentComplexStructure hJu hne)

variable (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- The inclusion `(T_u, J) → u^*(TN, J)` is a smooth bundle map. -/
theorem contMDiff_generalizedTangentInclusion :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedTangentComplexStructure hJu hne).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G' (J.pullbackComplexStructure u).Fiber
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G →L[ℝ] G')) ∞ fun x ↦
      TotalSpace.mk' (G →L[ℝ] G') (E := fun x ↦
        (generalizedTangentComplexStructure hJu hne).Fiber x →L[ℝ]
          (J.pullbackComplexStructure u).Fiber x) x
        ((generalizedTangentInclusion hJu hne x).restrictScalars ℝ) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  have hT := hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne
  let := hT.fiberBundle
  let := hT.vectorBundle
  exact (T).contMDiff_hom_fiberMapOfIntertwines P _ _ G G'
    (contMDiff_generalizedTangentComplexStructure hJu hne)
    (fun x ↦ J.contMDiffAt_pullbackComplexStructure (u.contMDiff x))
    ((contMDiff_hom_bundle_iff _).2 hT.contMDiff_totalSpace_inclusion)

end Smooth

/-! ### The tangential operator -/

/-- Every fibre of `(T_u, J)` has a complex linear projection from the fibre of `u^*(TN, J)`. -/
private theorem exists_generalizedTangentProjection (x : S) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    ∃ r : (J.pullbackComplexStructure u).Fiber x →L[ℂ]
      (generalizedTangentComplexStructure hJu hne).Fiber x,
      ∀ v, r (generalizedTangentInclusion hJu hne x v) = v := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  have : FiniteDimensional ℝ (V x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ ((P).Fiber x) :=
    ((P).fiberEquiv x).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ ((P).Fiber x) := .right ℝ ℂ _
  have : T2Space (V x) := inferInstanceAs (T2Space E)
  have : T2Space ((P).Fiber x) := ((P).fiberEquiv x).toHomeomorph.isEmbedding.t2Space
  obtain ⟨r, hr⟩ :=
    (generalizedTangentInclusion hJu hne x).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (injective_generalizedTangentInclusion hJu hne x))
  exact ⟨r.toContinuousLinearMap, fun v ↦ LinearMap.congr_fun hr v⟩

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
    (fun x ↦ (exists_generalizedTangentProjection hJu hne x).choose)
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
  comp_operatorCompression (fun x ↦ (exists_generalizedTangentProjection hJu hne x).choose_spec)
    (linearizedCauchyRiemannOperator_mem_range_generalizedTangentInclusion hJu hne hξ)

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
  have h₁ := generalizedTangentInclusion_comp_generalizedTangentCauchyRiemannOperator hJu hne hξ
  have h₂ := generalizedTangentInclusion_comp_generalizedTangentCauchyRiemannOperator hJu hne hIξ
  -- `D_u` commutes with `J` on the sections of `u*TN` with values in `T_u`.
  have hJ := normalizedManifoldCauchyRiemannLinearization_commutes_on_generalizedTangentSpace u J
    hJu hne (hξ.mono fun y hy ↦ contMDiffAt_section_generalizedTangent hJu hne hy)
    (.of_forall fun y ↦ (mem_range_generalizedTangentInclusion hJu hne).1 (mem_range_self _))
  have hsec : (fun y ↦ (P).fiberEquiv y (generalizedTangentInclusion hJu hne y
      ((Complex.I • ξ) y))) = fun y ↦ J.toEndomorphism (u y)
        ((P).fiberEquiv y (generalizedTangentInclusion hJu hne y (ξ y))) := by
    funext y
    rw [Pi.smul_apply, map_smul, (P).fiberEquiv_I_smul, pullbackComplexStructure_apply]
    rfl
  refine ContinuousLinearMap.ext fun v ↦
    injective_generalizedTangentInclusion hJu hne x (((P).fiberEquiv x).injective ?_)
  have h₁' := congrArg ((P).fiberEquiv x) (DFunLike.congr_fun h₁ v)
  have h₂' := congrArg ((P).fiberEquiv x) (DFunLike.congr_fun h₂ v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    fiberEquiv_linearizedCauchyRiemannOperator_apply] at h₁' h₂'
  rw [smul_apply, map_smul, (P).fiberEquiv_I_smul, h₁', h₂', hsec, hJ,
    pullbackComplexStructure_apply]
  rfl

omit [IsManifold 𝓘(ℂ) ∞ S] [PreconnectedSpace S] [I.Boundaryless] in
include hne in
/-- The model space of an almost complex manifold through which a nonconstant map passes is the
underlying real space of a complex space. -/
private theorem exists_finrank_eq_two_mul (J' : SmoothAlmostComplexStructure I N) :
    ∃ m : ℕ, Fact (finrank ℝ E = 2 * finrank ℂ (Fin m → ℂ)) := by
  obtain ⟨x, -⟩ := hne
  have : FiniteDimensional ℝ (TangentSpace I (u x)) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨m, hm⟩ := (J'.almostComplexStructureAt (u x)).even_finrank_real
  refine ⟨m, ⟨?_⟩⟩
  rw [finrank_fin_fun, two_mul]
  exact hm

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
  obtain ⟨m, _⟩ := exists_finrank_eq_two_mul hne J
  let := VectorBundle.restrictScalars ℝ ℂ G (T).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ (Fin m → ℂ) (P).Fiber
  have := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G
  exact (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J (Fin m → ℂ)
    hJu).compression (fun σ x hσ ↦ MDifferentiableAt.clm_bundle_apply
      ((contMDiff_generalizedTangentInclusion hJu hne G (Fin m → ℂ) x).mdifferentiableAt
        (by simp)) hσ)
    fun x ↦ (exists_generalizedTangentProjection hJu hne x).choose_spec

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
  obtain ⟨m, _⟩ := exists_finrank_eq_two_mul hne J
  let := VectorBundle.restrictScalars ℝ ℂ G (T).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ (Fin m → ℂ) (P).Fiber
  have := contMDiffVectorBundle_generalizedTangentComplexStructure hJu hne G
  have : FiniteDimensional ℝ G := .complexToReal G
  exact contMDiffCovariantDerivativeOn_operatorCompression
    (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J (Fin m → ℂ) hJu)
    (contMDiff_generalizedTangentInclusion hJu hne G (Fin m → ℂ))
    (fun x ↦ (exists_generalizedTangentProjection hJu hne x).choose_spec)
    fun σ hσ x ↦ linearizedCauchyRiemannOperator_mem_range_generalizedTangentInclusion hJu hne
      (G := G) (.of_forall fun y ↦ (hσ y).of_le (by simp))

/-- **The tangential operator is complex linear**: `D_u^T (J ξ) = J D_u^T ξ`. So the antilinear
zeroth-order part of `D_u`, given by the Nijenhuis tensor of `J`, vanishes on `T_u`, and `D_u^T` is
the `∂bar`-operator of a holomorphic line bundle. -/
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
  have hτ0 := hD.antilinearPart_apply (hτ.self_of_nhds.mdifferentiableAt one_ne_zero)
  have hσ0 := hD.antilinearPart_apply hσ
  rw [show τ x = σ x from extend_apply_self _ _, hσ0, hτI, smul_smul, Complex.I_mul_I, neg_one_smul,
    add_neg_cancel, smul_zero, smul_eq_zero_iff_right (by norm_num)] at hτ0
  have h := congrArg (Complex.I • ·) hτ0
  simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at h
  exact (add_neg_eq_zero.1 h).symm

end Operator

end TauCeti
