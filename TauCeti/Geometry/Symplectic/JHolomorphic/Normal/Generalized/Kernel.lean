/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Constancy.Comp
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.SmoothKernel
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Operator
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.Naturality
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Naturality
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# The kernel of the normal Cauchy–Riemann operator

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a boundaryless manifold with a smooth almost complex structure `J`, with generalized normal
bundle `N_u = u*TN ⧸ T_u` and normal Cauchy–Riemann operator `D_u^N`
(`TauCeti.generalizedNormalCauchyRiemannOperator`). This file defines `ker D_u^N`, the real
subspace of the smooth sections `ν` of `N_u` with `D_u^N ν = 0`
(`TauCeti.generalizedNormalKernel`), and describes it through lifts to `u*TN`: near every point,
a kernel element is the class of a smooth section `ξ` of `u*TN` for which `D_u ξ` takes values in
`T_u` (`TauCeti.mem_generalizedNormalKernel_iff_exists_lift`).

Since the linearization `D_u` is natural under pseudoholomorphic maps `g` of the target
(`Filter.Eventually.normalizedManifoldCauchyRiemannLinearization_comp`), and `dg` carries `T_u` onto
`T_(g ∘ u)` when it is injective along `u` (`ContMDiff.generalizedTangentSpace_comp_left`), the
fibrewise maps `N_u → N_(g ∘ u)` induced by such a `g` are injective and carry solutions of the
normal equation to solutions. Hence if the normal kernel of `g ∘ u` vanishes then so does that of
`u` (`TauCeti.generalizedNormalKernel_eq_bot_of_comp`). In particular a diffeomorphism of the target
intertwining the almost complex structures preserves the triviality of the kernel.

## Main definitions

* `TauCeti.generalizedNormalKernel`: the kernel of `D_u^N` on smooth sections.

## Main results

* `TauCeti.smoothKernel_generalizedNormalCauchyRiemannOperator`: `ker D_u^N` is the smooth kernel of
  the real Cauchy–Riemann operator `D_u^N`, for every complex model fibre.
* `TauCeti.mem_generalizedNormalKernel_iff_exists_lift`: the kernel through smooth local lifts.
* `TauCeti.generalizedNormalKernel_eq_bot_of_comp`: if `g` is pseudoholomorphic with derivative
  injective along `u`, and `ker D_(g ∘ u)^N = 0`, then `ker D_u^N = 0`.
* `TauCeti.generalizedNormalKernel_diffeomorph_comp_eq_bot_iff`: a diffeomorphism of the target
  intertwining the almost complex structures preserves and reflects `ker D_u^N = 0`.

## Implementation notes

The complex model fibre of `N_u` is a choice, so smoothness of a section `ν` is read in the real
bundle `N_u` through `TauCeti.Bundle.ContinuousComplexStructure.fiberEquiv`; by
`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_section_fiberEquiv` this agrees with
smoothness in any complex model.

The fibre at `x` of the pullback `u*TN` is the tangent space `T_(u x) N`, and the fibre at `x` of
`(g ∘ u)*TN'` is `T_(g (u x)) N'`, by definition. Rewriting does not unfold the pullback bundle or
the bundled composite, so lemmas about the quotient `T_(u x) N ⧸ T_u(x)` and about `dg` are applied
to vectors of these fibres with `exact`.
-/

public section

noncomputable section

open Bundle Filter Module ContinuousLinearMap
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

/-- The fibres `T_{u x} N ⧸ T_u(x)` of the generalized normal bundle. -/
local notation "Q" =>
  fun x : S ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x

/-- The model fibre `ℝ^(dim N - 2)` of the generalized normal bundle. -/
local notation "R" => Fin (finrank ℝ E - 2) → ℝ

/-- On smooth sections of `N_u`, the normal operator `D_u^N` is additive and commutes with
multiplication by real constants. -/
private theorem isLinear_generalizedNormalCauchyRiemannOperator
    {ν ν' : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      Π x, (generalizedNormalComplexStructure hJu hne).Fiber x}
    (hν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) ∞ (fun x ↦ TotalSpace.mk' R (E := Q) x
        ((generalizedNormalComplexStructure hJu hne).fiberEquiv x (ν x))))
    (hν' : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) ∞ (fun x ↦ TotalSpace.mk' R (E := Q) x
        ((generalizedNormalComplexStructure hJu hne).fiberEquiv x (ν' x)))) (c : ℝ) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    generalizedNormalCauchyRiemannOperator hJu hne (ν + ν') =
        generalizedNormalCauchyRiemannOperator hJu hne ν +
          generalizedNormalCauchyRiemannOperator hJu hne ν' ∧
      generalizedNormalCauchyRiemannOperator hJu hne (c • ν) =
        c • generalizedNormalCauchyRiemannOperator hJu hne ν := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let K := generalizedNormalComplexStructure hJu hne
  -- A complex model fibre `ℂ^k` of `(N_u, J_N)`.
  obtain ⟨k, hk⟩ : ∃ k, 2 * k + 2 = finrank ℝ E :=
    ⟨_, two_mul_finrank_generalizedNormalComplexStructure_fiber_add_two hJu hne hne.choose⟩
  have : Fact (finrank ℝ R = 2 * finrank ℂ (Fin k → ℂ)) := ⟨by
    rw [finrank_fin_fun, finrank_fin_fun]
    omega⟩
  have hD := isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne (Fin k → ℂ)
  have hd {σ : Π x, K.Fiber x}
      (hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) ∞
        (fun x ↦ TotalSpace.mk' R (E := Q) x (K.fiberEquiv x (σ x)))) (x : S) :
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin k → ℂ))
        (fun x ↦ TotalSpace.mk' (Fin k → ℂ) (E := K.Fiber) x (σ x)) x :=
    ((K.contMDiff_section_fiberEquiv_symm (Fin k → ℂ)
      (contMDiff_generalizedNormalComplexStructure hJu hne) hσ).congr fun x ↦
        congrArg (TotalSpace.mk' (Fin k → ℂ) x)
          ((K.fiberEquiv x).symm_apply_apply (σ x)).symm).mdifferentiable (by simp) x
  exact ⟨funext fun x ↦ hD.add (hd hν x) (hd hν' x), funext fun x ↦ hD.smul_const c (hd hν x)⟩

/-- **The kernel of the normal Cauchy–Riemann operator** `D_u^N`: the smooth sections `ν` of the
generalized normal bundle `N_u` with `D_u^N ν = 0`, a real subspace of the space of all sections. -/
def generalizedNormalKernel :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    Submodule ℝ (Π x, (generalizedNormalComplexStructure hJu hne).Fiber x) :=
  letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
  letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
  { carrier := {ν | ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) ∞ (fun x ↦ TotalSpace.mk' R (E := Q) x
        ((generalizedNormalComplexStructure hJu hne).fiberEquiv x (ν x))) ∧
      generalizedNormalCauchyRiemannOperator hJu hne ν = 0}
    zero_mem' := by
      have h0 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) ∞ (fun x ↦ TotalSpace.mk' R (E := Q) x
          ((generalizedNormalComplexStructure hJu hne).fiberEquiv x 0)) :=
        (contMDiff_zeroSection ℝ Q).congr fun x ↦ congrArg (TotalSpace.mk' R x) (map_zero _)
      exact ⟨h0, by
        simpa using (isLinear_generalizedNormalCauchyRiemannOperator hJu hne h0 h0 0).2⟩
    add_mem' := fun ⟨hν, hD⟩ ⟨hν', hD'⟩ ↦ by
      have := contMDiffVectorBundle_generalizedNormalPrebundle hJu hne
      exact ⟨(hν.add_section hν').congr fun x ↦ congrArg (TotalSpace.mk' R x) (map_add _ _ _), by
        rw [(isLinear_generalizedNormalCauchyRiemannOperator hJu hne hν hν' 0).1, hD, hD',
          add_zero]⟩
    smul_mem' := fun c _ ⟨hν, hD⟩ ↦ by
      have := contMDiffVectorBundle_generalizedNormalPrebundle hJu hne
      exact ⟨hν.const_smul_section.congr fun x ↦ congrArg (TotalSpace.mk' R x) (map_smul _ c _), by
        rw [(isLinear_generalizedNormalCauchyRiemannOperator hJu hne hν hν c).2, hD, smul_zero]⟩ }

/-- A section of `N_u` lies in the kernel of the normal operator exactly when it is smooth and
solves `D_u^N ν = 0`. -/
@[simp] theorem mem_generalizedNormalKernel_iff
    {ν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      Π x, (generalizedNormalComplexStructure hJu hne).Fiber x} :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    ν ∈ generalizedNormalKernel hJu hne ↔
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) ∞ (fun x ↦ TotalSpace.mk' R (E := Q) x
        ((generalizedNormalComplexStructure hJu hne).fiberEquiv x (ν x))) ∧
      generalizedNormalCauchyRiemannOperator hJu hne ν = 0 :=
  Iff.rfl

/-- The kernel of the normal operator is the smooth kernel of the real Cauchy–Riemann operator
`D_u^N`, for every choice of the complex model fibre `G` of `N_u`. -/
theorem smoothKernel_generalizedNormalCauchyRiemannOperator (G : Type*) [NormedAddCommGroup G]
    [NormedSpace ℂ G] [FiniteDimensional ℂ G] [Fact (finrank ℝ R = 2 * finrank ℂ G)] :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJu hne).Fiber
    (isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne G).smoothKernel =
      generalizedNormalKernel hJu hne := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJu hne).Fiber
  ext ν
  rw [IsRealCauchyRiemannOperator.mem_smoothKernel_iff, mem_generalizedNormalKernel_iff]
  refine and_congr_left fun _ ↦
    ⟨(generalizedNormalComplexStructure hJu hne).contMDiff_section_fiberEquiv G
      (contMDiff_generalizedNormalComplexStructure hJu hne), fun hν ↦ ?_⟩
  exact ((generalizedNormalComplexStructure hJu hne).contMDiff_section_fiberEquiv_symm G
    (contMDiff_generalizedNormalComplexStructure hJu hne) hν).congr fun x ↦
      congrArg (TotalSpace.mk' G x)
        (((generalizedNormalComplexStructure hJu hne).fiberEquiv x).symm_apply_apply (ν x)).symm

/-- **The kernel through lifts.** A section `ν` of `N_u = u*TN ⧸ T_u` lies in the kernel of the
normal operator exactly when near every point `x` it is the class of a smooth section `ξ` of
`u*TN` with `D_u ξ` in `T_u` at `x`. -/
theorem mem_generalizedNormalKernel_iff_exists_lift
    {ν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      Π x, (generalizedNormalComplexStructure hJu hne).Fiber x} :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    ν ∈ generalizedNormalKernel hJu hne ↔ ∀ x, ∃ ξ : Π y, V y,
      (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) y) ∧
      (∀ᶠ y in 𝓝 x, Submodule.Quotient.mk (ξ y) =
        (generalizedNormalComplexStructure hJu hne).fiberEquiv y (ν y)) ∧
      ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
        normalizedManifoldCauchyRiemannLinearization u J ξ x v ∈ generalizedTangentSpace I u x := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  -- For a smooth local lift `ξ` of `ν`, the equation at `x` says that `D_u ξ` lies in `T_u`.
  have key {x : S} {ξ : Π y, V y}
      (hξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) y)
      (hξν : ∀ᶠ y in 𝓝 x, Submodule.Quotient.mk (ξ y) =
        (generalizedNormalComplexStructure hJu hne).fiberEquiv y (ν y))
      (v : TangentSpace 𝓘(ℝ, ℂ) x) :
      generalizedNormalCauchyRiemannOperator hJu hne ν x v = 0 ↔
        normalizedManifoldCauchyRiemannLinearization u J ξ x v ∈ generalizedTangentSpace I u x := by
    rw [← ((generalizedNormalComplexStructure hJu hne).fiberEquiv x).map_eq_zero_iff,
      fiberEquiv_generalizedNormalCauchyRiemannOperator_apply hJu hne
        (hξ.mono fun y hy ↦ hy.of_le (by simp)) hξν v]
    -- `V x` is `T_(u x) N` by definition; see the implementation notes.
    exact Submodule.Quotient.mk_eq_zero _
  rw [mem_generalizedNormalKernel_iff]
  refine ⟨fun ⟨hν, hD⟩ x ↦ ?_, fun h ↦ ⟨fun x ↦ ?_, ?_⟩⟩
  · obtain ⟨U, hU, hxU, -, ξ, hξ, hξν⟩ :=
      exists_contMDiffOn_mk_eq_generalizedNormalPrebundle hJu hne isOpen_univ
        (hν.contMDiffOn (s := Set.univ)) (Set.mem_univ x)
    have hξ' := eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ hξ.contMDiffAt (hU.mem_nhds hy)
    have hξν' := eventually_of_mem (hU.mem_nhds hxU) hξν
    exact ⟨ξ, hξ', hξν', fun v ↦ (key hξ' hξν' v).1 (by rw [hD]; rfl)⟩
  · obtain ⟨ξ, hξ, hξν, -⟩ := h x
    exact ((contMDiff_totalSpace_mkQ_generalizedNormalPrebundle hJu hne).contMDiffAt.comp x
      hξ.self_of_nhds).congr_of_eventuallyEq
        (hξν.mono fun y hy ↦ by simp only [Function.comp_apply, hy])
  · ext x v
    obtain ⟨ξ, hξ, hξν, hD⟩ := h x
    exact (key hξ hξν v).2 (hD v)

/-! ### Target maps -/

section Target

variable {E' H' N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
  {J' : SmoothAlmostComplexStructure I' N'} {g : C^∞⟮I, N; I', N'⟯}

include hJu hne in
omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ N'] in
/-- `ContMDiff.generalizedTangentSpace_comp_left` for the bundled composite `g.comp u`. -/
private theorem generalizedTangentSpace_contMDiffMap_comp_left {x : S}
    (hinj : Function.Injective (mfderiv I I' g (u x))) :
    generalizedTangentSpace I' (g.comp u) x =
      (generalizedTangentSpace I u x).map (mfderiv I I' g (u x)).toLinearMap := by
  rw [ContMDiffMap.coe_comp]
  exact u.contMDiff.generalizedTangentSpace_comp_left hJu hne
    (g.contMDiff.contMDiffAt.of_le (by simp)) hinj

/-- The map `N_u(x) → N_(g ∘ u)(x)` induced by `dg`. -/
private def targetMap (hinj : ∀ x, Function.Injective (mfderiv I I' g (u x))) (x : S) :
    (TangentSpace I (u x) ⧸ generalizedTangentSpace I u x) →ₗ[ℝ]
      TangentSpace I' (g (u x)) ⧸ generalizedTangentSpace I' (g.comp u) x :=
  Submodule.mapQ (generalizedTangentSpace I u x) (generalizedTangentSpace I' (g.comp u) x)
    (mfderiv I I' g (u x)).toLinearMap (Submodule.map_le_iff_le_comap.1
      (generalizedTangentSpace_contMDiffMap_comp_left hJu hne (hinj x)).ge)

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ N'] in
/-- The induced map `N_u(x) → N_(g ∘ u)(x)` sends the class of `w` to the class of `dg w`. -/
private theorem targetMap_mk (hinj : ∀ x, Function.Injective (mfderiv I I' g (u x))) (x : S)
    (w : TangentSpace I (u x)) :
    targetMap hJu hne hinj x (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (mfderiv I I' g (u x) w) :=
  Submodule.mapQ_apply _ _ _ w

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ N'] in
/-- The induced map `N_u(x) → N_(g ∘ u)(x)` is injective, as `dg` is injective at `u x` and
`T_(g ∘ u)(x)` is the image of `T_u(x)`. -/
private theorem targetMap_injective (hinj : ∀ x, Function.Injective (mfderiv I I' g (u x)))
    (x : S) : Function.Injective (targetMap hJu hne hinj x) := by
  refine (Submodule.mapQ_injective_iff _ _ _ _).2 ?_
  rw [generalizedTangentSpace_contMDiffMap_comp_left hJu hne (hinj x)]
  exact (Submodule.comap_map_eq_of_injective (hinj x) _).le

/-- **The kernel of the normal operator and target maps.** Let `g` be a pseudoholomorphic map of
the target whose derivative is injective along `u`. If the normal operator of `g ∘ u` has trivial
kernel, so has that of `u`: `dg` induces injective maps `N_u → N_(g ∘ u)` which carry solutions of
the normal equation to solutions. -/
theorem generalizedNormalKernel_eq_bot_of_comp (hg : IsPseudoholomorphic J J' g)
    (hinj : ∀ x, Function.Injective (mfderiv I I' g (u x)))
    (h : generalizedNormalKernel (hg.contMDiffMap_comp hJu)
      (ContMDiffMap.exists_comp_apply_ne (by simp) hinj hne) = ⊥) :
    generalizedNormalKernel hJu hne = ⊥ := by
  have hJgu := hg.contMDiffMap_comp hJu
  have hgne := ContMDiffMap.exists_comp_apply_ne (by simp) hinj hne
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJgu hgne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJgu hgne).toFiberBundle
  let := (generalizedNormalPrebundle hJgu hgne).toVectorBundle
  refine (Submodule.eq_bot_iff _).2 fun ν hν ↦ ?_
  let ν' : Π x, (generalizedNormalComplexStructure hJgu hgne).Fiber x := fun x ↦
    ((generalizedNormalComplexStructure hJgu hgne).fiberEquiv x).symm
      (targetMap hJu hne hinj x ((generalizedNormalComplexStructure hJu hne).fiberEquiv x (ν x)))
  have hν'x (x : S) : (generalizedNormalComplexStructure hJgu hgne).fiberEquiv x (ν' x) =
      targetMap hJu hne hinj x ((generalizedNormalComplexStructure hJu hne).fiberEquiv x (ν x)) :=
    ((generalizedNormalComplexStructure hJgu hgne).fiberEquiv x).apply_symm_apply _
  have hν' : ν' ∈ generalizedNormalKernel hJgu hgne := by
    refine (mem_generalizedNormalKernel_iff_exists_lift hJgu hgne).2 fun x ↦ ?_
    obtain ⟨ξ, hξ, hξν, hD⟩ := (mem_generalizedNormalKernel_iff_exists_lift hJu hne).1 hν x
    refine ⟨fun y ↦ mfderiv I I' g (u y) (ξ y), hξ.mono fun y hy ↦ ?_, ?_, fun v ↦ ?_⟩
    · exact hy.contMDiffAt_pullback_mfderiv u.contMDiff.contMDiffAt g.contMDiff.contMDiffAt
        (by simp) fun y ↦ ContMDiffMap.comp_apply g u y
    · filter_upwards [hξν] with y hy
      rw [hν'x, ← hy]
      exact (targetMap_mk hJu hne hinj y (ξ y)).symm
    · have hlin := (Eventually.of_forall hg.isPseudoholomorphicAt)
        |>.normalizedManifoldCauchyRiemannLinearization_comp (hJu.isPseudoholomorphicAt x)
        (hξ.self_of_nhds.mdifferentiableAt (by simp)) v
      have hT := generalizedTangentSpace_contMDiffMap_comp_left hJu hne (hinj x)
      have hmem : mfderiv I I' g (u x) (normalizedManifoldCauchyRiemannLinearization u J ξ x v) ∈
          generalizedTangentSpace I' (g.comp u) x := hT ▸ Submodule.mem_map_of_mem (hD v)
      -- `hlin` is an equation in `T_(g (u x)) N'`, which is the fibre at `x` of the pullback along
      -- `g.comp u` by definition; see the implementation notes.
      exact hlin ▸ hmem
  have h0 : ν' = 0 := (Submodule.eq_bot_iff _).1 h ν' hν'
  funext x
  refine ((generalizedNormalComplexStructure hJu hne).fiberEquiv x).map_eq_zero_iff.1
    (targetMap_injective hJu hne hinj x ?_)
  rw [← hν'x, h0, Pi.zero_apply, map_zero, map_zero]

/-- Whether the kernel of the normal operator is trivial depends only on the curve. -/
theorem generalizedNormalKernel_eq_bot_congr {u' : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} (h : u = u') :
    generalizedNormalKernel hJu hne = ⊥ ↔
      generalizedNormalKernel (u := u') (h ▸ hJu) (h ▸ hne) = ⊥ := by
  subst h
  rfl

/-- **Target diffeomorphisms preserve the triviality of the kernel.** For a diffeomorphism `Φ` of
the target intertwining the almost complex structures, `ker D_(Φ ∘ u)^N = 0` exactly when
`ker D_u^N = 0`. -/
theorem generalizedNormalKernel_diffeomorph_comp_eq_bot_iff {Φ : N ≃ₘ⟮I, I'⟯ N'}
    (hΦ : IsPseudoholomorphic J J' Φ) :
    generalizedNormalKernel
        (IsPseudoholomorphic.contMDiffMap_comp (g := (Φ : C^∞⟮I, N; I', N'⟯))
          (Φ.coe_coe.symm ▸ hΦ) hJu)
        (by simpa using hne) = ⊥ ↔
      generalizedNormalKernel hJu hne = ⊥ := by
  have hΦ₁ : IsPseudoholomorphic J J' (Φ : C^∞⟮I, N; I', N'⟯) := Φ.coe_coe.symm ▸ hΦ
  have hinj (x : N) : Function.Injective (mfderiv I I' (Φ : C^∞⟮I, N; I', N'⟯) x) := by
    rw [Diffeomorph.coe_coe]
    exact (Φ.isInvertible_mfderiv (by simp)).injective
  have hinj' (y : N') : Function.Injective (mfderiv I' I (Φ.symm : C^∞⟮I', N'; I, N⟯) y) := by
    rw [Diffeomorph.coe_coe]
    exact (Φ.symm.isInvertible_mfderiv (by simp)).injective
  have hΦ' : IsPseudoholomorphic J' J (Φ.symm : C^∞⟮I', N'; I, N⟯) := by
    rw [Diffeomorph.coe_coe]
    exact hΦ.diffeomorph_symm (by simp)
  refine ⟨generalizedNormalKernel_eq_bot_of_comp hJu hne hΦ₁ fun x ↦ hinj (u x), fun h ↦ ?_⟩
  have hu : u = (Φ.symm : C^∞⟮I', N'; I, N⟯).comp ((Φ : C^∞⟮I, N; I', N'⟯).comp u) :=
    ContMDiffMap.ext fun x ↦ by
      simp only [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeomorph.symm_apply_apply]
  exact generalizedNormalKernel_eq_bot_of_comp _ _ hΦ' (fun x ↦ hinj' _)
    ((generalizedNormalKernel_eq_bot_congr hJu hne hu).1 h)

end Target

end TauCeti
