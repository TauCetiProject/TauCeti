/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Operator
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.Naturality
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Naturality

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
(`TauCeti.normalizedManifoldCauchyRiemannLinearization_comp`), and `dg` carries `T_u` onto
`T_(g ∘ u)` when it is injective along `u` (`TauCeti.generalizedTangentSpace_comp_left`), the
fibrewise maps `N_u → N_(g ∘ u)` induced by such a `g` are injective and carry solutions of the
normal equation to solutions. Hence if the normal kernel of `g ∘ u` vanishes then so does that of
`u` (`TauCeti.generalizedNormalKernel_eq_bot_of_comp`). In particular a diffeomorphism of the target
intertwining the almost complex structures preserves the triviality of the kernel.

## Main definitions

* `TauCeti.generalizedNormalKernel`: the kernel of `D_u^N` on smooth sections.

## Main results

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

/-- **Solutions of the normal equation through lifts.** -/
private theorem smooth_and_eq_zero_iff_exists_lift
    (ν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      Π x, (generalizedNormalComplexStructure hJu hne).Fiber x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    (ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) ∞ (fun x ↦ TotalSpace.mk' R (E := Q) x
        ((generalizedNormalComplexStructure hJu hne).fiberEquiv x (ν x))) ∧
      generalizedNormalCauchyRiemannOperator hJu hne ν = 0) ↔
    ∀ x, ∃ ξ : Π y, V y,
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
    zero_mem' := (smooth_and_eq_zero_iff_exists_lift hJu hne 0).2 fun x ↦
      ⟨0, .of_forall fun y ↦ (contMDiff_zeroSection ℝ V).contMDiffAt,
        .of_forall fun y ↦ ((Submodule.Quotient.mk_zero (generalizedTangentSpace I u y)).trans
          (map_zero ((generalizedNormalComplexStructure hJu hne).fiberEquiv y)).symm), fun v ↦ by
          rw [normalizedManifoldCauchyRiemannLinearization_zero]
          exact Submodule.zero_mem _⟩
    add_mem' := fun {ν ν'} hν hν' ↦ by
      refine (smooth_and_eq_zero_iff_exists_lift hJu hne _).2 fun x ↦ ?_
      obtain ⟨ξ, hξ, hξν, hD⟩ := (smooth_and_eq_zero_iff_exists_lift hJu hne ν).1 hν x
      obtain ⟨ξ', hξ', hξν', hD'⟩ := (smooth_and_eq_zero_iff_exists_lift hJu hne ν').1 hν' x
      refine ⟨ξ + ξ', ?_, ?_, fun v ↦ ?_⟩
      · filter_upwards [hξ, hξ'] with y hy hy' using hy.add_section hy'
      · filter_upwards [hξν, hξν'] with y hy hy'
        rw [Pi.add_apply, Pi.add_apply, map_add, ← hy, ← hy']
        -- `V y` is `T_(u y) N` by definition; see the implementation notes.
        exact Submodule.Quotient.mk_add _
      · rw [normalizedManifoldCauchyRiemannLinearization_add u J
          (hξ.self_of_nhds.mdifferentiableAt (by simp))
          (hξ'.self_of_nhds.mdifferentiableAt (by simp))]
        exact Submodule.add_mem _ (hD v) (hD' v)
    smul_mem' := fun c {ν} hν ↦ by
      refine (smooth_and_eq_zero_iff_exists_lift hJu hne _).2 fun x ↦ ?_
      obtain ⟨ξ, hξ, hξν, hD⟩ := (smooth_and_eq_zero_iff_exists_lift hJu hne ν).1 hν x
      refine ⟨c • ξ, ?_, ?_, fun v ↦ ?_⟩
      · filter_upwards [hξ] with y hy using contMDiffAt_const.smul_section hy
      · filter_upwards [hξν] with y hy
        rw [Pi.smul_apply, Pi.smul_apply, map_smul, ← hy]
        -- `V y` is `T_(u y) N` by definition; see the implementation notes.
        exact Submodule.Quotient.mk_smul (M := TangentSpace I (u y)) _ c _
      · rw [normalizedManifoldCauchyRiemannLinearization_smul]
        exact Submodule.smul_mem _ c (hD v) }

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
        normalizedManifoldCauchyRiemannLinearization u J ξ x v ∈ generalizedTangentSpace I u x :=
  smooth_and_eq_zero_iff_exists_lift hJu hne ν

/-! ### Target maps -/

section Target

variable {E' H' N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
  {J' : SmoothAlmostComplexStructure I' N'} {g : C^∞⟮I, N; I', N'⟯}

include hJu hne in
omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ N'] in
/-- `TauCeti.generalizedTangentSpace_comp_left` for the bundled composite `g.comp u`. -/
private theorem generalizedTangentSpace_contMDiffMap_comp {x : S}
    (hinj : Function.Injective (mfderiv I I' g (u x))) :
    generalizedTangentSpace I' (g.comp u) x =
      (generalizedTangentSpace I u x).map (mfderiv I I' g (u x)).toLinearMap := by
  rw [ContMDiffMap.coe_comp]
  exact generalizedTangentSpace_comp_left u.contMDiff hJu hne
    (g.contMDiff.contMDiffAt.of_le (by simp)) hinj

/-- The map `N_u(x) → N_(g ∘ u)(x)` induced by `dg`. -/
private def targetMap (hinj : ∀ x, Function.Injective (mfderiv I I' g (u x))) (x : S) :
    (TangentSpace I (u x) ⧸ generalizedTangentSpace I u x) →ₗ[ℝ]
      TangentSpace I' (g (u x)) ⧸ generalizedTangentSpace I' (g.comp u) x :=
  Submodule.mapQ (generalizedTangentSpace I u x) (generalizedTangentSpace I' (g.comp u) x)
    (mfderiv I I' g (u x)).toLinearMap (Submodule.map_le_iff_le_comap.1
      (generalizedTangentSpace_contMDiffMap_comp hJu hne (hinj x)).ge)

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
  refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hw : mfderiv I I' g (u x) w ∈ generalizedTangentSpace I' (g.comp u) x :=
    (Submodule.Quotient.mk_eq_zero _).1 ((targetMap_mk hJu hne hinj x w).symm.trans hq)
  rw [generalizedTangentSpace_contMDiffMap_comp hJu hne (hinj x)] at hw
  obtain ⟨w', hw', hww'⟩ := hw
  exact (Submodule.Quotient.mk_eq_zero _).2 (hinj x hww' ▸ hw')

/-- **The kernel of the normal operator and target maps.** Let `g` be a pseudoholomorphic map of
the target whose derivative is injective along `u`. If the normal operator of `g ∘ u` has trivial
kernel, so has that of `u`: `dg` induces injective maps `N_u → N_(g ∘ u)` which carry solutions of
the normal equation to solutions. -/
theorem generalizedNormalKernel_eq_bot_of_comp (hg : IsPseudoholomorphic J J' g)
    (hinj : ∀ x, Function.Injective (mfderiv I I' g (u x)))
    (hJgu : IsPseudoholomorphic (ofComplexManifold ℂ S) J' (g.comp u))
    (hgne : ∃ x₁ x₂, g.comp u x₁ ≠ g.comp u x₂)
    (h : generalizedNormalKernel hJgu hgne = ⊥) : generalizedNormalKernel hJu hne = ⊥ := by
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
    · have hlin := normalizedManifoldCauchyRiemannLinearization_comp
        (.of_forall hg.isPseudoholomorphicAt) (hJu.isPseudoholomorphicAt x)
        (hξ.self_of_nhds.mdifferentiableAt (by simp)) v
      have hT := generalizedTangentSpace_contMDiffMap_comp hJu hne (hinj x)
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
theorem generalizedNormalKernel_eq_bot_congr {u' : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} (h : u = u')
    (hJu' : IsPseudoholomorphic (ofComplexManifold ℂ S) J u') (hne' : ∃ x₁ x₂, u' x₁ ≠ u' x₂) :
    generalizedNormalKernel hJu hne = ⊥ ↔ generalizedNormalKernel hJu' hne' = ⊥ := by
  subst h
  rfl

/-- **Target diffeomorphisms preserve the triviality of the kernel.** For a diffeomorphism `Φ` of
the target intertwining the almost complex structures, `ker D_(Φ ∘ u)^N = 0` exactly when
`ker D_u^N = 0`. -/
theorem generalizedNormalKernel_diffeomorph_comp_eq_bot_iff {Φ : N ≃ₘ⟮I, I'⟯ N'}
    (hΦ : IsPseudoholomorphic J J' Φ)
    (hJΦ : IsPseudoholomorphic (ofComplexManifold ℂ S) J' ((Φ : C^∞⟮I, N; I', N'⟯).comp u))
    (hΦne : ∃ x₁ x₂, (Φ : C^∞⟮I, N; I', N'⟯).comp u x₁ ≠ (Φ : C^∞⟮I, N; I', N'⟯).comp u x₂) :
    generalizedNormalKernel hJΦ hΦne = ⊥ ↔ generalizedNormalKernel hJu hne = ⊥ := by
  refine ⟨generalizedNormalKernel_eq_bot_of_comp hJu hne hΦ
    (fun x ↦ (Φ.isInvertible_mfderiv (by simp)).injective) hJΦ hΦne, fun h ↦ ?_⟩
  have hu : u = (Φ.symm : C^∞⟮I', N'; I, N⟯).comp ((Φ : C^∞⟮I, N; I', N'⟯).comp u) :=
    ContMDiffMap.ext fun x ↦ by
      simp only [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeomorph.symm_apply_apply]
  exact generalizedNormalKernel_eq_bot_of_comp hJΦ hΦne (hΦ.diffeomorph_symm (by simp))
    (fun x ↦ (Φ.symm.isInvertible_mfderiv (by simp)).injective) (hu ▸ hJu) (hu ▸ hne)
    ((generalizedNormalKernel_eq_bot_congr hJu hne hu _ _).1 h)

end Target

end TauCeti
