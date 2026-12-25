/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.AdjointBundle
public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
import TauCeti.Geometry.Manifold.BumpFunction

/-!
# Local operators with parallel values in the adjoint bundle

For a connection form on a principal bundle, parallel equivariant functions are determined
by their value over one base point. On a preconnected noncompact base this eliminates
compactly supported parallel parameters. The support here is measured on the base.

More generally, a local linear operator from sections into the space of parallel parameters
is zero as soon as the preconnected base contains two points. A cutoff splits each input
into two sections, each vanishing near one of these points. This applies to the Yang–Mills
gauge generator `adCovariantDeriv` composed with any finite-order operator into the adjoint
bundle, using the identification of tensorial forms with bundle-valued forms on the base.
-/

public section

open Bundle Function Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (homeomorph)

noncomputable section

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [IG.Boundaryless]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

namespace IsConnectionForm

variable [PreconnectedSpace B] {ξ : adTensorialForms G P IB IG 0}

/-- A parallel adjoint section vanishing at one point of the base is zero. -/
theorem eq_zero_of_adCovariantDeriv_eq_zero_of_apply_eq_zero (hA : IsConnectionForm A)
    (hξ : adCovariantDeriv hβ hA ξ = 0) {b : B}
    (hb : (adTensorialFormsEquivAdjointBundleForms G P IB IG 0 ξ).val b = 0) :
    ξ = 0 := by
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P b
  refine Subtype.ext (hA.eq_zero_of_gaugeCovariantDeriv_eq_zero_of_apply_eq_zero
    (mem_adTensorialForms.mp ξ.property) ((mem_ker_adCovariantDeriv_iff hβ hA).mp hξ)
    (x₀ := homeomorph G P ⟨b, p⟩) ?_)
  apply (Lie.AdjointModule.of (I := IG) (G := G)).injective
  refine Eq.trans ?_ (map_zero (Lie.AdjointModule.of (I := IG) (G := G))).symm
  rw [coe_adTensorialFormsEquivAdjointBundleForms] at hb
  have h := adjointBundleForm_apply_mfderiv (mem_adTensorialForms.mp ξ.property) p 0
  rw [hb] at h
  exact (AssociatedBundle.mk_eq_zero_iff (G := G) p _).mp h.symm

/-- A compactly supported infinitesimal stabilizer vanishes on a preconnected noncompact
base, without any compactness assumption on the structure group. -/
theorem eq_zero_of_adCovariantDeriv_eq_zero_of_isCompact_tsupport [NoncompactSpace B]
    (hA : IsConnectionForm A) (hξ : adCovariantDeriv hβ hA ξ = 0)
    (hc : IsCompact
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 0 ξ).toContMDiffSection.tsupport) :
    ξ = 0 := by
  obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem _).mp hc.ne_univ
  apply hA.eq_zero_of_adCovariantDeriv_eq_zero_of_apply_eq_zero hβ hξ (b := b)
  rw [← SmoothBundleForm.toContMDiffSection_apply]
  exact ContMDiffSection.eq_zero_of_notMem_tsupport _ hb

variable [T2Space B] [Nontrivial B] [FiniteDimensional ℝ EB]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {Z : Cₛ^∞⟮IB; F, V⟯ →ₗ[ℝ] adTensorialForms G P IB IG 0}

/-- A local operator with all values in the infinitesimal stabilizer is zero. Locality is
tested on germs on the base, using the adjoint-bundle form of the output. -/
theorem adCovariantDeriv_comp_eq_zero_iff_of_local (hA : IsConnectionForm A)
    (hloc : ∀ (s : Cₛ^∞⟮IB; F, V⟯) (b : B), (∀ᶠ y in 𝓝 b, s y = 0) →
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 0 (Z s)).val b = 0) :
    adCovariantDeriv hβ hA ∘ₗ Z = 0 ↔ Z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, LinearMap.comp_zero]⟩
  have vanish (s : Cₛ^∞⟮IB; F, V⟯) (b : B) (hs : ∀ᶠ y in 𝓝 b, s y = 0) : Z s = 0 :=
    hA.eq_zero_of_adCovariantDeriv_eq_zero_of_apply_eq_zero hβ (DFunLike.congr_fun h s)
      (hloc s b hs)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne B
  obtain ⟨ρ, hρ, hx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := IB) (n := ∞) (x := x) (isOpen_compl_singleton.mem_nhds hxy)
  have hy : ρ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp fun he ↦ hρ he rfl
  refine LinearMap.ext fun s ↦ ?_
  have h₀ := vanish (ρ • s) y (by
    filter_upwards [hy] with b hb
    rw [ContMDiffSection.smul_apply, hb, Pi.zero_apply, zero_smul])
  have h₁ := vanish (s - ρ • s) x (by
    filter_upwards [hx] with b hb
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply, hb, one_smul,
      sub_self])
  rwa [map_sub, h₀, sub_zero] at h₁

/-- **Strict irreducibility of the principal-bundle gauge generator.** The differential
order of `Z` is measured on the base after passing from tensorial zero-forms to sections. -/
theorem adCovariantDeriv_comp_eq_zero_iff (hA : IsConnectionForm A) {k : ℕ}
    (hZ : (SmoothBundleForm.toContMDiffSectionEquiv IB _ _ 0).toLinearMap ∘ₗ
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 0).toLinearMap ∘ₗ Z ∈
        differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ _ _ k) :
    adCovariantDeriv hβ hA ∘ₗ Z = 0 ↔ Z = 0 := by
  refine hA.adCovariantDeriv_comp_eq_zero_iff_of_local hβ fun s b hs ↦ ?_
  have h := differentialOperators_section_apply_eq_zero_of_eventuallyEq hZ hs
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    SmoothBundleForm.toContMDiffSectionEquiv_apply,
    SmoothBundleForm.toContMDiffSection_apply] using h

end IsConnectionForm

end TauCeti.PrincipalBundle
