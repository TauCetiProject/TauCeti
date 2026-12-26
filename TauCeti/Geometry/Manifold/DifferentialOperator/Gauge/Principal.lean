/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.AdjointBundle
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Geometry.Manifold.BumpFunction

/-!
# Local operators with parallel values in the adjoint bundle

Suppose a smooth function separates two points of a preconnected base. A local
linear operator into the space of parallel adjoint sections vanishes. Pulling back a
cutoff from the real line splits each input into two sections, each zero near one
of the points.

For a finite-order operator one can instead split any input using coprime powers
of the separating function and its complement. This works on arbitrary parameter
modules, even when locality on germs is unavailable. The order is measured after
identifying tensorial zero-forms with sections of the adjoint bundle.
-/

public section

open Bundle Function Manifold MulOpposite Filter
open scoped ContDiff Manifold Topology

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

variable [PreconnectedSpace B]

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {Z : Cₛ^∞⟮IB; F, V⟯ →ₗ[ℝ] adTensorialForms G P IB IG 0}

/-- A local linear operator into the infinitesimal stabilizer vanishes if a smooth
function separates two points of the preconnected base. Locality is tested on
germs on the base, using the adjoint-bundle form of the output. -/
theorem adCovariantDeriv_comp_eq_zero_iff_of_local (hA : IsConnectionForm A)
    (hsep : ∃ (f : C^∞⟮IB, B; ℝ⟯) (x y : B), f x = 1 ∧ f y = 0)
    (hloc : ∀ (s : Cₛ^∞⟮IB; F, V⟯) (b : B), (∀ᶠ y in 𝓝 b, s y = 0) →
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 0 (Z s)).val b = 0) :
    adCovariantDeriv hβ hA ∘ₗ Z = 0 ↔ Z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, LinearMap.comp_zero]⟩
  have vanish (s : Cₛ^∞⟮IB; F, V⟯) (b : B) (hs : ∀ᶠ y in 𝓝 b, s y = 0) : Z s = 0 :=
    hA.eq_zero_of_adCovariantDeriv_eq_zero_of_apply_eq_zero hβ
      (by simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using DFunLike.congr_fun h s)
      (hloc s b hs)
  obtain ⟨f, x, y, hfx, hfy⟩ := hsep
  obtain ⟨g, hg, h1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ)) (n := ∞) (x := (1 : ℝ)) (isOpen_compl_singleton.mem_nhds one_ne_zero)
  have h0 : g =ᶠ[𝓝 (0 : ℝ)] 0 := notMem_tsupport_iff_eventuallyEq.mp fun he ↦ hg he rfl
  let ρ := g.comp f
  have hx : ∀ᶠ b in 𝓝 x, ρ b = 1 :=
    (show Tendsto f (𝓝 x) (𝓝 1) by
      rw [← hfx]
      exact f.contMDiff.continuous.tendsto x).eventually h1
  have hy : ∀ᶠ b in 𝓝 y, ρ b = 0 :=
    (show Tendsto f (𝓝 y) (𝓝 0) by
      rw [← hfy]
      exact f.contMDiff.continuous.tendsto y).eventually h0
  refine LinearMap.ext fun s ↦ ?_
  have h₀ := vanish (ρ • s) y (by
    filter_upwards [hy] with b hb
    rw [ContMDiffSection.smul_apply, hb, zero_smul])
  have h₁ := vanish (s - ρ • s) x (by
    filter_upwards [hx] with b hb
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply, hb, one_smul,
      sub_self])
  rwa [map_sub, h₀, sub_zero] at h₁

end

variable {S : Type*} [AddCommMonoid S] [Module ℝ S] [Module C^∞⟮IB, B; ℝ⟯ S]
  [IsScalarTower ℝ C^∞⟮IB, B; ℝ⟯ S] {Z : S →ₗ[ℝ] adTensorialForms G P IB IG 0}

/-- If a smooth function separates two points on a preconnected base, a finite-order operator into
the parallel adjoint sections vanishes. The powers of the function and its complement
are coprime, and the two summands are detected at opposite points. -/
theorem adCovariantDeriv_comp_eq_zero_iff_of_separates (hA : IsConnectionForm A)
    (hsep : ∃ (f : C^∞⟮IB, B; ℝ⟯) (x y : B), f x = 1 ∧ f y = 0) {k : ℕ}
    (hZ : (SmoothBundleForm.toContMDiffSectionEquiv IB _ _ 0).toLinearMap ∘ₗ
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 0).toLinearMap ∘ₗ Z ∈
        differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ _ _ k) :
    adCovariantDeriv hβ hA ∘ₗ Z = 0 ↔ Z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, LinearMap.comp_zero]⟩
  have vanish (b : B) (g : C^∞⟮IB, B; ℝ⟯) (hg : g b = 0) (s : S) :
      Z (g ^ (k + 1) • s) = 0 := by
    refine hA.eq_zero_of_adCovariantDeriv_eq_zero_of_apply_eq_zero hβ ?_ (b := b) ?_
    · simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
        DFunLike.congr_fun h (g ^ (k + 1) • s)
    · have hm : g ∈ smoothVanishingIdeal IB b := mem_smoothVanishingIdeal_iff.mpr hg
      have hv := apply_eq_zero_of_mem_smoothVanishingIdeal_smul_top
        (apply_mem_smul_top_of_mem_pow_smul_top hZ (smoothVanishingIdeal IB b)
          (Submodule.smul_mem_smul (Ideal.pow_mem_pow hm (k + 1))
            (Submodule.mem_top : s ∈ (⊤ : Submodule C^∞⟮IB, B; ℝ⟯ S))))
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        SmoothBundleForm.toContMDiffSectionEquiv_apply,
        SmoothBundleForm.toContMDiffSection_apply] using hv
  obtain ⟨f, x, y, hx, hy⟩ := hsep
  have hc : IsCoprime f (1 - f) := ⟨1, 1, by simp⟩
  obtain ⟨p, q, hpq⟩ := hc.pow (m := k + 1) (n := k + 1)
  refine LinearMap.ext fun s ↦ ?_
  have hs : f ^ (k + 1) • (p • s) + (1 - f) ^ (k + 1) • (q • s) = s := by
    rw [smul_smul, smul_smul, mul_comm _ p, mul_comm _ q, ← add_smul, hpq, one_smul]
  rw [LinearMap.zero_apply, ← hs, map_add, vanish y f hy, vanish x (1 - f) (by simp [hx]),
    add_zero]

/-- **Strict irreducibility of the principal-bundle gauge generator** over a preconnected
finite-dimensional Hausdorff base with at least two points. The order of `Z` is measured
on the base after passing from tensorial zero-forms to sections. -/
theorem adCovariantDeriv_comp_eq_zero_iff [T2Space B] [Nontrivial B] [FiniteDimensional ℝ EB]
    (hA : IsConnectionForm A) {k : ℕ}
    (hZ : (SmoothBundleForm.toContMDiffSectionEquiv IB _ _ 0).toLinearMap ∘ₗ
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 0).toLinearMap ∘ₗ Z ∈
        differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ _ _ k) :
    adCovariantDeriv hβ hA ∘ₗ Z = 0 ↔ Z = 0 := by
  refine hA.adCovariantDeriv_comp_eq_zero_iff_of_separates hβ ?_ hZ
  obtain ⟨x, y, hxy⟩ := exists_pair_ne B
  obtain ⟨ρ, hρ, hx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := IB) (n := ∞) (x := x) (isOpen_compl_singleton.mem_nhds hxy)
  exact ⟨ρ, x, y, hx.self_of_nhds,
    notMem_tsupport_iff_eventuallyEq.mp (fun he ↦ hρ he rfl) |>.eq_of_nhds⟩

end IsConnectionForm

end TauCeti.PrincipalBundle
