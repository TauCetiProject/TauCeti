/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Involutive
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Submersion
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Manifold.StronglyNondegenerate

/-!
# Hamiltonian flows along the fibres of coisotropic submersions

A solution for the Hamiltonian field of any pullback `g ∘ π` stays in one fibre component on
a preconnected time set if `π` is a C¹ submersion with coisotropic kernel along the solution.

Let `π : M → B` be a C¹ submersion with coisotropic kernels on a Hausdorff manifold. Suppose
`π` is C² at every point of the initial fibre component and the flat map is invertible there.
Two functions differentiable at `π x` with the same differential yield the same flow through
`x` (`flowOf_hamiltonianVectorField_comp_eq_of_isCoisotropic_of_isInvertible`).
The proof transfers solutions in both directions. For uniqueness it realizes the common
differential by a function that is C² at `π x` in the preferred chart. The base needs only
a charted space structure. In finite dimensions nondegeneracy gives invertibility automatically.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {π : M → B}

/-- On a preconnected time set, an integral curve of the Hamiltonian field of any pullback
stays in the initial fibre component if the projection is a C¹ submersion with coisotropic
kernel along the curve. -/
theorem mem_connectedComponentIn_of_isCoisotropic {g : B → ℝ}
    {γ : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField (g ∘ π)) s)
    (hs : IsPreconnected s) (hπ : ∀ t ∈ s, Manifold.IsSubmersionAt I J 1 π (γ t))
    (hW : ∀ t ∈ s, (hσ.symplecticFormAt (γ t)).IsCoisotropic (mfderiv I J π (γ t)).ker)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) {x : M} (hx : γ t₀ = x) (ht : t ∈ s) :
    γ t ∈ connectedComponentIn (π ⁻¹' {π x}) x :=
  hγ.mem_connectedComponentIn_of_isSubmersionAt hs hπ
    (fun u hu ↦ LinearMap.mem_ker.mp
      (hσ.hamiltonianVectorField_comp_mem_ker_mfderiv_of_isCoisotropic (hπ u hu) (hW u hu) g))
    ht₀ hx ht

variable (hπ : ∀ y, Manifold.IsSubmersionAt I J 1 π y)
variable (hW : ∀ y, (hσ.symplecticFormAt y).IsCoisotropic (mfderiv I J π y).ker)
include hπ hW

/-- Let `π` be a C¹ submersion with coisotropic kernels on a boundaryless model. If the base
differential vanishes at `π x`, the pullback flow fixes `x` even when `g` is not differentiable
at `π x`, since then neither is the pullback anywhere on the fibre. -/
theorem flowOf_hamiltonianVectorField_comp_eq_self_of_mvfderiv_eq_zero_of_isCoisotropic
    [I.Boundaryless]
    {g : B → ℝ} {x : M} (hg : mvfderiv J g (π x) = 0) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x = x := by
  rw [flowOf_apply]
  by_cases ht : t ∈ maximalIntegralCurveInterval (σ.hamiltonianVectorField (g ∘ π)) x
  · obtain ⟨γ, a, b, hγ, hx, h0, ht', he⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    rw [he, ← hx]
    refine hγ.apply_eq_of_mfderiv_apply_eq_zero (g := id) isPreconnected_Ioo
      (fun _ _ ↦ mdifferentiableAt_id) ?_ h0 ht'
    intro u hu
    have hy : π (γ u) = π x := connectedComponentIn_subset _ _
      (hσ.mem_connectedComponentIn_of_isCoisotropic hγ isPreconnected_Ioo
        (fun _ _ ↦ hπ _) (fun _ _ ↦ hW _) h0 hx hu)
    rw [mfderiv_id, ContinuousLinearMap.id_apply]
    by_cases hd : MDifferentiableAt J 𝓘(ℝ) g (π (γ u))
    · rw [hamiltonianVectorField_def,
        mvfderiv_comp _ hd ((hπ _).contMDiffAt.mdifferentiableAt one_ne_zero),
        show mvfderiv J g (π (γ u)) = 0 by rw [hy]; exact hg,
        ContinuousLinearMap.zero_comp, map_zero]
    · exact σ.hamiltonianVectorField_eq_zero_of_not_mdifferentiableAt
        (((hπ _).mdifferentiableAt_comp_iff one_ne_zero).not.mpr hd)
  · rw [maximalIntegralCurve_eq_of_not_mem ht]

variable {x : M} (hπ₂ : ∀ y ∈ connectedComponentIn (π ⁻¹' {π x}) x, ContMDiffAt I J 2 π y)
include hπ₂

open Set in
private theorem flowOf_comp_eq_of_contMDiffAt [T2Space M]
    {g k : B → ℝ}
    (hflat : ∀ y ∈ connectedComponentIn (π ⁻¹' {π x}) x, (σ.flat y).IsInvertible)
    (hg : ContMDiffAt J 𝓘(ℝ) 2 g (π x))
    (hk : MDifferentiableAt J 𝓘(ℝ) k (π x)) (he : mvfderiv J g (π x) = mvfderiv J k (π x))
    (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x =
      flowOf (σ.hamiltonianVectorField (k ∘ π)) t x := by
  have : CompleteSpace E :=
    σ.completeSpace_of_isInvertible_flat (hflat x (mem_connectedComponentIn rfl))
  -- Every solution through x transfers in either direction, even on a bounded interval.
  have transfer {f f' : B → ℝ}
      (heq : ∀ y, π y = π x →
        σ.hamiltonianVectorField (f ∘ π) y = σ.hamiltonianVectorField (f' ∘ π) y)
      {γ : ℝ → M} {a b : ℝ} (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField (f ∘ π)) (Ioo a b))
      (hx : γ 0 = x) (h0 : (0 : ℝ) ∈ Ioo a b) :
      IsMIntegralCurveOn γ (σ.hamiltonianVectorField (f' ∘ π)) (Ioo a b) := by
    intro u hu
    have hy : π (γ u) = π x := connectedComponentIn_subset _ _
      (hσ.mem_connectedComponentIn_of_isCoisotropic hγ isPreconnected_Ioo
        (fun _ _ ↦ hπ _) (fun _ _ ↦ hW _) h0 hx hu)
    rw [← heq _ hy]
    exact hγ u hu
  have heq (y : M) (hy : π y = π x) : σ.hamiltonianVectorField (g ∘ π) y =
      σ.hamiltonianVectorField (k ∘ π) y :=
    hamiltonianVectorField_comp_eq_of_mvfderiv_eq
      ((hπ y).contMDiffAt.mdifferentiableAt one_ne_zero)
      (hy.symm ▸ hg.mdifferentiableAt (by simp)) (hy.symm ▸ hk) (by rw [hy]; exact he)
  rw [flowOf_apply, flowOf_apply]
  by_cases ht : t ∈ maximalIntegralCurveInterval (σ.hamiltonianVectorField (k ∘ π)) x
  · obtain ⟨γ, a, b, hγ, hx, h0, ht', he'⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    have hγ' := transfer (fun y hy ↦ (heq y hy).symm) hγ hx h0
    rw [he']
    refine hγ'.eqOn_maximalIntegralCurve_of_contMDiffAt isPreconnected_Ioo ?_ h0 hx
      ⟨ht', hγ'.subset_maximalIntegralCurveInterval h0 hx ht'⟩
    intro u hu
    have hmem := hσ.mem_connectedComponentIn_of_isCoisotropic hγ isPreconnected_Ioo
      (fun _ _ ↦ hπ _) (fun _ _ ↦ hW _) h0 hx hu.1
    have hy : π (γ u) = π x := connectedComponentIn_subset _ _ hmem
    refine σ.contMDiffAt_hamiltonianVectorField_of_isInvertible (by simp) (hflat _ hmem) ?_
    rw [one_add_one_eq_two]
    exact ContMDiffAt.comp _ (hy.symm ▸ hg) (hπ₂ _ hmem)
  · have ht' : t ∉ maximalIntegralCurveInterval (σ.hamiltonianVectorField (g ∘ π)) x := by
      intro ht'
      obtain ⟨γ, a, b, hγ, hx, h0, ht'', -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht'
      exact ht ((transfer heq hγ hx h0).subset_maximalIntegralCurveInterval h0 hx ht'')
    rw [maximalIntegralCurve_eq_of_not_mem ht, maximalIntegralCurve_eq_of_not_mem ht']

/-- Let `π` be a C¹ submersion with coisotropic kernels on a Hausdorff manifold. Suppose that
at each point of the connected component of `x` in its fibre, `π` is C² and the flat map is
invertible. If two functions are differentiable at `π x` with the same differential there, the
flows of their pullbacks agree at `x` for all times, including outside the maximal interval. -/
theorem flowOf_hamiltonianVectorField_comp_eq_of_isCoisotropic_of_isInvertible [T2Space M]
    {g g' : B → ℝ}
    (hflat : ∀ y ∈ connectedComponentIn (π ⁻¹' {π x}) x, (σ.flat y).IsInvertible)
    (hg : MDifferentiableAt J 𝓘(ℝ) g (π x))
    (hg' : MDifferentiableAt J 𝓘(ℝ) g' (π x))
    (hgg' : mvfderiv J g (π x) = mvfderiv J g' (π x)) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x =
      flowOf (σ.hamiltonianVectorField (g' ∘ π)) t x := by
  -- Realize the common differential by a linear functional in the preferred chart.
  let e := extChartAt J (π x)
  let L := fderivWithin ℝ (g ∘ e.symm) (Set.range J) (e (π x))
  have he : ContMDiffAt J 𝓘(ℝ, F) 2 e (π x) := contMDiffAt_extChartAt
  have hL : ContMDiffAt J 𝓘(ℝ) 2 (L ∘ e) (π x) := L.contMDiff.contMDiffAt.comp _ he
  have hLg : mvfderiv J (L ∘ e) (π x) = mvfderiv J g (π x) := by
    ext v
    rw [L.mvfderiv_comp_apply (he.mdifferentiableAt (by simp)),
      mvfderiv_apply_of_eventuallyEq_extChartAt (I := J) Filter.EventuallyEq.rfl]
    exact DFunLike.congr_fun (mvfderiv_eq_fderivWithin_range hg).symm v
  exact (hσ.flowOf_comp_eq_of_contMDiffAt hπ hW hπ₂ hflat hL hg hLg t).symm.trans
    (hσ.flowOf_comp_eq_of_contMDiffAt hπ hW hπ₂ hflat hL hg' (hLg.trans hgg') t)

/-- Let `π` be a C¹ submersion with coisotropic kernels on a finite-dimensional Hausdorff
manifold, C² at every point of the initial fibre component. The pullback flows of two functions
differentiable at `π x` with the same differential there agree at `x` for all times. -/
theorem flowOf_hamiltonianVectorField_comp_eq_of_isCoisotropic
    [FiniteDimensional ℝ E] [T2Space M]
    {g g' : B → ℝ} (hg : MDifferentiableAt J 𝓘(ℝ) g (π x))
    (hg' : MDifferentiableAt J 𝓘(ℝ) g' (π x))
    (hgg' : mvfderiv J g (π x) = mvfderiv J g' (π x)) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ π)) t x =
      flowOf (σ.hamiltonianVectorField (g' ∘ π)) t x :=
  hσ.flowOf_hamiltonianVectorField_comp_eq_of_isCoisotropic_of_isInvertible hπ hW hπ₂
    (fun y _ ↦ hσ.isInvertible_flat y) hg hg' hgg' t

end TauCeti.SmoothTwoForm.IsNondegenerate
