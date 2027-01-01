/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.NumericalAnalysis.Galerkin.DiscreteInfSup
import TauCeti.NumericalAnalysis.Galerkin.Mixed.Basic

/-!
# Quasi-optimality for conforming Stokes pairs

For the unit-viscosity Stokes problem the energy of a velocity is the squared L² norm
of its gradient matrix. Work in the Hilbert space of such matrices, with discrete
subspace the closed span of the discrete gradients. This gives coercivity with constant
one and keeps the pressure in L² even when the discrete pressures are continuous.

The Galerkin equations are given in error form, so the estimate applies to any common
load. No mesh or polynomial structure is required.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Corollary 50.5.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Metric
open scoped RealInnerProductSpace

namespace TauCeti

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "μ" => volume.restrict (Ω : Set E)
local notation "H" => W1p volume Ω 2
local notation "V" => W1p0 volume Ω 2
local notation "Y" => Lp ℝ 2 μ
local notation "X" => PiLp 2 (fun _ : Fin d ↦ Lp E 2 μ)
local notation "G(" v ")" =>
  (WithLp.toLp 2 (fun i : Fin d ↦ W1p.gradient ((v) i : H)) : X)
local notation "pair(" v ", " q ")" =>
  (∫ x in (Ω : Set E), (∑ i : Fin d, W1p.gradient ((v) i : H) x i) * (q) x)

private def stokesPressureForm : X →L[ℝ] StrongDual ℝ Y :=
  -((innerSL ℝ).comp (∑ i : Fin d, ((EuclideanSpace.proj i : E →L[ℝ] ℝ).compLpL 2 μ).comp
    (PiLp.proj 2 _ i)))

private theorem stokesPressureForm_apply (v : Fin d → V) (q : Y) :
    stokesPressureForm G(v) q = -pair(v, q) := by
  let f (i : Fin d) := (EuclideanSpace.proj i : E →L[ℝ] ℝ).compLpL 2 μ (G(v) i)
  simp only [stokesPressureForm, neg_apply, ContinuousLinearMap.comp_apply,
    sum_apply, innerSL_apply_apply]
  congr 1
  rw [real_inner_comm]
  have hf (i : Fin d) : f i =ᵐ[μ] fun x ↦ G(v) i x i :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).coeFn_compLpL _
  simpa only [f, PiLp.proj_apply, Finset.sum_fn, mul_comm] using
    L2.inner_eq_integral_mul (f := q)
      ((Lp.coeFn_finsetSum Finset.univ f).trans (eventuallyEq_sum fun i _ ↦ hf i))

private theorem stokesPressureForm_infSup
    {S : Submodule ℝ V} {Q : Submodule ℝ Y} {β : ℝ} {R : Submodule ℝ X}
    (hβ : 0 < β) (hR : ∀ v : Fin d → V, (∀ i, v i ∈ S) → G(v) ∈ R)
    (hs : ∀ q ∈ Q, ∃ v : Fin d → V, (∀ i, v i ∈ S) ∧ ‖G(v)‖ ≤ ‖q‖ ∧
      β * ‖q‖ ^ 2 ≤ pair(v, q)) :
    ∀ q : Q, β * ‖q‖ ≤ ‖(stokesPressureForm.flip q).comp R.subtypeL‖ := by
  intro q
  obtain ⟨v, hv, hn, hb⟩ := hs q q.property
  let z : R := ⟨G(v), hR v hv⟩
  let F := (stokesPressureForm.flip q).comp R.subtypeL
  have he : F z = -pair(v, (q : Y)) := stokesPressureForm_apply v _
  refine (le_div_iff₀' hβ).mp (le_div_of_mul_sq_le_mul hβ (norm_nonneg F) (norm_nonneg q) ?_)
  calc
    β * ‖q‖ ^ 2 ≤ pair(v, (q : Y)) := hb
    _ ≤ ‖F z‖ := by rw [he, norm_neg]; exact Real.le_norm_self _
    _ ≤ ‖F‖ * ‖q‖ := F.le_opNorm_of_le (x := z) hn

/-- **Quasi-optimality for stable Stokes pairs.** Suppose the discrete inf-sup test holds
with constant `β` on the pressure space `Q`. If the discrete velocity and pressure
satisfy the two Galerkin error equations, their combined error is controlled by that
of any comparison pair. This also applies to discontinuous discrete pressures. -/
theorem exists_stokes_quasi_optimal_constant {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Submodule ℝ V) (Q : Submodule ℝ Y),
      (∀ q ∈ Q, ∃ v : Fin d → V, (∀ i, v i ∈ S) ∧ ‖G(v)‖ ≤ ‖q‖ ∧
        β * ‖q‖ ^ 2 ≤ pair(v, q)) →
      ∀ (u uh : Fin d → V) (p ph : Y), (∀ i, uh i ∈ S) → ph ∈ Q →
        (∀ v : Fin d → V, (∀ i, v i ∈ S) →
          ⟪G(u), G(v)⟫ - pair(v, p) = ⟪G(uh), G(v)⟫ - pair(v, ph)) →
        (∀ q ∈ Q, pair(u, q) = pair(uh, q)) →
        ∀ (v : Fin d → V), (∀ i, v i ∈ S) → ∀ q ∈ Q,
          ‖G(u) - G(uh)‖ + ‖p - ph‖ ≤ C * (‖G(u) - G(v)‖ + ‖p - q‖) := by
  let A : X →L[ℝ] StrongDual ℝ X := innerSL ℝ
  let B : X →L[ℝ] StrongDual ℝ Y := stokesPressureForm
  obtain ⟨C, hC, h⟩ := A.exists_mixed_quasi_optimal_constant B zero_lt_one hβ
  refine ⟨C, hC, fun S Q hs u uh p ph hu hp h₁ h₂ v hv q hq ↦ ?_⟩
  -- Closing the gradient space gives reflexivity without a closed-range hypothesis.
  let D : Set X := {z | ∃ v : Fin d → V, (∀ i, v i ∈ S) ∧ G(v) = z}
  let R := (Submodule.span ℝ D).topologicalClosure
  have hR (v : Fin d → V) (hv : ∀ i, v i ∈ S) : G(v) ∈ R :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (s := D) ⟨v, hv, rfl⟩)
  have hAe (z w : X) : A z w = ⟪z, w⟫ := innerSL_apply_apply ℝ z w
  have hA := A.infSup_restrict_of_coercive (discreteKernel B R Q) (α := 1)
    (fun z ↦ by simp [hAe])
  let f := A G(u) + B.flip p
  have he : IsMixedSolution A B f (B G(u)) G(u) p := by
    rw [isMixedSolution_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hd : IsDiscreteMixedSolution A B R Q f (B G(u)) G(uh) ph := by
    refine ⟨hR uh hu, hp, ?_, ?_⟩
    · intro z hz
      refine ContinuousLinearMap.eqOn_closure_span
        (s := D) (f := A G(uh) + B.flip ph) (g := f) ?_ hz
      rintro _ ⟨w, hw, rfl⟩
      simpa only [f, add_apply, ContinuousLinearMap.flip_apply, hAe, B,
        stokesPressureForm_apply, sub_eq_add_neg] using (h₁ w hw).symm
    · intro r hr
      simpa only [B, stokesPressureForm_apply, neg_inj] using (h₂ r hr).symm
  refine (h R Q surjective_inclusionInDoubleDual_of_innerProductSpace hA
    (stokesPressureForm_infSup hβ hR hs) he hd).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC)
  · rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem (hR v hv)
  · rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem hq

end TauCeti
