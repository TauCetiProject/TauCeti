/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.Maxwell.Flux
public import TauCeti.Analysis.Distribution.SchwartzSpace.Flux
public import TauCeti.Analysis.Distribution.SchwartzSpace.Divergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Electric flux sectors

A fixed flux sector is an affine space of electric fields with Schwartz differences.
Changing the interior cutoff preserves this space. We compute the total divergence
and the actual asymptotic flux of every field in it before imposing a Gauss equation.
The error decays faster than any inverse power even for centres moving inside the
sphere with a fixed relative margin.
-/

public section

noncomputable section

open Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace Real SchwartzMap ContDiff

namespace TauCeti.Maxwell

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable (b a : ContDiffBump (0 : ℝ³)) (c : ℝ)

/-- The electric fields differing from the reference by a Schwartz function. -/
def sector : Set (ℝ³ → ℝ³) := {F | ∃ u : 𝓢(ℝ³, ℝ³), F = electricField b c + ⇑u}

theorem mem_sector_iff {F : ℝ³ → ℝ³} :
    F ∈ sector b c ↔ ∃ u : 𝓢(ℝ³, ℝ³), F = electricField b c + ⇑u :=
  Iff.rfl

@[simp]
theorem electricField_mem_sector : electricField b c ∈ sector b c :=
  ⟨0, by simp⟩

/-- Translation by a Schwartz vector field preserves membership in a charge sector. -/
@[simp]
theorem add_mem_sector_iff {F : ℝ³ → ℝ³} (u : 𝓢(ℝ³, ℝ³)) :
    F + ⇑u ∈ sector b c ↔ F ∈ sector b c := by
  constructor
  · rintro ⟨v, h⟩
    exact ⟨v - u, by rw [FunLike.coe_sub, ← add_sub_assoc, ← h, add_sub_cancel_right]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v + u, by rw [FunLike.coe_add, add_assoc]⟩

/-- Two fields in the same sector differ by a Schwartz vector field. -/
theorem exists_schwartz_sub_of_mem_sector {b : ContDiffBump (0 : ℝ³)} {c : ℝ}
    {F G : ℝ³ → ℝ³} (hF : F ∈ sector b c) (hG : G ∈ sector b c) :
    ∃ u : 𝓢(ℝ³, ℝ³), F - G = ⇑u := by
  obtain ⟨u, rfl⟩ := hF
  obtain ⟨v, rfl⟩ := hG
  refine ⟨u - v, ?_⟩
  rw [FunLike.coe_sub, add_sub_add_left_eq_sub]

/-- The charge sector is independent of the choice of cutoff. -/
theorem sector_eq : sector b c = sector a c := by
  suffices ∀ b a : ContDiffBump (0 : ℝ³), sector b c ⊆ sector a c from
    Set.Subset.antisymm (this b a) (this a b)
  rintro b a _ ⟨u, rfl⟩
  have hs := (contDiff_electricField b c).sub (contDiff_electricField a c)
  refine ⟨(hasCompactSupport_electricField_sub b a c).toSchwartzMap hs + u, ?_⟩
  funext x
  simp [HasCompactSupport.toSchwartzMap_toFun]
  abel

theorem trace_fderiv_electricField_add (u : 𝓢(ℝ³, ℝ³)) (x : ℝ³) :
    LinearMap.trace ℝ ℝ³ (fderiv ℝ (electricField b c + ⇑u) x : ℝ³ →ₗ[ℝ] ℝ³) =
      LinearMap.trace ℝ ℝ³ (fderiv ℝ (electricField b c) x : ℝ³ →ₗ[ℝ] ℝ³) +
      LinearMap.trace ℝ ℝ³ (fderiv ℝ u x : ℝ³ →ₗ[ℝ] ℝ³) := by
  rw [fderiv_add ((contDiff_electricField b c).differentiable (by simp) x) u.differentiableAt,
    ContinuousLinearMap.toLinearMap_add, map_add]

variable {b c} {F : ℝ³ → ℝ³}

theorem integrable_trace_fderiv_of_mem_sector (h : F ∈ sector b c) :
    Integrable (fun x ↦ LinearMap.trace ℝ ℝ³ (fderiv ℝ F x : ℝ³ →ₗ[ℝ] ℝ³)) := by
  obtain ⟨u, rfl⟩ := h
  simp_rw [trace_fderiv_electricField_add]
  exact (integrable_trace_fderiv_electricField b c).add u.integrable_trace_fderiv

/-- Every field in the charge sector has total divergence `4πc`. -/
theorem integral_trace_fderiv_of_mem_sector (h : F ∈ sector b c) :
    ∫ x, LinearMap.trace ℝ ℝ³ (fderiv ℝ F x : ℝ³ →ₗ[ℝ] ℝ³) = 4 * π * c := by
  obtain ⟨u, rfl⟩ := h
  simp_rw [trace_fderiv_electricField_add]
  rw [integral_add (integrable_trace_fderiv_electricField b c) u.integrable_trace_fderiv,
    integral_trace_fderiv_electricField, u.integral_trace_fderiv_eq_zero, add_zero]

/-- Once the sphere encloses the cutoff, the error in its flux is exactly the
flux of the perturbation. The perturbation need not have compact support. -/
theorem flux_electricField_add_sub (b : ContDiffBump (0 : ℝ³)) (c : ℝ) (u : 𝓢(ℝ³, ℝ³))
    {z : ℝ³} {r : ℝ} (hr : b.rOut + ‖z‖ < r) :
    r ^ 2 * (∫ w : sphere (0 : ℝ³) 1,
      ⟪(electricField b c + ⇑u) (z + r • (w : ℝ³)), w⟫ ∂volume.toSphere) - 4 * π * c =
    r ^ 2 * ∫ w : sphere (0 : ℝ³) 1, ⟪u (z + r • (w : ℝ³)), w⟫ ∂volume.toSphere := by
  have hi (v : ℝ³ → ℝ³) (hv : Continuous v) :
      Integrable (fun w : sphere (0 : ℝ³) 1 ↦ ⟪v (z + r • (w : ℝ³)), w⟫) volume.toSphere :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  simp_rw [Pi.add_apply, inner_add_left]
  rw [integral_add (hi _ (contDiff_electricField b c).continuous) (hi _ u.continuous),
    mul_add, flux_electricField_of_add_lt b c hr, add_sub_cancel_left]

/-- The flux error decays faster than any inverse power, even when the centre moves
with the radius. The ball must contain a concentric-at-zero ball of radius `δ * r`
for all sufficiently large radii. -/
theorem tendsto_pow_mul_flux_sub_of_mem_sector (h : F ∈ sector b c) (k : ℕ)
    {z : ℝ → ℝ³} {δ : ℝ} (hδ : 0 < δ) (hz : ∀ᶠ r in atTop, ‖z r‖ + δ * r ≤ r) :
    Tendsto (fun r : ℝ ↦ r ^ k * (r ^ 2 * (∫ w : sphere (0 : ℝ³) 1,
      ⟪F (z r + r • (w : ℝ³)), w⟫ ∂volume.toSphere) - 4 * π * c)) atTop (𝓝 0) := by
  obtain ⟨u, rfl⟩ := h
  refine (u.tendsto_pow_mul_integral_sphere_inner_of_eventually_add_le
    volume.toSphere (k + 2) hδ hz).congr' ?_
  filter_upwards [hz, (tendsto_id.const_mul_atTop hδ).eventually
    (eventually_gt_atTop b.rOut)] with r hr hr'
  have he : b.rOut + ‖z r‖ < r := by
    rw [id_eq] at hr'
    linarith
  rw [flux_electricField_add_sub b c u he, pow_add, mul_assoc]

/-- The limiting flux is independent of both the cutoff and the fixed centre. -/
theorem tendsto_flux_of_mem_sector (h : F ∈ sector b c) (z : ℝ³) :
    Tendsto (fun r : ℝ ↦ r ^ 2 *
      ∫ u : sphere (0 : ℝ³) 1, ⟪F (z + r • (u : ℝ³)), u⟫ ∂volume.toSphere)
      atTop (𝓝 (4 * π * c)) := by
  have hz : ∀ᶠ r : ℝ in atTop, ‖z‖ + 1 / 2 * r ≤ r := by
    filter_upwards [eventually_ge_atTop (2 * ‖z‖)] with r hr
    linarith
  have ht := tendsto_pow_mul_flux_sub_of_mem_sector h 0 (z := fun _ ↦ z) (by norm_num) hz
  simpa using ht.add_const (4 * π * c)

/-- Two sectors are disjoint exactly when their charges differ. -/
theorem disjoint_sector_iff {a : ContDiffBump (0 : ℝ³)} {d : ℝ} :
    Disjoint (sector b c) (sector a d) ↔ c ≠ d := by
  constructor
  · rintro h rfl
    rw [← sector_eq b a c] at h
    exact Set.disjoint_left.mp h (electricField_mem_sector b c) (electricField_mem_sector b c)
  · intro h
    refine Set.disjoint_left.mpr fun F h₁ h₂ ↦ h ?_
    exact mul_left_cancel₀ (by positivity : (4 : ℝ) * π ≠ 0)
      ((integral_trace_fderiv_of_mem_sector h₁).symm.trans
        (integral_trace_fderiv_of_mem_sector h₂))

theorem eq_zero_of_schwartz_mem_sector {u : 𝓢(ℝ³, ℝ³)} (h : ⇑u ∈ sector b c) : c = 0 := by
  have hz := integral_trace_fderiv_of_mem_sector h
  rw [u.integral_trace_fderiv_eq_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (by positivity)

end TauCeti.Maxwell
