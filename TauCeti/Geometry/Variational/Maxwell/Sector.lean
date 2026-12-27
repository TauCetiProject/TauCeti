/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.Maxwell.Flux
public import TauCeti.Analysis.Distribution.SchwartzSpace.Flux
public import TauCeti.Analysis.Distribution.SchwartzSpace.Divergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Electric flux sectors

A fixed flux sector is an affine space of electric fields with Schwartz differences.
Changing the interior cutoff translates the electric and scalar perturbations by
`referenceShift`. Its electric component preserves the sector. Every field in the sector
has total divergence and limiting outward flux `4πc` without imposing a Gauss equation.
The flux error decays faster than any inverse power of the radius, even for moving
centres `z r` with `‖z r‖ ≤ (1 - δ) * r` for some fixed `δ > 0` and all large `r`.
-/

public section

noncomputable section

open Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace Real SchwartzMap ContDiff

namespace TauCeti.Maxwell

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Changes in the electric field and in the scalar multiplier, respectively. -/
abbrev ReferencePerturbation := 𝓢(ℝ³, ℝ³) × 𝓢(ℝ³, ℝ)

variable (b a : ContDiffBump (0 : ℝ³)) (c : ℝ)

/-- Add this pair to perturbations at cutoff `b` to use cutoff `a` instead. -/
def referenceShift : ReferencePerturbation :=
  ⟨(hasCompactSupport_referenceField_sub b a c).toSchwartzMap
      ((contDiff_referenceField b c).sub (contDiff_referenceField a c)),
    (hasCompactSupport_referencePotential_sub b a c).toSchwartzMap
      ((contDiff_referencePotential b c).sub (contDiff_referencePotential a c))⟩

@[simp]
theorem referenceShift_fst :
    ⇑(referenceShift b a c).1 = referenceField b c - referenceField a c :=
  (rfl)

@[simp]
theorem referenceShift_snd :
    ⇑(referenceShift b a c).2 = referencePotential b c - referencePotential a c :=
  (rfl)

/-- The electric fields differing from the reference by a Schwartz function. -/
def fluxSector : Set (ℝ³ → ℝ³) := {F | ∃ u : 𝓢(ℝ³, ℝ³), F = referenceField b c + ⇑u}

theorem mem_fluxSector_iff {F : ℝ³ → ℝ³} :
    F ∈ fluxSector b c ↔ ∃ u : 𝓢(ℝ³, ℝ³), F = referenceField b c + ⇑u :=
  Iff.rfl

@[simp]
theorem referenceField_mem_fluxSector : referenceField b c ∈ fluxSector b c :=
  ⟨0, by simp⟩

/-- Translation by a Schwartz vector field preserves membership in a charge sector. -/
@[simp]
theorem add_mem_fluxSector_iff {F : ℝ³ → ℝ³} (u : 𝓢(ℝ³, ℝ³)) :
    F + ⇑u ∈ fluxSector b c ↔ F ∈ fluxSector b c := by
  constructor
  · rintro ⟨v, h⟩
    exact ⟨v - u, by rw [FunLike.coe_sub, ← add_sub_assoc, ← h, add_sub_cancel_right]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v + u, by rw [FunLike.coe_add, add_assoc]⟩

/-- Two fields in the same sector differ by a Schwartz vector field. -/
theorem exists_schwartzMap_sub_eq_of_mem_fluxSector {b : ContDiffBump (0 : ℝ³)} {c : ℝ}
    {F G : ℝ³ → ℝ³} (hF : F ∈ fluxSector b c) (hG : G ∈ fluxSector b c) :
    ∃ u : 𝓢(ℝ³, ℝ³), F - G = ⇑u := by
  obtain ⟨u, rfl⟩ := hF
  obtain ⟨v, rfl⟩ := hG
  refine ⟨u - v, ?_⟩
  rw [FunLike.coe_sub, add_sub_add_left_eq_sub]

/-- The charge sector is independent of the choice of cutoff. -/
theorem fluxSector_eq : fluxSector b c = fluxSector a c := by
  suffices ∀ b a : ContDiffBump (0 : ℝ³), fluxSector b c ⊆ fluxSector a c from
    Set.Subset.antisymm (this b a) (this a b)
  rintro b a _ ⟨u, rfl⟩
  refine ⟨(referenceShift b a c).1 + u, ?_⟩
  rw [FunLike.coe_add, referenceShift_fst, ← add_assoc, add_sub_cancel]

theorem trace_fderiv_referenceField_add (u : 𝓢(ℝ³, ℝ³)) (x : ℝ³) :
    LinearMap.trace ℝ ℝ³ (fderiv ℝ (referenceField b c + ⇑u) x : ℝ³ →ₗ[ℝ] ℝ³) =
      LinearMap.trace ℝ ℝ³ (fderiv ℝ (referenceField b c) x : ℝ³ →ₗ[ℝ] ℝ³) +
      LinearMap.trace ℝ ℝ³ (fderiv ℝ u x : ℝ³ →ₗ[ℝ] ℝ³) := by
  rw [fderiv_add ((contDiff_referenceField b c).differentiable (by simp) x) u.differentiableAt,
    ContinuousLinearMap.toLinearMap_add, map_add]

variable {b c} {F : ℝ³ → ℝ³}

theorem integrable_trace_fderiv_of_mem_fluxSector (h : F ∈ fluxSector b c) :
    Integrable (fun x ↦ LinearMap.trace ℝ ℝ³ (fderiv ℝ F x : ℝ³ →ₗ[ℝ] ℝ³)) := by
  obtain ⟨u, rfl⟩ := h
  simp_rw [trace_fderiv_referenceField_add]
  exact (integrable_trace_fderiv_referenceField b c).add u.integrable_trace_fderiv

/-- Every field in the charge sector has total divergence `4πc`. -/
theorem integral_trace_fderiv_of_mem_fluxSector (h : F ∈ fluxSector b c) :
    ∫ x, LinearMap.trace ℝ ℝ³ (fderiv ℝ F x : ℝ³ →ₗ[ℝ] ℝ³) = 4 * π * c := by
  obtain ⟨u, rfl⟩ := h
  simp_rw [trace_fderiv_referenceField_add]
  rw [integral_add (integrable_trace_fderiv_referenceField b c) u.integrable_trace_fderiv,
    integral_trace_fderiv_referenceField, u.integral_trace_fderiv_eq_zero, add_zero]

/-- Once the sphere encloses the cutoff, the error in its flux is exactly the
flux of the perturbation. The perturbation need not have compact support. -/
theorem flux_referenceField_add_sub (b : ContDiffBump (0 : ℝ³)) (c : ℝ) (u : 𝓢(ℝ³, ℝ³))
    {z : ℝ³} {r : ℝ} (hr : b.rOut + ‖z‖ < r) :
    r ^ 2 * (∫ w : sphere (0 : ℝ³) 1,
      ⟪(referenceField b c + ⇑u) (z + r • (w : ℝ³)), w⟫ ∂volume.toSphere) - 4 * π * c =
    r ^ 2 * ∫ w : sphere (0 : ℝ³) 1, ⟪u (z + r • (w : ℝ³)), w⟫ ∂volume.toSphere := by
  have hi (v : ℝ³ → ℝ³) (hv : Continuous v) :
      Integrable (fun w : sphere (0 : ℝ³) 1 ↦ ⟪v (z + r • (w : ℝ³)), w⟫) volume.toSphere :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  simp_rw [Pi.add_apply, inner_add_left]
  rw [integral_add (hi _ (contDiff_referenceField b c).continuous) (hi _ u.continuous),
    mul_add, flux_referenceField_of_add_lt b c hr, add_sub_cancel_left]

/-- For every `k`, the outward flux minus `4πc`, multiplied by `r ^ k`, tends to zero
as `r` grows. For all sufficiently large `r`, the ball of centre `z r` and radius `r`
must contain the ball of radius `δ * r` centred at the origin, for some fixed `δ > 0`. -/
theorem tendsto_pow_mul_flux_sub_of_mem_fluxSector (h : F ∈ fluxSector b c) (k : ℕ)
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
  rw [flux_referenceField_add_sub b c u he, pow_add, mul_assoc]

/-- The outward flux through spheres of fixed centre `z` tends to `4πc` as the radius grows. -/
theorem tendsto_flux_of_mem_fluxSector (h : F ∈ fluxSector b c) (z : ℝ³) :
    Tendsto (fun r : ℝ ↦ r ^ 2 *
      ∫ u : sphere (0 : ℝ³) 1, ⟪F (z + r • (u : ℝ³)), u⟫ ∂volume.toSphere)
      atTop (𝓝 (4 * π * c)) := by
  have hz : ∀ᶠ r : ℝ in atTop, ‖z‖ + 1 / 2 * r ≤ r := by
    filter_upwards [eventually_ge_atTop (2 * ‖z‖)] with r hr
    linarith
  have ht := tendsto_pow_mul_flux_sub_of_mem_fluxSector h 0 (z := fun _ ↦ z) (by norm_num) hz
  simpa using ht.add_const (4 * π * c)

/-- Two sectors are disjoint exactly when their charges differ. -/
theorem disjoint_fluxSector_iff {a : ContDiffBump (0 : ℝ³)} {d : ℝ} :
    Disjoint (fluxSector b c) (fluxSector a d) ↔ c ≠ d := by
  constructor
  · rintro h rfl
    rw [← fluxSector_eq b a c] at h
    have hmem := referenceField_mem_fluxSector b c
    exact Set.disjoint_left.mp h hmem hmem
  · intro h
    refine Set.disjoint_left.mpr fun F h₁ h₂ ↦ h ?_
    exact mul_left_cancel₀ (by positivity : (4 : ℝ) * π ≠ 0)
      ((integral_trace_fderiv_of_mem_fluxSector h₁).symm.trans
        (integral_trace_fderiv_of_mem_fluxSector h₂))

/-- A Schwartz vector field can belong to the flux sector only if `c = 0`. -/
theorem eq_zero_of_schwartzMap_mem_fluxSector {u : 𝓢(ℝ³, ℝ³)}
    (h : ⇑u ∈ fluxSector b c) : c = 0 := by
  have hz := integral_trace_fderiv_of_mem_fluxSector h
  rw [u.integral_trace_fderiv_eq_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (by positivity)

end TauCeti.Maxwell
