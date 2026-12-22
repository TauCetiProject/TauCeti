/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Semigroups.Group.SpectralMeasure.Atoms
public import TauCeti.Dynamics.Ergodic.Action.Eigenfunction
public import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Diagonal
import TauCeti.Analysis.Semigroups.Group.SpectralMeasure.Correlation
import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Koopman
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Weak mixing of real flows and spectral measures

Let `ℝ` act jointly measurably on `X`, preserving a probability measure `μ`. For `f ∈ L²(μ; ℂ)` the
spectral measure of `f` is the finite measure `σ_f` on `ℝ` with
`⟪f, f ∘ ((-t) +ᵥ ·)⟫ = ∫ exp (2πitξ) dσ_f(ξ)` for every `t`. This file proves that the flow is
weakly mixing exactly when `σ_f` has no atoms for every `f` with `∫ f dμ = 0`
(`TauCeti.weakMixingVAdd_real_iff_exists_atomless_spectralMeasure`).

The mass of the atom of `σ_f` at `ξ` is the squared norm of the projection of `f` onto the
eigenspace of the Koopman group at frequency `-ξ`, so `σ_f` is atomless exactly when `f` is
orthogonal to every eigenfunction. For a weakly mixing flow the eigenfunctions are the constants,
and functions of integral `0` are orthogonal to them. Conversely, let every function of integral `0`
be orthogonal to every eigenfunction. An eigenfunction of nonzero frequency is orthogonal to the
constants, so it is orthogonal to itself, and an invariant function minus its integral is as well;
hence all eigenfunctions are constant.

## References

* M. Hochman, *Notes on ergodic theory*, 2012, Corollary 6.6.4 (for actions of `ℤ`).
-/

public section

open Filter MeasureTheory Topology TauCeti.Semigroups
open scoped InnerProductSpace

namespace TauCeti

/-! ### Unitary groups on a Hilbert space -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : StronglyContinuousGroup H}

/-- In the normalization `⟪v, U_{-t} v⟫ = ∫ exp (2πitξ) dσ(ξ)`, the vector `v` has an atomless
spectral measure exactly when it is orthogonal to every eigenspace of the unitary group. -/
private theorem exists_atomless_iff_forall_mem_orthogonal [CompleteSpace H] (hU : U.IsUnitary)
    (v : H) :
    (∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
      (∀ t : ℝ, ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * t * ξ) ∂σ = ⟪v, U (-t) v⟫_ℂ) ∧
        ∀ ξ : ℝ, σ {ξ} = 0) ↔
      ∀ ω : ℝ, v ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ := by
  have hπ : -(2 * Real.pi) ≠ 0 := neg_ne_zero.2 (by positivity)
  -- Rescaling the frequencies by `c ≠ 0` moves atoms to atoms.
  have hatom (σ : Measure ℝ) {c : ℝ} (hc : c ≠ 0) (ξ : ℝ) :
      σ.map (c * ·) {ξ} = σ {c⁻¹ * ξ} := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton ξ)]
    congr 1
    ext x
    simp [eq_inv_mul_iff_mul_eq₀ hc]
  -- The integral in the statement is a characteristic function.
  have hchar (σ : Measure ℝ) (t : ℝ) :
      ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * t * ξ) ∂σ = charFun σ (2 * Real.pi * t) := by
    rw [charFun_apply_real]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    push_cast
    ring_nf
  constructor
  · rintro ⟨σ, hσf, hσ, hσ0⟩ ω
    have h (t : ℝ) : ⟪v, U t v⟫_ℂ = charFun (σ.map (-(2 * Real.pi) * ·)) t := by
      have := hσ (-t)
      rw [hchar, neg_neg] at this
      rw [charFun_map_mul, ← this]
      ring_nf
    rw [← Submodule.starProjection_apply_eq_zero_iff, ← norm_eq_zero, ← sq_eq_zero_iff,
      hU.norm_starProjection_eigenspace_sq_eq_measureReal_singleton ω v h, measureReal_def,
      hatom σ hπ, hσ0, ENNReal.toReal_zero]
  · intro hv
    obtain ⟨σ, ⟨hσf, hσ⟩, -⟩ := hU.existsUnique_spectralMeasure v
    refine ⟨σ.map ((-(2 * Real.pi))⁻¹ * ·), inferInstance, fun t ↦ ?_, fun ξ ↦ ?_⟩
    · rw [hchar, charFun_map_mul, hσ]
      congr 1
      field_simp
    · rw [hatom σ (inv_ne_zero hπ), ← measureReal_eq_zero_iff,
        ← hU.norm_starProjection_eigenspace_sq_eq_measureReal_singleton _ v hσ,
        (Submodule.starProjection_apply_eq_zero_iff _).2 (hv _), norm_zero, zero_pow two_ne_zero]

/-- If `U` fixes the unit vector `e`, and every vector orthogonal to `e` is orthogonal to every
eigenspace, then every eigenvector is a multiple of `e`. -/
private theorem exists_eq_smul_of_forall_mem_orthogonal (hU : U.IsUnitary) {e : H}
    (he : ⟪e, e⟫_ℂ = 1) (hUe : ∀ t, U t e = e)
    (h : ∀ v : H, ⟪e, v⟫_ℂ = 0 → ∀ ω : ℝ, v ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ)
    (ω : ℝ) (u : H) (hu : u ∈ U.eigenspace hU.isComplexLinear ω) : ∃ c : ℂ, u = c • e := by
  have hu' := (U.mem_eigenspace_iff hU.isComplexLinear ω u).1 hu
  -- A vector of the eigenspace that is orthogonal to `e` is orthogonal to itself.
  have hself (v : H) (hv : v ∈ U.eigenspace hU.isComplexLinear ω) (hev : ⟪e, v⟫_ℂ = 0) : v = 0 :=
    inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal (𝕜 := ℂ) hv (h v hev ω))
  rcases eq_or_ne ω 0 with rfl | hω
  · refine ⟨⟪e, u⟫_ℂ, sub_eq_zero.1 (hself _ ?_ ?_)⟩
    · refine (U.mem_eigenspace_iff hU.isComplexLinear 0 _).2 fun t ↦ ?_
      rw [map_sub, hU.map_smul, hUe, hu' t]
      simp
    · rw [inner_sub_right, inner_smul_right, he, mul_one, sub_self]
  · -- At the time `π / ω` the group acts on `u` by `-1`, and it fixes `e`.
    refine ⟨0, (hself u hu ?_).trans (zero_smul ℂ e).symm⟩
    have hneg : U (Real.pi / ω) u = -u := by
      rw [hu', show (ω * (Real.pi / ω : ℝ) * Complex.I : ℂ) = Real.pi * Complex.I by
        push_cast; field_simp [Complex.ofReal_ne_zero.2 hω], Complex.exp_pi_mul_I, neg_one_smul]
    have hinv := hU.inner_map_map (Real.pi / ω) e u
    rw [hUe, hneg, inner_neg_right] at hinv
    linear_combination (-1 / 2 : ℂ) * hinv

end Hilbert

/-! ### The spectral criterion -/

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-- For a real flow, weak mixing means that every function of integral `0` is orthogonal to every
eigenspace of the Koopman group. -/
private theorem weakMixingVAdd_real_iff_forall_mem_orthogonal :
    WeakMixingVAdd ℝ X μ ↔ ∀ f : Lp ℂ 2 μ, ∫ x, f x ∂μ = 0 → ∀ ω : ℝ,
      f ∈ ((koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top).eigenspace
        (koopmanGroup_isUnitary μ ℂ).isComplexLinear ω)ᗮ := by
  -- Koopman eigenvectors are eigenfunctions of frequency `ω / 2π`.
  have heig {ω : ℝ} {u : Lp ℂ 2 μ} (hu : u ∈ (koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top).eigenspace
      (koopmanGroup_isUnitary μ ℂ).isComplexLinear ω) (t : ℝ) : (fun x ↦ u (t +ᵥ x)) =ᵐ[μ]
        fun x ↦ Complex.exp (2 * Real.pi * (ω / (2 * Real.pi) : ℝ) * t * Complex.I) * u x := by
    filter_upwards [(mem_eigenspace_koopmanGroup_iff ω u).1 hu t] with x hx
    rw [hx]
    congr 2
    push_cast
    field_simp
  rw [weakMixingVAdd_real_iff_isWeaklyMixing]
  refine ⟨fun h f hf ω ↦ (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h.exists_ae_eq_const_of_eigenfunction (Lp.aestronglyMeasurable u) (heig hu)
    obtain rfl : u = Lp.const 2 μ c := Lp.ext (hc.trans (Lp.coeFn_const 2 μ c).symm)
    refine (L2.inner_const_left c f).trans ?_
    rw [hf, inner_zero_right]
  · refine Measure.isWeaklyMixing_iff_tendsto_average_norm_inner_koopmanGroup.2 fun f g ↦ ?_
    have he : ⟪Lp.const 2 μ (1 : ℂ), Lp.const 2 μ (1 : ℂ)⟫_ℂ = 1 := by
      rw [L2.inner_const_left, integral_congr_ae (Lp.coeFn_const 2 μ (1 : ℂ))]
      simp
    have hfix := koopmanGroup_const μ ℂ 2 ENNReal.ofNat_ne_top 1
    have hU := koopmanGroup_isUnitary μ ℂ
    have hlim := hU.tendsto_average_norm_inner_sub_of_forall_mem_eigenspace he hfix
      (exists_eq_smul_of_forall_mem_orthogonal hU he hfix fun v hv ↦ h v (by
        have := (L2.inner_const_left (𝕜 := ℂ) (1 : ℂ) v).symm.trans hv
        simpa using this)) f g
    refine hlim.congr fun T ↦ ?_
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h₁ : ⟪Lp.const 2 μ (1 : ℂ), f⟫_ℂ = ∫ x, f x ∂μ :=
      (L2.inner_const_left (𝕜 := ℂ) (1 : ℂ) f).trans (by simp)
    have h₂ : ⟪g, Lp.const 2 μ (1 : ℂ)⟫_ℂ = starRingEnd ℂ (∫ x, g x ∂μ) :=
      (L2.inner_const_right (𝕜 := ℂ) (1 : ℂ) g).trans (by simp)
    exact congrArg₂ (fun a b : ℂ ↦ ‖⟪g, koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top t f⟫_ℂ - a * b‖)
      h₁ h₂

/-- **The spectral criterion for weak mixing of real flows.** A jointly measurable action of `ℝ`
preserving a probability measure is weakly mixing exactly when every `f` in complex `L²(μ)` of
integral `0` has an atomless spectral measure: a finite measure `σ` on `ℝ` with
`∫ exp (2πitξ) dσ(ξ) = ⟪f, U_t f⟫` for the Koopman group `U_t f = f ∘ ((-t) +ᵥ ·)`. -/
theorem weakMixingVAdd_real_iff_exists_atomless_spectralMeasure :
    WeakMixingVAdd ℝ X μ ↔ ∀ f : Lp ℂ 2 μ, ∫ x, f x ∂μ = 0 →
      ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
        (∀ t : ℝ, ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * t * ξ) ∂σ =
          ⟪f, Lp.compMeasurePreservingₗᵢ ℂ (fun x : X ↦ (-t) +ᵥ x)
            (measurePreserving_vadd (-t) μ) f⟫_ℂ) ∧
        ∀ ξ : ℝ, σ {ξ} = 0 := by
  refine weakMixingVAdd_real_iff_forall_mem_orthogonal.trans (forall₂_congr fun f _ ↦ ?_)
  refine (exists_atomless_iff_forall_mem_orthogonal (koopmanGroup_isUnitary μ ℂ) f).symm.trans ?_
  have happly (t : ℝ) : koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top (-t) f =
      Lp.compMeasurePreservingₗᵢ ℂ (fun x : X ↦ (-t) +ᵥ x) (measurePreserving_vadd (-t) μ) f :=
    koopmanGroup_apply μ ℂ 2 ENNReal.ofNat_ne_top (-t) f
  exact exists_congr fun σ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun t ↦
    Eq.congr_right (congrArg (fun g : Lp ℂ 2 μ ↦ ⟪f, g⟫_ℂ) (happly t))

end TauCeti
