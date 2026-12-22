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
import TauCeti.Analysis.Semigroups.Group.SpectralMeasure.Basic
import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Koopman
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Weak mixing of real flows and spectral measures

Let `ℝ` act jointly measurably on `X`, preserving a probability measure `μ`. For `f ∈ L²(μ; ℂ)` the
spectral measure of `f` is the finite measure `σ_f` on `ℝ` with
`⟪f, f ∘ ((-t) +ᵥ ·)⟫ = ∫ exp (2πitξ) dσ_f(ξ)` for every `t`. This file proves that the flow is
weakly mixing exactly when `σ_f` vanishes on singletons for every `f` with `∫ f dμ = 0`
(`TauCeti.weakMixingVAdd_real_iff_exists_spectralMeasure_nullSingletonClass`).

The mass of `σ_f` at `ξ` is the squared norm of the projection of `f` onto the eigenspace of the
Koopman group `U_t f = f ∘ (t +ᵥ ·)` (`TauCeti.koopmanGroup`) at angular frequency `-2πξ`, whose
elements satisfy `f (t +ᵥ x) = exp (-2πiξt) f x`. So `σ_f` vanishes on singletons exactly when `f`
is orthogonal to every eigenfunction. For a weakly mixing flow the eigenfunctions are the constants,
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

/-- In the normalization `⟪v, U_{-t} v⟫ = ∫ exp (2πitξ) dσ(ξ)`, the vector `v` has a spectral
measure vanishing on singletons exactly when it is orthogonal to every eigenspace of the unitary
group. This rescales `IsUnitary.nullSingletonClass_iff_forall_mem_orthogonal`. -/
private theorem exists_nullSingletonClass_iff_forall_mem_orthogonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : StronglyContinuousGroup H}
    (hU : U.IsUnitary) (v : H) :
    (∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
      (∀ t : ℝ, ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * t * ξ) ∂σ = ⟪v, U (-t) v⟫_ℂ) ∧
        NullSingletonClass σ) ↔
      ∀ ω : ℝ, v ∈ (U.eigenspace hU.isComplexLinear ω)ᗮ := by
  have hπ : -(2 * Real.pi) ≠ 0 := neg_ne_zero.2 (by positivity)
  -- Rescaling the frequencies by a nonzero factor preserves vanishing on singletons.
  have hmap (σ : Measure ℝ) [NullSingletonClass σ] {c : ℝ} (hc : c ≠ 0) :
      NullSingletonClass (σ.map (c * ·)) :=
    Measure.nullSingletonClass_map_of_injective (by fun_prop) (mul_right_injective₀ hc)
  -- The integral in the statement is a characteristic function.
  have hchar (σ : Measure ℝ) (t : ℝ) :
      ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * t * ξ) ∂σ = charFun σ (2 * Real.pi * t) := by
    rw [charFun_apply_real]
    congr! 3 with ξ
    push_cast
    ring
  constructor
  · rintro ⟨σ, _, hσ, _⟩
    have := hmap σ hπ
    refine (hU.nullSingletonClass_iff_forall_mem_orthogonal v
      (σ := σ.map (-(2 * Real.pi) * ·)) fun t ↦ ?_).1 this
    rw [charFun_map_mul, neg_mul_comm, ← hchar, hσ, neg_neg]
  · intro hv
    obtain ⟨σ, ⟨_, hσ⟩, -⟩ := hU.existsUnique_spectralMeasure v
    have := (hU.nullSingletonClass_iff_forall_mem_orthogonal v hσ).2 hv
    refine ⟨σ.map ((-(2 * Real.pi))⁻¹ * ·), inferInstance, fun t ↦ ?_, hmap σ (inv_ne_zero hπ)⟩
    rw [hchar, charFun_map_mul, hσ]
    congr 3
    field_simp

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-- For a real flow, weak mixing means that every function of integral `0` is orthogonal to every
eigenspace of the Koopman group. -/
private theorem weakMixingVAdd_real_iff_forall_mem_orthogonal :
    WeakMixingVAdd ℝ X μ ↔ ∀ f : Lp ℂ 2 μ, ∫ x, f x ∂μ = 0 → ∀ ω : ℝ,
      f ∈ ((koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top).eigenspace
        (koopmanGroup_isUnitary μ ℂ).isComplexLinear ω)ᗮ := by
  rw [weakMixingVAdd_real_iff_isWeaklyMixing]
  refine ⟨fun h f hf ω ↦ (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_, fun h ↦
    Measure.isWeaklyMixing_of_forall_mem_eigenspace_koopmanGroup fun ω u hu ↦
      (koopmanGroup_isUnitary μ ℂ).exists_eq_smul_of_mem_eigenspace
        (koopmanGroup_const μ ℂ 2 ENNReal.ofNat_ne_top 1)
        (fun v hv ↦ h v ((L2.inner_const_one v).symm.trans hv)) hu⟩
  obtain ⟨c, hc⟩ := h.exists_ae_eq_const_of_eigenfunction (Lp.aestronglyMeasurable u)
    (ae_eq_of_mem_eigenspace_koopmanGroup hu)
  obtain rfl : u = Lp.const 2 μ c := Lp.ext (hc.trans (Lp.coeFn_const 2 μ c).symm)
  exact (L2.inner_const_left c f).trans (by rw [hf, inner_zero_right])

/-- **The spectral criterion for weak mixing of real flows.** A jointly measurable action of `ℝ`
preserving a probability measure is weakly mixing exactly when every `f` in complex `L²(μ)` of
integral `0` has a spectral measure vanishing on singletons: a finite measure `σ` on `ℝ` with
`∫ exp (2πitξ) dσ(ξ) = ⟪f, f ∘ ((-t) +ᵥ ·)⟫` for every `t`, where `f ∘ ((-t) +ᵥ ·)` is `U_{-t} f`
for the Koopman group `U` (`TauCeti.koopmanGroup`). -/
theorem weakMixingVAdd_real_iff_exists_spectralMeasure_nullSingletonClass :
    WeakMixingVAdd ℝ X μ ↔ ∀ f : Lp ℂ 2 μ, ∫ x, f x ∂μ = 0 →
      ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
        (∀ t : ℝ, ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * t * ξ) ∂σ =
          ⟪f, Lp.compMeasurePreservingₗᵢ ℂ (fun x : X ↦ (-t) +ᵥ x)
            (measurePreserving_vadd (-t) μ) f⟫_ℂ) ∧
        NullSingletonClass σ := by
  refine weakMixingVAdd_real_iff_forall_mem_orthogonal.trans (forall₂_congr fun f _ ↦ ?_)
  refine (exists_nullSingletonClass_iff_forall_mem_orthogonal
    (koopmanGroup_isUnitary μ ℂ) f).symm.trans ?_
  have happly (t : ℝ) : koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top (-t) f =
      Lp.compMeasurePreservingₗᵢ ℂ (fun x : X ↦ (-t) +ᵥ x) (measurePreserving_vadd (-t) μ) f :=
    koopmanGroup_apply μ ℂ 2 ENNReal.ofNat_ne_top (-t) f
  exact exists_congr fun σ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun t ↦
    Eq.congr_right (congrArg (fun g : Lp ℂ 2 μ ↦ ⟪f, g⟫_ℂ) (happly t))

end TauCeti
