/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Topology.ContinuousMap.Algebra

/-!
# Differentiating resolvent integrals

The spectrum of an element and those of all its small perturbations admit a common
surrounding cycle in any open neighbourhood of the original spectrum. On a fixed cycle
avoiding the spectrum, differentiating the weighted resolvent integral inserts the
perturbation between two resolvents. The scalar weight may have jumps provided its
contour integrand is interval-integrable on each supporting curve.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Contour.Cycle

/-- In a complex normed algebra with summable geometric series, one cycle in `D` avoids
and winds once around the spectra of all elements near `A`, provided `D` is an open
neighbourhood of the spectrum of `A`. The cycle is null-homologous in `D`. -/
theorem exists_cycle_eventually_surrounding_spectrum {E : Type*} [NormedRing E]
    [NormedAlgebra ℂ E] [HasSummableGeomSeries E] (A : E) {D : Set ℂ}
    (hD : IsOpen D) (hA : spectrum ℂ A ⊆ D) :
    ∃ Γ : Cycle, Γ.IsNullHomologous D ∧ ∀ᶠ B in 𝓝 A, Γ.IsIn (D \ spectrum ℂ B) ∧
      ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z Γ = 1 := by
  obtain ⟨V, _, Γ, hv, hav, -, hsd, hd, hΓ, hn, hw, -⟩ :=
    (spectrum.isCompact (𝕜 := ℂ) A).exists_open_segments_cycle_windingNumber_eq_one.{0} hD hA
  refine ⟨Γ, hn, ?_⟩
  filter_upwards [(upperHemicontinuous_spectrum ℂ E).forall_isOpen A V hv hav] with B hb
  exact ⟨hΓ.mono fun _ hz => ⟨hsd hz, fun h => Set.disjoint_left.mp hd hz (hb h)⟩,
    fun z hz => hw z (hb hz)⟩

/-- Suppose the cycle avoids the spectrum of `a` and `t ↦ γ' t • f (γ t)` is
interval-integrable along each supporting curve. The derivative of the weighted
resolvent integral in direction `x` inserts `x` between two copies of the resolvent.
In an incomplete algebra both cycle integrals are zero. -/
theorem exists_hasFDerivAt_integral_smul_resolvent {E : Type*} [NormedRing E]
    [NormedAlgebra ℂ E] {a : E} {Γ : Cycle} {f : ℂ → ℂ}
    (hf : ∀ γ ∈ FreeAddCommGroup.support Γ,
      IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume γ.a γ.b)
    (ha : Γ.IsIn (resolventSet ℂ a)) :
    ∃ L : E →L[ℂ] E,
      HasFDerivAt (fun b => Cycle.integral (fun z => f z • resolvent b z) Γ) L a ∧
      ∀ x, L x = Cycle.integral (fun z => f z • (resolvent a z * x * resolvent a z)) Γ := by
  by_cases hE : CompleteSpace E
  case neg =>
    refine ⟨0, ?_, ?_⟩
    · simp only [integral_of_not_completeSpace hE]
      exact hasFDerivAt_const 0 a
    · intro x
      rw [integral_of_not_completeSpace hE, _root_.zero_apply]
  let := isCompact_iff_compactSpace.mp (Cycle.isCompact_trace Γ)
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_eq_integral_smul (E := E) hf
  let P : C(Cycle.trace Γ, E) := ⟨fun z => algebraMap ℂ E z, by fun_prop⟩
  let K : E →L[ℂ] C(Cycle.trace Γ, E) := ContinuousLinearMap.const ℂ _
  let Q (b : E) := P - K b
  have hQ (b : E) (z : Cycle.trace Γ) : Q b z = algebraMap ℂ E z - b := by
    simp [Q, P, K]
  have hu (b : E) (h : Cycle.trace Γ ⊆ resolventSet ℂ b) : IsUnit (Q b) := by
    refine (Q b).isUnit_iff_forall_isUnit.mpr fun z => ?_
    rw [hQ]
    exact spectrum.mem_resolventSet_iff.mp (h z.property)
  have he (b : E) (h : IsUnit (Q b)) (z : Cycle.trace Γ) :
      Ring.inverse (Q b) z = resolvent b (z : ℂ) := by
    rw [ContinuousMap.ringInverse_apply h, hQ, resolvent]
  have h := hu a (Cycle.isIn_iff.mp ha)
  have hq : HasFDerivAt Q (-K) a := K.hasFDerivAt.const_sub P
  have hd := T.hasFDerivAt.comp a (hq.ringInverse h)
  refine ⟨_, hd.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [(Cycle.isCompact_trace Γ).eventually_subset_resolventSet
      (Cycle.isIn_iff.mp ha)] with b hb
    exact (hT (resolvent b) _ (he b (hu b hb))).symm
  · intro x
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, mul_neg, neg_mul, neg_neg]
    apply hT (fun z => resolvent a z * x * resolvent a z)
    intro z
    rw [_root_.mul_apply, _root_.mul_apply, he a h]
    simp [K]

end TauCeti.Contour.Cycle
