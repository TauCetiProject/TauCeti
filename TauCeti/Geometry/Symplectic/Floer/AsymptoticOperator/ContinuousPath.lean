/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.SpectralFlow
public import TauCeti.Analysis.ODE.DysonSeries.Path
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.ContinuousPath
import TauCeti.Analysis.Sobolev.Circle.LinearODE.SelfAdjoint
import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.LocallyConstant.Preconnected

/-!
# The spectral flow and the index of a continuous path of asymptotic operators

Let `F` be a finite-dimensional complex inner product space, such as `ℂⁿ`, with its symplectic
form `ω₀ = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) and its complex structure `J₀ = i`, and
let `S μ` be a family of loops of period one of infinitesimally symplectic real-linear maps of `F`,
continuous in the parameter `μ ∈ [a, b]`. The asymptotic operators

`A_μ = J₀ (d/dt - S μ t) : H¹(S¹, F) → H⁰(S¹, F)`,

the operators `I • CircleSobolev.loopOperator 1 (S μ)`, are symmetric through the compact
inclusion `ι : H¹ → H⁰`. If the return maps `Ψ_a(1)` and `Ψ_b(1)` of the propagators
`Ψ_μ = TauCeti.dysonSeriesLeft (S μ)` have no fixed vector, the spectral flow of `A` from `a` to
`b` is the Conley–Zehnder difference `CZ(Ψ_b) - CZ(Ψ_a)`
(`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex_sub`).

This is the identification of the spectral flow with the Conley–Zehnder index of Robbin and
Salamon, for every continuous path of asymptotic operators. The linearized Floer operator along a
cylinder, read in a unitary trivialization, has asymptotic operators of this kind that depend only
continuously on the parameter and have no reason to cross the eigenvalue `0` regularly, so the
regular-crossing formula (`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_finsum`) does not
apply to them directly; the statement here does.

The proof reduces the path to the weight shifts `A_μ - c ι`, whose spectral flow is already a
Conley–Zehnder difference
(`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`).

* **Locally admissible shifts.** By compactness there is `δ > 0` such that near every parameter
  `p` some shift `c ∈ (0, 1)` keeps `A_μ - c ι` invertible for all `μ` within `δ` of `p`
  (`ContinuousLinearMap.exists_pos_exists_forall_mem_Ioo_isInvertible_sub_smul`).
* **Short intervals.** Over `[p, q]` of length less than `δ`, the spectral flow around the
  rectangle `(ε, μ) ↦ A_μ - ε ι`, `ε ∈ [0, c]`, vanishes, and its top side `A_μ - c ι` is
  invertible. So the spectral flow of `A` over `[p, q]` is the difference of the spectral flows
  of the weight shifts at `p` and at `q`
  (`TauCeti.domainSpectralFlow_eq_sub_of_forall_isInvertible_sub_smul`). On the symplectic side,
  the propagators of `S μ - c J₀` along `[p, q]` have return maps without fixed vectors, so their
  Conley–Zehnder index does not change
  (`TauCeti.SymplecticForm.conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq`).
* **Telescoping.** Both statements combine into a quantity of the parameter that is unchanged over
  short intervals, hence over `[a, b]` (`TauCeti.apply_eq_of_forall_sub_lt`); its values at the
  ends are the two sides of the formula.

**The index.** The same holds for the Fredholm index of the trajectory operator
`u ↦ (ι ∘ u)' + A(s) u` from `L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` to `L²(ℝ, H⁰(S¹, F))`
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`), the operator `∂s + J₀ (∂t - S(s, t))` on
the cylinder read on paths of loops. For a continuous path `S` from `S₋` at `-∞` to `S₊` at `∞`,
whose limits are infinitesimally symplectic with return maps without fixed vectors, its index is
`CZ(Ψ₊) - CZ(Ψ₋)`
(`TauCeti.Floer.index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub`).
Since the index depends only on the limits
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq`), it is read along the smooth
segment from `S₋` to `S₊`, whose loops are infinitesimally symplectic. There the index is the
spectral flow of the asymptotic operators
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`), which is the
Conley–Zehnder difference by the first statement.

## Main results

* `TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex_sub`: the spectral
  flow of a continuous path of asymptotic operators is the difference of the Conley–Zehnder
  indices of the propagators at its ends.
* `TauCeti.Floer.index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub`:
  the index of the trajectory operator of a path of asymptotic operators is the difference of the
  Conley–Zehnder indices of the propagators at its limits.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, Section 4 (the spectral flow of the operators `J₀ ∂_t + S` as the Maslov
  index of their fundamental solutions).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, Lecture 2 (the index of the linearized operator as a
  Conley–Zehnder difference).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Module Set Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti.Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

/-- The inclusion `H¹(S¹, F) → H⁰(S¹, F)` as a real-linear map. -/
local notation "ι" =>
  ContinuousLinearMap.restrictScalars ℝ (CircleSobolev.inclusion (E := F) zero_le_one)

local notation "μ₀" => (MeasureTheory.volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))

/-- The complex structure `J₀ = i` of `F` as a continuous real-linear map. -/
local notation "J₀" =>
  LinearMap.toContinuousLinearMap
    (AlmostComplexStructure.toLinearMap (AlmostComplexStructure.ofComplexModule F))

/-- For a continuous path `S` of real-linear maps of `F` that are infinitesimally symplectic for
`ω₀ = Im ⟪·, ·⟫`, every map of the propagator `TauCeti.propagatorPath` of `ζ' = S_t ζ` preserves
`ω₀`. This is `TauCeti.SymplecticForm.apply_propagatorPath_apply` for `ω₀`, with the hypothesis on
`S` written out in terms of the inner product. -/
theorem imInnerSymplecticForm_propagatorPath_apply {S : ℝ → F →L[ℝ] F} (hS : Continuous S)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (t : unitInterval) (v w : F) :
    imInnerSymplecticForm F (propagatorPath hS t v) (propagatorPath hS t w) =
      imInnerSymplecticForm F v w :=
  (imInnerSymplecticForm F).apply_propagatorPath_apply hS
    (fun t v w ↦ by simpa [imInnerSymplecticForm_apply] using hSω t v w) t v w

/-! ### The shifted propagators of one loop -/

section Loop

variable {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}

/-- The field `S_t - c J₀` is continuous on the real line. -/
private theorem continuous_shift (S : C(AddCircle (1 : ℝ), F →L[ℝ] F)) (c : ℝ) :
    Continuous fun r : ℝ ↦ S r - c • J₀ :=
  (AddCircle.continuous_comp_coe S).sub continuous_const

/-- The propagator of `ζ' = (S_t - c J₀) ζ` on `[0, 1]`, a path from the identity. -/
private def shiftPropagator (S : C(AddCircle (1 : ℝ), F →L[ℝ] F)) (c : ℝ) :
    Path (1 : F →L[ℝ] F) (dysonSeriesLeft (fun r : ℝ ↦ S r - c • J₀) 1) :=
  propagatorPath (continuous_shift S c)

/-- The shifted propagator at time `t` is the Dyson series of the field `S_t - c J₀`. -/
private theorem shiftPropagator_apply (S : C(AddCircle (1 : ℝ), F →L[ℝ] F)) (c : ℝ)
    (t : unitInterval) :
    shiftPropagator S c t = dysonSeriesLeft (fun r : ℝ ↦ S r - c • J₀) t :=
  propagatorPath_apply _ t

/-- The field `S_t - c J₀` is infinitesimally symplectic for `ω₀ = Im ⟪·, ·⟫`. -/
private theorem shift_skew (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (c r : ℝ)
    (u w : F) :
    imInnerSymplecticForm F ((S r - c • J₀) u) w +
      imInnerSymplecticForm F u ((S r - c • J₀) w) = 0 :=
  sub_smul_apply_add_apply_eq_zero imInnerSymplecticForm_compatible.invariant
    (fun v w ↦ by simpa [imInnerSymplecticForm_apply] using hS r v w) c u w

/-- The shifted propagator preserves `ω₀`. -/
private theorem shiftPropagator_apply_apply
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (c : ℝ) (t : unitInterval) (u v : F) :
    imInnerSymplecticForm F (shiftPropagator S c t u) (shiftPropagator S c t v) =
      imInnerSymplecticForm F u v := by
  simpa only [shiftPropagator_apply] using apply_dysonSeriesLeft_sub_smul_apply
    (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F) (AddCircle.continuous_comp_coe S)
    continuous_const (fun _ ↦ imInnerSymplecticForm_compatible.invariant)
    (fun r u w ↦ by simpa using hS r u w) c t u v

/-- The Conley–Zehnder index of the propagator of `ζ' = (S_t - c J₀) ζ` on `[0, 1]`. -/
private def shiftConleyZehnderIndex (S : C(AddCircle (1 : ℝ), F →L[ℝ] F))
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (c : ℝ) : ℝ :=
  (imInnerSymplecticForm F).conleyZehnderIndex (shiftPropagator S c)
    (shiftPropagator_apply_apply hS c)

/-- At shift `0`, the Conley–Zehnder index of the shifted propagator is that of any path of
symplectic maps that agrees with the propagator of `ζ' = S_t ζ` on `[0, 1]`. -/
private theorem shiftConleyZehnderIndex_zero_eq
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {B : F →L[ℝ] F} (Ψ : Path 1 B)
    (hΨ : ∀ t u v, imInnerSymplecticForm F (Ψ t u) (Ψ t v) = imInnerSymplecticForm F u v)
    (hΨf : ∀ t : unitInterval, Ψ t = dysonSeriesLeft (fun r : ℝ ↦ S r) t) :
    shiftConleyZehnderIndex S hS 0 = (imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ :=
  (imInnerSymplecticForm F).conleyZehnderIndex_congr _ Ψ _ fun t ↦ by
    rw [hΨf, shiftPropagator_apply]
    simp

/-- Every shift `A - t ι` of the asymptotic operator `A` of `S` has an invertible shift. -/
private theorem exists_isInvertible_smul_sub_I_smul_loopOperator_sub_smul
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (t : ℝ) :
    ∃ c : ℝ, (c • ι - (I • CircleSobolev.loopOperator 1 S - t • ι)).IsInvertible := by
  obtain ⟨c₀, h⟩ := CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator 1 hS
  exact exists_isInvertible_smul_sub_sub_smul (ContinuousLinearMap.isInvertible_sub_comm.1 h) t

/-- Every shift `A - ε ι` of the asymptotic operator `A` of `S` is symmetric through `ι`. -/
private theorem inner_I_smul_loopOperator_sub_smul_comm
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (ε : ℝ) (x y : CircleSobolev 1 F) :
    ⟪(I • CircleSobolev.loopOperator 1 S - ε • ι) x, ι y⟫_ℝ =
      ⟪ι x, (I • CircleSobolev.loopOperator 1 S - ε • ι) y⟫_ℝ :=
  inner_sub_smul_apply_comm (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 S hS) ε x y

/-- **Weight shifts of one asymptotic operator.** For invertible shifts `A - c₁ ι` and `A - c₂ ι`
with `c₁, c₂ ≥ 0`, the spectral flows of the weight shifts from `0` to `c₂` and to `c₁` differ by
the difference of the Conley–Zehnder indices of the shifted propagators. -/
private theorem domainSpectralFlow_sub_domainSpectralFlow_eq_shiftConleyZehnderIndex_sub
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁)
    (h₂ : 0 ≤ c₂) (hc₁ : (I • CircleSobolev.loopOperator 1 S - c₁ • ι).IsInvertible)
    (hc₂ : (I • CircleSobolev.loopOperator 1 S - c₂ • ι).IsInvertible) :
    ((domainSpectralFlow ι (fun ε ↦ I • CircleSobolev.loopOperator 1 S - ε • ι) 0 c₂ -
        domainSpectralFlow ι (fun ε ↦ I • CircleSobolev.loopOperator 1 S - ε • ι) 0 c₁ : ℤ) :
          ℝ) =
      shiftConleyZehnderIndex S hS c₂ - shiftConleyZehnderIndex S hS c₁ := by
  have hι : IsCompactOperator ι := CircleSobolev.isCompactOperator_inclusion zero_lt_one
  -- Between two invertible shifts the spectral flow is the Conley–Zehnder difference, and the
  -- spectral flow from `0` splits at the smaller shift.
  have key {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂)
      (hi₁ : (I • CircleSobolev.loopOperator 1 S - d₁ • ι).IsInvertible)
      (hi₂ : (I • CircleSobolev.loopOperator 1 S - d₂ • ι).IsInvertible) :
      ((domainSpectralFlow ι (fun ε ↦ I • CircleSobolev.loopOperator 1 S - ε • ι) 0 d₂ -
          domainSpectralFlow ι (fun ε ↦ I • CircleSobolev.loopOperator 1 S - ε • ι) 0 d₁ : ℤ) :
            ℝ) =
        shiftConleyZehnderIndex S hS d₂ - shiftConleyZehnderIndex S hS d₁ := by
    rw [domainSpectralFlow_add_adjacent_intervals hι hd₁ hd (by fun_prop)
      (fun t _ ↦ inner_I_smul_loopOperator_sub_smul_comm hS t)
      (fun t _ ↦ exists_isInvertible_smul_sub_I_smul_loopOperator_sub_smul hS t),
      add_sub_cancel_left]
    exact domainSpectralFlow_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub hS hd hi₁ hi₂
      _ _ _ _ (shiftPropagator_apply _ _) (shiftPropagator_apply _ _)
  rcases le_total c₁ c₂ with h | h
  · exact key h₁ h hc₁ hc₂
  · have := key h₂ h hc₂ hc₁
    push_cast at this ⊢
    linarith

end Loop

/-! ### Paths of loops -/

section Path

variable {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)}

/-- **The index along invertible shifts.** If `A_μ - c ι` is invertible for every `μ ∈ [p, q]`,
the propagators of `S μ - c J₀` at `p` and at `q` have the same Conley–Zehnder index. -/
private theorem shiftConleyZehnderIndex_eq_of_forall_isInvertible (hSc : Continuous S)
    (hS : ∀ μ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0) {p q c : ℝ} (hpq : p ≤ q)
    (hinv : ∀ μ ∈ Icc p q, (I • CircleSobolev.loopOperator 1 (S μ) - c • ι).IsInvertible) :
    shiftConleyZehnderIndex (S p) (hS p) c = shiftConleyZehnderIndex (S q) (hS q) c := by
  -- The square of propagators along `[p, q]` reduces the difference to the index of the path of
  -- return maps, none of which has a fixed vector.
  obtain ⟨R, hR, hRf, h⟩ := exists_conleyZehnderIndex_sub_conleyZehnderIndex_eq
    (ω := imInnerSymplecticForm F) (p := fun ν r ↦ S ν r - c • J₀)
    ((AddCircle.continuous_uncurry_apply_coe hSc).sub continuous_const) hpq
    (fun ν _ r ↦ shift_skew (hS ν) c r) (shiftPropagator (S p) c) (shiftPropagator (S q) c)
    (shiftPropagator_apply_apply (hS p) c) (shiftPropagator_apply_apply (hS q) c)
    (shiftPropagator_apply _ _) (shiftPropagator_apply _ _)
  have hzero : (imInnerSymplecticForm F).conleyZehnderIndex R hR = 0 := by
    refine (imInnerSymplecticForm F).conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq R hR
      (k := 0) fun s ↦ ?_
    have hs : p + s * (q - p) ∈ Icc p q :=
      ⟨by nlinarith [unitInterval.nonneg s], by nlinarith [unitInterval.le_one s]⟩
    rw [hRf s, (isInvertible_I_smul_loopOperator_sub_smul_iff c).1 (hinv _ hs), finrank_bot]
  unfold shiftConleyZehnderIndex
  linarith

/-- The spectral flow of a continuous path of asymptotic operators, everywhere infinitesimally
symplectic and invertible at the ends, as the difference of the Conley–Zehnder indices of the
propagators at the ends. -/
private theorem domainSpectralFlow_eq_shiftConleyZehnderIndex_sub (hSc : Continuous S)
    (hS : ∀ μ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0) {a b : ℝ} (hab : a ≤ b)
    (ha : (I • CircleSobolev.loopOperator 1 (S a)).IsInvertible)
    (hb : (I • CircleSobolev.loopOperator 1 (S b)).IsInvertible) :
    (domainSpectralFlow ι (fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ)) a b : ℝ) =
      shiftConleyZehnderIndex (S b) (hS b) 0 - shiftConleyZehnderIndex (S a) (hS a) 0 := by
  have hι : IsCompactOperator ι := CircleSobolev.isCompactOperator_inclusion zero_lt_one
  have hAc := CircleSobolev.continuous_I_smul_loopOperator 1 hSc
  have hsymm (μ : ℝ) := CircleSobolev.real_inner_I_smul_loopOperator_comm 1 _ (hS μ)
  have h₀ (μ : ℝ) :=
    CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator 1 (hS μ)
  -- Shifts in `(0, 1)` admissible within a uniform radius `δ` of every parameter.
  obtain ⟨δ, hδ, c, hc, hadm⟩ :=
    ContinuousLinearMap.exists_pos_exists_forall_mem_Ioo_isInvertible_sub_smul hι isCompact_Icc
      hAc.continuousOn (fun μ (_ : μ ∈ Icc a b) ↦ h₀ μ) zero_lt_one
  have hself {μ : ℝ} (hμ : μ ∈ Icc a b) := hadm μ hμ μ hμ (by simpa using hδ)
  -- `Φ μ` is the spectral flow of `A` up to `μ`, followed by the weight shifts at `μ` up to the
  -- admissible shift `c μ`, minus the index of the shifted propagator at `μ`. It does not change
  -- over short intervals.
  set Φ : ℝ → ℝ := fun μ ↦
    (domainSpectralFlow ι (fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ)) a μ : ℝ) +
      domainSpectralFlow ι (fun ε ↦ I • CircleSobolev.loopOperator 1 (S μ) - ε • ι) 0 (c μ) -
        shiftConleyZehnderIndex (S μ) (hS μ) (c μ) with hΦ
  have key := apply_eq_of_forall_sub_lt (f := Φ) hab hδ fun p q hap hpq hqb hlt ↦ by
    have hp : p ∈ Icc a b := ⟨hap, hpq.trans hqb⟩
    have hq : q ∈ Icc a b := ⟨hap.trans hpq, hqb⟩
    -- The shift `c p` is admissible along `[p, q]`.
    have hpq' : ∀ μ ∈ Icc p q, (I • CircleSobolev.loopOperator 1 (S μ) - c p • ι).IsInvertible :=
      fun μ hμ ↦ hadm p hp μ (Icc_subset_Icc hap hqb hμ) (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hμ.1])]
        linarith [hμ.2])
    have hcat := congrArg ((↑) : ℤ → ℝ) (domainSpectralFlow_add_adjacent_intervals hι hap hpq
      hAc.continuousOn (fun μ _ ↦ hsymm μ) fun μ _ ↦ h₀ μ)
    have hshort := congrArg ((↑) : ℤ → ℝ) (domainSpectralFlow_eq_sub_of_forall_isInvertible_sub_smul
      hι hpq (hc p hp).1.le hAc.continuousOn (fun μ _ ↦ hsymm μ) hpq')
    have hvq := domainSpectralFlow_sub_domainSpectralFlow_eq_shiftConleyZehnderIndex_sub (hS q)
      (hc p hp).1.le (hc q hq).1.le (hpq' q ⟨hpq, le_rfl⟩) (hself hq)
    have hcz := shiftConleyZehnderIndex_eq_of_forall_isInvertible hSc hS hpq hpq'
    push_cast at hcat hshort hvq
    simp only [hΦ, hcat]
    linarith
  -- At the invertible ends the weight shifts start at an invertible shift.
  have hend {μ : ℝ} (hμ : μ ∈ Icc a b)
      (h : (I • CircleSobolev.loopOperator 1 (S μ)).IsInvertible) :=
    domainSpectralFlow_sub_domainSpectralFlow_eq_shiftConleyZehnderIndex_sub (hS μ) le_rfl
      (hc μ hμ).1.le (by simpa using h) (hself hμ)
  have ha' := hend ⟨le_rfl, hab⟩ ha
  have hb' := hend ⟨hab, le_rfl⟩ hb
  simp only [hΦ, domainSpectralFlow_self, Int.cast_zero, zero_add, sub_zero] at key ha' hb'
  linarith

end Path

/-- **The spectral flow of the asymptotic operators is a Conley–Zehnder difference.** Let `S` be a
family of loops of period one of infinitesimally symplectic maps for `ω₀ = Im ⟪·, ·⟫`, continuous
on `[a, b]`, with asymptotic operators `A_μ = J₀ (d/dt - S μ)`, and such that the return maps of
the propagators of `ζ' = S a t ζ` and `ζ' = S b t ζ` have no fixed vector. Let `Ψ₀` and `Ψ₁` be
these propagators on `[0, 1]`, paths of linear symplectic maps from the identity. Then the spectral
flow of `A` from `a` to `b` is `CZ(Ψ₁) - CZ(Ψ₀)`. -/
theorem domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex_sub
    {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {a b : ℝ}
    (hS : ∀ μ ∈ Icc a b, ∀ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0)
    (hSc : ContinuousOn S (Icc a b)) (hab : a ≤ b)
    (ha : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S a r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hb : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S b r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (h₀ : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r : ℝ ↦ S a r) t)
    (h₁ : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r : ℝ ↦ S b r) t) :
    (domainSpectralFlow ι (fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ)) a b : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ := by
  -- Extend `S` from `[a, b]` to a continuous family on the whole line.
  set S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F) := fun μ ↦ S (projIcc a b hab μ) with hS'
  have hS'c : Continuous S' :=
    hSc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun μ ↦ Subtype.mem _
  have hS's (μ : ℝ) := hS _ (projIcc a b hab μ).property
  have hS'a : S' a = S a := by simp [hS', projIcc_left]
  have hS'b : S' b = S b := by simp [hS', projIcc_right]
  -- Invertibility of the end operators is the absence of fixed vectors of the return maps.
  have key := domainSpectralFlow_eq_shiftConleyZehnderIndex_sub hS'c hS's hab
    (by rw [hS'a]; exact isInvertible_I_smul_loopOperator_iff_not_hasEigenvalue.2 ha)
    (by rw [hS'b]; exact isInvertible_I_smul_loopOperator_iff_not_hasEigenvalue.2 hb)
  rw [shiftConleyZehnderIndex_zero_eq (hS's a) Ψ₀ hΨ₀ fun t ↦ by simp [h₀, projIcc_left],
    shiftConleyZehnderIndex_zero_eq (hS's b) Ψ₁ hΨ₁ fun t ↦ by simp [h₁, projIcc_right],
    domainSpectralFlow_congr (B := fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ)) fun μ hμ ↦ by
      simp [hS', projIcc_of_mem hab hμ]] at key
  exact key

/-- **The index of a path of asymptotic operators is a Conley–Zehnder difference.** Let `S` be a
continuous path of loops of period one of real-linear maps of `F`, converging to `S₋` at `-∞` and
to `S₊` at `∞`, where `S₋` and `S₊` are loops of infinitesimally symplectic maps for
`ω₀ = Im ⟪·, ·⟫` such that the return maps of the propagators of `ζ' = S±_t ζ` have no fixed
vector. Let `Ψ₋` and `Ψ₊` be these propagators on
`[0, 1]`, paths of linear symplectic maps from the identity. Then the trajectory operator
`u ↦ (ι ∘ u)' + A(s) u` of the asymptotic operators `A(s) = J₀ (d/dt - S(s))`, from
`L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` to `L²(ℝ, H⁰(S¹, F))`, has index
`CZ(Ψ₊) - CZ(Ψ₋)`. -/
theorem index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub
    {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hSc : Continuous S)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hbot : Tendsto S atBot (𝓝 Sm))
    (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0)
    (hm : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hp : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s))
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (h₀ : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r : ℝ ↦ Sm r) t)
    (h₁ : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r : ℝ ↦ Sp r) t) :
    ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ := by
  have hι : IsCompactOperator ι := CircleSobolev.isCompactOperator_inclusion zero_lt_one
  -- The index depends only on the limits, so it is read along the smooth segment `T` from `S₋` to
  -- `S₊`, whose loops are infinitesimally symplectic.
  set T : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F) := smoothSegmentPath Sm Sp with hT
  have hTc : Continuous T := continuous_smoothSegmentPath Sm Sp
  have hTbot : Tendsto T atBot (𝓝 Sm) := tendsto_smoothSegmentPath_atBot Sm Sp
  have hTtop : Tendsto T atTop (𝓝 Sp) := tendsto_smoothSegmentPath_atTop Sm Sp
  have hTs (μ : ℝ) : ∀ t v w, (⟪T μ t v, w⟫_ℂ).im + (⟪v, T μ t w⟫_ℂ).im = 0 := by
    rw [hT, smoothSegmentPath_def]
    exact CircleSobolev.im_inner_add_smul_sub_apply_add_eq_zero 1 Sm hSm hSp _
  have hT0 : T 0 = Sm := smoothSegmentPath_of_nonpos Sm Sp le_rfl
  have hT1 : T 1 = Sp := smoothSegmentPath_of_one_le Sm Sp le_rfl
  -- Invertibility of the end operators is the absence of fixed vectors of the return maps.
  have hinvm := isInvertible_I_smul_loopOperator_iff_not_hasEigenvalue.2 hm
  have hinvp := isInvertible_I_smul_loopOperator_iff_not_hasEigenvalue.2 hp
  have hInv (s : ℝ) (hs : s ∉ Ioo (0 : ℝ) 1) :
      (I • CircleSobolev.loopOperator 1 (T s)).IsInvertible := by
    rcases not_and_or.1 hs with h | h
    · rwa [hT, smoothSegmentPath_of_nonpos Sm Sp (not_lt.1 h)]
    · rwa [hT, smoothSegmentPath_of_one_le Sm Sp (not_lt.1 h)]
  have hTm := (CircleSobolev.continuous_I_smul_loopOperator 1 hTc).memLp_top_of_tendsto
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hTbot)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hTtop) μ₀
  have hTb := CircleSobolev.forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le 1 hTc hTbot
    hTtop Sp
  -- The index along `T` is the spectral flow of its asymptotic operators over `[0, 1]`.
  rw [WeakDerivStep.index_familyDomainTrajectoryOperator_eq hι
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sm hSm) hinvm
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sp hSp) hinvp hAL
      (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
      (CircleSobolev.tendsto_I_smul_loopOperator 1 htop)
      (CircleSobolev.forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le 1 hSc hbot htop Sp)
      hTm.coeFn_toLp (CircleSobolev.tendsto_I_smul_loopOperator 1 hTbot)
      (CircleSobolev.tendsto_I_smul_loopOperator 1 hTtop) hTb,
    WeakDerivStep.index_familyDomainTrajectoryOperator_eq_domainSpectralFlow hι
      (CircleSobolev.continuous_I_smul_loopOperator 1 hTc)
      (fun s ↦ CircleSobolev.real_inner_I_smul_loopOperator_comm 1 _ (hTs s))
      (fun s ↦ CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator 1 (hTs s))
      hinvm hinvp hTm.coeFn_toLp (CircleSobolev.tendsto_I_smul_loopOperator 1 hTbot)
      (CircleSobolev.tendsto_I_smul_loopOperator 1 hTtop) hTb zero_le_one hInv]
  exact domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex_sub (fun μ _ ↦ hTs μ)
    hTc.continuousOn zero_le_one (by rwa [hT0]) (by rwa [hT1]) Ψ₀ Ψ₁ hΨ₀ hΨ₁
    (fun t ↦ by rw [hT0]; exact h₀ t) (fun t ↦ by rw [hT1]; exact h₁ t)

end TauCeti.Floer
