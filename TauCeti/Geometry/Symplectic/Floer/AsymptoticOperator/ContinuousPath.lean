/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.SpectralFlow
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.IndexLocalization
import TauCeti.Analysis.Sobolev.Circle.LinearODE.SelfAdjoint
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
  (`ContinuousLinearMap.exists_pos_forall_exists_mem_Ioo_isInvertible_ofReal_smul_sub`).
* **Short intervals.** Over `[p, q]` of length less than `δ`, the spectral flow around the
  rectangle `(ε, μ) ↦ A_μ - ε ι`, `ε ∈ [0, c]`, vanishes
  (`TauCeti.domainSpectralFlow_add_domainSpectralFlow_eq_add`), and its top side `A_μ - c ι` is
  invertible. So the spectral flow of `A` over `[p, q]` is the difference of the spectral flows of
  the weight shifts at `p` and at `q`. On the symplectic side, the propagators of `S μ - c J₀`
  along `[p, q]` have return maps without fixed vectors, so their Conley–Zehnder index does not
  change (`TauCeti.SymplecticForm.conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq`).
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
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq`), it is read along the segment
from `S₋` to `S₊`, and the telescoping runs on the index itself. Write `[μ₁, c₁; μ₂, c₂]` for the
index of a path of shifted operators from `A_{μ₁} - c₁ ι` to `A_{μ₂} - c₂ ι` along the segment
between the two pairs of parameter and shift. It is additive under catenation at invertible
operators (`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_add`), it vanishes over
`[p, q]` at a shift `c` admissible along `[p, q]`
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_zero_of_forall_isInvertible`), and
between two shifts of one operator it is the Conley–Zehnder difference of the shifted propagators
(`TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub`). So
`[a, 0; μ, c μ] - CZ(Ψ_{μ, c μ})`, for admissible shifts `c μ`, is unchanged over short intervals,
as above.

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

/-! ### The shifted propagators of one loop -/

section Loop

variable {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}

/-- The field `S_t - c J₀` is continuous on the real line. -/
private theorem continuous_shift (S : C(AddCircle (1 : ℝ), F →L[ℝ] F)) (c : ℝ) :
    Continuous fun r : ℝ ↦ S r - c • J₀ :=
  (AddCircle.continuous_comp_coe S).sub continuous_const

/-- The propagator of `ζ' = (S_t - c J₀) ζ` on `[0, 1]`, a path from the identity. -/
private def shiftPropagator (S : C(AddCircle (1 : ℝ), F →L[ℝ] F)) (c : ℝ) :
    Path (1 : F →L[ℝ] F) (dysonSeriesLeft (fun r : ℝ ↦ S r - c • J₀) 1) where
  toFun t := dysonSeriesLeft (fun r : ℝ ↦ S r - c • J₀) t
  continuous_toFun := (continuous_dysonSeriesLeft (continuous_shift S c)).comp continuous_subtypeVal
  source' := by simp [dysonSeriesLeft_zero]
  target' := by simp

/-- The shifted propagator at time `t` is the Dyson series of the field `S_t - c J₀`. -/
private theorem shiftPropagator_apply (S : C(AddCircle (1 : ℝ), F →L[ℝ] F)) (c : ℝ)
    (t : unitInterval) :
    shiftPropagator S c t = dysonSeriesLeft (fun r : ℝ ↦ S r - c • J₀) t :=
  (rfl)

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

/-- **Short intervals.** If `A_μ - c ι` is invertible for every `μ ∈ [p, q]`, with `c ≥ 0`, the
spectral flow of `A` over `[p, q]` is the spectral flow of the weight shifts of `A_p` from `0` to
`c` minus that of `A_q`: the spectral flow around the rectangle `(ε, μ) ↦ A_μ - ε ι` vanishes, and
its side at `ε = c` has none. -/
private theorem domainSpectralFlow_eq_sub_of_forall_isInvertible (hSc : Continuous S)
    (hS : ∀ μ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0) {p q c : ℝ} (hpq : p ≤ q)
    (hc : 0 ≤ c)
    (hinv : ∀ μ ∈ Icc p q, (I • CircleSobolev.loopOperator 1 (S μ) - c • ι).IsInvertible) :
    domainSpectralFlow ι (fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ)) p q =
      domainSpectralFlow ι (fun ε ↦ I • CircleSobolev.loopOperator 1 (S p) - ε • ι) 0 c -
        domainSpectralFlow ι (fun ε ↦ I • CircleSobolev.loopOperator 1 (S q) - ε • ι) 0 c := by
  have hι : IsCompactOperator ι := CircleSobolev.isCompactOperator_inclusion zero_lt_one
  have hrect := domainSpectralFlow_add_domainSpectralFlow_eq_add hι
    (G := fun ε μ ↦ I • CircleSobolev.loopOperator 1 (S μ) - ε • ι) hpq hc (by fun_prop)
    (fun ε _ μ _ ↦ inner_I_smul_loopOperator_sub_smul_comm (hS μ) ε)
    (fun ε _ μ _ ↦ exists_isInvertible_smul_sub_I_smul_loopOperator_sub_smul (hS μ) ε)
  simp only [zero_smul, sub_zero] at hrect
  rw [domainSpectralFlow_eq_zero_of_forall_isInvertible hι hpq (by fun_prop)
    (fun μ _ ↦ inner_I_smul_loopOperator_sub_smul_comm (hS μ) c) hinv, add_zero] at hrect
  omega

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
  have hAc : Continuous fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ) :=
    ((CircleSobolev.continuous_loopOperator 1).comp hSc).const_smul I
  -- Shifts in `(0, 1)` admissible within a uniform radius `δ` of every parameter.
  obtain ⟨δ, hδ, hloc⟩ :=
    ContinuousLinearMap.exists_pos_forall_exists_mem_Ioo_isInvertible_ofReal_smul_sub hι
      isCompact_Icc hAc.continuousOn
      (fun μ _ ↦ CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator 1 (hS μ))
      (p := 0) (q := 1) zero_lt_one
  choose! c hc hinv using hloc
  have hadm {p : ℝ} (hp : p ∈ Icc a b) {μ : ℝ} (hμ : μ ∈ Icc a b) (hμp : dist μ p < δ) :
      (I • CircleSobolev.loopOperator 1 (S μ) - c p • ι).IsInvertible :=
    ContinuousLinearMap.isInvertible_sub_comm.1 (by simpa using hinv p hp μ hμ hμp)
  have hself {μ : ℝ} (hμ : μ ∈ Icc a b) := hadm hμ hμ (by simpa using hδ)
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
      fun μ hμ ↦ hadm hp (Icc_subset_Icc hap hqb hμ) (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hμ.1])]
        linarith [hμ.2])
    have hcat := congrArg ((↑) : ℤ → ℝ) (domainSpectralFlow_add_adjacent_intervals hι hap hpq
      hAc.continuousOn (fun μ _ ↦ CircleSobolev.real_inner_I_smul_loopOperator_comm 1 _ (hS μ))
      fun μ _ ↦ CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator 1 (hS μ))
    have hshort := congrArg ((↑) : ℤ → ℝ)
      (domainSpectralFlow_eq_sub_of_forall_isInvertible hSc hS hpq (hc p hp).1.le hpq')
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

/-! ### The index of paths of shifted asymptotic operators -/

section Index

variable {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)}

/-- Along a path `S` of loops with limits at both ends, the asymptotic operators
`A(s) = i (d/dt - S(s))` differ from the asymptotic operator of a fixed loop `S'` by operators
bounded through the inclusion `ι`, uniformly in `s`: the difference is the multiplication by
`-i (S(s) - S')`. -/
theorem exists_forall_norm_I_smul_loopOperator_sub_apply_le (hS : Continuous S)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hbot : Tendsto S atBot (𝓝 Sm))
    (htop : Tendsto S atTop (𝓝 Sp)) (S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)) :
    ∃ c, ∀ s x, ‖(I • CircleSobolev.loopOperator 1 (S s) -
      I • CircleSobolev.loopOperator 1 S') x‖ ≤ c * ‖ι x‖ := by
  obtain ⟨M, hM⟩ :=
    exists_forall_norm_le_of_tendsto (F := C(AddCircle (1 : ℝ), F →L[ℝ] F)) hS hbot htop
  refine ⟨M + ‖S'‖, fun s x ↦ ?_⟩
  rw [sub_apply, smul_apply, smul_apply, ← smul_sub, norm_smul, Complex.norm_I, one_mul,
    ContinuousLinearMap.coe_restrictScalars']
  refine (CircleSobolev.norm_loopOperator_apply_sub_loopOperator_apply_le 1 _ _ x).trans ?_
  gcongr
  exact (norm_sub_le (S s) S').trans (by linarith [hM s])

/-- Shifts of asymptotic operators of two loops differ by an operator bounded through `ι`: the
difference of `A_T - c ι` and `A_T' - c' ι` is the multiplication by `-i (T - T')` minus
`(c - c') ι`. -/
private theorem norm_sub_apply_le (T T' : C(AddCircle (1 : ℝ), F →L[ℝ] F)) (c c' : ℝ)
    (x : CircleSobolev 1 F) :
    ‖((I • CircleSobolev.loopOperator 1 T - c • ι) -
        (I • CircleSobolev.loopOperator 1 T' - c' • ι)) x‖ ≤ (‖T - T'‖ + |c - c'|) * ‖ι x‖ := by
  have h : ((I • CircleSobolev.loopOperator 1 T - c • ι) -
      (I • CircleSobolev.loopOperator 1 T' - c' • ι)) x =
        I • (CircleSobolev.loopOperator 1 T x - CircleSobolev.loopOperator 1 T' x) -
          (c - c') • ι x := by
    simp only [sub_apply, smul_apply, smul_sub, sub_smul, ContinuousLinearMap.coe_restrictScalars']
    abel
  rw [h, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_I, one_mul]
    simpa using CircleSobolev.norm_loopOperator_apply_sub_loopOperator_apply_le 1 T T' x
  · rw [norm_smul, Real.norm_eq_abs]

/-- The path of shifted asymptotic operators `A_{μ(s)} - c(s) ι` along the reparametrized segment
`(μ(s), c(s)) = (μ₁, c₁) + ψ(s) ((μ₂, c₂) - (μ₁, c₁))` of parameters and shifts, where `ψ` is
`Real.smoothTransition`. It is `A_{μ₁} - c₁ ι` for `s ≤ 0` and `A_{μ₂} - c₂ ι` for `s ≥ 1`. -/
private def segmentFamily (S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)) (μ₁ c₁ μ₂ c₂ s : ℝ) :
    CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F :=
  I • CircleSobolev.loopOperator 1 (S (μ₁ + Real.smoothTransition s * (μ₂ - μ₁))) -
    (c₁ + Real.smoothTransition s * (c₂ - c₁)) • ι

private theorem continuous_segmentFamily (hSc : Continuous S) (μ₁ c₁ μ₂ c₂ : ℝ) :
    Continuous (segmentFamily S μ₁ c₁ μ₂ c₂) :=
  (((CircleSobolev.continuous_loopOperator 1).comp (hSc.comp (continuous_const.add
    (Real.smoothTransition.continuous.mul continuous_const)))).const_smul I).sub
    ((continuous_const.add (Real.smoothTransition.continuous.mul continuous_const)).smul
      continuous_const)

private theorem tendsto_segmentFamily_atBot (μ₁ c₁ μ₂ c₂ : ℝ) :
    Tendsto (segmentFamily S μ₁ c₁ μ₂ c₂) atBot
      (𝓝 (I • CircleSobolev.loopOperator 1 (S μ₁) - c₁ • ι)) :=
  tendsto_const_nhds.congr' <| (eventually_le_atBot 0).mono fun s hs ↦ by
    simp [segmentFamily, Real.smoothTransition.zero_of_nonpos hs]

private theorem tendsto_segmentFamily_atTop (μ₁ c₁ μ₂ c₂ : ℝ) :
    Tendsto (segmentFamily S μ₁ c₁ μ₂ c₂) atTop
      (𝓝 (I • CircleSobolev.loopOperator 1 (S μ₂) - c₂ • ι)) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun s hs ↦ by
    simp [segmentFamily, Real.smoothTransition.one_of_one_le hs]

private theorem memLp_segmentFamily (hSc : Continuous S) (μ₁ c₁ μ₂ c₂ : ℝ) :
    MemLp (segmentFamily S μ₁ c₁ μ₂ c₂) ∞ μ₀ := by
  obtain ⟨M, hM⟩ := exists_forall_norm_le_of_tendsto (continuous_segmentFamily hSc μ₁ c₁ μ₂ c₂)
    (tendsto_segmentFamily_atBot μ₁ c₁ μ₂ c₂) (tendsto_segmentFamily_atTop μ₁ c₁ μ₂ c₂)
  exact memLp_top_of_bound (continuous_segmentFamily hSc μ₁ c₁ μ₂ c₂).aestronglyMeasurable M
    (ae_of_all _ hM)

/-- Along the segment family, the difference from its limit at `∞` is bounded through `ι`,
uniformly in `s`. -/
private theorem exists_forall_norm_segmentFamily_sub_apply_le (hSc : Continuous S)
    (μ₁ c₁ μ₂ c₂ : ℝ) : ∃ C, ∀ s x,
      ‖(segmentFamily S μ₁ c₁ μ₂ c₂ s - (I • CircleSobolev.loopOperator 1 (S μ₂) - c₂ • ι)) x‖ ≤
        C * ‖ι x‖ := by
  have hc : Continuous fun s ↦ S (μ₁ + Real.smoothTransition s * (μ₂ - μ₁)) :=
    hSc.comp (continuous_const.add (Real.smoothTransition.continuous.mul continuous_const))
  obtain ⟨M, hM⟩ := exists_forall_norm_le_of_tendsto (F := C(AddCircle (1 : ℝ), F →L[ℝ] F))
    (Aminus := S μ₁) (Aplus := S μ₂) hc
    (tendsto_const_nhds.congr' <| (eventually_le_atBot 0).mono fun s hs ↦ by
      simp [Real.smoothTransition.zero_of_nonpos hs])
    (tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun s hs ↦ by
      simp [Real.smoothTransition.one_of_one_le hs])
  refine ⟨M + ‖S μ₂‖ + |c₁ - c₂|, fun s x ↦ (norm_sub_apply_le _ _ _ _ x).trans ?_⟩
  have hβ₀ := Real.smoothTransition.nonneg s
  have hβ₁ := Real.smoothTransition.le_one s
  have hcs : |c₁ + Real.smoothTransition s * (c₂ - c₁) - c₂| ≤ |c₁ - c₂| := by
    rw [show c₁ + Real.smoothTransition s * (c₂ - c₁) - c₂ =
      (1 - Real.smoothTransition s) * (c₁ - c₂) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hβ₁)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have h₁ := norm_sub_le (S (μ₁ + Real.smoothTransition s * (μ₂ - μ₁))) (S μ₂)
  have h₂ := hM s
  gcongr
  linarith

/-- The index of the trajectory operator of the segment family. -/
private def segmentIndex (hSc : Continuous S) (μ₁ c₁ μ₂ c₂ : ℝ) : ℤ :=
  (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι
    ((memLp_segmentFamily hSc μ₁ c₁ μ₂ c₂).toLp _)).index

/-- **Catenation of segment families.** If the shifted asymptotic operators at `(a₀, c₀)`,
`(a₁, c₁)` and `(a₂, c₂)` are invertible, the index from the first to the third is the sum of the
indices from the first to the second and from the second to the third. -/
private theorem segmentIndex_add_segmentIndex (hSc : Continuous S)
    (hS : ∀ μ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0) {a₀ c₀ a₁ c₁ a₂ c₂ : ℝ}
    (h₀ : (I • CircleSobolev.loopOperator 1 (S a₀) - c₀ • ι).IsInvertible)
    (h₁ : (I • CircleSobolev.loopOperator 1 (S a₁) - c₁ • ι).IsInvertible)
    (h₂ : (I • CircleSobolev.loopOperator 1 (S a₂) - c₂ • ι).IsInvertible) :
    segmentIndex hSc a₀ c₀ a₁ c₁ + segmentIndex hSc a₁ c₁ a₂ c₂ =
      segmentIndex hSc a₀ c₀ a₂ c₂ := by
  have hc (b₁ d₁ b₂ d₂ : ℝ) (T : ℝ) : ∃ C, ∀ᵐ s ∂volume, s ∈ Set.Ioo (-T) T → ∀ x,
      ‖(segmentFamily S b₁ d₁ b₂ d₂ s - (I • CircleSobolev.loopOperator 1 (S b₂) - d₂ • ι)) x‖ ≤
        C * ‖ι x‖ := by
    obtain ⟨C, hC⟩ := exists_forall_norm_segmentFamily_sub_apply_le hSc b₁ d₁ b₂ d₂
    exact ⟨C, ae_of_all _ fun s _ x ↦ hC s x⟩
  exact (WeakDerivStep.index_familyDomainTrajectoryOperator_eq_add
    (CircleSobolev.isCompactOperator_inclusion zero_lt_one)
    (inner_I_smul_loopOperator_sub_smul_comm (hS a₀) c₀) h₀
    (inner_I_smul_loopOperator_sub_smul_comm (hS a₁) c₁) h₁
    (inner_I_smul_loopOperator_sub_smul_comm (hS a₂) c₂) h₂
    ⟨_, norm_sub_apply_le (S a₁) (S a₂) c₁ c₂⟩
    (memLp_segmentFamily hSc a₀ c₀ a₁ c₁).coeFn_toLp (tendsto_segmentFamily_atBot _ _ _ _)
    (tendsto_segmentFamily_atTop _ _ _ _) (hc a₀ c₀ a₁ c₁)
    (memLp_segmentFamily hSc a₁ c₁ a₂ c₂).coeFn_toLp (tendsto_segmentFamily_atBot _ _ _ _)
    (tendsto_segmentFamily_atTop _ _ _ _) (hc a₁ c₁ a₂ c₂)
    (memLp_segmentFamily hSc a₀ c₀ a₂ c₂).coeFn_toLp (tendsto_segmentFamily_atBot _ _ _ _)
    (tendsto_segmentFamily_atTop _ _ _ _) (hc a₀ c₀ a₂ c₂)).symm

/-- **Invertible pieces.** If `A_μ - c ι` is invertible for every `μ ∈ [p, q]`, the segment
family from `(p, c)` to `(q, c)` has index zero. -/
private theorem segmentIndex_eq_zero (hSc : Continuous S)
    (hS : ∀ μ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0) {p q c : ℝ} (hpq : p ≤ q)
    (hinv : ∀ μ ∈ Set.Icc p q, (I • CircleSobolev.loopOperator 1 (S μ) - c • ι).IsInvertible) :
    segmentIndex hSc p c q c = 0 := by
  obtain ⟨C, hC⟩ := exists_forall_norm_segmentFamily_sub_apply_le hSc p c q c
  refine WeakDerivStep.index_familyDomainTrajectoryOperator_eq_zero_of_forall_isInvertible
    (CircleSobolev.isCompactOperator_inclusion zero_lt_one) (continuous_segmentFamily hSc p c q c)
    (fun s ↦ ?_) (fun s ↦ ?_) (hinv p ⟨le_rfl, hpq⟩) (hinv q ⟨hpq, le_rfl⟩)
    (memLp_segmentFamily hSc p c q c).coeFn_toLp (tendsto_segmentFamily_atBot _ _ _ _)
    (tendsto_segmentFamily_atTop _ _ _ _) fun _ ↦ ⟨C, ae_of_all _ fun s _ x ↦ hC s x⟩
  · simpa [segmentFamily] using
      inner_I_smul_loopOperator_sub_smul_comm (hS (p + Real.smoothTransition s * (q - p))) c
  · have hβ₀ := Real.smoothTransition.nonneg s
    have hβ₁ := Real.smoothTransition.le_one s
    simpa [segmentFamily] using hinv _ ⟨by nlinarith, by nlinarith⟩

/-- **Shift pieces.** Between two invertible shifts of one asymptotic operator, the segment family
has index the difference of the Conley–Zehnder indices of the shifted propagators. -/
private theorem segmentIndex_eq_shiftConleyZehnderIndex_sub (hSc : Continuous S)
    (hS : ∀ μ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0) {μ c₁ c₂ : ℝ}
    (h₁ : (I • CircleSobolev.loopOperator 1 (S μ) - c₁ • ι).IsInvertible)
    (h₂ : (I • CircleSobolev.loopOperator 1 (S μ) - c₂ • ι).IsInvertible) :
    (segmentIndex hSc μ c₁ μ c₂ : ℝ) =
      shiftConleyZehnderIndex (S μ) (hS μ) c₂ - shiftConleyZehnderIndex (S μ) (hS μ) c₁ := by
  unfold segmentIndex shiftConleyZehnderIndex
  exact index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub (hS μ)
    (lam := fun s ↦ c₁ + Real.smoothTransition s * (c₂ - c₁))
    (continuous_const.add (Real.smoothTransition.continuous.mul continuous_const))
    (tendsto_const_nhds.congr' <| (eventually_le_atBot 0).mono fun s hs ↦ by
      simp [Real.smoothTransition.zero_of_nonpos hs])
    (tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun s hs ↦ by
      simp [Real.smoothTransition.one_of_one_le hs]) h₁ h₂ _
    ((memLp_segmentFamily hSc μ c₁ μ c₂).coeFn_toLp.mono fun s hs ↦ by
      rw [hs]
      simp [segmentFamily])
    (shiftPropagator (S μ) c₁) (shiftPropagator (S μ) c₂) (shiftPropagator_apply_apply (hS μ) c₁)
    (shiftPropagator_apply_apply (hS μ) c₂) (shiftPropagator_apply _ _)
    (shiftPropagator_apply _ _)

/-- The index of the segment family between two invertible asymptotic operators of a continuous
family `S` of infinitesimally symplectic loops is the difference of the Conley–Zehnder indices of
the propagators at its ends. -/
private theorem segmentIndex_eq_shiftConleyZehnderIndex_sub_zero (hSc : Continuous S)
    (hS : ∀ μ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0) {a b : ℝ} (hab : a ≤ b)
    (ha : (I • CircleSobolev.loopOperator 1 (S a)).IsInvertible)
    (hb : (I • CircleSobolev.loopOperator 1 (S b)).IsInvertible) :
    (segmentIndex hSc a 0 b 0 : ℝ) =
      shiftConleyZehnderIndex (S b) (hS b) 0 - shiftConleyZehnderIndex (S a) (hS a) 0 := by
  have hι : IsCompactOperator ι := CircleSobolev.isCompactOperator_inclusion zero_lt_one
  have hAc : Continuous fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ) :=
    ((CircleSobolev.continuous_loopOperator 1).comp hSc).const_smul I
  -- Shifts admissible within a uniform radius `δ` of every parameter.
  obtain ⟨δ, hδ, hloc⟩ :=
    ContinuousLinearMap.exists_pos_forall_exists_mem_Ioo_isInvertible_ofReal_smul_sub
      hι isCompact_Icc hAc.continuousOn
      (fun μ _ ↦ CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator 1 (hS μ))
      (p := 0) (q := 1) zero_lt_one
  choose! c _ hinv using hloc
  have hadm {p : ℝ} (hp : p ∈ Set.Icc a b) {μ : ℝ} (hμ : μ ∈ Set.Icc a b) (hμp : dist μ p < δ) :
      (I • CircleSobolev.loopOperator 1 (S μ) - c p • ι).IsInvertible :=
    ContinuousLinearMap.isInvertible_sub_comm.1 (by simpa using hinv p hp μ hμ hμp)
  have hself {μ : ℝ} (hμ : μ ∈ Set.Icc a b) := hadm hμ hμ (by simpa using hδ)
  have ha₀ : (I • CircleSobolev.loopOperator 1 (S a) - (0 : ℝ) • ι).IsInvertible := by simpa
  have hb₀ : (I • CircleSobolev.loopOperator 1 (S b) - (0 : ℝ) • ι).IsInvertible := by simpa
  have hA : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hB : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  -- `Φ μ` is the index from `A_a` to the admissible shift `A_μ - c μ ι`, minus the index of the
  -- shifted propagator at `μ`. It does not change over short intervals.
  set Φ : ℝ → ℝ := fun μ ↦
    (segmentIndex hSc a 0 μ (c μ) : ℝ) - shiftConleyZehnderIndex (S μ) (hS μ) (c μ) with hΦ
  have key := apply_eq_of_forall_sub_lt (f := Φ) hab hδ fun p q hap hpq hqb hlt ↦ by
    have hp : p ∈ Set.Icc a b := ⟨hap, hpq.trans hqb⟩
    have hq : q ∈ Set.Icc a b := ⟨hap.trans hpq, hqb⟩
    -- The shift `c p` is admissible along `[p, q]`.
    have hpq' : ∀ μ ∈ Set.Icc p q,
        (I • CircleSobolev.loopOperator 1 (S μ) - c p • ι).IsInvertible :=
      fun μ hμ ↦ hadm hp (Set.Icc_subset_Icc hap hqb hμ) (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hμ.1])]
        linarith [hμ.2])
    -- From `A_a` to `A_q - c q ι` through `A_p - c p ι` and `A_q - c p ι`.
    have h₁ := congrArg ((↑) : ℤ → ℝ) (segmentIndex_add_segmentIndex hSc hS ha₀ (hself hp)
      (hself hq))
    have h₂ := congrArg ((↑) : ℤ → ℝ) (segmentIndex_add_segmentIndex hSc hS (hself hp)
      (hpq' q ⟨hpq, le_rfl⟩) (hself hq))
    have h₃ := segmentIndex_eq_zero hSc hS hpq hpq'
    have h₄ := segmentIndex_eq_shiftConleyZehnderIndex_sub hSc hS (hpq' q ⟨hpq, le_rfl⟩)
      (hself hq)
    have h₅ := shiftConleyZehnderIndex_eq_of_forall_isInvertible hSc hS hpq hpq'
    push_cast at h₁ h₂
    simp only [hΦ, ← h₁, ← h₂, h₃, Int.cast_zero, h₄, h₅]
    ring
  -- At the ends the shift starts from the invertible operator itself.
  have ha' := segmentIndex_eq_shiftConleyZehnderIndex_sub hSc hS ha₀ (hself hA)
  have hb' := segmentIndex_eq_shiftConleyZehnderIndex_sub hSc hS (hself hB) hb₀
  have hcat := congrArg ((↑) : ℤ → ℝ) (segmentIndex_add_segmentIndex hSc hS ha₀ (hself hB) hb₀)
  push_cast at hcat
  simp only [hΦ] at key
  linarith

end Index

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
  have hinv {μ : ℝ} (h : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 :
      F →L[ℝ] F) : F →ₗ[ℝ] F) 1) : (I • CircleSobolev.loopOperator 1 (S μ)).IsInvertible := by
    have := (isInvertible_I_smul_loopOperator_sub_smul_iff (S := S μ) 0).2
      (by simpa [End.hasEigenvalue_iff] using h)
    simpa using this
  have hcz {μ : ℝ} (hμ : S' μ = S μ) {B : F →L[ℝ] F} (Ψ : Path 1 B)
      (hΨ : ∀ t u v, imInnerSymplecticForm F (Ψ t u) (Ψ t v) = imInnerSymplecticForm F u v)
      (hΨf : ∀ t : unitInterval, Ψ t = dysonSeriesLeft (fun r : ℝ ↦ S μ r) t) :
      shiftConleyZehnderIndex (S' μ) (hS's μ) 0 =
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ :=
    (imInnerSymplecticForm F).conleyZehnderIndex_congr _ Ψ _ fun t ↦ by
      rw [hΨf]
      simp [shiftPropagator, hμ]
  have key := domainSpectralFlow_eq_shiftConleyZehnderIndex_sub hS'c hS's hab
    (by rw [hS'a]; exact hinv ha) (by rw [hS'b]; exact hinv hb)
  rw [hcz hS'a Ψ₀ hΨ₀ h₀, hcz hS'b Ψ₁ hΨ₁ h₁,
    domainSpectralFlow_congr (B := fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ)) fun μ hμ ↦ by
      simp [hS', projIcc_of_mem hab hμ]] at key
  exact key

omit [FiniteDimensional ℂ F] in
/-- The segment between two loops of infinitesimally symplectic maps for `ω₀ = Im ⟪·, ·⟫`
consists of such loops. -/
private theorem im_inner_add_smul_sub_apply_add_eq_zero {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) (μ : ℝ) (t : AddCircle (1 : ℝ))
    (v w : F) :
    (⟪(Sm + μ • (Sp - Sm)) t v, w⟫_ℂ).im + (⟪v, (Sm + μ • (Sp - Sm)) t w⟫_ℂ).im = 0 := by
  have hm := hSm t v w
  have hp := hSp t v w
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    add_apply, smul_apply, sub_apply, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul] at hm hp ⊢
  linear_combination (1 - μ) * hm + μ * hp

/-- The trajectory operator of a path from `A₋ = J₀ (d/dt - S₋)` to `A₊ = J₀ (d/dt - S₊)`, both
invertible, has the index of the segment family of any continuous family `T` of infinitesimally
symplectic loops with `T 0 = S₋` and `T 1 = S₊`: the index depends only on the limits. -/
private theorem index_familyDomainTrajectoryOperator_eq_segmentIndex (hSc : Continuous S)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hbot : Tendsto S atBot (𝓝 Sm))
    (htop : Tendsto S atTop (𝓝 Sp))
    {T : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hTc : Continuous T)
    (hTs : ∀ μ t v w, (⟪T μ t v, w⟫_ℂ).im + (⟪v, T μ t w⟫_ℂ).im = 0) (hT0 : T 0 = Sm)
    (hT1 : T 1 = Sp) (hm : (I • CircleSobolev.loopOperator 1 Sm).IsInvertible)
    (hp : (I • CircleSobolev.loopOperator 1 Sp).IsInvertible)
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s)) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index =
      segmentIndex hTc 0 0 1 0 := by
  have hlim {l : Filter ℝ} {T' : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (h : Tendsto S l (𝓝 T')) :
      Tendsto (fun s ↦ I • CircleSobolev.loopOperator 1 (S s)) l
        (𝓝 (I • CircleSobolev.loopOperator 1 T')) :=
    (((CircleSobolev.continuous_loopOperator 1).tendsto T').comp h).const_smul I
  have hsymm {μ : ℝ} {T' : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hμ : T μ = T') :=
    by simpa [hμ] using inner_I_smul_loopOperator_sub_smul_comm (hTs μ) 0
  obtain ⟨c, hc⟩ := exists_forall_norm_I_smul_loopOperator_sub_apply_le hSc hbot htop Sp
  obtain ⟨C, hC⟩ := exists_forall_norm_segmentFamily_sub_apply_le hTc 0 0 1 0
  have hbot' := tendsto_segmentFamily_atBot (S := T) 0 0 1 0
  have htop' := tendsto_segmentFamily_atTop (S := T) 0 0 1 0
  simp only [hT0, hT1, zero_smul, sub_zero] at hbot' htop' hC
  exact WeakDerivStep.index_familyDomainTrajectoryOperator_eq
    (CircleSobolev.isCompactOperator_inclusion zero_lt_one) (hsymm hT0) hm (hsymm hT1) hp hAL
    (hlim hbot) (hlim htop) (fun _ ↦ ⟨c, ae_of_all _ fun s _ x ↦ hc s x⟩)
    (memLp_segmentFamily hTc 0 0 1 0).coeFn_toLp hbot' htop'
    (fun _ ↦ ⟨C, ae_of_all _ fun s _ x ↦ hC s x⟩)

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
  -- Read the index along the segment `T μ = S₋ + μ (S₊ - S₋)` of loops.
  set T : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F) := fun μ ↦ Sm + μ • (Sp - Sm) with hT
  have hTc : Continuous T := continuous_const.add (continuous_id.smul continuous_const)
  have hTs := im_inner_add_smul_sub_apply_add_eq_zero hSm hSp
  have hT0 : T 0 = Sm := ContinuousMap.ext fun t ↦ by simp [hT]
  have hT1 : T 1 = Sp := ContinuousMap.ext fun t ↦ by simp [hT]
  -- Invertibility of the end operators is the absence of fixed vectors of the return maps.
  have hinv {T' : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (h : ¬ End.HasEigenvalue
      ((dysonSeriesLeft (fun r : ℝ ↦ T' r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) :
      (I • CircleSobolev.loopOperator 1 T').IsInvertible := by
    have := (isInvertible_I_smul_loopOperator_sub_smul_iff (S := T') 0).2
      (by simpa [End.hasEigenvalue_iff] using h)
    simpa using this
  have hcz {μ : ℝ} {T' : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hμ : T μ = T') {B : F →L[ℝ] F}
      (Ψ : Path 1 B)
      (hΨ : ∀ t u v, imInnerSymplecticForm F (Ψ t u) (Ψ t v) = imInnerSymplecticForm F u v)
      (hΨf : ∀ t : unitInterval, Ψ t = dysonSeriesLeft (fun r : ℝ ↦ T' r) t) :
      shiftConleyZehnderIndex (T μ) (hTs μ) 0 =
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ :=
    (imInnerSymplecticForm F).conleyZehnderIndex_congr _ Ψ _ fun t ↦ by
      rw [hΨf]
      simp [shiftPropagator, hμ]
  have key := segmentIndex_eq_shiftConleyZehnderIndex_sub_zero hTc hTs zero_le_one
    (by rw [hT0]; exact hinv hm) (by rw [hT1]; exact hinv hp)
  rw [hcz hT0 Ψ₀ hΨ₀ h₀, hcz hT1 Ψ₁ hΨ₁ h₁] at key
  rw [index_familyDomainTrajectoryOperator_eq_segmentIndex hSc hbot htop hTc hTs hT0 hT1
    (hinv hm) (hinv hp) hAL, key]

end TauCeti.Floer
