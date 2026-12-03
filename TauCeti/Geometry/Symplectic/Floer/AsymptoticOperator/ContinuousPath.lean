/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.SpectralFlow
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.Sobolev.Circle.LinearODE.SelfAdjoint
import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.LocallyConstant.Preconnected

/-!
# The spectral flow of a continuous path of asymptotic operators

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

## Main results

* `TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex_sub`: the spectral
  flow of a continuous path of asymptotic operators is the difference of the Conley–Zehnder
  indices of the propagators at its ends.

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

open Complex Function Module Set
open scoped InnerProductSpace

namespace TauCeti.Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

/-- The inclusion `H¹(S¹, F) → H⁰(S¹, F)` as a real-linear map. -/
local notation "ι" =>
  ContinuousLinearMap.restrictScalars ℝ (CircleSobolev.inclusion (E := F) zero_le_one)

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
  have hB (u w : F) : (imInnerSymplecticForm F).toBilinForm.toContinuousBilinearMap u w =
      imInnerSymplecticForm F u w :=
    LinearMap.toContinuousBilinearMap_apply _ _ _
  simpa only [shiftPropagator_apply, hB] using
    apply_dysonSeriesLeft_apply_dysonSeriesLeft (continuous_shift S c)
    (imInnerSymplecticForm F).toBilinForm.toContinuousBilinearMap
    (fun r u w ↦ by simpa only [hB] using shift_skew hS c r u w) t u v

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

end TauCeti.Floer
