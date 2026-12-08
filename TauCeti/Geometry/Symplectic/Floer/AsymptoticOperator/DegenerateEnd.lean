/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ContinuousPath
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis

/-!
# Exponential weights at degenerate ends

Let `F` be a finite-dimensional complex inner product space with its symplectic form
`ω₀ = Im ⟪·, ·⟫` and complex structure `J₀ = i`, and let `S` be a continuous path of loops of
period one of real-linear maps of `F`, from `S₋` at `-∞` to `S₊` at `∞`, where `S±` are loops of
infinitesimally symplectic maps. The linearized Floer operator along a cylinder, read in a unitary
trivialization, is the trajectory operator

`u ↦ (ι ∘ u)' + A(s) u`,  `A(s) = J₀ (d/dt - S(s))`,

from `L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` to `L²(ℝ, H⁰(S¹, F))`
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`). When the ends are nondegenerate, so that
the asymptotic operators `A± = J₀ (d/dt - S±)` are invertible, its index is `CZ(Ψ₊) - CZ(Ψ₋)`
(`TauCeti.Floer.index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub`). At a degenerate
end, where `A±` has a kernel, the unweighted operator is not Fredholm, and the operator is
realized instead on exponentially weighted spaces. Conjugating by a weight `e^w` with slope
`λ = w'` replaces `A(s)` by `A(s) - λ(s) ι`, which is the asymptotic operator of the loop
`S(s) - λ(s) J₀` (`TauCeti.CircleSobolev.I_smul_loopOperator_sub_smul_const_I`).

This file computes the index of these weighted realizations. All names below are in the namespace
`TauCeti.Floer`.

* **The weighted index.** If the slope `λ` tends to `c₋` at `-∞` and to `c₊` at `∞`, with
  `A± - c± ι` invertible, the index of `u ↦ (ι ∘ u)' + (A(s) - λ(s) ι) u` is
  `CZ(Ψ_{+, c₊}) - CZ(Ψ_{-, c₋})`, where `Ψ_{±, c}` is the propagator of
  `ζ' = (S±_t - c J₀) ζ` on `[0, 1]`
  (`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`).
  Writing `CZ(A - c)` for `CZ(Ψ_c)`, the index is `CZ(A₊ - c₊) - CZ(A₋ - c₋)`: the
  Conley–Zehnder indices of the two ends are read at the shifted asymptotic operators. The ends
  may be degenerate; only the shifted ends need to be invertible.
* **Decay and growth.** Every asymptotic operator has a spectral gap around `0`
  (`TauCeti.CircleSobolev.exists_pos_forall_isInvertible_I_smul_loopOperator_sub_smul`). For
  `ε > 0` inside the gaps of `A₋` and `A₊`, a decay weight `e^(ε |s|)` has slope tending to `-ε`
  at `-∞` and to `ε` at `∞`, and a growth weight `e^(-ε |s|)` the opposite. So the decay
  realization has index `CZ(A₊ - ε) - CZ(A₋ + ε)`, and the growth realization
  `CZ(A₊ + ε) - CZ(A₋ - ε)`. Imposing decay instead of growth lowers the index by the
  degeneracies of the two ends, the dimensions of the fixed spaces of the return maps `Ψ±(1)` of
  `ζ' = S±_t ζ` (`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank`); a
  nondegenerate end contributes `0`. The index does not change as the limits of the slope move
  without crossing an eigenvalue of the ends
  (`index_familyDomainTrajectoryOperator_sub_smul_eq_of_forall_isInvertible`), so neither index
  depends on the choice of `ε` in the gaps.

These are the index comparisons at degenerate ends of Lee's bifurcation analysis of Floer–Novikov
torsion. Put `ν(A) = c - CZ(A)` for a reference constant `c`, and `ind₊ = ν(A - ε)`,
`ind₋ = ν(A + ε)` at an end. The scalar crossing
(`conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank_eigenspace`) gives
`ind₊ - ind₋ = dim ker A`. The growth index is the upper relative index `ind₊(x₋) - ind₋(x₊)` of
the ends `x₋` at `-∞` and `x₊` at `∞`, and the decay index is `ind₋(x₋) - ind₊(x₊)`, the upper
relative index minus the degeneracies of the ends. In particular, if some end is degenerate, the
decay index is less than the growth index
(`index_familyDomainTrajectoryOperator_sub_smul_lt_index`), so when the upper relative index is at
most `1` the quotient by the free translation of the cylinder has negative expected dimension.
Turning this into the emptiness of a space of trajectories needs transversality, which is not part
of these statements.

## Main results

* `index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`:
  the index of the weighted trajectory operator is the Conley–Zehnder difference of the shifted
  ends.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_of_forall_isInvertible`: the weighted index
  does not depend on the weights within the spectral gaps of the ends.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank`: decay weights lower
  the index of growth weights by the degeneracies of the ends.
* `index_familyDomainTrajectoryOperator_sub_smul_lt_index`: if some end is degenerate, the decay
  index is less than the growth index.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §4.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, Lecture 2 (exponential weights at the ends).
* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), 409–447 (the index on weighted spaces
  changes only at the exceptional weights, by the dimension of the crossed asymptotic
  eigenspace).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6, and *II*, arXiv:math/0505013 (degenerate ends at birth–death
  points and the index bookkeeping of the bifurcation analysis).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Module Set Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti.Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The inclusion `H¹(S¹, F) → H⁰(S¹, F)` as a real-linear map. -/
local notation "ι" =>
  ContinuousLinearMap.restrictScalars ℝ (CircleSobolev.inclusion (E := F) zero_le_one)

local notation "μ₀" => (MeasureTheory.volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))

/-- The complex structure `J₀ = i` of `F` as a continuous real-linear map. -/
local notation "J₀" =>
  LinearMap.toContinuousLinearMap
    (AlmostComplexStructure.toLinearMap (AlmostComplexStructure.ofComplexModule F))

/-- The constant loop `J₀ = i • id`. -/
local notation "K₀" =>
  ContinuousMap.const (AddCircle (1 : ℝ)) (I • ContinuousLinearMap.id ℝ F)

/-- **The index of a weighted trajectory operator is the Conley–Zehnder difference of the shifted
ends.** Let `S` be a continuous path of loops of period one of real-linear maps of `F`, converging
to `S₋` at `-∞` and to `S₊` at `∞`, where `S±` are loops of infinitesimally symplectic maps for
`ω₀ = Im ⟪·, ·⟫`, and let `λ` be a continuous slope with limits `c₋` at `-∞` and `c₊` at `∞` at
which the shifts `A± - c± ι` of the asymptotic operators `A± = J₀ (d/dt - S±)` are invertible.
Then the trajectory operator `u ↦ (ι ∘ u)' + (A(s) - λ(s) ι) u` of `A(s) = J₀ (d/dt - S(s))` has
index `CZ(Ψ₊) - CZ(Ψ₋)`, where `Ψ±` are the propagators of `ζ' = (S±_t - c± J₀) ζ` on `[0, 1]`.

This is the index of the linearized Floer operator conjugated by a weight of slope `λ`; the ends
`A±` themselves may be degenerate. -/
theorem index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub
    {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hSc : Continuous S)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hbot : Tendsto S atBot (𝓝 Sm))
    (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0)
    {lam : ℝ → ℝ} (hlam : Continuous lam) {cbot ctop : ℝ}
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hm : (I • CircleSobolev.loopOperator 1 Sm - cbot • ι).IsInvertible)
    (hp : (I • CircleSobolev.loopOperator 1 Sp - ctop • ι).IsInvertible)
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (h₀ : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r : ℝ ↦ Sm r - cbot • J₀) t)
    (h₁ : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r : ℝ ↦ Sp r - ctop • J₀) t) :
    ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ := by
  -- The weighted operators are the asymptotic operators of the path of loops `S - λ K₀`.
  have hAL' : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s - lam s • K₀) :=
    hAL.mono fun s hs ↦ hs.trans (CircleSobolev.I_smul_loopOperator_sub_smul_const_I 1 _ _).symm
  -- Invertibility of the shifted ends is the absence of fixed vectors of their return maps.
  have hfix {S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {c : ℝ}
      (h : (I • CircleSobolev.loopOperator 1 S' - c • ι).IsInvertible) :
      ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ (S' - c • K₀) r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1 := by
    rw [← CircleSobolev.I_smul_loopOperator_sub_smul_const_I] at h
    exact isInvertible_I_smul_loopOperator_iff_not_hasEigenvalue.1 h
  exact index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub
    (hSc.sub (hlam.smul continuous_const)) (hbot.sub (hlbot.smul_const _))
    (htop.sub (hltop.smul_const _)) (CircleSobolev.im_inner_sub_smul_const_I_add_eq_zero 1 hSm cbot)
    (CircleSobolev.im_inner_sub_smul_const_I_add_eq_zero 1 hSp ctop) (hfix hm) (hfix hp) hAL' Ψ₀
    Ψ₁ hΨ₀ hΨ₁ (fun t ↦ by rw [h₀, coe_sub_smul_const_I]) (fun t ↦ by rw [h₁, coe_sub_smul_const_I])

section Weights

variable {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}

/-- The asymptotic operators of two loops differ by an operator bounded through `ι`. -/
private theorem exists_norm_sub_apply_le (Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)) :
    ∃ C, ∀ x : CircleSobolev 1 F,
      ‖(I • CircleSobolev.loopOperator 1 Sm - I • CircleSobolev.loopOperator 1 Sp) x‖ ≤
        C * ‖ι x‖ := by
  obtain ⟨C, hC⟩ := CircleSobolev.exists_forall_norm_I_smul_loopOperator_sub_apply_le 1
    (S := fun _ : ℝ ↦ Sm) continuous_const tendsto_const_nhds tendsto_const_nhds Sp
  exact ⟨C, fun x ↦ by rw [ContinuousLinearMap.coe_restrictScalars']; exact hC 0 x⟩

/-- The weight-crossing formula for a path of loops: moving the limits of the slope changes the
index by the signed eigenvalue counts of the asymptotic operators of the ends. -/
private theorem index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    {cbot cbot' ctop ctop' : ℝ} (hlbot : Tendsto lam atBot (𝓝 cbot))
    (hlbot' : Tendsto lam' atBot (𝓝 cbot')) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hltop' : Tendsto lam' atTop (𝓝 ctop'))
    (hm : (I • CircleSobolev.loopOperator 1 Sm - cbot • ι).IsInvertible)
    (hm' : (I • CircleSobolev.loopOperator 1 Sm - cbot' • ι).IsInvertible)
    (hp : (I • CircleSobolev.loopOperator 1 Sp - ctop • ι).IsInvertible)
    (hp' : (I • CircleSobolev.loopOperator 1 Sp - ctop' • ι).IsInvertible)
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index +
        (∑ᶠ c ∈ Ioo cbot cbot',
            (finrank ℝ (I • CircleSobolev.loopOperator 1 Sm - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo cbot' cbot,
            (finrank ℝ (I • CircleSobolev.loopOperator 1 Sm - c • ι).ker : ℤ)) +
        (∑ᶠ c ∈ Ioo ctop' ctop,
            (finrank ℝ (I • CircleSobolev.loopOperator 1 Sp - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo ctop ctop',
            (finrank ℝ (I • CircleSobolev.loopOperator 1 Sp - c • ι).ker : ℤ)) :=
  WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum
    (CircleSobolev.isCompactOperator_inclusion zero_lt_one)
    (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sm hSm)
    (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sp hSp) (exists_norm_sub_apply_le Sm Sp)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop)
    (forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le hSc hbot htop Sp) hlam hlam' hlbot
    hlbot' hltop hltop' hm hm' hp hp' hAL hAL'

/-- **The weighted index is constant within the spectral gaps.** In the setting of
`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`,
let `λ` and `λ'` be continuous slopes whose limits `c₋, c₋'` at `-∞` and `c₊, c₊'` at `∞` are such
that every shift `A₋ - c ι` with `c` between `c₋` and `c₋'`, and every shift `A₊ - c ι` with `c`
between `c₊` and `c₊'`, is invertible. Then the trajectory operators of `A(s) - λ(s) ι` and
`A(s) - λ'(s) ι` have the same index. In particular the index of a decay or growth realization at
degenerate ends does not depend on the choice of the weight inside the spectral gaps. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_of_forall_isInvertible
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    {cbot cbot' ctop ctop' : ℝ} (hlbot : Tendsto lam atBot (𝓝 cbot))
    (hlbot' : Tendsto lam' atBot (𝓝 cbot')) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hltop' : Tendsto lam' atTop (𝓝 ctop'))
    (hgapm : ∀ c ∈ uIcc cbot cbot', (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    (hgapp : ∀ c ∈ uIcc ctop ctop', (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  -- No eigenvalue lies strictly between the limits at either end, in either order.
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum hSc hbot htop hSm hSp
      hlam hlam' hlbot hlbot' hltop hltop' (hgapm cbot left_mem_uIcc) (hgapm cbot' right_mem_uIcc)
      (hgapp ctop left_mem_uIcc) (hgapp ctop' right_mem_uIcc) hAL hAL',
    ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero fun c hc ↦
      LinearMap.ker_eq_bot.2 (hgapm c (Ioo_subset_Icc_self.trans Icc_subset_uIcc hc)).injective,
    ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero fun c hc ↦
      LinearMap.ker_eq_bot.2 (hgapm c (Ioo_subset_Icc_self.trans Icc_subset_uIcc' hc)).injective,
    ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero fun c hc ↦
      LinearMap.ker_eq_bot.2 (hgapp c (Ioo_subset_Icc_self.trans Icc_subset_uIcc' hc)).injective,
    ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero fun c hc ↦
      LinearMap.ker_eq_bot.2 (hgapp c (Ioo_subset_Icc_self.trans Icc_subset_uIcc hc)).injective]
  simp

/-- **Decay weights at the ends lower the index by the degeneracies of the ends.** In the setting
of `index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`,
let `ε > 0` be such that every shift `A± - c ι` with `0 < |c| ≤ ε` is invertible. Let `λ` be a
growth slope, with limits `ε` at `-∞` and `-ε` at `∞`, and `λ'` a decay slope, with limits `-ε`
at `-∞` and `ε` at `∞`, the slopes of the weights `e^(∓ ε |s|)`. Then the index of the decay
realization `u ↦ (ι ∘ u)' + (A(s) - λ'(s) ι) u` is the index of the growth realization minus the
dimensions of the spaces of fixed vectors of the return maps `Ψ±(1)` of the propagators of
`ζ' = S±_t ζ`: the degeneracies of the two ends. A nondegenerate end contributes `0`, and an end
whose asymptotic operator has a one-dimensional kernel, as at a birth–death point, contributes
`1`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {ε : ℝ} (hε : 0 < ε)
    (hgapm : ∀ c ∈ Icc (-ε) ε, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    (hgapp : ∀ c ∈ Icc (-ε) ε, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 ε)) (hltop : Tendsto lam atTop (𝓝 (-ε)))
    (hlbot' : Tendsto lam' atBot (𝓝 (-ε))) (hltop' : Tendsto lam' atTop (𝓝 ε))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index -
        finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) 1) -
        finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) 1) := by
  have hle : -ε ≤ ε := by linarith
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  -- Between `-ε` and `ε` the only eigenvalue of `A±` is `0`, of multiplicity the degeneracy.
  have hsum {S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
      (hgap : ∀ c ∈ Icc (-ε) ε, c ≠ 0 →
        (I • CircleSobolev.loopOperator 1 S' - c • ι).IsInvertible) :
      ∑ᶠ c ∈ Ioo (-ε) ε, (finrank ℝ (I • CircleSobolev.loopOperator 1 S' - c • ι).ker : ℤ) =
        finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ S' r) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) 1) := by
    rw [ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank h0 fun c hc hne ↦
        LinearMap.ker_eq_bot.2 (hgap c (Ioo_subset_Icc_self hc) hne).injective,
      finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace, ← coe_sub_smul_const_I,
      zero_smul ℝ K₀, sub_zero]
  have hinv {S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
      (hgap : ∀ c ∈ Icc (-ε) ε, c ≠ 0 →
        (I • CircleSobolev.loopOperator 1 S' - c • ι).IsInvertible) (c : ℝ) (hc : c = ε ∨ c = -ε) :
      (I • CircleSobolev.loopOperator 1 S' - c • ι).IsInvertible := by
    rcases hc with rfl | rfl
    · exact hgap _ (right_mem_Icc.2 hle) hε.ne'
    · exact hgap _ (left_mem_Icc.2 hle) (neg_ne_zero.2 hε.ne')
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum hSc hbot htop hSm hSp
      hlam hlam' hlbot hlbot' hltop hltop' (hinv hgapm ε (.inl rfl)) (hinv hgapm (-ε) (.inr rfl))
      (hinv hgapp (-ε) (.inr rfl)) (hinv hgapp ε (.inl rfl)) hAL hAL',
    Ioo_eq_empty_of_le hle, finsum_mem_empty, finsum_mem_empty, hsum hgapm, hsum hgapp]
  ring

/-- **At a degenerate end, decay weights strictly lower the index.** In the setting of
`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank`, if at least one end
is degenerate, then the decay realization has smaller index than the growth realization. So if the
growth index is at most `1`, the quotient of the decay realization by the free translation of the
cylinder, of expected dimension the index minus `1`, has negative expected dimension. This is the
index count behind the absence of trajectories with strong exponential decay at their degenerate
ends in this index window; the absence itself needs transversality, which is not part of this
statement. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_lt_index (hSc : Continuous S)
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {ε : ℝ} (hε : 0 < ε)
    (hgapm : ∀ c ∈ Icc (-ε) ε, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    (hgapp : ∀ c ∈ Icc (-ε) ε, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 ε)) (hltop : Tendsto lam atTop (𝓝 (-ε)))
    (hlbot' : Tendsto lam' atBot (𝓝 (-ε))) (hltop' : Tendsto lam' atTop (𝓝 ε))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι)
    (hdeg : End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1 ∨
      End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index <
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank hSc hbot htop hSm
    hSp hε hgapm hgapp hlam hlam' hlbot hltop hlbot' hltop' hAL hAL']
  -- A degenerate end has a nonzero fixed space.
  have hpos (B : F →L[ℝ] F) (h : End.HasEigenvalue (B : F →ₗ[ℝ] F) 1) :
      0 < finrank ℝ (End.eigenspace (B : F →ₗ[ℝ] F) 1) :=
    Nat.pos_of_ne_zero fun h0 ↦ End.hasEigenvalue_iff.1 h (Submodule.finrank_eq_zero.1 h0)
  rcases hdeg with h | h
  · have := hpos _ h
    omega
  · have := hpos _ h
    omega

end Weights

end TauCeti.Floer
