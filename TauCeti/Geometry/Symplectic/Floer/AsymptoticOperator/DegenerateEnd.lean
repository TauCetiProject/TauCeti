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
* **Crossing eigenvalues.** Moving the limits of the slope from `c±` to `c±'` changes the index by
  the signed number of eigenvalues of `A₋` from `c₋` to `c₋'` plus that of `A₊` from `c₊'` to
  `c₊`, counted with multiplicity
  (`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum`). All the comparisons
  below are special cases.
* **Decay and growth.** Every asymptotic operator has a spectral gap around `0`
  (`TauCeti.CircleSobolev.exists_pos_forall_isInvertible_I_smul_loopOperator_sub_smul`). For
  `ε₋ > 0` inside the gap of `A₋` and `ε₊ > 0` inside the gap of `A₊`, a decay weight on the
  negative tail has slope tending to `-ε₋` at `-∞` and a growth weight `ε₋`; on the positive tail
  a decay weight has slope tending to `ε₊` at `∞` and a growth weight `-ε₊`. So the realization
  with decay at both ends has index `CZ(A₊ - ε₊) - CZ(A₋ + ε₋)`, and the one with growth at both
  ends `CZ(A₊ + ε₊) - CZ(A₋ - ε₋)`. Imposing decay instead of growth on one tail lowers the index
  by the degeneracy of that end, the dimension of the fixed space of the return map `Ψ±(1)` of
  `ζ' = S±_t ζ` (`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot`,
  `index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`), and imposing it on both
  tails lowers it by the sum of the two degeneracies
  (`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank`); a nondegenerate
  end contributes `0`. The index does not change as the limits of the slope move without crossing
  an eigenvalue of the ends
  (`index_familyDomainTrajectoryOperator_sub_smul_eq_of_forall_isInvertible`), so no index depends
  on the choice of `ε±` in the gaps.

These are the index comparisons at degenerate ends of Lee's bifurcation analysis of Floer–Novikov
torsion. Put `ν(A) = c - CZ(A)` for a reference constant `c`, and `ind₊ = ν(A - ε)`,
`ind₋ = ν(A + ε)` at an end. The scalar crossing
(`conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank_eigenspace`) gives
`ind₊ - ind₋ = dim ker A`. The growth index is the upper relative index `ind₊(x₋) - ind₋(x₊)` of
the ends `x₋` at `-∞` and `x₊` at `∞`, and the decay index is `ind₋(x₋) - ind₊(x₊)`, the upper
relative index minus the degeneracies of the ends. Decay on a selected tail changes the index of
that end from `ind₊` to `ind₋` at `-∞`, or from `ind₋` to `ind₊` at `∞`. In particular, decay on a
degenerate tail strictly lowers the index (`index_familyDomainTrajectoryOperator_sub_smul_lt_index`,
`index_familyDomainTrajectoryOperator_sub_smul_lt_index_atBot`,
`index_familyDomainTrajectoryOperator_sub_smul_lt_index_atTop`), so when the upper relative index
is at most `1` the quotient by the free translation of the cylinder has negative expected
dimension. Turning this into the emptiness of a space of trajectories needs transversality, which
is not part of these statements.

## Main results

* `index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`:
  the index of the weighted trajectory operator is the Conley–Zehnder difference of the shifted
  ends.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum`: moving the limits of
  the slope changes the index by the signed numbers of eigenvalues of the ends that are crossed.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_of_forall_isInvertible`: the weighted index
  does not depend on the weights within the spectral gaps of the ends.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot`,
  `index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`: decay on one tail lowers
  the index by the degeneracy of that end.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank`: decay weights at both
  ends lower the index of growth weights by the degeneracies of the ends.
* `index_familyDomainTrajectoryOperator_sub_smul_lt_index_atBot`,
  `index_familyDomainTrajectoryOperator_sub_smul_lt_index_atTop`,
  `index_familyDomainTrajectoryOperator_sub_smul_lt_index`: decay on a degenerate tail strictly
  lowers the index.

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

/-- **The weight-crossing formula for a path of loops.** In the setting of
`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`,
let `λ` and `λ'` be continuous slopes with limits `c₋, c₋'` at `-∞` and `c₊, c₊'` at `∞`, at which
the shifts `A₋ - c₋ ι`, `A₋ - c₋' ι`, `A₊ - c₊ ι` and `A₊ - c₊' ι` of the asymptotic operators of
the ends are invertible. Then the index of `u ↦ (ι ∘ u)' + (A(s) - λ'(s) ι) u` is that of
`u ↦ (ι ∘ u)' + (A(s) - λ(s) ι) u` plus the signed number of eigenvalues of `A₋` crossed from
`c₋` to `c₋'` and the signed number of eigenvalues of `A₊` crossed from `c₊'` to `c₊`, counted
with multiplicity. This is the Lockhart–McOwen change of index across arbitrary weights; the ends
may be degenerate and the crossed eigenvalues need not be `0`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum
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
    (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sp hSp)
    (CircleSobolev.exists_norm_I_smul_loopOperator_sub_apply_le 1 Sm Sp)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop)
    (CircleSobolev.forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le 1 hSc hbot htop Sp) hlam
    hlam' hlbot hlbot' hltop hltop' hm hm' hp hp' hAL hAL'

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
    (ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero hgapm).1,
    (ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero hgapm).2,
    (ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero hgapp).1,
    (ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero hgapp).2]
  simp

/-- The kernel of the asymptotic operator of a loop is the space of fixed vectors of its return
map. -/
private theorem finrank_ker_I_smul_loopOperator_sub_zero_smul_eq_finrank_eigenspace
    (S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)) :
    finrank ℝ (I • CircleSobolev.loopOperator 1 S' - (0 : ℝ) • ι).ker =
      finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ S' r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1) := by
  rw [finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace, ← coe_sub_smul_const_I,
    zero_smul ℝ K₀, sub_zero]

/-- Between `-ε` and `ε` the only possible eigenvalue of an asymptotic operator is `0`, of
multiplicity the degeneracy of the end. -/
private theorem finsum_mem_Ioo_finrank_ker_eq_finrank_eigenspace
    {S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ c ∈ Icc (-ε) ε, c ≠ 0 → (I • CircleSobolev.loopOperator 1 S' - c • ι).IsInvertible) :
    ∑ᶠ c ∈ Ioo (-ε) ε, (finrank ℝ (I • CircleSobolev.loopOperator 1 S' - c • ι).ker : ℤ) =
      finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ S' r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1) := by
  rw [ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank
      (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.2 hε, hε⟩) fun c hc hne ↦
        LinearMap.ker_eq_bot.2 (hgap c (Ioo_subset_Icc_self hc) hne).injective,
    finrank_ker_I_smul_loopOperator_sub_zero_smul_eq_finrank_eigenspace]

/-- Inside a spectral gap `(-ε, 0) ∪ (0, ε)` the shifts by `ε` and `-ε` are invertible. -/
private theorem isInvertible_sub_smul_and_isInvertible_neg_sub_smul
    {S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ c ∈ Icc (-ε) ε, c ≠ 0 → (I • CircleSobolev.loopOperator 1 S' - c • ι).IsInvertible) :
    (I • CircleSobolev.loopOperator 1 S' - ε • ι).IsInvertible ∧
      (I • CircleSobolev.loopOperator 1 S' - (-ε) • ι).IsInvertible :=
  ⟨hgap _ (right_mem_Icc.2 (neg_le_self hε.le)) hε.ne',
    hgap _ (left_mem_Icc.2 (neg_le_self hε.le)) (neg_ne_zero.2 hε.ne')⟩

/-- **Decay at `-∞` lowers the index by the degeneracy of the negative end.** In the setting of
`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`,
let `ε₋ > 0` be such that every shift `A₋ - c ι` with `0 < |c| ≤ ε₋` is invertible, and let `λ`
and `λ'` be continuous slopes with the same limit `c₊` at `∞`, at which `A₊ - c₊ ι` is invertible.
Let `λ` tend to `ε₋` at `-∞`, a growth weight on the negative tail, and `λ'` to `-ε₋`, a decay
weight `e^(ε₋ |s|)` on that tail. Then the index of `u ↦ (ι ∘ u)' + (A(s) - λ'(s) ι) u` is that of
`u ↦ (ι ∘ u)' + (A(s) - λ(s) ι) u` minus the dimension of the space of fixed vectors of the return
map `Ψ₋(1)` of `ζ' = S₋_t ζ`, the degeneracy of the negative end. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εm : ℝ} (hεm : 0 < εm)
    (hgapm : ∀ c ∈ Icc (-εm) εm, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    {ctop : ℝ} (hp : (I • CircleSobolev.loopOperator 1 Sp - ctop • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 εm)) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hlbot' : Tendsto lam' atBot (𝓝 (-εm))) (hltop' : Tendsto lam' atTop (𝓝 ctop))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index -
        finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) 1) := by
  rw [WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot
      (CircleSobolev.isCompactOperator_inclusion zero_lt_one)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sm hSm)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sp hSp)
      (CircleSobolev.exists_norm_I_smul_loopOperator_sub_apply_le 1 Sm Sp)
      (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
      (CircleSobolev.tendsto_I_smul_loopOperator 1 htop)
      (CircleSobolev.forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le 1 hSc hbot htop Sp)
      hlam hlam' hlbot hlbot' hltop hltop' (c := 0) ⟨neg_lt_zero.2 hεm, hεm⟩ hgapm hp hAL hAL',
    finrank_ker_I_smul_loopOperator_sub_zero_smul_eq_finrank_eigenspace]

/-- **Decay at `∞` lowers the index by the degeneracy of the positive end.** In the setting of
`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`,
let `ε₊ > 0` be such that every shift `A₊ - c ι` with `0 < |c| ≤ ε₊` is invertible, and let `λ`
and `λ'` be continuous slopes with the same limit `c₋` at `-∞`, at which `A₋ - c₋ ι` is
invertible. Let `λ` tend to `-ε₊` at `∞`, a growth weight on the positive tail, and `λ'` to `ε₊`,
a decay weight `e^(ε₊ |s|)` on that tail. Then the index of `u ↦ (ι ∘ u)' + (A(s) - λ'(s) ι) u` is
that of `u ↦ (ι ∘ u)' + (A(s) - λ(s) ι) u` minus the dimension of the space of fixed vectors of
the return map `Ψ₊(1)` of `ζ' = S₊_t ζ`, the degeneracy of the positive end. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εp : ℝ} (hεp : 0 < εp)
    (hgapp : ∀ c ∈ Icc (-εp) εp, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {cbot : ℝ} (hm : (I • CircleSobolev.loopOperator 1 Sm - cbot • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hltop : Tendsto lam atTop (𝓝 (-εp)))
    (hlbot' : Tendsto lam' atBot (𝓝 cbot)) (hltop' : Tendsto lam' atTop (𝓝 εp))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index -
        finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) 1) := by
  rw [WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop
      (CircleSobolev.isCompactOperator_inclusion zero_lt_one)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sm hSm)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sp hSp)
      (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
      (CircleSobolev.tendsto_I_smul_loopOperator 1 htop)
      (CircleSobolev.forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le 1 hSc hbot htop Sp)
      hlam hlam' hlbot hlbot' hltop hltop' hm (c := 0) ⟨neg_lt_zero.2 hεp, hεp⟩ hgapp hAL hAL',
    finrank_ker_I_smul_loopOperator_sub_zero_smul_eq_finrank_eigenspace]

/-- **Decay weights at both ends lower the index by the degeneracies of the ends.** In the setting
of `index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`,
let `ε₋, ε₊ > 0` be such that every shift `A₋ - c ι` with `0 < |c| ≤ ε₋`, and every shift
`A₊ - c ι` with `0 < |c| ≤ ε₊`, is invertible. Let `λ` be a growth slope, with limits `ε₋` at `-∞`
and `-ε₊` at `∞`, and `λ'` a decay slope, with limits `-ε₋` at `-∞` and `ε₊` at `∞`. Then the
index of the decay realization `u ↦ (ι ∘ u)' + (A(s) - λ'(s) ι) u` is the index of the growth
realization minus the dimensions of the spaces of fixed vectors of the return maps `Ψ±(1)` of the
propagators of `ζ' = S±_t ζ`: the degeneracies of the two ends. A nondegenerate end contributes
`0`, and an end whose asymptotic operator has a one-dimensional kernel, as at a birth–death point,
contributes `1`. For decay at one end only, see
`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot` and
`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εm εp : ℝ} (hεm : 0 < εm)
    (hεp : 0 < εp)
    (hgapm : ∀ c ∈ Icc (-εm) εm, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    (hgapp : ∀ c ∈ Icc (-εp) εp, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 εm)) (hltop : Tendsto lam atTop (𝓝 (-εp)))
    (hlbot' : Tendsto lam' atBot (𝓝 (-εm))) (hltop' : Tendsto lam' atTop (𝓝 εp))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index -
        finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) 1) -
        finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) 1) := by
  have hm := isInvertible_sub_smul_and_isInvertible_neg_sub_smul hεm hgapm
  have hp := isInvertible_sub_smul_and_isInvertible_neg_sub_smul hεp hgapp
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum hSc hbot htop hSm hSp
      hlam hlam' hlbot hlbot' hltop hltop' hm.1 hm.2 hp.2 hp.1 hAL hAL',
    Ioo_eq_empty_of_le (neg_le_self hεm.le), Ioo_eq_empty_of_le (neg_le_self hεp.le),
    finsum_mem_Ioo_finrank_ker_eq_finrank_eigenspace hεm hgapm,
    finsum_mem_Ioo_finrank_ker_eq_finrank_eigenspace hεp hgapp]
  simp only [finsum_mem_empty]
  ring

/-- **Decay at a degenerate negative end strictly lowers the index.** In the setting of
`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot`, if the negative end is
degenerate, then imposing decay on the negative tail strictly lowers the index. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_lt_index_atBot
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εm : ℝ} (hεm : 0 < εm)
    (hgapm : ∀ c ∈ Icc (-εm) εm, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    {ctop : ℝ} (hp : (I • CircleSobolev.loopOperator 1 Sp - ctop • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 εm)) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hlbot' : Tendsto lam' atBot (𝓝 (-εm))) (hltop' : Tendsto lam' atTop (𝓝 ctop))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι)
    (hdeg : End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index <
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot hSc hbot htop hSm hSp hεm
    hgapm hp hlam hlam' hlbot hltop hlbot' hltop' hAL hAL']
  have := Submodule.one_le_finrank_iff.2 (End.hasEigenvalue_iff.1 hdeg)
  omega

/-- **Decay at a degenerate positive end strictly lowers the index.** In the setting of
`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`, if the positive end is
degenerate, then imposing decay on the positive tail strictly lowers the index. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_lt_index_atTop
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εp : ℝ} (hεp : 0 < εp)
    (hgapp : ∀ c ∈ Icc (-εp) εp, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {cbot : ℝ} (hm : (I • CircleSobolev.loopOperator 1 Sm - cbot • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hltop : Tendsto lam atTop (𝓝 (-εp)))
    (hlbot' : Tendsto lam' atBot (𝓝 cbot)) (hltop' : Tendsto lam' atTop (𝓝 εp))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι)
    (hdeg : End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index <
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop hSc hbot htop hSm hSp hεp
    hgapp hm hlam hlam' hlbot hltop hlbot' hltop' hAL hAL']
  have := Submodule.one_le_finrank_iff.2 (End.hasEigenvalue_iff.1 hdeg)
  omega

/-- **At a degenerate end, decay weights strictly lower the index.** In the setting of
`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank`, if at least one end
is degenerate, then the decay realization has smaller index than the growth realization. So if the
growth index is at most `1`, the quotient of the decay realization by the free translation of the
cylinder, of expected dimension the index minus `1`, has negative expected dimension. This is the
index count behind the absence of trajectories with strong exponential decay at their degenerate
ends in this index window; the absence itself needs transversality, which is not part of this
statement. For decay at one end only, see
`index_familyDomainTrajectoryOperator_sub_smul_lt_index_atBot` and
`index_familyDomainTrajectoryOperator_sub_smul_lt_index_atTop`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_lt_index (hSc : Continuous S)
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εm εp : ℝ} (hεm : 0 < εm)
    (hεp : 0 < εp)
    (hgapm : ∀ c ∈ Icc (-εm) εm, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    (hgapp : ∀ c ∈ Icc (-εp) εp, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 εm)) (hltop : Tendsto lam atTop (𝓝 (-εp)))
    (hlbot' : Tendsto lam' atBot (𝓝 (-εm))) (hltop' : Tendsto lam' atTop (𝓝 εp))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι)
    (hdeg : End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1 ∨
      End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index <
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank hSc hbot htop hSm
    hSp hεm hεp hgapm hgapp hlam hlam' hlbot hltop hlbot' hltop' hAL hAL']
  rcases hdeg with h | h
  · have := Submodule.one_le_finrank_iff.2 (End.hasEigenvalue_iff.1 h)
    omega
  · have := Submodule.one_le_finrank_iff.2 (End.hasEigenvalue_iff.1 h)
    omega

end Weights

end TauCeti.Floer
