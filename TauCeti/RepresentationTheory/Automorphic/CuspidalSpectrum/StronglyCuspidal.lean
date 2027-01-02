/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.AveragedConstantTerm
public import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.Basic
public import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport
import TauCeti.MeasureTheory.Group.ModularCharacter.FiniteCovolume
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Convolution
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Strongly cuspidal test functions act through the cuspidal spectrum

Let `𝒢` be a second countable locally compact Hausdorff group, `Γ` a closed subgroup, `ν` a nonzero
right invariant measure on `Γ \ 𝒢`, and `N` a family of subgroups of `𝒢` with `Γ ∩ N i` discrete
and cocompact in `N i`. Let `f` be continuous of compact support on `𝒢` and *strongly cuspidal*
along every `N i`: the integrals `∫ n : N i, f (x * n * y)` vanish for all `x`, `y`
(`MeasureTheory.Measure.IsStronglyCuspidal`). Let `μ` be a left Haar measure on `𝒢`. This file shows
that the right convolution operator `R(f) u = ∫ g, f g • R(g) u ∂μ` only sees the cuspidal subspace of `L²(Γ \ 𝒢)`:

* `R(f)` has values in the cuspidal subspace, also on `Lᵖ(Γ \ 𝒢)`;
* `R(f)` vanishes on the orthogonal complement of the cuspidal subspace of `L²(Γ \ 𝒢)`, if `𝒢` is
  unimodular.

For the adelic points of a reductive group and the unipotent radicals of its proper rational
parabolic subgroups, the complement of the cuspidal subspace is spanned by the residual and the continuous
spectrum. So neither contributes to the trace of a strongly cuspidal function, which is why such
functions give simple forms of the trace formula.

The first statement holds because right convolution by `f` kills constant terms
(`Subgroup.constantTerm_integral_smul_comp_mul_eq_zero`). The second follows by taking adjoints: the
adjoint of `R(f)` is `R(f^*)` with `f^* g = conj (f g⁻¹)`, and `f^*` is again strongly cuspidal
because each `N i` is unimodular.

## Main results

* `Subgroup.integral_smul_lpRightTranslation_mem_cuspidalLp`: `R(f)` maps `Lᵖ(Γ \ 𝒢)` into its
  cuspidal subspace.
* `Subgroup.integral_mul_eq_zero_of_forall_lpRightTranslation_eq_smul`: the integral of `f` against
  a character of `𝒢` that occurs in `Lᵖ(Γ \ 𝒢)` outside the cuspidal subspace is zero.
* `Subgroup.integral_smul_lpRightTranslation_eq_zero_of_mem_orthogonal`: `R(f)` vanishes on the
  orthogonal complement of the cuspidal subspace of `L²(Γ \ 𝒢)`, for `𝒢` unimodular.
* `Subgroup.integratedOperatorCc_subrepresentation_eq_zero_of_le_orthogonal`: `f` then acts by zero
  on every closed invariant subspace orthogonal to the cuspidal subspace.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005), 1–263.
-/

public section

open ContRepresentation MeasureTheory Measure Function MulAction Set TauCeti
open scoped CompactlySupported ENNReal InnerProductSpace Pointwise

namespace Subgroup

variable {𝒢 : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [LocallyCompactSpace 𝒢]
  [SecondCountableTopology 𝒢] [T2Space 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢] (Γ : Subgroup 𝒢)

variable [IsClosed (Γ : Set 𝒢)] {ν : Measure (orbitRel.Quotient Γ 𝒢)}
  [IsFiniteMeasureOnCompacts ν] [NeZero ν] [SMulInvariantMeasure 𝒢ᵐᵒᵖ (orbitRel.Quotient Γ 𝒢) ν]
  {ι : Type*} {N : ι → Subgroup 𝒢} [∀ i, LocallyCompactSpace (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
  (μ : Measure 𝒢) [μ.IsHaarMeasure] {lam : ∀ i, Measure (N i)} [∀ i, (lam i).IsHaarMeasure]

/-- **Strongly cuspidal functions map into the cuspidal subspace.** Let `μ` be a left Haar measure on
`𝒢`. If `f` is continuous of compact support on `𝒢` and strongly cuspidal along every `N i`, then
`R(f) u = ∫ g, f g • R(g) u ∂μ` is cuspidal for every `u` in `Lᵖ(Γ \ 𝒢)`. -/
theorem integral_smul_lpRightTranslation_mem_cuspidalLp {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : 𝒢 → 𝕜} (hf : Continuous f) (hc : HasCompactSupport f)
    (hcusp : ∀ i, (lam i).IsStronglyCuspidal f) (u : Lp V p ν) :
    ∫ g, f g • lpRightTranslation 𝒢 𝕜 V p ν g u ∂μ ∈ Γ.cuspidalLp V p ν N 𝕜 := by
  have : SecondCountableTopology (orbitRel.Quotient Γ 𝒢) :=
    ContinuousConstSMul.secondCountableTopology
  have : LocallyCompactSpace (orbitRel.Quotient Γ 𝒢) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  by_cases hint : Integrable (fun g ↦ f g • lpRightTranslation 𝒢 𝕜 V p ν g u) μ
  swap
  · rw [integral_undef hint]
    exact Submodule.zero_mem _
  have h := (Γ.quasiMeasurePreserving_quotient_mk_of_isHaarMeasure μ ν).ae_eq_comp
    (coeFn_integral_smul_lpRightTranslation_ae_eq_integral_smul hf.aestronglyMeasurable hint)
  simp only [Function.comp_def, orbitRel.Quotient.smul_mk, op_smul_eq_mul] at h
  refine (Γ.mem_cuspidalLp_iff_of_ae_eq μ h).2 fun i ↦ .of_eq ?_
  exact Γ.constantTerm_integral_smul_comp_mul_eq_zero (N i) μ hf hc (hcusp i)
    (fun γ hγ x ↦ by rw [Γ.orbitRel_mk_mul_of_mem hγ.1])
    (Γ.locallyIntegrable_coeFn_Lp_comp_mk μ u)

/-- **Characters outside the cuspidal spectrum do not see strongly cuspidal functions.** Let `μ` be a left
Haar measure on `𝒢`, let `u` in `Lᵖ(Γ \ 𝒢)` be an eigenvector of right translation with
eigencharacter `χ`, and suppose that `u` is not cuspidal. If `f` is continuous of compact support on `𝒢` and strongly cuspidal along
every `N i`, then `∫ g, f g * χ g ∂μ = 0`. -/
theorem integral_mul_eq_zero_of_forall_lpRightTranslation_eq_smul {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : 𝒢 → 𝕜} (hf : Continuous f) (hc : HasCompactSupport f)
    (hcusp : ∀ i, (lam i).IsStronglyCuspidal f) {u : Lp V p ν} {χ : 𝒢 → 𝕜}
    (hχ : ∀ g, lpRightTranslation 𝒢 𝕜 V p ν g u = χ g • u) (hu : u ∉ Γ.cuspidalLp V p ν N 𝕜) :
    ∫ g, f g * χ g ∂μ = 0 := by
  have h := Γ.integral_smul_lpRightTranslation_mem_cuspidalLp μ hf hc hcusp u
  simp only [hχ, smul_smul, integral_smul_const] at h
  by_contra h0
  exact hu ((Submodule.smul_mem_iff _ h0).1 h)

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedSpace ℝ V] [CompleteSpace V] [μ.IsInvInvariant]

/-- **Strongly cuspidal functions vanish off the cuspidal spectrum.** Let the Haar measure `μ` on
`𝒢` be invariant under inversion, and let `f` be continuous of compact support on `𝒢` and strongly
cuspidal along every `N i`. Then `R(f) u = ∫ g, f g • R(g) u ∂μ` is zero for every `u` in the
orthogonal complement of the cuspidal subspace of `L²(Γ \ 𝒢)`. -/
theorem integral_smul_lpRightTranslation_eq_zero_of_mem_orthogonal {f : 𝒢 → 𝕜} (hf : Continuous f)
    (hc : HasCompactSupport f) (hcusp : ∀ i, (lam i).IsStronglyCuspidal f) {u : Lp V 2 ν}
    (hu : u ∈ (Γ.cuspidalLp V 2 ν N 𝕜)ᗮ) :
    ∫ g, f g • lpRightTranslation 𝒢 𝕜 V 2 ν g u ∂μ = 0 := by
  have hcont := Γ.continuous_lpRightTranslation_apply (𝕜 := 𝕜) (E := V) (ν := ν) (p := 2)
    ENNReal.ofNat_ne_top
  have hinv (i) : (lam i).IsInvInvariant := by
    have : SecondCountableTopology (N i) := TopologicalSpace.Subtype.secondCountableTopology _
    exact (Γ.subgroupOf (N i)).isInvInvariant_of_isFiniteMeasure_cutoffMeasure (lam i)
  let F : C_c(𝒢, 𝕜) := ⟨⟨f, hf⟩, hc⟩
  let F' : C_c(𝒢, 𝕜) := star (F.comp (Homeomorph.inv 𝒢).toCocompactMap)
  have hF' (g : 𝒢) : F' g = starRingEnd 𝕜 (F g⁻¹) := by simp [F']
  have hcusp' (i) : (lam i).IsStronglyCuspidal F' := by
    rw [funext hF']
    exact (hcusp i).comp_inv.conj
  have hadj := isUnitary_lpRightTranslation.adjoint_integratedOperatorCc μ hcont hF'
  refine ext_inner_right 𝕜 fun v ↦ ?_
  have h := ContinuousLinearMap.adjoint_inner_right (integratedOperatorCc _ hcont μ F) u v
  rw [hadj, Submodule.inner_left_of_mem_orthogonal ?_ hu, integratedOperatorCc_apply] at h
  · rw [inner_zero_left]
    exact h.symm
  · rw [integratedOperatorCc_apply]
    exact Γ.integral_smul_lpRightTranslation_mem_cuspidalLp μ
      (map_continuous F') F'.hasCompactSupport hcusp' v

/-- If the Haar measure `μ` on `𝒢` is invariant under inversion, then a function that is strongly
cuspidal along every `N i` acts by zero on every closed invariant subspace of `L²(Γ \ 𝒢)` that is
orthogonal to the cuspidal subspace. -/
theorem integratedOperatorCc_subrepresentation_eq_zero_of_le_orthogonal {f : C_c(𝒢, 𝕜)}
    (hcusp : ∀ i, (lam i).IsStronglyCuspidal f) {W : Submodule 𝕜 (Lp V 2 ν)} [CompleteSpace W]
    (hW : ∀ g, ∀ u ∈ W, lpRightTranslation 𝒢 𝕜 V 2 ν g u ∈ W)
    (horth : W ≤ (Γ.cuspidalLp V 2 ν N 𝕜)ᗮ) :
    integratedOperatorCc ((lpRightTranslation 𝒢 𝕜 V 2 ν).subrepresentation W hW)
      (continuous_subrepresentation_lpRightTranslation_apply ENNReal.ofNat_ne_top hW) μ f = 0 := by
  ext1 u
  refine Subtype.ext ((coe_integratedOperatorCc_subrepresentation _
    (Γ.continuous_lpRightTranslation_apply (p := 2) ENNReal.ofNat_ne_top) μ hW f u).trans ?_)
  rw [integratedOperatorCc_apply]
  exact Γ.integral_smul_lpRightTranslation_eq_zero_of_mem_orthogonal μ (map_continuous f)
    f.hasCompactSupport hcusp (horth u.property)

end Subgroup
