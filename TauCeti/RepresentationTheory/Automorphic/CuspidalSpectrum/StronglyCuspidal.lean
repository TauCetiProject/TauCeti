/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.AveragedConstantTerm
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.LocallyIntegrable
public import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.Basic
public import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Group.ModularCharacter.FiniteCovolume
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Strongly cuspidal test functions act through the cuspidal spectrum

Let `𝒢` be a second countable locally compact Hausdorff group, `Γ` a closed subgroup, `ν` a nonzero
right invariant measure on `Γ \ 𝒢`, and `N` a family of subgroups of `𝒢` with `Γ ∩ N i` discrete
and cocompact in `N i`. Let `f` be continuous of compact support on `𝒢` and *strongly cuspidal*
along every `N i`: the integrals `∫ n : N i, f (x * n * y)` vanish for all `x`, `y`
(`MeasureTheory.Measure.IsStronglyCuspidal`). This file shows that the right convolution operator
`R(f) u = ∫ g, f g • R(g) u ∂μ` only sees the cuspidal subspace of `L²(Γ \ 𝒢)`:

* `R(f)` has values in the cuspidal subspace, also on `Lᵖ(Γ \ 𝒢)`;
* `R(f)` vanishes on the orthogonal complement of the cuspidal subspace of `L²(Γ \ 𝒢)`, if `𝒢` is
  unimodular.

For the adelic points of a reductive group and the unipotent radicals of its rational parabolic
subgroups, the complement of the cuspidal subspace is spanned by the residual and the continuous
spectrum. So neither contributes to the trace of a strongly cuspidal function, which is why such
functions give simple forms of the trace formula.

The first statement is a computation on `𝒢`. For a locally integrable left `Γ ∩ N`-invariant `φ`,
the constant term of `x ↦ ∫ y, f y • φ (x * y)` is, after exchanging the integrals and
substituting, `∫ y, f (x⁻¹ * y) • φ_N y`. The constant term `φ_N` is left `N`-invariant, so the
integral can be taken along the cosets of `N` first, where `f` has integral zero. The second
statement follows by taking adjoints: the adjoint of `R(f)` is `R(f^*)` with
`f^* g = conj (f g⁻¹)`, and `f^*` is again strongly cuspidal because each `N i` is unimodular.

## Main results

* `Subgroup.constantTerm_integral_smul_comp_mul_eq_zero`: right convolution by a function strongly
  cuspidal along `N` kills constant terms along `N`.
* `Subgroup.integral_smul_lpRightTranslation_mem_cuspidalLp`: `R(f)` maps `Lᵖ(Γ \ 𝒢)` into its
  cuspidal subspace.
* `Subgroup.integral_mul_eq_zero_of_forall_lpRightTranslation_eq_smul`: the integral of `f` against
  a character of `𝒢` that occurs in `Lᵖ(Γ \ 𝒢)` outside the cuspidal subspace is zero.
* `Subgroup.integral_smul_lpRightTranslation_eq_zero_of_mem_orthogonal`: `R(f)` vanishes on the
  orthogonal complement of the cuspidal subspace of `L²(Γ \ 𝒢)`.
* `Subgroup.integratedOperatorCc_subrepresentation_eq_zero_of_le_orthogonal`: `f` acts by zero on
  every closed invariant subspace orthogonal to the cuspidal subspace.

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

section Pointwise

variable (N : Subgroup 𝒢) [LocallyCompactSpace N] [DiscreteTopology (Γ.subgroupOf N)]
  [CompactSpace (N ⧸ Γ.subgroupOf N)] (μ : Measure 𝒢) [μ.IsHaarMeasure]
  {lam : Measure N} [lam.IsHaarMeasure]
  {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  {f : 𝒢 → 𝕜} {φ : 𝒢 → V}

omit [T2Space 𝒢] [LocallyCompactSpace N] [NormedSpace ℝ V] in
/-- If `ρ` is a finite measure on `N` carried by a compact set `C`, then
`(n, y) ↦ f y • φ (n * x * y)` is integrable for `f` continuous of compact support and `φ` locally
integrable: only the values of `φ` on the compact set `C * x * tsupport f` matter. -/
private theorem integrable_prod_smul_comp_mul_mul (hf : Continuous f) (hc : HasCompactSupport f)
    (hφ : StronglyMeasurable φ) (hφi : LocallyIntegrable φ μ) {C : Set N} (hC : IsCompact C)
    {ρ : Measure N} [IsProbabilityMeasure ρ] (hρC : ∀ᵐ n ∂ρ, n ∈ C) (x : 𝒢) :
    Integrable (fun p : N × 𝒢 ↦ f p.2 • φ (p.1 * x * p.2)) (ρ.prod μ) := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hc
  have hfm : StronglyMeasurable fun p : N × 𝒢 ↦ f p.2 • φ (p.1 * x * p.2) :=
    (hf.stronglyMeasurable.comp_measurable measurable_snd).smul
      (hφ.comp_measurable (by fun_prop))
  refine ⟨hfm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm' _ hfm.eNorm]
  have hCx : IsCompact ((fun n : N ↦ (n : 𝒢) * x) '' C * tsupport f) :=
    (hC.image (by fun_prop)).mul hc
  calc ∫⁻ y, ∫⁻ n : N, ‖f y • φ (n * x * y)‖ₑ ∂ρ ∂μ
      = ∫⁻ y in tsupport f, ∫⁻ n : N, ‖f y • φ (n * x * y)‖ₑ ∂ρ ∂μ :=
        (setLIntegral_eq_of_support_subset <| support_subset_iff'.2 fun y hy ↦ by
          simp [image_eq_zero_of_notMem_tsupport hy]).symm
    _ ≤ ∫⁻ y in tsupport f, ∫⁻ n : N, ENNReal.ofReal M * ‖φ (n * x * y)‖ₑ ∂ρ ∂μ := by
        gcongr with y n
        rw [eNorm_smul, ← ofReal_norm]
        gcongr
        exact hM y
    _ = ENNReal.ofReal M * ∫⁻ y in tsupport f, ∫⁻ n : N, ‖φ (n * x * y)‖ₑ ∂ρ ∂μ := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal M *
        ∫⁻ y in (fun n : N ↦ (n : 𝒢) * x) '' C * tsupport f, ‖φ y‖ₑ ∂μ := by
        refine mul_le_mul_right ?_ _
        simpa using setLIntegral_lintegral_mul_left_le (ρ := ρ) μ
          (φ := fun n : N ↦ (n : 𝒢) * x) (by fun_prop)
          (hρC.mono fun n hn ↦ mem_image_of_mem _ hn) (tsupport f) hφ.eNorm
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hφi.integrableOn_isCompact hCx).hasFiniteIntegral

/-- `Subgroup.constantTerm_integral_smul_comp_mul_eq_zero` for strongly measurable `φ`. -/
private theorem constantTerm_integral_smul_comp_mul_eq_zero_of_stronglyMeasurable
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hcusp : lam.IsStronglyCuspidal f) (hφ : StronglyMeasurable φ)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, φ (γ * x) = φ x) (hφi : LocallyIntegrable φ μ) :
    Γ.constantTerm N (fun x ↦ ∫ y, f y • φ (x * y) ∂μ) = 0 := by
  borelize 𝒢 V
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  have : IsClosed (N : Set 𝒢) := N.isClosed_of_weaklyLocallyCompactSpace
  ext x
  -- The constant term is an average over a compact subset `C` of `N`.
  obtain ⟨C, ρ, hC, _, hρC, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  have hm : StronglyMeasurable fun x ↦ ∫ y, f y • φ (x * y) ∂μ :=
    StronglyMeasurable.integral_prod_right' (f := fun p : 𝒢 × 𝒢 ↦ f p.2 • φ (p.1 * p.2))
      ((hf.stronglyMeasurable.comp_measurable measurable_snd).smul
        (hφ.comp_measurable (by fun_prop)))
  rw [hρ hm.measurable fun γ hγ x ↦ by simp only [mul_assoc, hinv γ hγ], Pi.zero_apply]
  -- The integrals over `𝒢` and `C` can be exchanged, as `φ` is integrable on `C * x * tsupport f`.
  have hint : Integrable (fun p : N × 𝒢 ↦ f p.2 • φ (p.1 * x * p.2)) (ρ.prod μ) :=
    integrable_prod_smul_comp_mul_mul N μ hf hc hφ hφi hC hρC x
  rw [integral_integral_swap hint]
  have hN (y : 𝒢) : ∫ n, f y • φ (n * x * y) ∂ρ = f y • Γ.constantTerm N φ (x * y) := by
    rw [integral_smul, hρ hφ.measurable hinv]
    simp only [mul_assoc]
  simp only [hN]
  -- After the substitution `y ↦ x⁻¹ * y` the second factor is left `N`-invariant.
  rw [← integral_mul_left_eq_self _ x⁻¹]
  simp only [mul_inv_cancel_left]
  have := MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed (G := 𝒢) lam.inv
  refine integral_smul_eq_zero_of_forall_integral_smul_eq_zero (ν := lam) (fun y ↦ ?_)
    (fun n y ↦ ?_) ?_
  · simpa only [Subgroup.smul_def, smul_eq_mul, mul_assoc] using hcusp.integral_eq_zero x⁻¹ y
  · exact Γ.constantTerm_mul_left N n.property hφ.measurable hinv y
  · exact (Γ.locallyIntegrable_constantTerm N hφ hinv hφi).integrable_smul_left_of_hasCompactSupport
      (by fun_prop) (hc.comp_homeomorph (Homeomorph.mulLeft x⁻¹))

/-- **Right convolution by a strongly cuspidal function kills constant terms.** Let `f` be
continuous of compact support on `𝒢` and strongly cuspidal along `N`, and let `φ` be locally
integrable on `𝒢` and left invariant under `Γ ∩ N`. The constant term along `N` of
`x ↦ ∫ y, f y • φ (x * y)` is zero. -/
theorem constantTerm_integral_smul_comp_mul_eq_zero (hf : Continuous f) (hc : HasCompactSupport f)
    (hcusp : lam.IsStronglyCuspidal f) (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, φ (γ * x) = φ x)
    (hφi : LocallyIntegrable φ μ) :
    Γ.constantTerm N (fun x ↦ ∫ y, f y • φ (x * y) ∂μ) = 0 := by
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  have : Countable (Γ.subgroupOf N) := countable_of_discreteTopology _
  have hφm := hφi.aestronglyMeasurable
  -- `φ` is strongly measurable on a conull set `X` that is invariant under `Γ ∩ N`.
  obtain ⟨X, hX, hX0, hXinv, hφX⟩ := exists_measurableSet_forall_mapsTo_of_ae
    (fun γ : Γ.subgroupOf N ↦ (measurePreserving_mul_left μ ((γ : N) : 𝒢)).quasiMeasurePreserving)
    hφm.ae_eq_mk
  have hmem (γ : 𝒢) (hγ : γ ∈ Γ ⊓ N) (x : 𝒢) : γ * x ∈ X ↔ x ∈ X := by
    refine ⟨fun h ↦ ?_, fun h ↦ hXinv ⟨⟨γ, hγ.2⟩, hγ.1⟩ h⟩
    simpa using hXinv (⟨⟨γ, hγ.2⟩, hγ.1⟩⁻¹) h
  have hφ' : X.indicator φ =ᵐ[μ] φ := indicator_ae_eq_of_ae_eq_set (ae_eq_univ.2 hX0) |>.trans
    (by simp)
  have h (x : 𝒢) : ∫ y, f y • φ (x * y) ∂μ = ∫ y, f y • X.indicator φ (x * y) ∂μ :=
    integral_congr_ae <| ((measurePreserving_mul_left μ x).quasiMeasurePreserving.ae hφ').mono
      fun y hy ↦ by simp only [hy]
  simp only [h]
  refine Γ.constantTerm_integral_smul_comp_mul_eq_zero_of_stronglyMeasurable N μ hf hc hcusp ?_
    (fun γ hγ x ↦ ?_) (hφi.congr hφ'.symm)
  · rw [indicator_congr hφX]
    exact hφm.stronglyMeasurable_mk.indicator hX
  · by_cases hx : x ∈ X <;> simp [indicator, hmem γ hγ, hx, hinv γ hγ]

end Pointwise

section Lp

variable [IsClosed (Γ : Set 𝒢)] {ν : Measure (orbitRel.Quotient Γ 𝒢)}
  [IsFiniteMeasureOnCompacts ν] [NeZero ν] [SMulInvariantMeasure 𝒢ᵐᵒᵖ (orbitRel.Quotient Γ 𝒢) ν]
  {ι : Type*} {N : ι → Subgroup 𝒢} [∀ i, LocallyCompactSpace (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
  (μ : Measure 𝒢) [μ.IsHaarMeasure] {lam : ∀ i, Measure (N i)} [∀ i, (lam i).IsHaarMeasure]

/-- **Strongly cuspidal functions map into the cuspidal subspace.** If `f` is continuous of compact
support on `𝒢` and strongly cuspidal along every `N i`, then `R(f) u = ∫ g, f g • R(g) u ∂μ` is
cuspidal for every `u` in `Lᵖ(Γ \ 𝒢)`. -/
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

/-- **Characters outside the cuspidal spectrum do not see strongly cuspidal functions.** Let `u` in
`Lᵖ(Γ \ 𝒢)` be an eigenvector of right translation with eigencharacter `χ`, and suppose
that `u` is not cuspidal. If `f` is continuous of compact support on `𝒢` and strongly cuspidal along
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
    have : CompactSpace (orbitRel.Quotient (Γ.subgroupOf (N i)) (N i)) := by
      obtain ⟨K, hK, hΓK⟩ := (QuotientGroup.compactSpace_iff_exists_isCompact_coe_mul_eq_univ
        (Γ := Γ.subgroupOf (N i))).1 inferInstance
      refine TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact.2
        ⟨K, hK, fun n ↦ ?_⟩
      obtain ⟨γ, hγ, k, hk, rfl⟩ := hΓK.ge (mem_univ n)
      exact ⟨⟨γ, hγ⟩⁻¹, by simpa [Subgroup.smul_def] using hk⟩
    have := isMulRightInvariant_of_modularCharacter_eq_one (lam i) fun n ↦
      DFunLike.congr_fun (Γ.subgroupOf (N i)).modularCharacter_eq_one_of_compactSpace n
    exact isInvInvariant_of_isMulRightInvariant _
  let F : C_c(𝒢, 𝕜) := ⟨⟨f, hf⟩, hc⟩
  let F' : C_c(𝒢, 𝕜) := star (F.comp (Homeomorph.inv 𝒢).toCocompactMap)
  have hF' (g : 𝒢) : F' g = starRingEnd 𝕜 (F g⁻¹) := by simp [F']
  have hadj := isUnitary_lpRightTranslation.adjoint_integratedOperatorCc μ hcont hF'
  refine ext_inner_right 𝕜 fun v ↦ ?_
  have h := ContinuousLinearMap.adjoint_inner_right (integratedOperatorCc _ hcont μ F) u v
  rw [hadj, Submodule.inner_left_of_mem_orthogonal ?_ hu, integratedOperatorCc_apply] at h
  · rw [inner_zero_left]
    exact h.symm
  · rw [integratedOperatorCc_apply]
    exact Γ.integral_smul_lpRightTranslation_mem_cuspidalLp μ
      (map_continuous F') F'.hasCompactSupport (fun i ↦ (hcusp i).comp_inv.conj) v

/-- A strongly cuspidal function acts by zero on every closed invariant subspace of `L²(Γ \ 𝒢)` that
is orthogonal to the cuspidal subspace. -/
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

end Lp

end Subgroup
