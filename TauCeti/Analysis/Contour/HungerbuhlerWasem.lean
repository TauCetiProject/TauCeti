/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
public import TauCeti.Analysis.Contour.PolarPart.Decomposition
public import TauCeti.Analysis.Contour.PwC1ImmersionOn
public import TauCeti.Analysis.Contour.RegularityConditions
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.FDeriv.FiniteExceptions
import TauCeti.Analysis.Contour.ConditionDischarge
import TauCeti.Analysis.Contour.InvSubCPVExistence
import TauCeti.Analysis.Contour.Residue.Assembly
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Data.Finset.Basic
import TauCeti.Analysis.Contour.Crossing.Finiteness
import TauCeti.Analysis.Contour.FlatnessOne
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The Hungerbühler–Wasem generalized residue theorem

HW Thm 3.3: for `f` holomorphic on `U ∖ S`, for a finite `S`, and a **null-homologous, closed**
piecewise-`C¹` **immersion** `γ` in `U` rooted off `S`, along which `f` is meromorphic at the
points of `S` it meets, under the regularity conditions (A′) and (B), the set-level Cauchy
principal value of `f` along `γ` exists and equals `2πi · Σ_{s ∈ S} n_s(γ) · Res_s f` — with the
generalized (non-integer) winding numbers as weights, valid when singularities lie **on** the
curve. The points of `S` in `U` off the curve may be isolated singularities of any kind, and a
point of `S` outside `U` has winding number `0` and contributes nothing. A singularity `s` on `γ`
with `n_s(γ) = ½` contributes the summand `πi · Res_s f` to that sum. In the valence formula `f`
is the logarithmic derivative of a modular form, with simple poles at the zeros of the form, and a
zero at the smooth boundary point `i` of the modular fundamental domain contributes such a
summand. The single-singularity case `S = {s}` with `n_s(γ) = ½` is `hasCauchyPV_half_residue`:
there `s` is the only singularity of `f` in `U`, and the principal value is `πi · Res_s f`.

The proof first splits off the singular parts of `f` at the points of `S` in `U` off the curve
(`DifferentiableOn.exists_sum_singularParts`): holomorphic on the curve, they integrate to their
winding-weighted residues by the classical residue theorem, and what remains is meromorphic at
every point of `S` in `U`. For that remainder the proof instantiates the canonical polar
decomposition, discharges the conditions into the per-pole hypotheses, and assembles the residue
sum; a reversed parametrization (`b ≤ a`) reduces to the oriented case through the orientation
lemmas, every ingredient being endpoint-swap invariant. That assembly is kept separate from the
null-homology hypothesis, which enters only at the last step to kill the analytic remainder — so
the splitting it factors through is available to callers that must add several curves up before
any of them bounds.

## Main results

* `Contour.PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions` —
  the null-homology-free splitting of the principal value into the analytic remainder's contour
  integral and the winding-weighted residue sum, in either parametrization orientation.
* `DifferentiableOn.exists_sum_singularParts` — the singular parts of a function at finitely many
  isolated singularities split off, leaving a removable singularity at each and the other residues
  intact.
* `Contour.hungerbuhlerWasem_residueTheorem` — HW Thm 3.3.
* `Contour.hasCauchyPV_half_residue` — the single-singularity (`S = {s}`), winding-`½` on-cycle
  case.
* `Contour.hungerbuhlerWasem_residueTheorem_of_simple_poles` — the simple-pole form, with
  conditions (A′) and (B) discharged automatically; the form the argument principle and the
  valence formula need, since a logarithmic derivative has only simple poles.
* `Contour.hasCauchyPV_half_residue_of_simple_pole` — its `S = {s}`, winding-`½` specialization,
  the simple-pole form of `Contour.hasCauchyPV_half_residue`.

## Provenance

Migrated from `residueTheorem_crossing_paper_faithful_clean` of `MultiCrossingCPV.lean`
(re-exported as `hw_3_3_clean_full_mero` in `HW33Clean.lean`) in the AINTLIB
`LeanModularForms` development, restated for a raw curve over `[a, b]`; the basepoint
hypothesis `hγa` is that statement's `hx_notin_S`. See N. Hungerbühler, M. Wasem,
*Non-integer valued winding numbers and a generalized Residue Theorem*, arXiv:1808.00997,
Thm 3.3.
-/

public section

noncomputable section

namespace TauCeti.Contour

open Filter Set Topology

/-- **The winding-weighted residue sum splits off the generalized principal value.** For `f`
holomorphic on `U ∖ S` and meromorphic at each point of the finite `S ⊆ U`, and a **closed**
piecewise-`C¹` immersion `γ` in `U` rooted off the poles, under conditions (A′) and (B) the
set-level Cauchy principal value of `f` along `γ` is the ordinary contour integral of the
analytic remainder of a polar decomposition plus `2πi · Σ_{s ∈ S} n_s(γ) · Res_s f`.

No null-homology is asked of `γ`, so this is the form that survives being summed over the
generators of a formal cycle, none of which need bound on its own
(`TauCeti.Contour.Cycle.hungerbuhlerWasem_residueTheorem`). Discharging the analytic remainder
by the homology Cauchy theorem recovers HW Thm 3.3 itself.

Both parametrization orientations are covered: the reversed case reduces to `a ≤ b` on `(b, a)`
through the orientation lemmas, every ingredient being endpoint-swap invariant. -/
theorem PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions
    {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} (decomp : PolarPartDecomposition f S U)
    (hU : IsOpen U) (h_ord : ∀ s : S, decomp.order s = meromorphicPolarOrderAt f ↑s)
    (hSU : (S : Set ℂ) ⊆ U) {γ : ℝ → ℂ} {a b : ℝ} (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ)) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hA : ConditionAprime γ a b f S) (hB : ConditionB γ a b f) :
    HasCauchyPV γ a b f
      ((∫ t in a..b, deriv γ t • decomp.analyticRemainder (γ t))
        + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber γ a b s * residue f s) := by
  classical
  have hmero : ∀ s ∈ S, MeromorphicAt f s := fun s hs ↦ decomp.meromorphicAt hU (hSU hs)
  -- The oriented case: instantiate the null-homology-free splitting of the polar decomposition,
  -- discharging conditions (A′) and (B) into its per-pole hypotheses.
  have core : ∀ c d : ℝ, c ≤ d → IsPwC1ImmersionOn γ c d → γ c = γ d → γ c ∉ (S : Set ℂ) →
      (∀ t ∈ Set.uIcc c d, γ t ∈ U) → ConditionAprime γ c d f S → ConditionB γ c d f →
      HasCauchyPV γ c d f
        ((∫ t in c..d, deriv γ t • decomp.analyticRemainder (γ t))
          + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber γ c d s * residue f s) := by
    intro c d hcd h_imm hcl hc hcU hA' hB'
    have h_interior : ∀ s : S, ∀ t ∈ Icc c d, γ t = (s : ℂ) → t ∈ Ioo c d := fun s =>
      mem_Ioo_of_closed_of_ne hcl fun h => hc (h ▸ Finset.mem_coe.mpr s.property)
    exact decomp.hasCauchyPV_analyticRemainder_add_residue_sum h_imm hcd hcl hcU h_interior
      (fun s k hk1 _ => hA'.flatOfOrder_of_crossing _ s s.property h_imm hcd (h_interior s)
        (h_ord s) k hk1)
      (fun s => hB'.pow_unit_tangent_eq_of_coeff_ne_zero _ hU hSU s (hmero ↑s s.property) h_imm
        (h_interior s) (h_ord s))
  rcases le_total a b with hab | hba
  · exact core a b hab hγ_imm hclosed hγa hγU hA hB
  · -- reduce the reversed parametrization to the oriented case on `(b, a)`
    have h_core := core b a hba hγ_imm.symm hclosed.symm (fun h => hγa (by rwa [hclosed]))
      (fun t ht => hγU t (by rwa [Set.uIcc_comm])) (conditionAprime_comm.mp hA)
      (conditionB_comm.mp hB)
    have h_exists : ∀ s ∈ S, CauchyPVExistsAt γ b a (fun w => (w - s)⁻¹) s := fun s hs =>
      hγ_imm.symm.cauchyPVExistsAt_inv_sub hba
        (mem_Ioo_of_closed_of_ne hclosed.symm
          (fun h => hγa (hclosed ▸ h ▸ Finset.mem_coe.mpr hs)))
    have h_val : ((∫ t in b..a, deriv γ t • decomp.analyticRemainder (γ t))
          + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber γ b a s * residue f s)
        = -((∫ t in a..b, deriv γ t • decomp.analyticRemainder (γ t))
          + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber γ a b s * residue f s) := by
      have h_sum : (∑ s ∈ S, windingNumber γ b a s * residue f s)
          = -∑ s ∈ S, windingNumber γ a b s * residue f s := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s hs => by
          rw [windingNumber_symm (h_exists s hs)]; ring
      rw [h_sum, intervalIntegral.integral_symm a b]
      ring
    have h := h_core.symm
    rwa [h_val, neg_neg] at h

/-- The Hungerbühler–Wasem theorem for `f` meromorphic at every point of `S` in `U`. -/
private theorem hungerbuhlerWasem_residueTheorem_of_meromorphicAt {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U)
    (S : Finset ℂ) (γ : ℝ → ℂ) (a b : ℝ) (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s) (hnull : IsNullHomologous γ a b U)
    (hA : ConditionAprime γ a b f S) (hB : ConditionB γ a b f) :
    HasCauchyPV γ a b f
      (2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S, windingNumber γ a b s * residue f s)) := by
  classical
  -- The polar-part decomposition of `f` splits the residue sum off the principal value, and the
  -- analytic remainder integrates to `0` by the homology Cauchy theorem.
  -- Restrict to the singularities inside `U`; the others have winding number `0`.
  have hsub : S.filter (· ∈ U) ⊆ S := Finset.filter_subset _ _
  have hf' : DifferentiableOn ℂ f (U \ ((S.filter (· ∈ U) : Finset ℂ) : Set ℂ)) := by
    rwa [Finset.sdiff_coe_filter_mem_eq]
  have hmero' : ∀ s ∈ S.filter (· ∈ U), MeromorphicAt f s := fun s hs ↦
    hmero s (hsub hs) (Finset.mem_filter.mp hs).2
  have h := PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions
    (PolarPartDecomposition.ofMeromorphic hf' hmero') hU
    (fun s => PolarPartDecomposition.ofMeromorphic_order s)
    (fun s hs ↦ (Finset.mem_filter.mp hs).2) hγ_imm hclosed (fun h ↦ hγa (hsub h)) hγU
    (hA.mono hsub) hB
  have hsum : ∑ s ∈ S.filter (· ∈ U), windingNumber γ a b s * residue f s =
      ∑ s ∈ S, windingNumber γ a b s * residue f s :=
    Finset.sum_filter_mem_mul_eq S U fun s hsU ↦ isNullHomologous_iff.mp hnull s hsU
  rwa [PolarPartDecomposition.intervalIntegral_deriv_smul_analyticRemainder_eq_zero
    (PolarPartDecomposition.ofMeromorphic hf' hmero') hU
    hγ_imm.isPiecewiseC1On.absolutelyContinuousOnInterval hγU hclosed hnull, zero_add, hsum] at h

/-- **Splitting off the singular parts at finitely many isolated singularities.** Let `f` be
differentiable on `U ∖ S`, for `U` open and `S` finite, and let `T` be a finite subset of `U`.
Then there are functions `q s`, for `s ∈ T`, each analytic off `s` and tending to `0` at infinity
(the singular part of the Laurent expansion of `f` at `s`), such that `f - ∑_{s ∈ T} q s` is
differentiable on `U ∖ (S ∪ T)` and has a removable singularity at each point of `T`, and the
residue of `f` at each point of `U` is that of `f - ∑_{s ∈ T} q s` plus, at a point `s ∈ T`, that
of `q s`. -/
theorem _root_.DifferentiableOn.exists_sum_singularParts {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {U : Set ℂ} {S T : Finset ℂ}
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (hU : IsOpen U) (hT : ∀ s ∈ T, s ∈ U) :
    ∃ q : ℂ → ℂ → E,
      (∀ s ∈ T, AnalyticOnNhd ℂ (q s) {s}ᶜ ∧ Tendsto (q s) (cocompact ℂ) (𝓝 0)) ∧
      DifferentiableOn ℂ (fun z ↦ f z - ∑ s ∈ T, q s z) (U \ ((S : Set ℂ) ∪ T)) ∧
      (∀ s ∈ T, ∃ g : ℂ → E, AnalyticAt ℂ g s ∧
        (fun z ↦ f z - ∑ s' ∈ T, q s' z) =ᶠ[𝓝[≠] s] g) ∧
      ∀ s ∈ U, residue f s =
        residue (fun z ↦ f z - ∑ s' ∈ T, q s' z) s + if s ∈ T then residue (q s) s else 0 := by
  classical
  choose! q hq hq_lim g hg hfq using fun s (hs : s ∈ T) ↦
    exists_analyticOnNhd_compl_singleton_tendsto_cocompact_sub_analyticAt
      (hf.eventually_differentiableAt_nhdsNE_of_finite hU S.finite_toSet (hT s hs))
  -- Near a point `s ∈ T`, `f` minus the singular parts is analytic.
  have hrem : ∀ s ∈ T, (fun z ↦ f z - ∑ s' ∈ T, q s' z) =ᶠ[𝓝[≠] s]
      fun z ↦ g s z - ∑ s' ∈ T.erase s, q s' z := fun s hs ↦ by
    filter_upwards [hfq s hs] with z hz
    rw [← Finset.add_sum_erase T _ hs, ← hz]
    abel
  have hremA : ∀ s ∈ T, AnalyticAt ℂ (fun z ↦ g s z - ∑ s' ∈ T.erase s, q s' z) s :=
    fun s hs ↦ (hg s hs).sub (Finset.analyticAt_fun_sum _ fun s' hs' ↦
      hq s' (Finset.mem_of_mem_erase hs') s (Finset.ne_of_mem_erase hs').symm)
  have hQ : ∀ z ∉ (T : Set ℂ), AnalyticAt ℂ (fun z ↦ ∑ s ∈ T, q s z) z := fun z hz ↦
    Finset.analyticAt_fun_sum _ fun s hs ↦ hq s hs z fun h ↦ hz (by
      rw [mem_singleton_iff.1 h]
      exact hs)
  refine ⟨q, fun s hs ↦ ⟨hq s hs, hq_lim s hs⟩, (hf.mono (sdiff_subset_sdiff_right
    subset_union_left)).sub fun z hz ↦ (hQ z fun h ↦ hz.2 (Or.inr h)).differentiableAt
      |>.differentiableWithinAt,
    fun s hs ↦ ⟨_, hremA s hs, hrem s hs⟩, fun s hsU ↦ ?_⟩
  have hfs := hf.eventually_differentiableAt_nhdsNE_of_finite hU S.finite_toSet hsU
  by_cases hsT : s ∈ T
  · have hqs : ∀ᶠ z in 𝓝[≠] s, DifferentiableAt ℂ (q s) z :=
      eventually_mem_nhdsWithin.mono fun z hz ↦ (hq s hsT z hz).differentiableAt
    have h2 : residue (f - q s) s = 0 := by
      rw [residue_congr_nhdsNE (f := f - q s) (hfq s hsT),
        residue_eq_zero_of_analyticAt (hg s hsT)]
    rw [residue_sub hfs hqs, sub_eq_zero] at h2
    rw [residue_congr_nhdsNE (hrem s hsT), residue_eq_zero_of_analyticAt (hremA s hsT),
      ite_eq_left hsT, h2, zero_add]
  · have h3 := residue_sub (g := fun z ↦ ∑ s' ∈ T, q s' z) hfs
      (((hQ s hsT).eventually_analyticAt.filter_mono nhdsWithin_le_nhds).mono
        fun _ h ↦ h.differentiableAt)
    rw [residue_eq_zero_of_analyticAt (hQ s hsT), sub_zero] at h3
    rw [ite_eq_right hsT, add_zero]
    exact h3.symm

/-- A function holomorphic off a point `s` that the closed curve avoids, such as the singular part
of a Laurent expansion at `s`, has principal value `2πi · n_s(γ) · Res_s q` along the curve. -/
private theorem hasCauchyPV_of_analyticOnNhd_compl_singleton {γ : ℝ → ℂ} {a b : ℝ} {q : ℂ → ℂ}
    {s : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hs : s ∉ γ '' uIcc a b) (hq : AnalyticOnNhd ℂ q {s}ᶜ) :
    HasCauchyPV γ a b q
      (2 * (Real.pi : ℂ) * Complex.I * (windingNumber γ a b s * residue q s)) := by
  -- The principal value is the contour integral, which the residue theorem for `s` evaluates.
  have hne : ∀ t ∈ uIcc a b, γ t ≠ s := fun t ht h ↦ hs ⟨t, ht, h⟩
  have hint : IntervalIntegrable (fun t ↦ q (γ t) * deriv γ t) MeasureTheory.volume a b :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional.continuousOn_mul
      (ContinuousOn.comp (g := q) (fun z hz ↦ (hq z hz).continuousAt.continuousWithinAt)
        hγ.continuousOn fun t ht ↦ hne t ht)
  have hres := classicalResidueTheorem_nullHomologous (S := {s}) (f := q) isOpen_univ
    (fun z hz ↦ (hq z (by simpa using hz.2)).differentiableAt.differentiableWithinAt) hγ
    (fun _ _ ↦ mem_univ _) hclosed (fun t ht h ↦ hne t ht (by simpa using h))
    (isNullHomologous_iff.mpr fun z hz ↦ absurd (mem_univ z) hz)
  rw [Finset.sum_singleton, smul_eq_mul, smul_eq_mul] at hres
  convert HasCauchyPV.of_integrable hint using 1
  rw [← hres]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul, mul_comm]

/-- **The Hungerbühler–Wasem generalized residue theorem** (HW Thm 3.3): for `f` holomorphic
on `U ∖ S`, and a null-homologous closed piecewise-`C¹` immersion `γ` in `U` rooted off `S` along
which `f` is meromorphic at the points of `S` it meets, under conditions (A′) and (B) the set-level
Cauchy principal value of `f` along `γ` is `2πi · Σ_{s ∈ S} n_s(γ) · Res_s f`, with the generalized
(non-integer) winding numbers as weights — valid when singularities of `f` lie **on** the curve.
The points of `S` in `U` off the curve may be isolated singularities of any kind, and a point of `S`
outside `U` has winding number `0` by null-homology, so nothing is assumed of `f` there. -/
theorem hungerbuhlerWasem_residueTheorem {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (S : Finset ℂ) (γ : ℝ → ℂ) (a b : ℝ) (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b → MeromorphicAt f s)
    (hnull : IsNullHomologous γ a b U)
    (hA : ConditionAprime γ a b f S) (hB : ConditionB γ a b f) :
    HasCauchyPV γ a b f
      (2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S, windingNumber γ a b s * residue f s)) := by
  classical
  have hγ := hγ_imm.isPiecewiseC1On.absolutelyContinuousOnInterval
  -- Split off the singular parts of `f` at the points of `S` in `U` off the curve.
  set T := S.filter fun s ↦ s ∈ U ∧ s ∉ γ '' uIcc a b
  have hTS : ∀ s ∈ T, s ∈ S ∧ s ∈ U ∧ s ∉ γ '' uIcc a b := fun s hs ↦ by
    simpa [T] using hs
  obtain ⟨q, hq, hFd, hFm, hres⟩ := hf.exists_sum_singularParts hU fun s hs ↦ (hTS s hs).2.1
  rw [union_eq_left.2 fun s hs ↦ Finset.mem_coe.2 (hTS s hs).1] at hFd
  have hQ : ∀ t ∈ uIcc a b, AnalyticAt ℂ (fun z ↦ ∑ s ∈ T, q s z) (γ t) := fun t ht ↦
    Finset.analyticAt_fun_sum _ fun s hs ↦ (hq s hs).1 _ fun h ↦ (hTS s hs).2.2 ⟨t, ht, h⟩
  -- The theorem for meromorphic integrands applies to `f` minus those singular parts.
  have hF := hungerbuhlerWasem_residueTheorem_of_meromorphicAt hU S γ a b hγ_imm hclosed hγa hγU
    hFd (fun s hs hsU ↦ by
      by_cases hsT : s ∈ T
      · obtain ⟨g, hg, hfg⟩ := hFm s hsT
        exact hg.meromorphicAt.congr hfg.symm
      · obtain ⟨t, ht, rfl⟩ : s ∈ γ '' uIcc a b := by
          by_contra hcon
          exact hsT (Finset.mem_filter.2 ⟨hs, hsU, hcon⟩)
        exact (hmero _ hs ⟨t, ht, rfl⟩).sub (hQ t ht).meromorphicAt)
    hnull (hA.sub_analyticAt hQ) (hB.sub_analyticAt hQ)
  -- Each singular part integrates along `γ` to its winding-weighted residue.
  have hsing := HasCauchyPV.sum fun s (hs : s ∈ T) ↦
    hasCauchyPV_of_analyticOnNhd_compl_singleton hγ hclosed (hTS s hs).2.2 (hq s hs).1
  convert hF.add hsing using 1
  · funext z
    ring
  · rw [← Finset.mul_sum, ← mul_add, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun s hs ↦ ?_)
    by_cases hsU : s ∈ U
    · rw [hres s hsU, mul_add, apply_ite (windingNumber γ a b s * ·), mul_zero]
      congr 1
      exact if_congr (by simp [T, hs]) rfl rfl
    · rw [isNullHomologous_iff.mp hnull s hsU]
      simp

/-- **Half-residue: the winding-`½` on-cycle case of HW Thm 3.3** — the `S = {s}`
specialisation: when the generalized winding number of the closed, null-homologous immersion
about the on-cycle singularity `s` is `½`, the principal value is `πi · Res_s f`. (Then `s ∈ U`
automatically, since the winding number about a point outside `U` vanishes, so meromorphy is only
asked of `f` at `s` when `s ∈ U`.) -/
theorem hasCauchyPV_half_residue {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (γ : ℝ → ℂ)
    (a b : ℝ) (s : ℂ) (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ≠ s)
    (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U) (hf : DifferentiableOn ℂ f (U \ {s}))
    (hmero : s ∈ U → MeromorphicAt f s) (hnull : IsNullHomologous γ a b U)
    (hA : ConditionAprime γ a b f {s}) (hB : ConditionB γ a b f)
    (hwind : windingNumber γ a b s = 1 / 2) :
    HasCauchyPV γ a b f ((Real.pi : ℂ) * Complex.I * residue f s) := by
  have hsU : s ∈ U := by
    by_contra h
    rw [isNullHomologous_iff.mp hnull s h] at hwind
    norm_num at hwind
  have h := hungerbuhlerWasem_residueTheorem hU {s} γ a b hγ_imm hclosed
    (by simpa using hγa) hγU (by simpa using hf)
    (fun s' hs' _ => (Finset.mem_singleton.mp hs') ▸ hmero hsU) hnull hA hB
  rw [Finset.sum_singleton, hwind] at h
  rw [show (Real.pi : ℂ) * Complex.I * residue f s
    = 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 * residue f s) by ring]
  exact h

/-! ### The simple-pole form

When every prescribed singularity on the curve is at worst a simple pole, conditions (A′) and (B)
hold automatically — first-order flatness is every immersion's geometry, and the sector condition
only constrains poles of order `> 1`. This is HW's own base regime (Thm 3.3's unconditional
case, "`C` only contains singularities of `f` which are poles of order `1`"), and the form
the argument principle and the valence formula need: a logarithmic derivative has only
simple poles. -/

/-- **Condition (A′) is automatic at simple poles.** The only pole order the interior clause can
meet is `1`, discharged by the first-order flatness of the immersion, and the basepoint
`γ (min a b)` is off the singularities.

The curve need not be closed: `ConditionAprime` constrains the basepoint `γ (min a b)`, so
`hymin` is the whole premise the proof consumes. A closed contour supplies it from
`γ a = γ b` together with `γ a ∉ S`, which is what
`hungerbuhlerWasem_residueTheorem_of_simple_poles` does at its call site.

This is an instantiation lemma for `TauCeti.Contour.ConditionAprime`: it exhibits a hypothesis
set a caller can actually supply — a piecewise-`C¹` immersion whose basepoint lies off `S`, with
`f` having at worst simple poles on the curve — under which the condition holds. Where an interior
crossing occurs the flatness clause is met with content rather than by vacuity: the pole order there
is forced to `1` and `IsPwC1ImmersionOn.flatOfOrder_one` supplies the first-order flatness. On a
curve with no interior crossing the clause holds because there is nothing to discharge. -/
theorem conditionAprime_of_simple_poles {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    {S : Finset ℂ} (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hymin : γ (min a b) ∉ (S : Set ℂ))
    (h_simple : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    ConditionAprime γ a b f S := by
  refine ⟨fun s _ => hγ_imm.finite_crossings, fun t₀ ht₀ hmem n hn h_ord => ?_, fun hmem => ?_⟩
  · have h_le := h_simple _ hmem
      ⟨t₀, by rw [← Set.Icc_min_max]; exact Set.Ioo_subset_Icc_self ht₀, rfl⟩
    rw [h_ord] at h_le
    have h_n : n = 1 := by
      have : (-1 : ℤ) ≤ -(n : ℤ) := by exact_mod_cast h_le
      omega
    subst h_n
    exact hγ_imm.flatOfOrder_one ht₀
  · exact absurd hmem hymin

/-- **Condition (B) is automatic when the only poles on the curve are simple.** Both clauses
require an on-curve pole of order greater than one.

The companion instantiation lemma to `conditionAprime_of_simple_poles`: together the two
discharge both regularity hypotheses of HW Thm 3.3 from the same simple-pole hypothesis, which
is what makes `hungerbuhlerWasem_residueTheorem_of_simple_poles` unconditional. -/
theorem conditionB_of_simple_poles {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    {U : Set ℂ} {S : Finset ℂ} (hU : IsOpen U) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (h_simple : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    ConditionB γ a b f := by
  have h_ge (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f (γ t) :=
    hf.neg_one_le_meromorphicOrderAt hU S.finite_toSet.isClosed (hγU t ht)
      fun hs ↦ h_simple _ hs ⟨t, ht, rfl⟩
  refine ⟨fun t₀ ht₀ h_lt => absurd h_lt (not_lt.mpr
      (h_ge t₀ (by rw [← Set.Icc_min_max]; exact Set.Ioo_subset_Icc_self ht₀))),
    fun h_lt => absurd h_lt (not_lt.mpr (h_ge (min a b)
      (by rw [← Set.Icc_min_max]; exact Set.left_mem_Icc.mpr min_le_max)))⟩

/-- **The generalized residue theorem for simple poles** — HW Thm 3.3's unconditional regime:
when every prescribed singularity on the curve is at worst a simple pole of `f`
(`meromorphicOrderAt f s ≥ -1`), conditions (A′) and (B) hold automatically, and the principal
value is the winding-weighted residue sum with no regularity hypotheses beyond the immersion. The
points of `S` in `U` off the curve may be isolated singularities of any kind, and a point of `S`
outside `U` has winding number `0` by null-homology and contributes nothing. The form the
argument principle and the valence formula need. -/
theorem hungerbuhlerWasem_residueTheorem_of_simple_poles {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (S : Finset ℂ) (γ : ℝ → ℂ) (a b : ℝ) (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b → MeromorphicAt f s)
    (hnull : IsNullHomologous γ a b U)
    (h_simple : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    HasCauchyPV γ a b f
      (2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S, windingNumber γ a b s * residue f s)) :=
  hungerbuhlerWasem_residueTheorem hU S γ a b hγ_imm hclosed hγa hγU hf hmero hnull
    (conditionAprime_of_simple_poles hγ_imm
      (by rcases le_total a b with h | h
          · rwa [min_eq_left h]
          · rwa [min_eq_right h, ← hclosed]) h_simple)
    (conditionB_of_simple_poles hU hγU hf h_simple)

/-- **The half-residue theorem at a simple pole**: the `S = {s}`, winding-`½` specialization of
`hungerbuhlerWasem_residueTheorem_of_simple_poles`, with conditions (A′) and (B) discharged
automatically. Since `f` is differentiable on `U ∖ {s}`, the point `s`, at worst a simple pole, is
the only singularity of `f` in `U`, and the principal value is `πi · Res_s f`, for example when `γ`
is the boundary of a half-disc and `s` an interior point of its diameter. With several
singularities, such as the poles of a logarithmic derivative in the argument principle or the
valence formula, use `hungerbuhlerWasem_residueTheorem_of_simple_poles`, where each pole with
winding number `½` contributes the summand `πi · Res_s f`. -/
theorem hasCauchyPV_half_residue_of_simple_pole {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (γ : ℝ → ℂ) (a b : ℝ) (s : ℂ) (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ≠ s)
    (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U) (hf : DifferentiableOn ℂ f (U \ {s}))
    (hmero : s ∈ U → MeromorphicAt f s) (hnull : IsNullHomologous γ a b U)
    (h_simple : s ∈ U → ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s)
    (hwind : windingNumber γ a b s = 1 / 2) :
    HasCauchyPV γ a b f ((Real.pi : ℂ) * Complex.I * residue f s) := by
  have htrace : ∀ z ∈ ({s} : Finset ℂ), z ∈ γ '' Set.uIcc a b →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z := by
    intro z hz hmem
    obtain rfl : z = s := Finset.mem_singleton.mp hz
    obtain ⟨t, ht, hts⟩ := hmem
    exact h_simple (hts ▸ hγU t ht)
  exact hasCauchyPV_half_residue hU γ a b s hγ_imm hclosed hγa hγU hf hmero hnull
    (conditionAprime_of_simple_poles hγ_imm
      (by rcases le_total a b with h | h
          · simpa [min_eq_left h] using hγa
          · simpa [min_eq_right h, ← hclosed] using hγa) htrace)
    (conditionB_of_simple_poles hU hγU (S := {s}) (by simpa using hf) htrace)
    hwind

end TauCeti.Contour

end
