/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Cuspidal
public import TauCeti.RepresentationTheory.Automorphic.Smoothing.Basic
import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Integrable
import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.LocallyIntegrable
import TauCeti.RepresentationTheory.Automorphic.SchwartzFunction

/-!
# Constant terms and smoothing by adelic Schwartz functions

An adelic Schwartz function `Φ` on `G × Gf` acts on a measurable function `φ` of moderate growth by
`(R(Φ) φ) x = ∫ p, Φ p * φ (x * p) ∂(μ.prod m)`, and `R(Φ) φ` is smooth of finite level. If `φ` is
left invariant under `Γ`, its constant term along `N` is the average of `φ (n * x)` over
`(Γ ∩ N) \ N`. The first operation is an average over right translations and the second over left
translations, so they commute:

`(R(Φ) φ)_N = R(Φ) φ_N`.

The double integral converges absolutely: since `(Γ ∩ N) \ N` is compact, the growth estimate of
`φ (n * x)` is uniform in `n ∈ N`. In particular, if all constant terms of `φ` along a family of
subgroups vanish, then `R(Φ) φ` is cuspidal for that family.

## Main results

* `TauCeti.GroupHeight.constantTerm_mem_moderateGrowthSubmodule`: the constant term of a measurable
  function of moderate growth has the same properties.
* `TauCeti.AdelicSchwartzFunction.constantTerm_smoothing`: `(R(Φ) φ)_N = R(Φ) φ_N`.
* `TauCeti.AdelicSchwartzFunction.smoothing_mem_cuspidalFunctions`: smoothing preserves the
  vanishing of constant terms.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

/-- The constant term of a measurable left `Γ ∩ N`-invariant function of moderate growth is
measurable of moderate growth. Measurability is meant almost everywhere, for a left invariant
measure. -/
theorem GroupHeight.constantTerm_mem_moderateGrowthSubmodule {𝕜 V 𝒢 : Type*} [SeminormedRing 𝕜]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V] [Group 𝒢]
    [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [SecondCountableTopology 𝒢] [MeasurableSpace 𝒢]
    [BorelSpace 𝒢] {H : GroupHeight 𝒢} {μ : Measure 𝒢} [μ.IsMulLeftInvariant] [SFinite μ]
    {Γ N : Subgroup 𝒢} [LocallyCompactSpace N] [CompactSpace (N ⧸ Γ.subgroupOf N)] {φ : 𝒢 → V}
    (hφ : φ ∈ H.moderateGrowthSubmodule 𝕜 V μ) (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, φ (γ * x) = φ x) :
    Γ.constantTerm N φ ∈ H.moderateGrowthSubmodule 𝕜 V μ := by
  obtain ⟨hφm, hφg⟩ := mem_moderateGrowthSubmodule.1 hφ
  refine mem_moderateGrowthSubmodule.2 ⟨⟨_, Γ.stronglyMeasurable_constantTerm N
    hφm.stronglyMeasurable_mk, Γ.constantTerm_congr_ae N hφm.ae_eq_mk⟩, ?_⟩
  refine hφg.constantTerm H.nonneg (fun C _ hC ↦ ?_) hinv
  obtain ⟨c, -, hc⟩ := H.exists_forall_mem_mul_le hC
  exact ⟨c, 1, zero_le_one, fun k hk x ↦ by simpa using (hc k hk x).1.1⟩

namespace AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf] [SecondCountableTopology Gf]
  [MeasurableSpace Gf] [BorelSpace Gf]
  {μ : Measure G} [μ.IsMulLeftInvariant] {m : Measure Gf} [SFinite m] [IsFiniteMeasureOnCompacts m]
  [m.IsMulLeftInvariant]
  {K : GroupHeight (G × Gf)} (hK : K.restrictFst.HasIntegrableInvPow μ) {Γ : Subgroup (G × Gf)}
  (Φ : AdelicSchwartzFunction I K.restrictFst Gf) (φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m))

section ConstantTerm

variable {N : Subgroup (G × Gf)} [LocallyCompactSpace N] [T2Space N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]

/-- **The constant term commutes with smoothing**: `(R(Φ) φ)_N = R(Φ) φ_N` for a measurable left
`Γ`-invariant function `φ` of moderate growth. The equality holds at every point, although `φ_N`
is defined by the values of `φ` on null sets. -/
theorem constantTerm_smoothing [SecondCountableTopology N]
    (hinv : ∀ γ ∈ Γ, ∀ x, φ.val (γ * x) = φ.val x) :
    adelicSmoothFunctions.constantTerm I Γ N
        ⟨smoothing hK Φ φ, smoothing_mem_leftInvariant hK Φ φ hinv⟩ =
      smoothing (m := m) hK Φ ⟨Γ.constantTerm N φ.val,
        have := hK.sigmaFinite
        GroupHeight.constantTerm_mem_moderateGrowthSubmodule φ.property fun γ hγ ↦
          hinv γ hγ.1⟩ := by
  borelize ↥N
  have := hK.sigmaFinite
  obtain ⟨hφm, hφg⟩ := GroupHeight.mem_moderateGrowthSubmodule.1 φ.property
  -- `φ (n * p)` is bounded by a multiple of `K p ^ r`, uniformly in `n ∈ N`
  obtain ⟨r, -, A, hA, hφA⟩ := hasModerateGrowth_iff.1 hφg
  obtain ⟨C, -, hC, hφC⟩ := Γ.exists_isCompact_forall_exists_apply_mul_eq N
  obtain ⟨c, hc, hmul⟩ := K.exists_forall_mem_mul_rpow_le hC r
  obtain ⟨B, k, -, hmul'⟩ := K.exists_mul_rpow_le r
  refine Subtype.ext <| funext fun x ↦ ?_
  simp only [adelicSmoothFunctions.coe_constantTerm, smoothing_apply, Subgroup.constantTerm_def,
    average_eq', mul_assoc, ← integral_const_mul]
  -- the double integral converges absolutely, so the integrations can be exchanged
  refine integral_integral_swap ((((integrable_pow_mul_norm hK Φ k (m := m)).const_mul
    (A * (c * (B * K x ^ r)))).comp_snd _).mono' ?_ (.of_forall fun z ↦ ?_))
  · exact (Φ.continuous.comp continuous_snd).aestronglyMeasurable.mul
      (hφm.comp_quasiMeasurePreserving (.prod_of_right (by fun_prop) (.of_forall fun n ↦
        ((measurePreserving_mul_left _ (n : G × Gf)).comp
          (measurePreserving_mul_left _ x)).quasiMeasurePreserving)))
  · obtain ⟨n, hn, hzn⟩ := hφC (fun γ hγ ↦ hinv γ hγ.1) z.1 z.1.property (x * z.2)
    calc ‖Φ z.2 * φ.val (z.1 * (x * z.2))‖
        ≤ ‖Φ z.2‖ * (A * (c * (B * (K x ^ r * K z.2 ^ k)))) := by
          rw [norm_mul, hzn]
          gcongr
          refine (hφA _).trans ?_
          gcongr
          exact (hmul n hn _).trans (by gcongr; exact hmul' x z.2)
      _ = _ := by ring

end ConstantTerm

/-- **Smoothing preserves cuspidality**: if the constant terms of a measurable left `Γ`-invariant
function `φ` of moderate growth along the subgroups `N i` vanish, then `R(Φ) φ` is cuspidal for the
family `N`. -/
theorem smoothing_mem_cuspidalFunctions {ι : Type*} {N : ι → Subgroup (G × Gf)}
    [∀ i, LocallyCompactSpace (N i)] [∀ i, SecondCountableTopology (N i)] [∀ i, T2Space (N i)]
    [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
    (hinv : ∀ γ ∈ Γ, ∀ x, φ.val (γ * x) = φ.val x)
    (hφN : ∀ i, Γ.constantTerm (N i) φ.val = 0) :
    ⟨smoothing hK Φ φ, smoothing_mem_leftInvariant hK Φ φ hinv⟩ ∈
      adelicSmoothFunctions.cuspidalFunctions I Γ N := by
  refine adelicSmoothFunctions.mem_cuspidalFunctions_iff.2 fun i ↦ ?_
  rw [constantTerm_smoothing hK Φ φ hinv]
  exact Subtype.ext <| funext fun x ↦ by simp [hφN i]

end AdelicSchwartzFunction

end TauCeti
