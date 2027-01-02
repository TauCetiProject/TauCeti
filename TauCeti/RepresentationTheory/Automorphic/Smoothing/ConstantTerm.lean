/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.Smoothing.FinalTopology
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.FinalTopology.ConstantTerm
import TauCeti.RepresentationTheory.Automorphic.SchwartzFunction

/-!
# Smoothing commutes with constant terms

Let `G` be a second countable real Lie group and `Gf` a topological group, for instance the
archimedean and the finite adelic points of a reductive group, with left-invariant measures `μ` and
`m`, where `m` is s-finite and finite on compact sets. Let `K` be a height on `G × Gf` such that
some negative power of `K (·, 1)` is `μ`-integrable. An adelic Schwartz function `Φ` acts on a
function `φ` of moderate growth by `(R(Φ) φ) x = ∫ p, Φ p * φ (x * p) ∂(μ.prod m)`.

Let `Γ` and `N` be subgroups of `G × Gf`, where `N` is locally compact, second countable and
Hausdorff, such that `Γ ∩ N` is discrete and cocompact in `N`. The constant term of a left
`Γ`-invariant function along `N` is an integral over left translations, so it commutes with `R(Φ)`:

`(R(Φ) φ)_N = R(Φ) φ_N`.

In particular the operators `R(Φ)` preserve the cuspidal functions of uniform moderate growth.

## Main results

* `TauCeti.AdelicSchwartzFunction.constantTerm_smoothing_apply`: the identity for a Borel measurable
  function of moderate growth.
* `TauCeti.UniformGrowthStage.constantTerm_smoothing`,
  `TauCeti.UniformModerateGrowth.constantTerm_smoothing`: the identity for functions of uniform
  moderate growth, with fixed level and exponent, and in the whole space.
* `TauCeti.UniformGrowthStage.smoothing_mem_cuspidal`,
  `TauCeti.UniformModerateGrowth.smoothing_mem_cuspidal`: smoothing preserves cuspidal functions.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.8 and 2.5.10,
  pp. 18–19.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open Asymptotics MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

open adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf]
  [MeasurableSpace Gf] [BorelSpace Gf] {K : GroupHeight (G × Gf)} {Γ : Subgroup (G × Gf)}
  {μ : Measure G} [μ.IsMulLeftInvariant] (hK : K.restrictFst.HasIntegrableInvPow μ)

section Single

variable {N : Subgroup (G × Gf)} [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]

namespace AdelicSchwartzFunction

variable {m : Measure Gf} [SFinite m] [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant]

/-- **Smoothing commutes with the constant term**: `(R(Φ) φ)_N = R(Φ) φ_N` for a Borel measurable
function `φ` of moderate growth which is left invariant under `Γ ∩ N`. -/
theorem constantTerm_smoothing_apply (Φ : AdelicSchwartzFunction I K.restrictFst Gf)
    (φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) (hφ : Measurable φ.val)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, φ.val (γ * x) = φ.val x) (x : G × Gf) :
    Γ.constantTerm N (smoothing hK Φ φ).val x =
      ∫ p, Φ p * Γ.constantTerm N φ.val (x * p) ∂μ.prod m := by
  have := hK.sigmaFinite
  borelize ↥N
  obtain ⟨C, ρ, hC, _, hρC, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  have hφ' : Measurable[borel (G × Gf), borel ℂ] φ.val := by
    rwa [← BorelSpace.measurable_eq, ← BorelSpace.measurable_eq]
  have hinv' : ∀ γ ∈ Γ ⊓ N, ∀ x, (smoothing hK Φ φ).val (γ * x) = (smoothing hK Φ φ).val x :=
    fun γ hγ x ↦ by simp only [smoothing_apply, mul_assoc, hinv γ hγ]
  obtain ⟨r, -, A, hA, hN⟩ :=
    hasModerateGrowth_iff.1 (GroupHeight.mem_moderateGrowthSubmodule.1 φ.property).2
  obtain ⟨c, hc, hcmul⟩ :=
    K.exists_forall_mem_mul_rpow_le (hC.image continuous_subtypeVal) r
  obtain ⟨c', k, _, hmul⟩ := K.exists_mul_rpow_le r
  -- The integrand is dominated by a multiple of `K ^ k * ‖Φ‖`, uniformly for `n` in `C`.
  have hint : Integrable (fun z : N × (G × Gf) ↦ Φ z.2 * φ.val (z.1 * x * z.2))
      (ρ.prod (μ.prod m)) := by
    refine (((integrable_pow_mul_norm hK Φ k (m := m)).const_mul
      (A * (c * (c' * K x ^ r)))).comp_snd ρ).mono' ?_ ?_
    · exact ((Φ.continuous.comp continuous_snd).measurable.mul
        (hφ.comp (by fun_prop : Continuous fun z : N × (G × Gf) ↦
          (z.1 : G × Gf) * x * z.2).measurable)).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρC] with z hz
      calc ‖Φ z.2 * φ.val (z.1 * x * z.2)‖
          ≤ ‖Φ z.2‖ * (A * (c * (c' * (K x ^ r * K z.2 ^ k)))) := by
            rw [norm_mul, mul_assoc]
            gcongr
            refine (hN _).trans ?_
            gcongr
            refine (hcmul _ (Set.mem_image_of_mem _ hz) _).trans ?_
            gcongr
            exact hmul x z.2
        _ = A * (c * (c' * K x ^ r)) * (K z.2 ^ k * ‖Φ z.2‖) := by ring
  rw [hρ (adelicSmoothFunctions.continuous _).borel_measurable hinv']
  simp only [smoothing_apply, hρ hφ' hinv, ← integral_const_mul]
  rw [integral_integral_swap hint]
  simp only [mul_assoc]

end AdelicSchwartzFunction

variable (m : Measure Gf) [SFinite m] [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant]

/-- **Smoothing commutes with the constant term** on the functions of uniform moderate growth. -/
theorem UniformModerateGrowth.constantTerm_smoothing
    (Φ : AdelicSchwartzFunction I K.restrictFst Gf) (f : UniformModerateGrowth I K Γ) :
    constantTerm I K Γ N (smoothing m hK Φ f) = smoothing m hK Φ (constantTerm I K Γ N f) :=
  ext <| Subtype.ext <| funext fun x ↦ by
    have h := AdelicSchwartzFunction.constantTerm_smoothing_apply (Γ := Γ) (N := N) hK Φ
      (toModerateGrowth I K Γ (μ.prod m) f) (by
        rw [coe_toModerateGrowth]
        exact (adelicSmoothFunctions.continuous _).measurable)
      (fun γ hγ x ↦ by
        rw [coe_toModerateGrowth]
        exact mem_leftInvariant_iff.1 (uniformModerateGrowth_le_leftInvariant (toSmooth_mem f))
          γ hγ.1 x) x
    simpa only [toSmooth_constantTerm, coe_constantTerm, coe_toLeftInvariant, toSmooth_smoothing,
      AdelicSchwartzFunction.smoothing_apply, coe_toModerateGrowth] using h

variable {C : Compacts Gf} {J J' : OpenSubgroup Gf} {r : ℝ}

/-- **Smoothing commutes with the constant term** on the functions of uniform moderate growth of
fixed level and exponent. -/
theorem UniformGrowthStage.constantTerm_smoothing
    (φ : adelicSchwartzStage I K.restrictFst (C : Set Gf) (J' : Subgroup Gf))
    (f : UniformGrowthStage I K Γ J.toSubgroup r) :
    constantTerm I K Γ N J'.toSubgroup r (smoothing Γ m hK C J.toSubgroup J' r φ f) =
      smoothing _ m hK C J.toSubgroup J' r φ (constantTerm I K Γ N J.toSubgroup r f) :=
  UniformModerateGrowth.ofStage_injective <| by
    rw [← UniformModerateGrowth.constantTerm_ofStage, ← UniformModerateGrowth.smoothing_ofStage,
      ← UniformModerateGrowth.smoothing_ofStage, UniformModerateGrowth.constantTerm_smoothing,
      UniformModerateGrowth.constantTerm_ofStage]

end Single

section Family

variable {ι : Type*} {N : ι → Subgroup (G × Gf)}
  [∀ i, LocallyCompactSpace (N i)] [∀ i, SecondCountableTopology (N i)] [∀ i, T2Space (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
  (m : Measure Gf) [SFinite m] [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant]

/-- **Smoothing preserves the cuspidal functions** of uniform moderate growth. -/
theorem UniformModerateGrowth.smoothing_mem_cuspidal
    (Φ : AdelicSchwartzFunction I K.restrictFst Gf) {f : UniformModerateGrowth I K Γ}
    (hf : f ∈ cuspidal I K Γ N) : smoothing m hK Φ f ∈ cuspidal I K Γ N :=
  mem_cuspidal_iff.2 fun i ↦ by
    rw [constantTerm_smoothing, mem_cuspidal_iff.1 hf i, map_zero]

variable {C : Compacts Gf} {J J' : OpenSubgroup Gf} {r : ℝ}

/-- **Smoothing preserves the cuspidal functions** of uniform moderate growth of fixed level and
exponent. The level of `R(Φ) f` is that of `Φ`. -/
theorem UniformGrowthStage.smoothing_mem_cuspidal
    (φ : adelicSchwartzStage I K.restrictFst (C : Set Gf) (J' : Subgroup Gf))
    {f : UniformGrowthStage I K Γ J.toSubgroup r} (hf : f ∈ cuspidal I K Γ J.toSubgroup r N) :
    smoothing Γ m hK C J.toSubgroup J' r φ f ∈ cuspidal I K Γ J'.toSubgroup r N :=
  mem_cuspidal_iff.2 fun i ↦ by
    rw [constantTerm_smoothing, mem_cuspidal_iff.1 hf i, map_zero]

end Family

end TauCeti
