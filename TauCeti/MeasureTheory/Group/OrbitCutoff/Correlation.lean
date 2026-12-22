/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.GroupTheory.Coset.Normalizer

/-!
# Unfolding Petersson pairings of Poincaré series

For a discrete subgroup of a locally compact group, the pairing of two periodized seeds on the
quotient unfolds to the sum of the correlations of one seed with the translates of the other.
For seeds supported on finite-place cosets, the finite-place integrals select the matching
translates and contribute the volume of the level subgroup.

## References

For classical Poincaré series of integrable functions, see:

* H. Petersson, *Theorie der automorphen Formen beliebiger reeller Dimension und ihre
  Darstellung durch eine neue Art Poincaréscher Reihen*, Math. Ann. 103 (1930).
* R. Godement, *Série de Poincaré et Spitzenformen*, Séminaire Henri Cartan 10 (1957–1958),
  exposé 10, §4, Théorèmes 5 and 5 bis.
* G. Muić, *On a construction of certain classes of cuspidal automorphic forms via Poincaré
  series*, Math. Ann. 343 (2009), for the adelic setting.

The formal source is `New.Filling.Fits.petersson_poincare` in `grh-lean`,
`grh/src/New/Spanning/Unfolding/PoincareSeries.lean` at `72fead1`.
-/

public section

open MeasureTheory Measure
open scoped ComplexConjugate Pointwise

namespace Subgroup

section Unfolding

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] {μ : Measure G} [μ.IsHaarMeasure]

/-- The Petersson pairing of two Poincaré series, with the second seed in the conjugate slot,
is the sum of the correlation integrals on the full group. Absolute integrability of the
translated products with respect to Haar times counting measure gives unconditional convergence
of the series of integrals. The identity uses the usual `tsum` convention for nonsummable series;
for convergent Poincaré series it gives their actual pairing. -/
theorem hasSum_integral_mul_conj_translate {𝕜 : Type*} [RCLike 𝕜] {f g : G → 𝕜}
    (hfg : Integrable (fun p : G × Γ ↦ f p.1 * conj (g ((p.2 : G)⁻¹ * p.1))) (μ.prod count)) :
    HasSum (fun γ : Γ ↦ ∫ x, f x * conj (g ((γ : G)⁻¹ * x)) ∂μ)
      (∫ x, (∑' γ : Γ, f ((γ : G) * x)) * conj (∑' γ : Γ, g ((γ : G) * x))
        ∂Γ.cutoffMeasure μ) := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  let k (γ : Γ) (x : G) := f x * conj (g ((γ : G)⁻¹ * x))
  let F (x : G) := ∑' γ : Γ, k γ x
  have hF : Integrable F μ := integrable_tsum_of_integrable_prod_count (k := k) hfg
  -- With the first translate fixed at γ, substitute δ ↦ δ⁻¹ γ in the second sum.
  have hpoint (x : G) : (∑' γ : Γ, F ((γ : G) * x)) =
      (∑' γ : Γ, f ((γ : G) * x)) * conj (∑' γ : Γ, g ((γ : G) * x)) := by
    have hterm (γ : Γ) : F ((γ : G) * x) = f ((γ : G) * x) * conj (∑' δ : Γ, g ((δ : G) * x)) := by
      let e : Γ ≃ Γ := (Equiv.inv Γ).trans (Equiv.mulRight γ)
      have he (δ : Γ) : (e δ : G) = (δ : G)⁻¹ * γ := rfl
      simp only [F, k, ← mul_assoc, ← he, tsum_mul_left, ← RCLike.conj_tsum]
      rw [e.tsum_eq (fun δ : Γ ↦ g ((δ : G) * x))]
    simp only [hterm, tsum_mul_right]
  rw [← integral_congr_ae (.of_forall hpoint), (Γ.integral_cutoffMeasure_tsum hF).2,
    ← integral_prod_count_eq_integral_tsum (k := k) hfg, integral_prod_symm _ hfg]
  exact hasSum_integral_count hfg.integral_prod_right

end Unfolding

section Product

open scoped ENNReal

variable {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
  [IsTopologicalGroup A] [IsTopologicalGroup B] [LocallyCompactSpace A] [LocallyCompactSpace B]
  [T2Space A] [T2Space B] [SecondCountableTopology A] [SecondCountableTopology B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
  {μ : Measure A} {ν : Measure B} [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open Classical in
/-- For Poincaré series built from real-place functions supported on single finite-place cosets,
the Petersson pairing after right translation by `k` is a sum of real-place amplitudes. A term
survives precisely when the relative finite component belongs to `kJ`. Each surviving term is
weighted by the volume of `J`. The convergence hypothesis is a bound on the sum of absolute
real-place overlaps, multiplied by that volume. -/
theorem hasSum_integral_indicator_mul_conj_translate {𝕜 : Type*} [RCLike 𝕜]
    (Γ : Subgroup (A × B)) [DiscreteTopology Γ] (J : Subgroup B) (hJ : MeasurableSet (J : Set B))
    {k : B} (hk : k ∈ Subgroup.normalizer (J : Set B)) (a a' : B) {f g : A → 𝕜}
    (hf : Measurable f) (hg : Measurable g)
    (habs : (∑' γ : Γ, if a⁻¹ * (γ : A × B).2 * a' ∈ k • (J : Set B) then
      ∫⁻ y, ‖f y‖ₑ * ‖g ((γ : A × B).1⁻¹ * y)‖ₑ ∂μ else 0) * ν (J : Set B) < ∞) :
    let F : A × B → 𝕜 := (Prod.snd ⁻¹' (a • (J : Set B))).indicator (f ∘ Prod.fst)
    let H : A × B → 𝕜 := (Prod.snd ⁻¹' (a' • (J : Set B))).indicator (g ∘ Prod.fst)
    HasSum (fun γ : Γ ↦ if a⁻¹ * (γ : A × B).2 * a' ∈ k • (J : Set B) then
      (ν.real (J : Set B) : 𝕜) * ∫ y, f y * conj (g ((γ : A × B).1⁻¹ * y)) ∂μ else 0)
      (∫ x, (∑' γ : Γ, F ((γ : A × B) * x)) *
        conj (∑' γ : Γ, H ((γ : A × B) * x * (1, k))) ∂Γ.cutoffMeasure (μ.prod ν)) := by
  intro F H
  have : Countable Γ := countable_of_Lindelof_of_discrete
  let S : Set B := a • (J : Set B)
  let C (γ : Γ) : Prop := a⁻¹ * (γ : A × B).2 * a' ∈ k • (J : Set B)
  let K (γ : Γ) (y : A) := if C γ then f y * conj (g ((γ : A × B).1⁻¹ * y)) else 0
  let L (γ : Γ) (x : A × B) := F x * conj (H ((γ : A × B)⁻¹ * x * (1, k)))
  have hS : MeasurableSet S := hJ.const_smul a
  have hK (γ : Γ) : Measurable (K γ) := by
    unfold K
    split_ifs
    · exact hf.mul (RCLike.conjCLE.continuous.measurable.comp (hg.comp (measurable_const_mul _)))
    · exact measurable_const
  -- Separate the real-place overlap from the finite coset indicator.
  have hL (γ : Γ) (x : A × B) : L γ x = K γ x.1 * S.indicator (fun _ ↦ 1) x.2 := by
    by_cases hx : x.2 ∈ S
    · have hcoset : (γ : A × B).2⁻¹ * x.2 * k ∈ a' • (J : Set B) ↔ C γ :=
        J.inv_mul_mul_mem_leftCoset_iff hk hx
      by_cases hγ : C γ <;> simp [L, F, H, K, S, hx, hγ, hcoset]
    · simp [L, F, S, hx, Set.indicator_of_notMem]
  have hmeas : Measurable (fun p : (A × B) × Γ ↦ L p.2 p.1) := by
    refine measurable_from_prod_countable_left fun γ ↦ ?_
    simp only [hL]
    exact ((hK γ).comp measurable_fst).mul ((measurable_const.indicator hS).comp measurable_snd)
  have hlin (γ : Γ) : ∫⁻ x, ‖L γ x‖ₑ ∂μ.prod ν = (∫⁻ y, ‖K γ y‖ₑ ∂μ) * ν (J : Set B) := by
    simp only [hL, eNorm_mul, eNorm_indicator_eq_indicator_eNorm, eNorm_one]
    have hv : (∫⁻ x, S.indicator (fun _ ↦ 1) x ∂ν) = ν (J : Set B) := by
      simpa only [Pi.one_def, S, measure_smul ν] using lintegral_indicator_one (μ := ν) hS
    rw [lintegral_prod_mul (f := fun y ↦ ‖K γ y‖ₑ) (g := S.indicator fun _ ↦ 1)
      (hK γ).eNorm.aemeasurable (measurable_const.indicator hS).aemeasurable, hv]
  have hint : Integrable (fun p : (A × B) × Γ ↦ L p.2 p.1) ((μ.prod ν).prod count) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm.aemeasurable, lintegral_count]
    simp only [hlin, ENNReal.tsum_mul_right]
    have he (γ : Γ) : (∫⁻ y, ‖K γ y‖ₑ ∂μ) =
        if C γ then ∫⁻ y, ‖f y‖ₑ * ‖g ((γ : A × B).1⁻¹ * y)‖ₑ ∂μ else 0 := by
      by_cases hγ : C γ <;> simp [K, hγ, eNorm_mul]
    simpa only [he, C] using habs
  have hsum := Γ.hasSum_integral_mul_conj_translate (f := F) (g := fun x ↦ H (x * (1, k))) hint
  refine HasSum.congr_fun hsum fun γ ↦ ?_
  symm
  calc
    (∫ x, L γ x ∂μ.prod ν) = (ν.real (J : Set B) : 𝕜) * ∫ y, K γ y ∂μ := by
      have hmass : ∫ x, S.indicator (fun _ ↦ (1 : 𝕜)) x ∂ν = (ν.real (J : Set B) : 𝕜) := by
        rw [integral_indicator_const (1 : 𝕜) hS, measureReal_def, measureReal_def, measure_smul ν,
          RCLike.real_smul_eq_coe_mul, mul_one]
      simp only [hL]
      rw [integral_prod_mul (K γ) (S.indicator fun _ ↦ 1), hmass, mul_comm]
    _ = _ := by by_cases hγ : C γ <;> simp [K, C, hγ]

end Product

end Subgroup
