/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
import TauCeti.MeasureTheory.Function.Lp.DenseSpan

/-!
# Orthogonal projections from Fourier symbols

Full-core Fourier multiplier realizations inherit orthogonal idempotence from their
symbols, even when the symbol identities hold only almost everywhere. The proof uses
composition on the inverse Fourier core and its density at finite exponents. This gives
the algebraic projection identities needed for sharp frequency decompositions without
a uniform bound on the family or any particular geometry of its frequency sets.

For projections that act by frequency restrictions on the core, density of finite sums
of ranges at a finite exponent gives a dense class of tests with prescribed frequency support.
Scalar density of such tests suffices for density with arbitrary complex Banach fibres.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.3.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace TauCeti

open fourierInvLpDomain

variable {V X ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Bounded full-core realizations of almost-everywhere orthogonal idempotent Fourier
symbols are orthogonal idempotents at every finite exponent `p ≥ 1`. The index type is
arbitrary, and no uniform bound on the realizations is required. -/
theorem orthogonalIdempotents_of_fourier [DecidableEq ι] (hp : p ≠ ∞)
    {m : ι → V → X →L[ℂ] X} (hm : ∀ i, IsFourierSymbol volume (m i))
    (hcomp : ∀ i j, ∀ᵐ ξ ∂volume,
      (m i ξ).comp (m j ξ) = if i = j then m i ξ else 0)
    (D : ι → Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V))
    (hD : ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (D i (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m i ξ (a ξ))) :
    OrthogonalIdempotents D := by
  apply OrthogonalIdempotents.iff_mul_eq.mpr
  intro j k
  apply DFunLike.coe_injective
  refine (fourierInvLpDomain.denseRange_toLp (V := V) (X := X) hp).equalizer
    (D j * D k).continuous (if j = k then D j else 0).continuous ?_
  funext a
  have hint := (hm k).integrable_apply (integrable a)
  have hDjDk := (D j).comp_apply_of_fourier (D k) (hD k) (hD j)
    a (integrable a) (memLp a) hint
  rw [← fourierInvLpDomain.toLp_def a] at hDjDk
  have heq : (fun ξ ↦ m j ξ (m k ξ ((a : V → X) ξ))) =ᵐ[volume]
      if j = k then (fun ξ ↦ m j ξ ((a : V → X) ξ)) else 0 := by
    filter_upwards [hcomp j k] with ξ hξ
    have hid := congrArg (fun T : X →L[ℂ] X ↦ T ((a : V → X) ξ)) hξ
    split_ifs at * <;> simpa only [ContinuousLinearMap.comp_apply, zero_apply, Pi.zero_apply]
      using hid
  have hfourier := funext (Real.fourierInv_congr_ae heq)
  rw [hfourier] at hDjDk
  by_cases hjk : j = k
  · apply Lp.ext
    rw [ite_eq_left hjk] at hDjDk
    simpa only [Function.comp_apply, mul_apply_eq_comp, ite_eq_left hjk,
      fourierInvLpDomain.toLp_def] using
      hDjDk.trans (hD j a (integrable a) (memLp a)).symm
  · simp only [ite_eq_right hjk]
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hz : 𝓕⁻ (0 : V → X) = 0 := by
      ext x
      simp [Real.fourierInv_eq]
    simpa only [Function.comp_apply, mul_apply_eq_comp, ite_eq_right hjk, hz] using hDjDk

/-- For `1 ≤ p < ∞`, suppose a projection family acts on the inverse Fourier core by
restricting frequencies to null-measurable sets. If finite sums of ranges are dense,
then so are finite sums of inverse transforms of core data supported in the corresponding
sets. -/
theorem ProjectionFamily.dense_sum_fourierInv_of_indicator
    (D : ProjectionFamily ι ℂ (Lp X p (volume : Measure V))) (hp : p ≠ ∞)
    (hd : Dense D.finiteSumsOfRanges) {Q : ι → Set V}
    (hQ : ∀ i, NullMeasurableSet (Q i) volume)
    (hD : ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (D.component i (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ ((Q i).indicator a)) :
    Dense {f : Lp X p (volume : Measure V) |
      ∃ (S : Finset ι) (a : S → fourierInvLpDomain V X p),
        (∀ i : S, Function.support (a i : V → X) ⊆ Q i.val) ∧
        f = ∑ i, fourierInvLpDomain.toLp (a i)} := by
  intro f
  refine closure_minimal ?_ isClosed_closure (hd f)
  intro x hx
  obtain ⟨S, y, rfl⟩ := (D.mem_finiteSumsOfRanges_iff x).mp hx
  refine (fourierInvLpDomain.denseRange_toLp hp).induction_on y
    (isClosed_closure.preimage (D.partialSum S).continuous) fun a ↦ subset_closure ?_
  have ha := fourierInvLpDomain.integrable a
  have he (i : S) := hD i.val a ha (fourierInvLpDomain.memLp a)
  let b (i : S) : fourierInvLpDomain V X p :=
    ⟨(Q i.val).indicator (a : V → X), mem_fourierInvLpDomain.mpr
      ⟨ha.indicator₀ (hQ i.val), (Lp.memLp _).ae_eq (he i)⟩⟩
  refine ⟨S, b, fun _ ↦ Set.support_indicator_subset, ?_⟩
  rw [D.partialSum_apply, ← Finset.sum_coe_sort, fourierInvLpDomain.toLp_def a]
  exact Finset.sum_congr rfl fun i _ ↦
    Lp.ext ((he i).trans (fourierInvLpDomain.toLp_ae (b i)).symm)

/-- Density of finite inverse Fourier sums with prescribed frequency supports transfers
from scalars to every complex Banach space for `1 ≤ p < ∞`. The sets may overlap.
Taking the sum of the supported subspaces combines repeated indices into a single datum. -/
theorem dense_sum_fourierInv_of_dense_scalar (hp : p ≠ ∞) {Q : ι → Set V}
    (hd : Dense {f : Lp ℂ p (volume : Measure V) |
      ∃ (S : Finset ι) (a : S → fourierInvLpDomain V ℂ p),
        (∀ i : S, Function.support (a i : V → ℂ) ⊆ Q i.val) ∧
        f = ∑ i, fourierInvLpDomain.toLp (a i)}) :
    Dense {f : Lp X p (volume : Measure V) |
      ∃ (S : Finset ι) (a : S → fourierInvLpDomain V X p),
        (∀ i : S, Function.support (a i : V → X) ⊆ Q i.val) ∧
        f = ∑ i, fourierInvLpDomain.toLp (a i)} := by
  let M (i : ι) : Submodule ℂ (Lp X p (volume : Measure V)) :=
    ((Submodule.pi (Q i)ᶜ fun _ ↦ (⊥ : Submodule ℂ X)).comap
      (fourierInvLpDomain V X p).subtype).map fourierInvLpDomain.toLp
  have hmem (i : ι) (f) : f ∈ M i ↔ ∃ a : fourierInvLpDomain V X p,
      Function.support (a : V → X) ⊆ Q i ∧ toLp a = f := by
    simp only [M, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_pi,
      Submodule.subtype_apply, Set.mem_compl_iff, Submodule.mem_bot, Function.support_subset_iff']
  have hM : Dense (↑(⨆ i, M i) : Set (Lp X p (volume : Measure V))) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff,
      ← Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top
        (𝕜 := ℂ) (E := X) (μ := (volume : Measure V)) hp]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨φ, x, rfl⟩
    let L := ContinuousLinearMap.toSpanSingleton ℂ x
    refine map_mem_closure (t := ↑(⨆ i, M i)) (L.compLpL p volume).continuous (hd φ) ?_
    rintro _ ⟨S, a, ha, rfl⟩
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i.val ?_
    let b : fourierInvLpDomain V X p :=
      ⟨fun ξ ↦ L ((a i : V → ℂ) ξ), mem_fourierInvLpDomain.mpr
        ⟨L.integrable_comp (integrable (a i)), by
          rw [funext (L.fourierInv_comp (integrable (a i)))]
          exact L.comp_memLp' (memLp (a i))⟩⟩
    refine (hmem _ _).mpr ⟨b, (Function.support_comp_subset (map_zero L) _).trans (ha i), ?_⟩
    apply Lp.ext
    refine (toLp_ae b).trans ?_
    filter_upwards [L.coeFn_compLpL (toLp (a i)), toLp_ae (a i)] with t ht ht'
    rw [ht, ht']
    exact L.fourierInv_comp (integrable (a i)) t
  refine hM.mono fun f hf ↦ ?_
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp M f).mp hf
  choose a ha he using fun i ↦ (hmem i _).mp (hg i)
  refine ⟨g.support, fun i ↦ a i.val, fun i ↦ ha i.val, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ ↦ (he i.val).symm

end TauCeti
