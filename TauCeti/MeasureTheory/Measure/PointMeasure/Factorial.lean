/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FactorialMeasure
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict
import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple

/-!
# Factorial powers of point measures

The `n`th factorial power `ξ⁽ⁿ⁾` of a point measure `ξ` (`MeasureTheory.Measure.factorialMeasure`)
counts the ordered `n`-tuples of distinct points of `ξ`, a point of mass `m` counting as `m`
separate points. On a product `B_{c 0} × ⋯ × B_{c (n - 1)}` of disjoint windows of finite mass it is
the factorial count moment `∏ⱼ ξ(Bⱼ)^{(nⱼ)}` (`TauCeti.PointMeasure.factorialCountMoment`), where
`nⱼ` is the number of indices `i` with `c i = j`: the `nⱼ` entries in the window `Bⱼ` are an
injective tuple of the `ξ(Bⱼ)` points there. This identity is what turns the factorial moment
measures `B ↦ 𝔼 N⁽ⁿ⁾(B)` of a point process into the factorial moments of its counts.

The proof restricts `ξ` to the union `W` of the windows, which is a finite integer-valued measure
and hence, on a standard Borel space, a finite sum of point masses; the factorial powers commute
with the restriction to `Wⁿ`, and the injective tuples into disjoint windows are counted cell by
cell.

The factorial count moments are measurable functions of the point measure, and so, on a
σ-compact standard Borel space, is the factorial power `ξ ↦ ξ⁽ⁿ⁾` itself, as a map into the
measures on `Fin n → S` with the Giry σ-algebra. This is what makes `ω ↦ N(ω)⁽ⁿ⁾` a measurable
family of measures for a measurable point process `N`, so that its mixtures, the factorial moment
measures, are integrals `B ↦ ∫ N(ω)⁽ⁿ⁾(B) dP(ω)`. The proof restricts `ξ` to an exhaustion of `S`
by compact sets, on which the factorial powers are finite measures; on a box `∏ᵢ Aᵢ` the factorial
power of such a restriction splits, over the cells of the finite partition of `S` cut out by the
sets `Aⱼ`, into factorial count moments, and boxes form a π-system generating the product
σ-algebra.

## Main statements

* `TauCeti.PointMeasure.factorialMeasure_pi_eq_factorialCountMoment`: on products of disjoint
  measurable windows of finite mass, the factorial power of a point measure is the factorial
  count moment.
* `TauCeti.PointMeasure.measurable_factorialMeasure`: the factorial powers depend measurably on
  the point measure.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (4.6)–(4.7), p. 28, and Proposition 4.3, p. 29.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- **Factorial powers on disjoint windows.** On the product `B_{c 0} × ⋯ × B_{c (n - 1)}` of
pairwise disjoint measurable windows of finite mass, the `n`th factorial power of an s-finite point
measure `ξ` on a standard Borel space is the factorial count moment `∏ⱼ ξ(Bⱼ)^{(nⱼ)}`, where `nⱼ` is
the number of indices `i` with `c i = j`. Disjointness is needed: for `ξ = 3δ_a + δ_b`,
`ξ⁽²⁾({a, b} × {a}) = 9` while `ξ({a, b}) ξ({a}) = 12`. -/
theorem factorialMeasure_pi_eq_factorialCountMoment [StandardBorelSpace S]
    (ξ : PointMeasure S) [SFinite (ξ : Measure S)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : κ → Set S} (hB : ∀ j, MeasurableSet (B j)) (hfin : ∀ j, (ξ : Measure S) (B j) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint B)) {n : ℕ} (c : Fin n → κ) :
    (ξ : Measure S).factorialMeasure n (univ.pi fun i ↦ B (c i)) =
      ξ.factorialCountMoment B c := by
  have hW : MeasurableSet (⋃ j, B j) := .iUnion hB
  have : IsFiniteMeasure ((ξ : Measure S).restrict (⋃ j, B j)) :=
    isFiniteMeasure_restrict.2 ((measure_iUnion_fintype_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun j _ ↦ (hfin j).lt_top)).ne
  obtain ⟨k, x, hx⟩ :=
    (ξ.isIntegerValued.restrict (A := ⋃ j, B j)).exists_eq_sum_fin_dirac
  -- `ξ` and the point measure of `x` agree on each window `B j ⊆ ⋃ j, B j`
  have hcount (j : κ) : ξ.count (B j) = (ofTuple x).count (B j) := by
    rw [← ENat.toENNReal_inj, coe_count, coe_count, toMeasure_ofTuple, configurationMeasure_def,
      ← hx, Measure.restrict_eq_self _ (subset_iUnion B j)]
  have hbox : (univ.pi fun i ↦ B (c i)) ⊆ univ.pi fun _ ↦ ⋃ j, B j :=
    pi_mono fun i _ ↦ subset_iUnion B (c i)
  simp only [factorialCountMoment_def, hcount]
  rw [← factorialCountMoment_def, factorialCountMoment_ofTuple hB hd c x,
    ← Measure.restrict_eq_self _ hbox, ← Measure.factorialMeasure_restrict _ hW, hx,
    Measure.factorialMeasure_sum_dirac]
  simp [Measure.dirac_apply' _ (MeasurableSet.univ_pi fun i ↦ hB (c i))]

/-- On a measurable set `K` to which every point measure gives finite mass, the factorial powers
of the restrictions to `K` depend measurably on the point measure. On a box `∏ᵢ Aᵢ` the factorial
power splits over the cells of the partition of `S` cut out by the sets `Aⱼ`, the fibres of
`x ↦ (x ∈ Aⱼ)ⱼ`, into factorial count moments; boxes generate the product σ-algebra, and the
factorial powers of the finite restrictions are finite measures. -/
private theorem measurable_factorialMeasure_restrict [StandardBorelSpace S] {K : Set S}
    (hK : MeasurableSet K) (hfin : ∀ ξ : PointMeasure S, (ξ : Measure S) K ≠ ∞) (n : ℕ) :
    Measurable fun ξ : PointMeasure S ↦
      ((ξ.restrict K : PointMeasure S) : Measure S).factorialMeasure n := by
  have (ξ : PointMeasure S) : IsFiniteMeasure ((ξ.restrict K : PointMeasure S) : Measure S) := by
    rw [toMeasure_restrict]
    exact isFiniteMeasure_restrict.2 (hfin ξ)
  have hbasic : ∀ s ∈ univ.pi '' univ.pi fun _ : Fin n ↦ {A : Set S | MeasurableSet A},
      Measurable fun ξ : PointMeasure S ↦
        ((ξ.restrict K : PointMeasure S) : Measure S).factorialMeasure n s := by
    classical
    rintro _ ⟨A, hA, rfl⟩
    replace hA (j : Fin n) : MeasurableSet (A j) := hA j (mem_univ j)
    -- the cell of `x` records which of the sets `A j` contain `x`
    let f : S → Fin n → Bool := fun x j ↦ decide (x ∈ A j)
    have hf : Measurable f := .of_eval fun j ↦
      measurable_to_bool (by convert hA j; ext; simp [f])
    have hB (t : Fin n → Bool) : MeasurableSet (f ⁻¹' {t}) := hf (measurableSet_singleton t)
    let F : Finset (Fin n → Fin n → Bool) := {c | ∀ i, c i i = true}
    have hbox : univ.pi A = (fun x i ↦ f (x i)) ⁻¹' F := by
      ext x
      simp [f, F]
    have hcell (c : Fin n → Fin n → Bool) :
        (fun x i ↦ f (x i)) ⁻¹' {c} = univ.pi fun i ↦ f ⁻¹' {c i} := by
      ext x
      simp [funext_iff]
    have heq (ξ : PointMeasure S) :
        ((ξ.restrict K : PointMeasure S) : Measure S).factorialMeasure n (univ.pi A) =
          ∑ c ∈ F, (ξ.restrict K).factorialCountMoment (fun t ↦ f ⁻¹' {t}) c := by
      rw [hbox, ← sum_measure_preimage_singleton F fun c _ ↦ by
        rw [hcell]
        exact .univ_pi fun i ↦ hB (c i)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hcell, factorialMeasure_pi_eq_factorialCountMoment _ hB (fun _ ↦ measure_ne_top _ _)
        (pairwise_disjoint_fiber f)]
    simp_rw [heq]
    exact Finset.measurable_sum _ fun c _ ↦
      (measurable_factorialCountMoment hB c).comp (measurable_restrict hK)
  refine .measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi hbasic ?_
  simpa only [pi_univ] using hbasic _ ⟨fun _ ↦ univ, fun _ _ ↦ MeasurableSet.univ, rfl⟩

/-- **Measurability of factorial powers.** On a σ-compact standard Borel R₁ space whose open sets
are measurable, the `n`th factorial power `ξ ↦ ξ⁽ⁿ⁾` is a measurable map from point measures to
the measures on `Fin n → S`. Hence `ω ↦ N(ω)⁽ⁿ⁾` is measurable for a measurable point process `N`,
and the factorial moment measure `B ↦ 𝔼 N⁽ⁿ⁾(B)` is the mixture of a measurable family. -/
theorem measurable_factorialMeasure [StandardBorelSpace S] [R1Space S] [SigmaCompactSpace S]
    [OpensMeasurableSpace S] (n : ℕ) :
    Measurable fun ξ : PointMeasure S ↦ (ξ : Measure S).factorialMeasure n := by
  -- the closures `K k` of the compact covering sets are compact, measurable, increasing and
  -- cover `S`, so the boxes `(K k)ⁿ` increase to the whole space of tuples
  set K : ℕ → Set S := fun k ↦ closure (compactCovering S k)
  have hKm (k : ℕ) : MeasurableSet (K k) := isClosed_closure.measurableSet
  have hKmono : Monotone K := fun _ _ h ↦ closure_mono (compactCovering_subset S h)
  have hKcov : ⋃ k, K k = univ :=
    eq_univ_of_univ_subset (iUnion_compactCovering S ▸ iUnion_mono fun _ ↦ subset_closure)
  have hKU : ⋃ k, univ.pi (fun _ : Fin n ↦ K k) = univ := by
    rw [iUnion_univ_pi_of_monotone fun _ ↦ hKmono, hKcov, pi_univ]
  refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
  have heq (ξ : PointMeasure S) : (ξ : Measure S).factorialMeasure n C =
      ⨆ k, ((ξ.restrict (K k) : PointMeasure S) : Measure S).factorialMeasure n C := by
    rw [← Measure.restrict_univ (μ := (ξ : Measure S).factorialMeasure n), ← hKU,
      Measure.restrict_iUnion_apply_eq_iSup
        (Monotone.directed_le fun _ _ h ↦ pi_mono fun _ _ ↦ hKmono h) hC]
    simp_rw [toMeasure_restrict, Measure.factorialMeasure_restrict _ (hKm _)]
  convert Measurable.iSup fun k ↦ (Measure.measurable_coe hC).comp <|
    measurable_factorialMeasure_restrict (hKm k)
      (fun ξ ↦ (isCompact_compactCovering S k).closure.measure_lt_top.ne) n using 1
  exact funext heq

end TauCeti.PointMeasure
