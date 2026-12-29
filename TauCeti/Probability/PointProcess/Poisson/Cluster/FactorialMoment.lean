/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Cluster.Basic
public import TauCeti.Probability.RandomMeasure.FactorialMoment
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.Kernel.Finite
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Mecke

/-!
# The second factorial moment measure of a Poisson cluster process

Let `N = ∑_{(c, ξ) ∈ M} ξ` be a Poisson cluster process on `S` with centre intensity `Λ` and
cluster kernel `K`, whose intensity measure `ν` is σ-finite. Its second factorial moment measure is

`α₂(N) = ∫ α₂(K(c, ·)) Λ(dc) + ν ⊗ ν`.

The first term counts the ordered pairs of distinct points in one cluster, and the second the pairs
from two different clusters, which are independent. In particular the first term is the excess of
`α₂(N)` over the second factorial moment measure `ν ⊗ ν` of a Poisson process of the same intensity.

The formula holds for clusters in any topological space, with any σ-algebra, and the base measure
`Λ` need not be σ-finite.

## Proof

The Mecke equation for `M`, applied to `(p, μ) ↦ (ξ_p ⊗ ∑_{q ∈ μ} ξ_q)(C)` for a pair
`p = (c, ξ_p)`, gives the second moment measure

`𝔼 (N ⊗ N)(C) = ∫ (ξ_p ⊗ ξ_p)(C) (Λ ⊗ K)(dp) + (ν ⊗ ν)(C)`,

since adding the point `p` to `M` adds the cluster `ξ_p` to `N`. For an integer-valued measure `ξ`,
the product `ξ ⊗ ξ` is the sum of `ξ⁽²⁾` and the image of `ξ` on the diagonal
(`MeasureTheory.Measure.IsIntegerValued.factorialMeasure_two_add_map`), so both sides of the
second moment formula contain the image of `ν` on the diagonal. It is σ-finite and can be cancelled.

The functions integrated here have to be measurable on spaces of measures, which requires s-finite
kernels. The identity kernel on the measures on `S` need not be s-finite, so it is replaced by its
restriction to the measures that are finite on each of the sets `spanningSets ν n`. Almost surely
`N` and all its clusters are of this kind.

The Mecke equation needs a σ-finite intensity. For `ε > 0` the pairs `(c, ξ)` with
`ξ (spanningSets ν n) ≥ ε` have `Λ ⊗ K`-mass at most `ν (spanningSets ν n) / ε`, so `Λ ⊗ K` is
σ-finite on the pairs with a nonempty cluster, and the others do not contribute.

## Main results

* `TauCeti.Probability.factorialMomentMeasure_two_of_isPoissonClusterProcess`: the second factorial
  moment measure of a Poisson cluster process.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes, Volume I*,
  2nd ed., Springer, 2003, Proposition 6.3.III(iii), (6.3.11), p. 179.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 4.1, p. 27 (the Mecke equation).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

/-! ### Truncating measures that are infinite on a spanning set -/

section Truncation

variable {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]

/-- The measures on `S` that are finite on each of the sets `spanningSets ν n`. -/
private def windowFinite : Set (Measure S) := {μ | ∀ n, μ (spanningSets ν n) < ∞}

private theorem measurableSet_windowFinite : MeasurableSet (windowFinite ν) := by
  simp only [windowFinite, ofPred_forall]
  exact .iInter fun n ↦ measurableSet_lt
    (Measure.measurable_coe (measurableSet_spanningSets ν n)) measurable_const

open scoped Classical in
/-- The identity kernel on the measures finite on each set `spanningSets ν n`, extended by zero to
all measures. It is s-finite, which the identity kernel need not be. -/
private noncomputable def truncKernel : Kernel (Measure S) S :=
  Kernel.piecewise (measurableSet_windowFinite ν) ⟨id, measurable_id⟩ 0

variable {ν}

private theorem truncKernel_apply {μ : Measure S} (h : μ ∈ windowFinite ν) :
    truncKernel ν μ = μ := by
  classical
  rw [truncKernel, Kernel.piecewise_apply, ite_eq_left h]
  rfl

private theorem truncKernel_apply_of_notMem {μ : Measure S} (h : μ ∉ windowFinite ν) :
    truncKernel ν μ = 0 := by
  classical
  rw [truncKernel, Kernel.piecewise_apply, ite_eq_right h]
  rfl

private theorem truncKernel_apply_lt_top (μ : Measure S) (n : ℕ) :
    truncKernel ν μ (spanningSets ν n) < ∞ := by
  by_cases h : μ ∈ windowFinite ν
  · rw [truncKernel_apply h]
    exact h n
  · simp [truncKernel_apply_of_notMem h]

private instance : IsSFiniteKernel (truncKernel ν) :=
  Kernel.isSFiniteKernel_of_iUnion_eq_univ _ (measurableSet_spanningSets ν)
    (iUnion_spanningSets ν) fun μ n ↦ (truncKernel_apply_lt_top μ n).ne

private instance (μ : Measure S) : SigmaFinite (truncKernel ν μ) :=
  ⟨⟨⟨spanningSets ν, fun _ ↦ trivial, truncKernel_apply_lt_top μ, iUnion_spanningSets ν⟩⟩⟩

private theorem isIntegerValued_truncKernel {μ : Measure S} (hμ : μ.IsIntegerValued) :
    (truncKernel ν μ).IsIntegerValued := by
  by_cases h : μ ∈ windowFinite ν
  · rwa [truncKernel_apply h]
  · rw [truncKernel_apply_of_notMem h]
    exact Measure.isIntegerValued_zero

/-- A random measure whose intensity is finite on the sets `spanningSets ν n` is almost surely
finite on them. -/
private theorem ae_mem_windowFinite {α : Type*} [MeasurableSpace α] {Q : Measure α}
    {Z : α → Measure S} (hZ : Measurable Z) (h : Q.bind Z = ν) :
    ∀ᵐ a ∂Q, Z a ∈ windowFinite ν := by
  refine ae_all_iff.2 fun n ↦ ?_
  have hn := measurableSet_spanningSets ν n
  exact ae_lt_top ((Measure.measurable_coe hn).comp hZ)
    ((Measure.bind_apply hn hZ.aemeasurable).symm.trans_lt
      (h ▸ measure_spanningSets_lt_top ν n)).ne

end Truncation

/-! ### The second moment measure of a superposition of clusters -/

section SecondMoment

variable {Ω E S : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace S]
  {P : Measure Ω} {M : Ω → Measure E} {Θ : Measure E} {ν : Measure S} [SigmaFinite ν]
  {η : Kernel E S}

/-- The second moment measure of a superposition of clusters, for a σ-finite intensity `Θ` and an
s-finite cluster kernel `η`. These two conditions are removed in `lintegral_prod_self`. -/
private theorem lintegral_prod_self_of_sigmaFinite [SigmaFinite Θ] [IsSFiniteKernel η]
    (hM : IsPoissonRandomMeasure P M Θ) (hν : Θ.bind η = ν) {C : Set (S × S)}
    (hC : MeasurableSet C) :
    ∫⁻ ω, ((M ω).bind η).prod ((M ω).bind η) C ∂P =
      ∫⁻ p, (η p).prod (η p) C ∂Θ + ν.prod ν C := by
  have := hM.isProbabilityMeasure
  have hηm : Measurable fun μ : Measure E ↦ μ.bind η := Measure.measurable_bind' η.measurable
  have hNm : Measurable fun ω ↦ (M ω).bind η := hηm.comp hM.measurable
  have hNν : P.bind (fun ω ↦ (M ω).bind η) = ν := by
    rw [← hν, ← hM.intensity_eq, Measure.intensity_def,
      Measure.bind_bind hM.measurable.aemeasurable η.aemeasurable]
  have hNw := ae_mem_windowFinite hNm hNν
  have hηw := ae_mem_windowFinite η.measurable hν
  -- The Mecke equation applies to the mass that the product of the cluster `η p` and the
  -- superposition of all clusters gives to `C`.
  let κ : Kernel (E × Measure E) (S × S) :=
    (η.comap Prod.fst measurable_fst) ×ₖ
      ((truncKernel ν).comap (fun p ↦ p.2.bind η) (hηm.comp measurable_snd))
  have hκ (p : E) {μ : Measure E} (h : μ.bind η ∈ windowFinite ν) :
      κ (p, μ) = (η p).prod (μ.bind η) := by
    rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply, truncKernel_apply h]
  have hleft : ∫⁻ ω, ((M ω).bind η).prod ((M ω).bind η) C ∂P =
      ∫⁻ ω, ∫⁻ p, κ (p, M ω) C ∂M ω ∂P := by
    refine lintegral_congr_ae (hNw.mono fun ω hω ↦ ?_)
    have : SFinite ((M ω).bind η) := truncKernel_apply hω ▸ inferInstance
    simp_rw [hκ _ hω, Measure.prod_apply hC]
    exact Measure.lintegral_bind η.aemeasurable (measurable_measure_prodMk_left hC).aemeasurable
  have hright : ∀ᵐ p ∂Θ, ∫⁻ ω, κ (p, M ω + Measure.dirac p) C ∂P =
      (η p).prod (η p) C + (η p).prod ν C := by
    filter_upwards [hηw] with p hp
    have h : ∀ᵐ ω ∂P, κ (p, M ω + Measure.dirac p) C =
        (η p).prod (η p) C + ∫⁻ y, η p ((fun x ↦ (x, y)) ⁻¹' C) ∂(M ω).bind η := by
      filter_upwards [hNw] with ω hω
      have : SFinite ((M ω).bind η) := truncKernel_apply hω ▸ inferInstance
      have hadd : (M ω + Measure.dirac p).bind η = η p + (M ω).bind η := by
        rw [Measure.bind_add η.aemeasurable, Measure.dirac_bind η.measurable, add_comm]
      rw [hκ p (hadd ▸ fun n ↦ ENNReal.add_lt_top.2 ⟨hp n, hω n⟩), hadd, Measure.prod_add,
        add_apply, Measure.prod_apply_symm (ν := (M ω).bind η) hC]
    rw [lintegral_congr_ae h, lintegral_add_left measurable_const, lintegral_const, measure_univ,
      mul_one, Measure.prod_apply_symm (ν := ν) hC, ← hNν, Measure.lintegral_bind hNm.aemeasurable
        (measurable_measure_prodMk_right hC).aemeasurable]
  rw [hleft, hM.lintegral_mecke (f := fun p μ ↦ κ (p, μ) C) (κ.measurable_coe hC),
    lintegral_congr_ae hright, lintegral_add_left]
  · congr 1
    simp_rw [Measure.prod_apply hC]
    rw [← hν, Measure.lintegral_bind η.aemeasurable
      (measurable_measure_prodMk_left hC).aemeasurable]
  · simp_rw [← Kernel.prod_apply]
    exact (η ×ₖ η).measurable_coe hC

/-- **The second moment measure of a superposition of clusters**, for a Poisson random measure `M`
of intensity `Θ`: if the clusters `η p` superpose to a random measure with σ-finite intensity `ν`,
its second moment measure is `∫ η p ⊗ η p Θ(dp) + ν ⊗ ν`. -/
private theorem lintegral_prod_self (hM : IsPoissonRandomMeasure P M Θ) (hν : Θ.bind η = ν)
    {C : Set (S × S)} (hC : MeasurableSet C) :
    ∫⁻ ω, ((M ω).bind η).prod ((M ω).bind η) C ∂P =
      ∫⁻ p, (η p).prod (η p) C ∂Θ + ν.prod ν C := by
  -- the truncated clusters form an s-finite kernel, and almost all clusters are not changed
  let ζ : Kernel E S := (truncKernel ν).comap η η.measurable
  have hζ : ∀ᵐ p ∂Θ, ζ p = η p := (ae_mem_windowFinite η.measurable hν).mono fun p hp ↦ by
    rw [Kernel.comap_apply, truncKernel_apply hp]
  have hζν : Θ.bind ζ = ν := (Measure.bind_congr_right hζ).trans hν
  -- `Θ` is σ-finite on the set of points with a nonzero cluster
  let G (q : ℕ × ℕ) : Set E := {p | ((q.2 : ℝ≥0∞) + 1)⁻¹ ≤ ζ p (spanningSets ν q.1)}
  have hm (n : ℕ) : Measurable fun p ↦ ζ p (spanningSets ν n) :=
    ζ.measurable_coe (measurableSet_spanningSets ν n)
  have hG (q : ℕ × ℕ) : MeasurableSet (G q) := measurableSet_le measurable_const (hm q.1)
  have hGfin (q : ℕ × ℕ) : Θ (G q) < ∞ := by
    have hq : ((q.2 : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by simp)
    refine (meas_ge_le_lintegral_div (hm q.1).aemeasurable hq
      (ENNReal.inv_ne_top.2 (by simp))).trans_lt (ENNReal.div_lt_top ?_ hq)
    rw [← Measure.bind_apply (measurableSet_spanningSets ν q.1) ζ.aemeasurable, hζν]
    exact (measure_spanningSets_lt_top ν q.1).ne
  have hU : MeasurableSet (⋃ q, G q) := .iUnion hG
  have hζ0 {p : E} (hp : p ∉ ⋃ q, G q) : ζ p = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← iUnion_spanningSets ν]
    refine measure_iUnion_null fun n ↦ by_contra fun h ↦ ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt h
    exact hp (mem_iUnion.2 ⟨(n, k), (ENNReal.inv_le_inv.2 le_self_add).trans hk.le⟩)
  have hbind (μ : Measure E) : (μ.restrict (⋃ q, G q)).bind ζ = μ.bind ζ := by
    ext s hs
    rw [Measure.bind_apply hs ζ.aemeasurable, Measure.bind_apply hs ζ.aemeasurable,
      setLIntegral_eq_of_support_subset fun p hp ↦ by_contra fun h ↦ hp (by simp [hζ0 h])]
  have : SigmaFinite (Θ.restrict (⋃ q, G q)) := by
    refine Measure.sigmaFinite_of_countable (S := insert (⋃ q, G q)ᶜ (range G))
      ((countable_range G).insert _) ?_ ?_
    · rintro _ (rfl | ⟨q, rfl⟩)
      · simp [Measure.restrict_apply hU.compl, -compl_iUnion]
      · exact (Measure.restrict_apply_le _ _).trans_lt (hGfin q)
    · rw [sUnion_insert, sUnion_range, compl_union_self]
  have h := lintegral_prod_self_of_sigmaFinite (hM.restrict hU) ((hbind Θ).trans hζν) hC
  simp_rw [hbind] at h
  rw [setLIntegral_eq_of_support_subset fun p hp ↦ by_contra fun h ↦ hp (by simp [hζ0 h])] at h
  have hη : ∫⁻ p, (ζ p).prod (ζ p) C ∂Θ = ∫⁻ p, (η p).prod (η p) C ∂Θ :=
    lintegral_congr_ae (hζ.mono fun p hp ↦ by simp only [hp])
  rw [← hη, ← h]
  exact lintegral_congr_ae ((hM.ae_ae_of_ae hζ).mono fun ω hω ↦ by
    simp only [Measure.bind_congr_right hω])

end SecondMoment

/-! ### Pairs of distinct points -/

section PointMeasure

variable {Ω S T : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace T] {P : Measure Ω} {N : Ω → PointMeasure S}

section Pairs

variable (ν : Measure S) [SigmaFinite ν]

omit [TopologicalSpace S] in
/-- The image of a σ-finite measure on the diagonal is σ-finite. -/
private theorem sigmaFinite_map_diag : SigmaFinite (ν.map fun (x : S) (_ : Fin 2) ↦ x) := by
  -- its image under the first coordinate is `ν`
  refine .of_map _ (measurable_pi_apply 0).aemeasurable ?_
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using ‹SigmaFinite ν›

/-- The second factorial power of a point measure that is finite on the sets `spanningSets ν n`, and
`0` for the other point measures. -/
private noncomputable def truncPairs (ξ : PointMeasure S) : Measure (Fin 2 → S) :=
  (truncKernel ν ξ).factorialMeasure 2

/-- The product of a truncated point measure with itself is the sum of its second factorial power
and its image on the diagonal. -/
private theorem truncPairs_add (ξ : PointMeasure S) {C : Set (Fin 2 → S)} (hC : MeasurableSet C) :
    truncPairs ν ξ C + truncKernel ν ξ ((fun x _ ↦ x) ⁻¹' C) =
      (truncKernel ν ξ).prod (truncKernel ν ξ) (MeasurableEquiv.finTwoArrow.symm ⁻¹' C) := by
  rw [← Measure.map_apply (by fun_prop) hC, truncPairs, ← add_apply,
    (isIntegerValued_truncKernel ξ.isIntegerValued).factorialMeasure_two_add_map,
    ← (measurePreserving_finTwoArrow _).symm.measure_preimage_equiv]

/-- On a set of finite mass the second factorial power is a difference of measurable functions. -/
private theorem measurable_truncPairs : Measurable (truncPairs ν) := by
  refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
  let B (n : ℕ) : Set (Fin 2 → S) := univ.pi fun _ ↦ spanningSets ν n
  have hB (n : ℕ) : MeasurableSet (B n) := .univ_pi fun _ ↦ measurableSet_spanningSets ν n
  have hBmono : Monotone B := fun _ _ h ↦ pi_mono fun _ _ ↦ monotone_spanningSets ν h
  have hBU : ⋃ n, C ∩ B n = C := by
    rw [← inter_iUnion, iUnion_univ_pi_of_monotone fun _ ↦ monotone_spanningSets ν,
      iUnion_spanningSets, Set.pi_univ, inter_univ]
  have hsup (ξ : PointMeasure S) : truncPairs ν ξ C = ⨆ n, truncPairs ν ξ (C ∩ B n) := by
    rw [← Monotone.measure_iUnion fun _ _ h ↦ inter_subset_inter_right C (hBmono h), hBU]
  simp_rw [hsup]
  refine .iSup fun n ↦ ?_
  have hCn := hC.inter (hB n)
  have hdiag : MeasurableSet ((fun (x : S) (_ : Fin 2) ↦ x) ⁻¹' (C ∩ B n)) :=
    measurableSet_preimage (by fun_prop) hCn
  have hfin (ξ : PointMeasure S) : truncKernel ν ξ ((fun x _ ↦ x) ⁻¹' (C ∩ B n)) ≠ ∞ :=
    ((measure_mono (s := (fun (x : S) (_ : Fin 2) ↦ x) ⁻¹' (C ∩ B n))
      fun x hx ↦ hx.2 0 trivial).trans_lt (truncKernel_apply_lt_top _ n)).ne
  simp_rw [fun ξ ↦ ENNReal.eq_sub_of_add_eq (hfin ξ) (truncPairs_add ν ξ hCn),
    ← Kernel.prod_apply]
  exact ((((truncKernel ν) ×ₖ (truncKernel ν)).measurable_coe
    (MeasurableEquiv.finTwoArrow.symm.measurable hCn)).sub
      ((truncKernel ν).measurable_coe hdiag)).comp PointMeasure.measurable_toMeasure

variable {ν}

/-- The truncation does not change the second factorial moment measure of a family of point measures
that are almost surely finite on the sets `spanningSets ν n`. -/
private theorem factorialMomentMeasure_eq_bind_truncPairs {α : Type*} [MeasurableSpace α]
    {Q : Measure α} {Z : α → PointMeasure S} (h : ∀ᵐ a ∂Q, (Z a : Measure S) ∈ windowFinite ν) :
    Q.factorialMomentMeasure (fun a ↦ (Z a : Measure S)) 2 = Q.bind fun a ↦ truncPairs ν (Z a) := by
  rw [Measure.factorialMomentMeasure_def]
  exact Measure.bind_congr_right (h.mono fun a ha ↦ by simp only [truncPairs, truncKernel_apply ha])

/-- The second moment measure of a family of point measures of intensity `ν` is the sum of the
second factorial moment measure and the image of `ν` on the diagonal. -/
private theorem bind_truncPairs_add {α : Type*} [MeasurableSpace α] {Q : Measure α}
    {Z : α → PointMeasure S} (hZ : Measurable Z) (h : Q.bind (fun a ↦ (Z a : Measure S)) = ν)
    {C : Set (Fin 2 → S)} (hC : MeasurableSet C) :
    (Q.bind fun a ↦ truncPairs ν (Z a)) C + ν ((fun x _ ↦ x) ⁻¹' C) =
      ∫⁻ a, (Z a : Measure S).prod (Z a)
        (MeasurableEquiv.finTwoArrow.symm ⁻¹' C) ∂Q := by
  have hZm : Measurable fun a ↦ (Z a : Measure S) := PointMeasure.measurable_toMeasure.comp hZ
  have hp : Measurable fun a ↦ truncPairs ν (Z a) := (measurable_truncPairs ν).comp hZ
  have hpC : Measurable fun a ↦ truncPairs ν (Z a) C := (Measure.measurable_coe hC).comp hp
  have hdiag : MeasurableSet ((fun (x : S) (_ : Fin 2) ↦ x) ⁻¹' C) :=
    measurableSet_preimage (by fun_prop) hC
  have hν : ν ((fun x _ ↦ x) ⁻¹' C) = ∫⁻ a, truncKernel ν (Z a) ((fun x _ ↦ x) ⁻¹' C) ∂Q := by
    conv_lhs => rw [← h]
    rw [Measure.bind_apply hdiag hZm.aemeasurable]
    exact lintegral_congr_ae ((ae_mem_windowFinite hZm h).mono fun a ha ↦ by
      simp only [truncKernel_apply ha])
  rw [Measure.bind_apply hC hp.aemeasurable, hν, ← lintegral_add_left hpC]
  exact lintegral_congr_ae ((ae_mem_windowFinite hZm h).mono fun a ha ↦ by
    simpa only [truncKernel_apply ha] using truncPairs_add ν (Z a) hC)

end Pairs

variable {Λ : Measure T} {K : Kernel T (PointMeasure S)}

/-- **Second factorial moment measure of a Poisson cluster process** whose intensity measure `ν` is
σ-finite: `α₂(N) = ∫ α₂(K(c, ·)) Λ(dc) + ν ⊗ ν`. The pairs of distinct points of one cluster
contribute the integral, and the pairs from two clusters the square of the intensity measure. The
base measure `Λ` and the cluster kernel `K` need only be s-finite. -/
theorem factorialMomentMeasure_two_of_isPoissonClusterProcess [SFinite Λ] [IsSFiniteKernel K]
    (h : IsPoissonClusterProcess P N Λ K)
    [SigmaFinite (Measure.intensity P fun ω ↦ (N ω : Measure S))] :
    Measure.factorialMomentMeasure P (fun ω ↦ (N ω : Measure S)) 2 =
      Λ.bind (fun c ↦ Measure.factorialMomentMeasure (K c) (fun ξ ↦ (ξ : Measure S)) 2) +
        Measure.pi fun _ : Fin 2 ↦ Measure.intensity P fun ω ↦ (N ω : Measure S) := by
  have hNm : Measurable fun ω ↦ (N ω : Measure S) :=
    PointMeasure.measurable_toMeasure.comp h.measurable
  obtain ⟨M, hM, hN⟩ := isPoissonClusterProcess_iff.mp h
  have hZ : Measurable fun p : T × PointMeasure S ↦ (p.2 : Measure S) :=
    PointMeasure.measurable_toMeasure.comp measurable_snd
  have hNν := (Measure.intensity_def P fun ω ↦ (N ω : Measure S)).symm
  set ν := Measure.intensity P fun ω ↦ (N ω : Measure S)
  have hΘν : (Λ ⊗ₘ K).bind (fun p ↦ (p.2 : Measure S)) = ν := by
    rw [← hNν, funext hN, ← hM.intensity_eq, Measure.intensity_def,
      Measure.bind_bind hM.measurable.aemeasurable hZ.aemeasurable]
  have hNw := ae_mem_windowFinite hNm hNν
  have hZw := ae_mem_windowFinite hZ hΘν
  have hcl : Λ.bind (fun c ↦ Measure.factorialMomentMeasure (K c) (fun ξ ↦ (ξ : Measure S)) 2) =
      (Λ ⊗ₘ K).bind fun p ↦ truncPairs ν p.2 := by
    rw [Measure.bind_congr_right ((Measure.ae_ae_of_ae_compProd hZw).mono fun c hc ↦
        factorialMomentMeasure_eq_bind_truncPairs hc),
      ← Measure.bind_bind K.aemeasurable (measurable_truncPairs ν).aemeasurable,
      ← Measure.snd_compProd, Measure.snd, Measure.bind_map measurable_snd.aemeasurable
        (measurable_truncPairs ν).aemeasurable]
  rw [factorialMomentMeasure_eq_bind_truncPairs hNw, hcl]
  -- It suffices to compare the two sides after adding the pairs on the diagonal.
  have : SigmaFinite (ν.map fun (x : S) (_ : Fin 2) ↦ x) := sigmaFinite_map_diag ν
  rw [← Measure.add_left_inj (ν.map fun x _ ↦ x)]
  ext C hC
  rw [add_apply, add_apply, add_apply, Measure.map_apply (by fun_prop) hC,
    bind_truncPairs_add h.measurable hNν hC, add_right_comm,
    bind_truncPairs_add measurable_snd hΘν hC,
    ← (measurePreserving_finTwoArrow ν).symm.measure_preimage_equiv]
  simp_rw [hN]
  exact lintegral_prod_self (η := ⟨_, hZ⟩) hM hΘν (MeasurableEquiv.finTwoArrow.symm.measurable hC)

end PointMeasure

end TauCeti.Probability
