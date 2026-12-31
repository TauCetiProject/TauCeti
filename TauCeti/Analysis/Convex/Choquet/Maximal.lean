/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Analysis.Convex.Choquet.Order
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Maximal measures and extreme points

Let `K` be a compact metrizable convex set in a real vector space `V` with a topology whose
continuous linear functionals separate points; every Hausdorff locally convex space is an example.
A finite measure on `K` is maximal in the Choquet order exactly when it is carried by the extreme
points of `K`, that is, when the points of `K` that are not extreme form a null set. This turns the
order-theoretic notion of maximality, in terms of which Choquet's theorem and the uniqueness of
representing measures are proved, into the geometric one.

## Main results

* `TauCeti.isChoquetMaximal_iff_measure_notMem_extremePoints_eq_zero`: a finite measure on `K` is
  maximal in the Choquet order iff it is carried by the extreme points of `K`.
* `IsCompact.eq_dirac_of_mem_extremePoints`: the only regular probability measure on `K` whose
  barycenter is an extreme point `x` is the Dirac measure at `x`. Here `K` need not be metrizable.
* `TauCeti.isChoquetMaximal_dirac_iff`: the Dirac measure at `x` is maximal iff `x` is extreme.
  Here too `K` need not be metrizable.

## References

* B. Simon, *Convexity: An Analytic Viewpoint*, Cambridge University Press, 2011, Theorem 10.8,
  p. 169.
* R. R. Phelps, *Lectures on Choquet's Theorem*, second edition, Lecture Notes in Mathematics 1757,
  Springer, 2001, Proposition 1.4 (extreme points and representing measures).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {K : Set V}
  [MeasurableSpace K] [BorelSpace K] {μ : Measure K}

omit [MeasurableSpace K] [BorelSpace K] in
/-- Let `x` be an extreme point of a compact convex set `K`, let `A ⊆ K` be compact and convex with
`x ∉ A`, and let `0 < r ≤ 1`. Then a continuous linear functional strictly separates `x` from the
points `r • a + (1 - r) • b` with `a ∈ A` and `b ∈ K`. -/
private theorem exists_strongDual_lt_of_mem_extremePoints [SeparatingDual ℝ V] (hK : IsCompact K)
    (hKc : Convex ℝ K) {x : V} (hx : x ∈ K.extremePoints ℝ) {A : Set V} (hA : IsCompact A)
    (hAc : Convex ℝ A) (hAK : A ⊆ K) (hxA : x ∉ A) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ ψ : StrongDual ℝ V, ∀ a ∈ A, ∀ b ∈ K, ψ x < r * ψ a + (1 - r) * ψ b := by
  -- The points to be avoided form a compact convex set in the weak topology.
  let L : V × V →ₗ[ℝ] WeakSpace ℝ V := (toWeakSpace ℝ V).toLinearMap ∘ₗ
    (r • LinearMap.fst ℝ V V + (1 - r) • LinearMap.snd ℝ V V)
  have hL : Continuous L := by
    have h : Continuous fun p : V × V ↦
        r • toWeakSpaceCLM ℝ V p.1 + (1 - r) • toWeakSpaceCLM ℝ V p.2 := by fun_prop
    exact h.congr fun p ↦ by simp [L]
  have hxL : toWeakSpace ℝ V x ∉ L '' A ×ˢ K := by
    rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
    have hab : r • a + (1 - r) • b = x :=
      (toWeakSpace ℝ V).injective (by simpa [L] using hab)
    have hax : a = x := by
      rcases hr1.eq_or_lt with h | h
      · simpa [h] using hab
      · exact hx.2 (hAK ha) hb ⟨r, 1 - r, hr, sub_pos.2 h, by ring, hab⟩
    exact hxA (hax ▸ ha)
  have : LocallyConvexSpace ℝ (WeakSpace ℝ V) :=
    LinearMap.IsWeak.locallyConvexSpace (WeakSpace.pairing ℝ V)
  obtain ⟨ψ, u, hxu, hu⟩ := geometric_hahn_banach_point_closed
    ((hAc.prod hKc).linear_image L) ((hA.prod hK).image hL).isClosed hxL
  refine ⟨ψ.comp (toWeakSpaceCLM ℝ V), fun a ha b hb ↦ ?_⟩
  simpa [L] using hxu.trans (hu _ (mem_image_of_mem L (mk_mem_prod ha hb)))

/-- Let `x` be an extreme point of a compact convex set `K` and `μ` a probability measure on `K`
with barycenter `x`. A closed half-space that does not contain `x` is `μ`-null. -/
private theorem measure_le_apply_eq_zero [SeparatingDual ℝ V] (hK : IsCompact K)
    (hKc : Convex ℝ K) [IsProbabilityMeasure μ] {x : V} (hx : x ∈ K.extremePoints ℝ)
    (hμ : ∀ φ : StrongDual ℝ V, ∫ y : K, φ y ∂μ = φ x) (φ : StrongDual ℝ V) {c : ℝ}
    (hc : φ x < c) : μ {y : K | c ≤ φ y} = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  by_contra hne
  let A : Set V := K ∩ {y | c ≤ φ y}
  have hA : IsCompact A := hK.inter_right (isClosed_le continuous_const φ.continuous)
  have hAne : A.Nonempty := by
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hne
    exact ⟨y, y.property, hy⟩
  have hpos : 0 < μ.real {y : K | c ≤ φ y} := ENNReal.toReal_pos hne (measure_ne_top _ _)
  obtain ⟨ψ, hψ⟩ := exists_strongDual_lt_of_mem_extremePoints hK hKc hx hA
    (hKc.inter (convex_halfSpace_ge φ.toLinearMap.isLinear c)) inter_subset_left
    (fun h ↦ h.2.not_gt hc) hpos measureReal_le_one
  -- `ψ` is at least its minimum `ψ a` on the half-space, and at least its minimum `ψ b` on `K`.
  obtain ⟨a, ha, hamin⟩ := hA.exists_isMinOn hAne ψ.continuous.continuousOn
  obtain ⟨b, hb, hbmin⟩ := hK.exists_isMinOn ⟨x, hx.1⟩ ψ.continuous.continuousOn
  have hAmeas : MeasurableSet {y : K | c ≤ φ y} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hle : ∀ y : K, {y : K | c ≤ φ y}.indicator (fun _ ↦ ψ a - ψ b) y + ψ b ≤ ψ y := fun y ↦ by
    by_cases hy : c ≤ φ y
    · simpa [hy] using hamin ⟨y.property, hy⟩
    · simpa [hy] using hbmin y.property
  have hind : Integrable ({y : K | c ≤ φ y}.indicator fun _ ↦ ψ a - ψ b) μ :=
    (integrable_const _).indicator hAmeas
  have hψint : Integrable (fun y : K ↦ ψ y) μ :=
    Continuous.integrable_of_compactSpace (by fun_prop)
  have hint : μ.real {y : K | c ≤ φ y} * (ψ a - ψ b) + ψ b ≤ ψ x := by
    rw [← hμ ψ, ← smul_eq_mul, ← integral_indicator_const _ hAmeas]
    simpa [integral_add hind (integrable_const (ψ b))] using
      integral_mono (hind.add (integrable_const (ψ b))) hψint hle
  linarith [hψ a ha b hb]

/-- If the barycenter of a regular probability measure `μ` on a compact convex set `K` is an
extreme point `x` of `K`, then `μ` is the Dirac measure at `x`. The barycenter is expressed by
`∫ φ dμ = φ x` for all continuous linear functionals `φ`, which are assumed to separate points. -/
theorem _root_.IsCompact.eq_dirac_of_mem_extremePoints [SeparatingDual ℝ V] (hK : IsCompact K)
    (hKc : Convex ℝ K) [IsProbabilityMeasure μ] [μ.Regular] {x : K}
    (hx : x.val ∈ K.extremePoints ℝ) (hμ : ∀ φ : StrongDual ℝ V, ∫ y : K, φ y ∂μ = φ x) :
    μ = Measure.dirac x := by
  have : T2Space V := SeparatingDual.t2Space (R := ℝ)
  -- The complement of `x` is covered by the open null sets `{y | φ x < φ y}`.
  have hnull : ∀ φ : StrongDual ℝ V, μ {y : K | φ x < φ y} = 0 := fun φ ↦ by
    have hsub : {y : K | φ x < φ y} ⊆ ⋃ n : ℕ, {y : K | φ x + 1 / ((n : ℝ) + 1) ≤ φ y} :=
      fun y hy ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact mem_iUnion.2 ⟨n, (lt_sub_iff_add_lt'.1 hn).le⟩
    exact measure_mono_null hsub (measure_iUnion_null fun n ↦
      measure_le_apply_eq_zero hK hKc hx hμ φ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat))
  have hopen : ∀ φ : StrongDual ℝ V, IsOpen {y : K | φ x < φ y} := fun φ ↦
    isOpen_lt continuous_const (by fun_prop)
  -- So every compact subset of it is null, and by regularity it is null itself.
  have hcompl : μ {x}ᶜ = 0 := by
    rw [isOpen_compl_singleton.measure_eq_iSup_isCompact]
    simp only [ENNReal.iSup_eq_zero]
    refine fun C hCx hC ↦ hC.measure_zero_of_nhdsWithin fun y hy ↦ ?_
    obtain ⟨φ, hφ⟩ :=
      SeparatingDual.exists_separating_of_ne (R := ℝ) (Subtype.coe_ne_coe.2 (hCx hy))
    rcases hφ.lt_or_gt with h | h
    · exact ⟨_, mem_nhdsWithin_of_mem_nhds ((hopen (-φ)).mem_nhds (by simpa using h)), hnull (-φ)⟩
    · exact ⟨_, mem_nhdsWithin_of_mem_nhds ((hopen φ).mem_nhds h), hnull φ⟩
  exact Measure.eq_dirac_of_measure_singleton_eq_one
    ((prob_compl_eq_zero_iff (measurableSet_singleton x)).1 hcompl)

/-- The Dirac measure at an extreme point of a compact convex set is maximal in the Choquet order,
if the continuous linear functionals separate the points of `V`. -/
private theorem isChoquetMaximal_dirac [SeparatingDual ℝ V] (hK : IsCompact K) (hKc : Convex ℝ K)
    {x : K} (hx : x.val ∈ K.extremePoints ℝ) : IsChoquetMaximal (Measure.dirac x) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : T2Space V := SeparatingDual.t2Space (R := ℝ)
  refine isChoquetMaximal_iff.2 fun ν _ hν ↦ ?_
  -- Some regular measure `ρ` is above `ν`, and it is the Dirac measure at `x`.
  obtain ⟨ρ, hρreg, hνρ, -⟩ :=
    hK.exists_choquetLE_isGLB_integral hKc ν (f := 0) continuousOn_const
  have hρ := hν.trans hνρ
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_iff_real.2 <| by
    simpa using (hρ.measureReal_univ_eq hKc).symm
  have hdirac : ρ = Measure.dirac x := hK.eq_dirac_of_mem_extremePoints hKc hx fun φ ↦ by
    simpa using (hρ.integral_strongDual_eq hKc φ).symm
  exact hdirac ▸ hνρ

omit [TopologicalSpace V] [MeasurableSpace K] [BorelSpace K] in
/-- For a linear functional `φ`, the function `φ ^ 2` is convex on every convex set. -/
private theorem convexOn_apply_sq (hKc : Convex ℝ K) (φ : V →ₗ[ℝ] ℝ) :
    ConvexOn ℝ K fun y ↦ φ y ^ 2 :=
  ((even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap φ).subset (subset_univ K) hKc

omit [MeasurableSpace K] [BorelSpace K] in
/-- Let `T` be a set of continuous linear functionals that separates the points of `K`, and let
`x ∈ K`. If for every `φ ∈ T` the value of `φ ^ 2` at `x` is the infimum of the values of its
concave majorants on `K`, then `x` is an extreme point of `K`. -/
private theorem mem_extremePoints_of_forall_exists_concaveOn_lt {T : Set (StrongDual ℝ V)}
    (hT : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∃ φ ∈ T, φ a ≠ φ b) {x : V} (hxK : x ∈ K)
    (hx : ∀ φ ∈ T, ∀ ε > 0, ∃ g : V → ℝ, ConcaveOn ℝ K g ∧ (∀ y ∈ K, φ y ^ 2 ≤ g y) ∧
      g x < φ x ^ 2 + ε) : x ∈ K.extremePoints ℝ := by
  -- If `x` is a proper convex combination of `a ≠ b`, some `φ ∈ T` separates `a` from `b`, and
  -- all concave majorants of `φ ^ 2` exceed it at `x` by at least `s * t * (φ a - φ b) ^ 2`.
  refine mem_extremePoints_iff_left.2 ⟨hxK, fun a ha b hb hxab ↦ ?_⟩
  by_contra hax
  have hab : a ≠ b := by
    rintro rfl
    rw [openSegment_same, mem_singleton_iff] at hxab
    exact hax hxab.symm
  obtain ⟨s, t, hs, ht, hst, hx_eq⟩ := hxab
  obtain ⟨φ, hφT, hφ⟩ := hT a ha b hb hab
  have hpos : 0 < s * t * (φ a - φ b) ^ 2 :=
    mul_pos (mul_pos hs ht) (sq_pos_of_ne_zero (sub_ne_zero.2 hφ))
  obtain ⟨g, hg, hφg, hgx⟩ := hx φ hφT _ hpos
  have hgab : s * g a + t * g b ≤ g x := hx_eq ▸ hg.2 ha hb hs.le ht.le hst
  have hφx : φ x = s * φ a + t * φ b := by simp [← hx_eq]
  have hident : (s * φ a + t * φ b) ^ 2 + s * t * (φ a - φ b) ^ 2 = s * φ a ^ 2 + t * φ b ^ 2 := by
    obtain rfl : t = 1 - s := by linarith
    ring
  have ha' := mul_le_mul_of_nonneg_left (hφg a ha) hs.le
  have hb' := mul_le_mul_of_nonneg_left (hφg b hb) ht.le
  rw [hφx, hident] at hgx
  linarith

/-- A finite measure on a compact metrizable convex set `K` that is maximal in the Choquet order is
carried by the extreme points of `K`, if the continuous linear functionals separate the points
of `V`. -/
private theorem IsChoquetMaximal.measure_notMem_extremePoints_eq_zero [SeparatingDual ℝ V]
    [MetrizableSpace K] [IsFiniteMeasure μ] (hμ : IsChoquetMaximal μ) (hK : IsCompact K)
    (hKc : Convex ℝ K) : μ {y : K | y.val ∉ K.extremePoints ℝ} = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let := metrizableSpaceMetric K
  -- Countably many continuous linear functionals separate the points of `K`.
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable
    (fun φ : StrongDual ℝ V ↦ {p : K × K | φ p.1 ≠ φ p.2})
    fun φ ↦ isOpen_ne_fun (by fun_prop) (by fun_prop)
  -- At almost every point, `φ ^ 2` is the infimum of its concave majorants for all `φ ∈ T`.
  have hae := (ae_ball_iff hT).2 fun φ _ ↦
    hμ.ae_exists_concaveOn_lt hK (convexOn_apply_sq hKc φ.toLinearMap)
      (φ.continuous.pow 2).continuousOn
  refine ae_iff.1 ?_
  filter_upwards [hae] with x hx
  refine mem_extremePoints_of_forall_exists_concaveOn_lt (T := T) (fun a ha b hb hab ↦ ?_)
    x.property fun φ hφ ε hε ↦ ?_
  · obtain ⟨φ₀, hφ₀⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hab
    have hmem : ((⟨a, ha⟩, ⟨b, hb⟩) : K × K) ∈ ⋃ φ ∈ T, {p : K × K | φ p.1 ≠ φ p.2} :=
      hTU ▸ mem_iUnion.2 ⟨φ₀, hφ₀⟩
    simpa using hmem
  · obtain ⟨g, hg, -, hφg, hgx⟩ := hx φ hφ ε hε
    exact ⟨g, hg, hφg, hgx⟩

/-- **Maximal measures are carried by the extreme points.** Let `K` be a compact metrizable convex
set in a real vector space whose continuous linear functionals separate points. A finite measure on
`K` is maximal in the Choquet order iff the points of `K` that are not extreme form a null set. -/
theorem isChoquetMaximal_iff_measure_notMem_extremePoints_eq_zero [SeparatingDual ℝ V]
    [MetrizableSpace K] [IsFiniteMeasure μ] (hK : IsCompact K) (hKc : Convex ℝ K) :
    IsChoquetMaximal μ ↔ μ {y : K | y.val ∉ K.extremePoints ℝ} = 0 := by
  refine ⟨fun hμ ↦ hμ.measure_notMem_extremePoints_eq_zero hK hKc, fun hμ ↦ ?_⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let := metrizableSpaceMetric K
  refine (isChoquetMaximal_iff_ae_exists_concaveOn_lt hK).2 fun f hf hfc ↦ ?_
  have hae : ∀ᵐ y : K ∂μ, y.val ∈ K.extremePoints ℝ := ae_iff.2 hμ
  filter_upwards [hae] with x hx ε hε
  simpa using (isChoquetMaximal_iff_exists_concaveOn hK).1 (isChoquetMaximal_dirac hK hKc hx)
    f hf hfc ε hε

/-- The Dirac measure at a point `x` of a compact convex set `K` is maximal in the Choquet order iff
`x` is an extreme point of `K`, if the continuous linear functionals separate the points of `V`. -/
theorem isChoquetMaximal_dirac_iff [SeparatingDual ℝ V] (hK : IsCompact K) (hKc : Convex ℝ K)
    {x : K} : IsChoquetMaximal (Measure.dirac x) ↔ x.val ∈ K.extremePoints ℝ := by
  have : T2Space V := SeparatingDual.t2Space (R := ℝ)
  refine ⟨fun h ↦ ?_, isChoquetMaximal_dirac hK hKc⟩
  refine mem_extremePoints_of_forall_exists_concaveOn_lt (T := univ) (fun a _ b _ hab ↦ ?_)
    x.property fun φ _ ε hε ↦ ?_
  · simpa using SeparatingDual.exists_separating_of_ne (R := ℝ) hab
  · obtain ⟨g, hg, -, hφg, hgx⟩ := (isChoquetMaximal_iff_exists_concaveOn hK).1 h _
      (convexOn_apply_sq hKc φ.toLinearMap) (φ.continuous.pow 2).continuousOn ε hε
    exact ⟨g, hg, hφg, by simpa using hgx⟩

end TauCeti
