/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import TauCeti.MeasureTheory.Function.LusinN.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Separation.CountableSeparatingOn
import TauCeti.Topology.MetricSpace.PiNat
import TauCeti.MeasureTheory.Covering.DisjointCover
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Extend

/-!
# Integrated fiber cardinality and weighted fiber sums

For a continuous map `f : X → Y` from a locally compact, second-countable
`T₀` space to a Hausdorff measurable space with measurable open sets, the function
`y ↦ #(f ⁻¹' {y})` is measurable as an extended nonnegative real-valued function.

If a continuous map `g : Y → Z` into another such target satisfies
`ν (g '' s) ≤ C * μ s` on every σ-compact set `s`, the integrated fiber
cardinality of `g ∘ f` against `ν` is at most `C` times that of `f` against
`μ`. This compares volumes counted with multiplicity under postcomposition.

For an arbitrary map `f : X → Y` into a measurable space, with no topology on either side,
integrated fiber cardinality is additive over a finite family of sets whose pairwise overlaps
have null image, provided the individual multiplicities are almost-everywhere measurable.
This gives additivity of volume under subdivision.

For a map with Lusin's property (N) on a set, almost-everywhere equality of subsets or of
weights on that set gives almost-everywhere equality of weighted fiber sums in the target
(`TauCeti.HasLusinN.tsum_fiber_congr_ae_set` and `TauCeti.HasLusinN.tsum_fiber_congr_ae_fun`).
The weights may take values in any additive commutative monoid equipped with a topology.

For a weight `w : X → ℝ≥0∞` and a set `s`, the weighted fiber sum
`y ↦ ∑' x : s ∩ f ⁻¹' {y}, w x` vanishes off `f '' s`
(`MeasureTheory.support_tsum_fiber_subset_image`) and is additive over disjoint unions
(`MeasureTheory.tsum_fiber_iUnion`). Over a set on which `f` restricts to a measurable embedding
it is measurable (`MeasurableEmbedding.measurable_tsum_fiber_of_domRestrict`). Two-sided
comparisons between its integral and the integral of a density, known on every null-measurable
subset of an open patch around each point of a Lindelöf set, glue to the whole set
(`MeasureTheory.tsum_fiber_comparison_of_forall_mem_exists_isOpen`).
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

section Codes

variable {X Y : Type*}

private noncomputable def membershipCode (S : ℕ → Set X) (n : ℕ) (x : X) : Fin n → Bool :=
  fun i ↦ @decide (x ∈ S i) (Classical.propDecidable _)

private theorem membershipCode_eq_iff (S : ℕ → Set X) {n : ℕ} {x y : X} :
    membershipCode S n x = membershipCode S n y ↔ ∀ i : Fin n, x ∈ S i ↔ y ∈ S i := by
  simp only [membershipCode, funext_iff, decide_eq_decide]

private theorem isSigmaCompact_membershipCode_fiber [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (S : ℕ → Set X) (hS : ∀ i, IsClosed (S i)) (n : ℕ) (b : Fin n → Bool) :
    IsSigmaCompact (membershipCode S n ⁻¹' {b}) := by
  let P := ⋂ i : Fin n, if b i then S i else univ
  let U := ⋂ i : Fin n, if b i then univ else (S i)ᶜ
  have hP : IsClosed P := isClosed_iInter fun i ↦ by split <;> simp [hS]
  have hU : IsOpen U := isOpen_iInter_of_finite fun i ↦ by split <;> simp [(hS i).isOpen_compl]
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨K, hK, hUK⟩ := isSigmaCompact_iff_sigmaCompactSpace.2
    (inferInstance : SigmaCompactSpace U)
  have he : membershipCode S n ⁻¹' {b} = P ∩ U := by
    ext x
    simp only [membershipCode, mem_preimage, mem_singleton_iff, funext_iff, mem_inter_iff,
      P, U, mem_iInter, ← forall_and]
    apply forall_congr'
    intro i
    cases b i <;> simp
  rw [he, ← hUK, inter_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ fun k ↦ (hK k).inter_left hP

private theorem monotone_encard_image_membershipCode (S : ℕ → Set X) (s : Set X) :
    Monotone (fun n ↦ (membershipCode S n '' s).encard) := by
  intro m n hmn
  let r : (Fin n → Bool) → (Fin m → Bool) := fun b i ↦ b (Fin.castLE hmn i)
  -- The monotonicity predicate applies the indexed function to m and n. Reduce
  -- those applications so rewriting can see the images of the two codes.
  change (membershipCode S m '' s).encard ≤ (membershipCode S n '' s).encard
  have hr : r ∘ membershipCode S n = membershipCode S m := rfl
  rw [← hr, image_comp]
  exact encard_image_le _ _

private theorem eventually_injective_membershipCode (S : ℕ → Set X)
    (hsep : ∀ x y : X, (∀ i, x ∈ S i ↔ y ∈ S i) → x = y)
    {m : ℕ} {v : Fin m → X} (hv : Function.Injective v) :
    ∀ᶠ n in atTop, Function.Injective (membershipCode S n ∘ v) := by
  classical
  let a (i : Fin m) (k : ℕ) : Bool := decide (v i ∈ S k)
  have ha : Function.Injective a := by
    intro i j hij
    apply hv (hsep _ _ fun k ↦ ?_)
    exact decide_eq_decide.1 (congrFun hij k)
  filter_upwards [PiNat.eventually_injective_res ha] with n hn
  intro i j hij
  apply hn (PiNat.res_eq_res.2 fun k hk ↦ ?_)
  exact decide_eq_decide.2 ((membershipCode_eq_iff S).1 hij ⟨k, hk⟩)

private theorem iSup_encard_image_membershipCode (S : ℕ → Set X)
    (hsep : ∀ x y : X, (∀ i, x ∈ S i ↔ y ∈ S i) → x = y) (s : Set X) :
    (⨆ n, (membershipCode S n '' s).encard) = s.encard := by
  apply le_antisymm (iSup_le fun n ↦ encard_image_le _ _)
  apply ENat.forall_natCast_le_iff_le.1
  intro m hm
  obtain ⟨v, hvs, hv⟩ := (le_encard_iff_exists_fin_injective s m).1 hm
  obtain ⟨n, hnv⟩ := (eventually_injective_membershipCode S hsep hv).exists
  refine le_iSup_of_le n ((le_encard_iff_exists_fin_injective _ m).2 ?_)
  exact ⟨_, fun i ↦ mem_image_of_mem _ (hvs i), hnv⟩

private theorem toENNReal_encard_image_membershipCode_eq_sum
    (S : ℕ → Set X) (f : X → Y) (n : ℕ) (y : Y) :
    ((membershipCode S n '' (f ⁻¹' {y})).encard : ℝ≥0∞) =
      ∑ b : Fin n → Bool, (f '' (membershipCode S n ⁻¹' {b})).indicator 1 y := by
  classical
  have he : membershipCode S n '' (f ⁻¹' {y}) =
      ((Finset.univ.filter fun b : Fin n → Bool ↦ y ∈ f '' (membershipCode S n ⁻¹' {b})) :
        Set (Fin n → Bool)) := by
    ext b
    simp only [mem_image, mem_preimage, mem_singleton_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact exists_congr fun _ ↦ and_comm
  rw [he, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  simp only [Finset.natCast_card_filter, indicator, Pi.one_apply]

private theorem measurableSet_image_membershipCode_fiber [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (S : ℕ → Set X) (hS : ∀ i, IsClosed (S i)) {f : X → Y} (hf : Continuous f)
    (n : ℕ) (b : Fin n → Bool) :
    MeasurableSet (f '' (membershipCode S n ⁻¹' {b})) := by
  obtain ⟨K, hK, hcov⟩ := (isSigmaCompact_membershipCode_fiber S hS n b).image hf
  rw [← hcov]
  exact MeasurableSet.iUnion fun k ↦ (hK k).measurableSet

private theorem lintegral_toENNReal_encard_fiber_eq_iSup [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (S : ℕ → Set X) (hS : ∀ i, IsClosed (S i))
    (hsep : ∀ x y : X, (∀ i, x ∈ S i ↔ y ∈ S i) → x = y)
    {f : X → Y} (hf : Continuous f) (μ : Measure Y) :
    (∫⁻ y, ((f ⁻¹' {y}).encard : ℝ≥0∞) ∂μ) =
      ⨆ n, ∑ b : Fin n → Bool, μ (f '' (membershipCode S n ⁻¹' {b})) := by
  have hmeas n b := measurableSet_image_membershipCode_fiber S hS hf n b
  have hm n : Measurable (fun y ↦ ((membershipCode S n '' (f ⁻¹' {y})).encard : ℝ≥0∞)) := by
    simp_rw [toENNReal_encard_image_membershipCode_eq_sum]
    exact Finset.measurable_sum _ fun b _ ↦ measurable_const.indicator (hmeas n b)
  have hmono : Monotone (fun n y ↦ ((membershipCode S n '' (f ⁻¹' {y})).encard : ℝ≥0∞)) :=
    fun m n hmn y ↦ ENat.toENNReal_mono (monotone_encard_image_membershipCode S _ hmn)
  have hi (y : Y) : ((f ⁻¹' {y}).encard : ℝ≥0∞) =
      ⨆ n, ((membershipCode S n '' (f ⁻¹' {y})).encard : ℝ≥0∞) := by
    rw [← ENat.toENNReal_iSup, iSup_encard_image_membershipCode S hsep]
  simp_rw [hi]
  rw [lintegral_iSup hm hmono]
  congr 1
  funext n
  simp_rw [toENNReal_encard_image_membershipCode_eq_sum]
  rw [lintegral_finsetSum (f := fun b ↦ (f '' (membershipCode S n ⁻¹' {b})).indicator 1)
    Finset.univ (fun b _ ↦ measurable_const.indicator (hmeas n b))]
  exact Finset.sum_congr rfl fun b _ ↦ lintegral_indicator_one (hmeas n b)

end Codes

/-- The extended cardinality of a fiber of a continuous map from a locally compact second-countable
Kolmogorov space is measurable, as a function with values in the extended nonnegative reals. -/
theorem _root_.Continuous.measurable_toENNReal_encard_fiber {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T0Space X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf : Continuous f) :
    Measurable (fun y ↦ ((f ⁻¹' {y}).encard : ℝ≥0∞)) := by
  obtain ⟨S, hS, hsep⟩ := exists_seq_separating X isClosed_empty univ
  have hsep' (x y : X) := hsep x (mem_univ x) y (mem_univ y)
  have he (y : Y) : ((f ⁻¹' {y}).encard : ℝ≥0∞) =
      ⨆ n, ((membershipCode S n '' (f ⁻¹' {y})).encard : ℝ≥0∞) := by
    rw [← ENat.toENNReal_iSup, iSup_encard_image_membershipCode S hsep']
  simp_rw [he, toENNReal_encard_image_membershipCode_eq_sum]
  apply Measurable.iSup
  intro n
  refine Finset.measurable_sum _ fun b _ ↦ measurable_const.indicator ?_
  exact measurableSet_image_membershipCode_fiber S hS hf n b

/-- If a continuous map increases the measure of every σ-compact set by at most a common
factor, it increases the integrated fiber cardinality by at most that factor when
postcomposed with a continuous map from a locally compact second-countable Kolmogorov space. -/
theorem _root_.Continuous.lintegral_toENNReal_encard_fiber_comp_le {X Y Z : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T0Space X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {f : X → Y} (hf : Continuous f) {g : Y → Z} (hg : Continuous g)
    (μ : Measure Y) (ν : Measure Z) (C : ℝ≥0∞)
    (h : ∀ s : Set Y, IsSigmaCompact s → ν (g '' s) ≤ C * μ s) :
    (∫⁻ z, (((g ∘ f) ⁻¹' {z}).encard : ℝ≥0∞) ∂ν) ≤
      C * (∫⁻ y, ((f ⁻¹' {y}).encard : ℝ≥0∞) ∂μ) := by
  obtain ⟨S, hS, hsep⟩ := exists_seq_separating X isClosed_empty univ
  have hsep' (x y : X) := hsep x (mem_univ x) y (mem_univ y)
  rw [lintegral_toENNReal_encard_fiber_eq_iSup S hS hsep' (hg.comp hf) ν,
    lintegral_toENNReal_encard_fiber_eq_iSup S hS hsep' hf μ, ENNReal.mul_iSup]
  refine iSup_mono fun n ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [image_comp]
  exact h _ ((isSigmaCompact_membershipCode_fiber S hS n b).image hf)

/-- The identity has one point in each fiber, so the integrated multiplicity is the total mass. -/
theorem lintegral_toENNReal_encard_fiber_id {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (∫⁻ y, (((id : X → X) ⁻¹' {y}).encard : ℝ≥0∞) ∂μ) = μ univ := by
  simp

/-- Integrated fiber cardinality adds over a finite family of carriers when overlaps have null
image and the individual fiber cardinalities are almost-everywhere measurable. -/
theorem Measure.lintegral_toENNReal_encard_fiber_iUnion {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace Y] (μ : Measure Y) (f : X → Y) (s : ι → Set X)
    (hmeas : ∀ i, AEMeasurable (fun y ↦ ((s i ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μ)
    (hnull : ∀ i j, i ≠ j → μ (f '' (s i ∩ s j)) = 0) :
    (∫⁻ y, (((⋃ i, s i) ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μ) =
      ∑ i, ∫⁻ y, ((s i ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μ := by
  classical
  rw [← lintegral_finsetSum' Finset.univ (fun i _ ↦ hmeas i)]
  apply lintegral_congr_ae
  have hae : ∀ᵐ y ∂μ, ∀ i j, i ≠ j → y ∉ f '' (s i ∩ s j) := by
    simp only [ae_all_iff]
    exact fun i j hij ↦ measure_eq_zero_iff_ae_notMem.1 (hnull i j hij)
  filter_upwards [hae] with y hy
  have hp : Pairwise (fun i j ↦ Disjoint (s i ∩ f ⁻¹' {y}) (s j ∩ f ⁻¹' {y})) := by
    intro i j hij
    refine disjoint_left.mpr fun x hi hj ↦ hy i j hij ?_
    exact ⟨x, ⟨hi.1, hj.1⟩, mem_singleton_iff.mp hi.2⟩
  rw [iUnion_inter, Set.encard_iUnion_of_finite hp, finsum_eq_sum_of_fintype]
  rw [← ENat.toENNRealRingHom_apply]
  exact _root_.map_sum ENat.toENNRealRingHom _ _

section WeightedFiber

open Function

variable {X Y : Type*}

/-- A weighted fiber sum vanishes off the image of the source set. -/
theorem support_tsum_fiber_subset_image (f : X → Y) (s : Set X) (w : X → ℝ≥0∞) :
    Function.support (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) ⊆ f '' s := by
  intro y hy
  by_contra hn
  have he : s ∩ f ⁻¹' {y} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦ hn ⟨x, hx.1, hx.2⟩
  exact hy (by simp [he])

/-- The weighted fiber sum over a disjoint union is the sum of the weighted fiber sums. -/
theorem tsum_fiber_iUnion {ι : Type*} (f : X → Y) (w : X → ℝ≥0∞) (D : ι → Set X)
    (hD : Pairwise (Disjoint on D)) (y : Y) :
    ∑' x : ↥((⋃ i, D i) ∩ f ⁻¹' {y}), w x = ∑' i, ∑' x : ↥(D i ∩ f ⁻¹' {y}), w x := by
  rw [iUnion_inter]
  exact tsum_iUnion fun _ _ _ _ h ↦ (hD h).mono inter_subset_left inter_subset_left

/-- If `f` restricts to a measurable embedding of the set `D`, then the sums over the fibres of
`f` in `D` of a measurable function `g : X → [0, ∞]` form a measurable function. -/
theorem _root_.MeasurableEmbedding.measurable_tsum_fiber_of_domRestrict [MeasurableSpace X]
    [MeasurableSpace Y] {f : X → Y} {D : Set X} (hf : MeasurableEmbedding (D.domRestrict f))
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun y ↦ ∑' x : ↥(D ∩ f ⁻¹' {y}), g x := by
  -- The fibre sum over `D` is `g` read on `f '' D` and extended by `0`.
  rw [funext ((injOn_iff_injective.2 hf.injective).tsum_fiber_eq_extend g)]
  exact hf.measurable_extend (hg.comp measurable_subtypeVal) measurable_zero

/-- **Gluing two-sided comparisons of weighted fiber integrals.** If near every point of a
null-measurable Lindelöf set `s` the weighted fiber integral of `f` and the integral of `J`
compare with a factor `k` on every null-measurable subset of `s` inside an open patch, then they
compare with the same factor on `s`. Almost-everywhere measurability of the weighted fiber sums
also extends to `s`. -/
theorem tsum_fiber_comparison_of_forall_mem_exists_isOpen [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {s : Set X} {f : X → Y} {w J : X → ℝ≥0∞} {k : ℝ≥0∞}
    (hs : NullMeasurableSet s μ) (hsL : IsLindelof s)
    (hpatch : ∀ x ∈ s, ∃ P : Set X, IsOpen P ∧ x ∈ P ∧
      ∀ t ⊆ s ∩ P, NullMeasurableSet t μ →
        AEMeasurable (fun y ↦ ∑' x : ↥(t ∩ f ⁻¹' {y}), w x) ν ∧
        (∫⁻ y, ∑' x : ↥(t ∩ f ⁻¹' {y}), w x ∂ν) ≤ k * (∫⁻ z in t, J z ∂μ) ∧
        (∫⁻ z in t, J z ∂μ) ≤ k * (∫⁻ y, ∑' x : ↥(t ∩ f ⁻¹' {y}), w x ∂ν)) :
    AEMeasurable (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) ν ∧
    (∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), w x ∂ν) ≤ k * (∫⁻ z in s, J z ∂μ) ∧
    (∫⁻ z in s, J z ∂μ) ≤ k * (∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), w x ∂ν) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  choose! P hPopen hxP hP using hpatch
  obtain ⟨D, hDm, hDd, hsD, hDP⟩ := TauCeti.exists_disjoint_measurableSet_cover_of_mem_nhds hne
    hsL P (fun x hx ↦ (hPopen x hx).mem_nhds (hxP x hx)) fun x hx ↦ (hPopen x hx).measurableSet
  choose c hc hcD using hDP
  have hC (n : ℕ) : NullMeasurableSet (s ∩ D n) μ := hs.inter (hDm n).nullMeasurableSet
  have hCd : Pairwise (Disjoint on fun n ↦ s ∩ D n) :=
    fun _ _ h ↦ (hDd h).mono inter_subset_right inter_subset_right
  have hCcover : ⋃ n, s ∩ D n = s := by
    rw [← inter_iUnion]
    exact inter_eq_self_of_subset_left hsD
  have hEach (n : ℕ) :=
    hP (c n) (hc n) (s ∩ D n) (inter_subset_inter_right s (hcD n)) (hC n)
  have hN : (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) =
      fun y ↦ ∑' n, ∑' x : ↥((s ∩ D n) ∩ f ⁻¹' {y}), w x := by
    funext y
    rw [← tsum_fiber_iUnion f w _ hCd y, hCcover]
  have hJ : (∫⁻ z in s, J z ∂μ) = ∑' n, ∫⁻ z in s ∩ D n, J z ∂μ := by
    rw [← lintegral_iUnion₀ hC (fun _ _ h ↦ (hCd h).aedisjoint), hCcover]
  rw [hN, lintegral_tsum fun n ↦ (hEach n).1, hJ, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  exact ⟨AEMeasurable.tsum fun n ↦ (hEach n).1, tsum_le_tsum fun n ↦ (hEach n).2.1,
    tsum_le_tsum fun n ↦ (hEach n).2.2⟩

end WeightedFiber

end MeasureTheory

namespace TauCeti.HasLusinN

open MeasureTheory
open scoped symmDiff

variable {X Y M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [AddCommMonoid M] [TopologicalSpace M] {μ : Measure X} {ν : Measure Y}
  {E : Set X} {f : X → Y}

/-- If `f` has property (N) on `E`, changing a subset of `E` on a `μ`-null set changes its
weighted fiber sums only on a `ν`-null set. -/
theorem tsum_fiber_congr_ae_set {s t : Set X} (hf : HasLusinN f E μ ν)
    (hs : s ⊆ E) (ht : t ⊆ E) (hst : s =ᵐ[μ] t) (w : X → M) :
    (fun y => ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) =ᵐ[ν] fun y => ∑' x : ↥(t ∩ f ⁻¹' {y}), w x := by
  have hnull := hasLusinN_def.mp hf (s ∆ t)
    (symmDiff_subset_union.trans (union_subset hs ht)) (measure_symmDiff_eq_zero_iff.mpr hst)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
  refine tsum_congr_set_coe w (Set.ext fun x => ?_)
  exact ⟨fun ⟨hxs, hfx⟩ => ⟨by_contra fun hxt => hy ⟨x, Or.inl ⟨hxs, hxt⟩, hfx⟩, hfx⟩,
    fun ⟨hxt, hfx⟩ => ⟨by_contra fun hxs => hy ⟨x, Or.inr ⟨hxt, hxs⟩, hfx⟩, hfx⟩⟩

/-- If `f` has property (N) on `E`, changing the weight on a `μ.restrict E`-null set changes
the weighted fiber sums over `E` only on a `ν`-null set. -/
theorem tsum_fiber_congr_ae_fun (hf : HasLusinN f E μ ν)
    {w₁ w₂ : X → M} (hw : w₁ =ᵐ[μ.restrict E] w₂) :
    (fun y => ∑' x : ↥(E ∩ f ⁻¹' {y}), w₁ x) =ᵐ[ν] fun y => ∑' x : ↥(E ∩ f ⁻¹' {y}), w₂ x := by
  have hN0 : μ ({x | w₁ x ≠ w₂ x} ∩ E) = 0 :=
    Measure.measure_inter_eq_zero_of_restrict (ae_iff.mp hw)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (hasLusinN_def.mp hf _ inter_subset_right hN0)] with y hy
  exact tsum_congr fun x => not_not.mp fun hne => hy ⟨x.val, ⟨hne, x.property.1⟩, x.property.2⟩

end TauCeti.HasLusinN
