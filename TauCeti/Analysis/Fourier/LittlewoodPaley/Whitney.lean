/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Directional
public import TauCeti.Analysis.Fourier.Haar.WhitneyCutoff
public import TauCeti.Analysis.Fourier.LittlewoodPaley.Duality
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-!
# Sharp Littlewood–Paley estimates for Whitney cubes and shells

A finite family of disjoint Whitney cubes can be randomized independently or grouped
within each shell. Both estimates cost at most `9 N h^d β`, where `N = 2^d (2^d - 1)`
is the number of shapes, `h` is the line Hilbert transform norm, and `β` is the complex
UMD constant. The cubes are half-open, so grouping them gives the exact shell indicator.

For each shape, choose one coordinate separated from zero. Lift the deterministic dyadic
Haar multiplier bound along this coordinate, then remove the Haar factors with the
localized Mihlin estimate. A group uses any given shape at most once and different
groups use distinct scales for that shape. Thus we can sum the estimates over shapes
without introducing a second family of random variables. Duality gives synthesis by
reflecting the dual test function, avoiding any change of the half-open faces.

The duality and optimal-constant arguments follow the line estimates in
`TauCeti.Analysis.Fourier.LittlewoodPaley.Line`. The localization step uses
`MihlinBound.randomized_whitney_cutoff_inv_fourier_shiftCorrelation_haarStep_pow_le`
at reciprocal power zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.3 and 5.5.
-/

public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal FourierTransform Pointwise

namespace TauCeti

/-- A randomized projection bound for pairwise disjoint frequency sets gives the same
bound for summands supported almost everywhere in the corresponding sets. Only the sum
of their inverse transforms needs to belong to `Lʳ`. -/
theorem eLpNorm_steinhausMoment_fourierInv_le_of_projection_bound
    {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {Q : Fin n → Set V} {a : Fin n → V → X} {p : ℝ} {r K : ℝ≥0∞}
    (hd : Pairwise (Disjoint on Q)) (ha : ∀ i, Integrable (a i))
    (hs : ∀ i, ∀ᵐ ξ, ξ ∉ Q i → a i ξ = 0) (hap : MemLp (∑ i, 𝓕⁻ (a i)) r volume)
    (hproj : ∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) r volume →
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ ((Q i).indicator g) x)) r volume ≤
        K * eLpNorm (𝓕⁻ g) r volume) :
    eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (a i) x)) r volume ≤
      K * eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) r volume := by
  have he := Real.fourierInv_finsetSum Finset.univ (g := a) (fun i _ ↦ ha i)
  rw [← he] at hap
  have hu := hproj _ (integrable_finsetSum' _ fun i _ ↦ ha i) hap
  simp only [Real.fourierInv_indicator_sum_of_pairwise_disjoint hd hs, he] at hu
  simpa only [Finset.sum_fn] using hu

variable {ι d X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} {B C : ℝ≥0}

variable [Fintype d] [DecidableEq d] [Fintype ι]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {g : EuclideanSpace ℝ d → X}

/-- On one Whitney shape, independent phase randomization of the sharp projections costs
at most `9 C^d B`, for line Hilbert bound `C` and complex UMD cube bound `B`. -/
theorem FourierMultiplierBound.randomized_dyadicWhitney_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X p B) (hp : 1 ≤ p) (ht : p ≠ ∞)
    {s : d → Fin 4} (hs : s ∈ dyadicWhitneyShapes)
    (k : ι → ℤ) (hk : Injective k) (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator g) z.1)
        p (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (9 * C ^ Fintype.card d * B : ℝ≥0) * eLpNorm (𝓕⁻ g) p volume := by
  obtain ⟨j, hj⟩ := mem_dyadicWhitneyShapes.mp hs
  obtain ⟨hi, hm, hb⟩ :=
    hB.randomized_fourier_shiftCorrelation_haarStep_coord_le (ν := ν) hp ht j k hk hg hgp
  have hid := (mihlinBound_const (ι := d) p.toReal
    (ContinuousLinearMap.id ℂ X)).mono ContinuousLinearMap.nnNorm_id_le
  have hu := hid.randomized_whitney_cutoff_inv_fourier_shiftCorrelation_haarStep_pow_le
    (ν := ν) (.inl h) hp ht 0 hj k (fun _ ↦ g) hi hm
  have he (S : Set (EuclideanSpace ℝ d)) (ξ : EuclideanSpace ℝ d) :
      (S.indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ) (g ξ) = S.indicator g ξ := by
    by_cases hξ : ξ ∈ S <;> simp [hξ]
  simp only [pow_zero, one_smul, he, zero_add, pow_one, mul_one] at hu
  rw [ENNReal.coe_mul (9 * C ^ Fintype.card d), mul_assoc]
  exact hu.trans (mul_le_mul_right hb _)

-- A shape uses only the phases of the groups in which it occurs.
private theorem FourierMultiplierBound.randomized_dyadicWhitney_subsum_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X p B) (hp : 1 ≤ p) (ht : p ≠ ∞)
    {s : d → Fin 4} (hs : s ∈ dyadicWhitneyShapes)
    (k : ι → ℤ) (t : Finset ι) (hk : InjOn k t) (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i ∈ t, (z.2 i : ℂ) •
      𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator g) z.1)
        p (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (9 * C ^ Fintype.card d * B : ℝ≥0) * eLpNorm (𝓕⁻ g) p volume := by
  let f (i : ι) :=
    𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator g)
  have hc (i) : Continuous (f i) := (hg.indicator ((measurableSet_dyadicCube _ _).preimage
    (PiLp.continuous_ofLp 2 _).measurable)).continuous_fourierInv
  have hc' : Continuous (fun z : EuclideanSpace ℝ d × (↥t → Circle) ↦
      ∑ i : ↥t, (z.2 i : ℂ) • f i z.1) := by fun_prop
  have he := (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ d))).prod
    (measurePreserving_pi_comp_embedding (fun _ : ι ↦ ν) (Embedding.subtype (· ∈ t)))
  refine le_of_eq_of_le ?_ (h.randomized_dyadicWhitney_le (ν := ν) hB hp ht hs
    (fun i : ↥t ↦ k i) hk.injective hg hgp)
  simp_rw [← Finset.sum_coe_sort t]
  exact eLpNorm_comp_measurePreserving hc'.aestronglyMeasurable he

omit [CompleteSpace X] in
private theorem fourierInv_biUnion_dyadicWhitney (k : ℤ)
    (S : Finset (d → Fin 4)) (hS : S ⊆ dyadicWhitneyShapes) (hg : Integrable g)
    (x : EuclideanSpace ℝ d) :
    𝓕⁻ ((WithLp.ofLp ⁻¹' ⋃ s ∈ S, dyadicCube k (dyadicWhitneyPosition s)).indicator g) x =
      ∑ s ∈ dyadicWhitneyShapes, if s ∈ S then
        𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube k (dyadicWhitneyPosition s)).indicator g) x else 0 := by
  let Q (s : d → Fin 4) : Set (EuclideanSpace ℝ d) :=
    WithLp.ofLp ⁻¹' dyadicCube k (dyadicWhitneyPosition s)
  have hd : (S : Set (d → Fin 4)).PairwiseDisjoint Q := fun _ _ _ _ h ↦
    Disjoint.preimage _ (disjoint_dyadicCube.mpr (dyadicWhitneyPosition_injective.ne h))
  have hi (s) : Integrable ((Q s).indicator g) :=
    hg.indicator ((measurableSet_dyadicCube _ _).preimage (PiLp.continuous_ofLp 2 _).measurable)
  have he := Finset.indicator_biUnion S Q (f := g) hd
  rw [← Finset.sum_fn] at he
  simp only [preimage_iUnion]
  rw [he, Real.fourierInv_finsetSum S (fun s _ ↦ hi s), Finset.sum_apply, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_of_subset hS]

/-- Randomize disjoint groups of Whitney cubes, each group lying in one shell. A shape
can occur in different groups only at distinct scales. The constant counts the shapes
and is independent of the number and sizes of the groups. -/
theorem FourierMultiplierBound.randomized_biUnion_dyadicWhitney_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X p B) (hp : 1 ≤ p) (ht : p ≠ ∞)
    (k : ι → ℤ) (S : ι → Finset (d → Fin 4)) (hS : ∀ i, S i ⊆ dyadicWhitneyShapes)
    (hk : ∀ s ∈ dyadicWhitneyShapes, InjOn k {i | s ∈ S i})
    (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ ((WithLp.ofLp ⁻¹' ⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s)).indicator g)
        z.1) p (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      ((dyadicWhitneyShapes (ι := d)).card * (9 * C ^ Fintype.card d * B) : ℝ≥0) *
        eLpNorm (𝓕⁻ g) p volume := by
  let F (s : d → Fin 4) (z : EuclideanSpace ℝ d × (ι → Circle)) :=
    ∑ i with s ∈ S i, (z.2 i : ℂ) •
      𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator g) z.1
  have he : (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ ((WithLp.ofLp ⁻¹' ⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s)).indicator g)
        z.1) = ∑ s ∈ dyadicWhitneyShapes, F s := by
    funext z
    simp only [fun i ↦ fourierInv_biUnion_dyadicWhitney (k i) _ (hS i) hg,
      Finset.smul_sum, smul_ite, smul_zero, Finset.sum_apply, F, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [he]
  refine (eLpNorm_sum_le hp).trans ?_
  have hb (s) (hs : s ∈ dyadicWhitneyShapes) :=
    h.randomized_dyadicWhitney_subsum_le (ν := ν) hB hp ht hs k
      (Finset.univ.filter fun i ↦ s ∈ S i)
      ((hk s hs).mono fun _ hi ↦ (Finset.mem_filter.mp hi).2) hg hgp
  simpa only [Finset.sum_const, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast,
    mul_assoc, F] using Finset.sum_le_sum hb

variable {n : ℕ} {p : ℝ} {a : Fin n → EuclideanSpace ℝ d → X}

/-- The sharp upper estimate for finite groups of cubes in terms of pointwise Steinhaus
moments. The frequency datum can have support outside the selected groups. -/
theorem FourierMultiplierBound.eLpNorm_steinhausMoment_biUnion_dyadicWhitney_le
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 ≤ p)
    (k : Fin n → ℤ) (S : Fin n → Finset (d → Fin 4)) (hS : ∀ i, S i ⊆ dyadicWhitneyShapes)
    (hk : ∀ s ∈ dyadicWhitneyShapes, InjOn k {i | s ∈ S i})
    (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) (.ofReal p) volume) :
    eLpNorm (fun x ↦ steinhausMoment p (fun i ↦
      𝓕⁻ ((WithLp.ofLp ⁻¹' ⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s)).indicator g) x))
        (.ofReal p) volume ≤
      ((dyadicWhitneyShapes (ι := d)).card * (9 * C ^ Fintype.card d * B) : ℝ≥0) *
        eLpNorm (𝓕⁻ g) (.ofReal p) volume := by
  let ν := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  have hu := h.randomized_biUnion_dyadicWhitney_le (ν := ν) hB (ENNReal.one_le_ofReal.mpr hp)
    ENNReal.ofReal_ne_top k S hS hk hg hgp
  rw [eLpNorm_sum_circle_smul_prod_eq_eLpNorm_steinhausMoment (Equiv.refl _) (fun i ↦
    (hg.indicator (((S i).measurableSet_biUnion fun _ _ ↦ measurableSet_dyadicCube _ _).preimage
      (PiLp.continuous_ofLp 2 _).measurable)).continuous_fourierInv.aestronglyMeasurable)] at hu
  exact hu

/-- Synthesis of data supported in disjoint groups of Whitney cubes has the same
bound as randomized projection, with constants taken on the original space. -/
theorem FourierMultiplierBound.eLpNorm_sum_fourierInv_le_steinhausMoment_of_biUnion_dyadicWhitney
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    (k : Fin n → ℤ) (S : Fin n → Finset (d → Fin 4)) (hS : ∀ i, S i ⊆ dyadicWhitneyShapes)
    (hk : ∀ s ∈ dyadicWhitneyShapes, InjOn k {i | s ∈ S i})
    (ha : ∀ i, Integrable (a i))
    (hs : ∀ i, ∀ᵐ ξ, WithLp.ofLp ξ ∉ (⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s)) →
      a i ξ = 0)
    (hap : ∀ i, MemLp (𝓕⁻ (a i)) (.ofReal p) volume) :
    eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) (.ofReal p) volume ≤
      ((dyadicWhitneyShapes (ι := d)).card * (9 * C ^ Fintype.card d * B) : ℝ≥0) *
        eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (a i) x)) (.ofReal p) volume := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  obtain ⟨hdual, hBdual⟩ := h.hilbert_and_cubeBound_dual hB hpq
  let Q (i : Fin n) : Set (EuclideanSpace ℝ d) :=
    WithLp.ofLp ⁻¹' ⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s)
  have hm (i) : MeasurableSet (Q i) :=
    ((S i).measurableSet_biUnion fun _ _ ↦ measurableSet_dyadicCube _ _).preimage
      (PiLp.continuous_ofLp 2 _).measurable
  refine eLpNorm_sum_fourierInv_le_of_dual_randomized_bound hpq hm ?_ ha hs hap
  intro v hv _ hvq
  let A := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ d)
  have hv' : 𝓕⁻ (v ∘ A) = 𝓕⁻ v ∘ A := funext (Real.fourierInv_comp_linearIsometry A v)
  have hu := hdual.eLpNorm_steinhausMoment_biUnion_dyadicWhitney_le
    hBdual hpq.symm.lt.le k S hS hk
    (A.measurePreserving.integrable_comp_of_integrable hv)
    (by rw [hv']; exact hvq.comp_measurePreserving A.measurePreserving)
  rw [hv', eLpNorm_comp_measurePreserving hvq.aestronglyMeasurable A.measurePreserving] at hu
  have he (i) : (Q i).indicator (v ∘ A) = (-Q i).indicator v ∘ A := by
    have hpre : A ⁻¹' (-Q i) = Q i := by
      have hA : ⇑A = Neg.neg := by simp only [A, LinearIsometryEquiv.coe_neg]
      rw [hA, Set.neg_preimage, neg_neg]
    funext ξ
    simpa only [hpre, comp_apply] using
      (indicator_comp_right A (s := -Q i) (g := v) (x := ξ))
  have hc (i) := (hv.indicator (hm i).neg).continuous_fourierInv
  have hc' : Continuous (fun x ↦ steinhausMoment q (fun i ↦ 𝓕⁻ ((-Q i).indicator v) x)) :=
    (continuous_steinhausMoment hpq.symm.lt.le n).comp (continuous_pi hc)
  rw [← eLpNorm_comp_measurePreserving hc'.aestronglyMeasurable A.measurePreserving]
  dsimp only [Q] at he
  simp only [he, Real.fourierInv_comp_linearIsometry] at hu
  exact hu

/-- **Sharp Littlewood–Paley estimates for groups of Whitney cubes.** Each group consists
of cubes from a single shell. No cube occurs in two groups. The same constant works for
analysis and synthesis, with the complex UMD constant at the original exponent. -/
theorem eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_biUnion_dyadicWhitney
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞)
    (k : Fin n → ℤ) (S : Fin n → Finset (d → Fin 4)) (hS : ∀ i, S i ⊆ dyadicWhitneyShapes)
    (hk : ∀ s ∈ dyadicWhitneyShapes, InjOn k {i | s ∈ S i})
    (ha : ∀ i, Integrable (a i))
    (hs : ∀ i, ∀ᵐ ξ, WithLp.ofLp ξ ∉ (⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s)) →
      a i ξ = 0)
    (hap : ∀ i, MemLp (𝓕⁻ (a i)) (.ofReal p) volume) :
    let K := (dyadicWhitneyShapes (ι := d)).card * (9 * fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X (.ofReal p))
    let T := eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) (.ofReal p) volume
    let R := eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (a i) x)) (.ofReal p) volume
    T ≤ K * R ∧ R ≤ K * T := by
  obtain ⟨hβ, hB, hH, h⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  let Q (i : Fin n) : Set (EuclideanSpace ℝ d) :=
    WithLp.ofLp ⁻¹' ⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s)
  have hd : Pairwise (Disjoint on Q) := fun _ _ hij ↦
    Disjoint.preimage _ (pairwise_disjoint_biUnion_dyadicWhitney hS hk hij)
  have hu := eLpNorm_steinhausMoment_fourierInv_le_of_projection_bound hd ha hs
    (memLp_finsetSum' _ fun i _ ↦ hap i)
    (fun _ hg hgp ↦ h.eLpNorm_steinhausMoment_biUnion_dyadicWhitney_le hB hp.le k S hS hk hg hgp)
  have hl := h.eLpNorm_sum_fourierInv_le_steinhausMoment_of_biUnion_dyadicWhitney
    hB hp k S hS hk ha hs hap
  simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast,
    ENNReal.coe_pow, ENNReal.coe_toNNReal hH, ENNReal.coe_toNNReal hβ] at hu hl
  exact ⟨hl, hu⟩

/-- **Sharp Whitney cube estimates.** Distinct cubes can carry independent phases,
even when they have the same dyadic scale. -/
theorem eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_dyadicWhitney
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞)
    (k : Fin n → ℤ) (s : Fin n → d → Fin 4) (hS : ∀ i, s i ∈ dyadicWhitneyShapes)
    (hk : Injective fun i ↦ (k i, s i)) (ha : ∀ i, Integrable (a i))
    (hs : ∀ i, ∀ᵐ ξ, WithLp.ofLp ξ ∉ dyadicCube (k i) (dyadicWhitneyPosition (s i)) → a i ξ = 0)
    (hap : ∀ i, MemLp (𝓕⁻ (a i)) (.ofReal p) volume) :
    let K := (dyadicWhitneyShapes (ι := d)).card * (9 * fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X (.ofReal p))
    let T := eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) (.ofReal p) volume
    let R := eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (a i) x)) (.ofReal p) volume
    T ≤ K * R ∧ R ≤ K * T := by
  refine eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_biUnion_dyadicWhitney
    hp hX k (fun i ↦ {s i}) (fun i ↦ Finset.singleton_subset_iff.mpr (hS i)) ?_ ha ?_ hap
  · intro r _ i hi j hj he
    exact hk (Prod.ext he ((Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj)))
  · simpa using hs

/-- **Sharp shell estimates.** Giving all cubes in each dyadic frequency shell the
same phase has the same two-sided bound as independent phases on the cubes. -/
theorem eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_dyadicFrequencyShell
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞)
    (k : Fin n → ℤ) (hk : Injective k) (ha : ∀ i, Integrable (a i))
    (hs : ∀ i, ∀ᵐ ξ, WithLp.ofLp ξ ∉ dyadicFrequencyShell (k i) → a i ξ = 0)
    (hap : ∀ i, MemLp (𝓕⁻ (a i)) (.ofReal p) volume) :
    let K := (dyadicWhitneyShapes (ι := d)).card * (9 * fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X (.ofReal p))
    let T := eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) (.ofReal p) volume
    let R := eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (a i) x)) (.ofReal p) volume
    T ≤ K * R ∧ R ≤ K * T := by
  exact eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_biUnion_dyadicWhitney
    hp hX k (fun _ ↦ dyadicWhitneyShapes) (fun _ ↦ Finset.Subset.refl _)
    (fun _ _ ↦ hk.injOn) ha (by simpa only [dyadicFrequencyShell_eq_biUnion] using hs) hap

end TauCeti
