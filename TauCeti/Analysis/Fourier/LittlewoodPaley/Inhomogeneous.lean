/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.Whitney
public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Lp
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp

/-!
# Sharp inhomogeneous Littlewood–Paley estimates

At any integer scale, give the central frequency cube one independent phase. Above
this cutoff, randomize disjoint groups of Whitney cubes within each shell. This includes
both independent phases on individual cubes and one phase per shell.

The central projection costs at most the dimension-th power of the line Hilbert norm.
For analysis we separate this coordinate from the higher ones before applying the
homogeneous bound of `TauCeti.Analysis.Fourier.LittlewoodPaley.Whitney`. For synthesis
we suppress it by phase contraction and bound its own contribution separately. The
resulting finite estimates are uniform in the cutoff and the number of blocks.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5.
-/

public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {d X : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {n : ℕ} {p : ℝ} {C B : ℝ≥0} {g : EuclideanSpace ℝ d → X}
  {a : Fin (n + 1) → EuclideanSpace ℝ d → X}

/-- Adding the central cube to a finite family of grouped Whitney projections costs
at most `C^d` in the randomized upper estimate. The input may have frequencies outside
the chosen blocks, and the central cube may overlap the selected shells. -/
theorem FourierMultiplierBound.eLpNorm_steinhausMoment_cube_biUnion_dyadicWhitney_le
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 ≤ p)
    (l : ℤ) (k : Fin n → ℤ) (S : Fin n → Finset (d → Fin 4))
    (hS : ∀ i, S i ⊆ dyadicWhitneyShapes)
    (hk : ∀ s ∈ dyadicWhitneyShapes, InjOn k {i | s ∈ S i})
    (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) (.ofReal p) volume) :
    let Q : Fin (n + 1) → Set (d → ℝ) := Fin.cons (dyadicFrequencyCube l)
      (fun i ↦ ⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s))
    eLpNorm (fun x ↦ steinhausMoment p (fun i ↦
      𝓕⁻ ((WithLp.ofLp ⁻¹' Q i).indicator g) x)) (.ofReal p) volume ≤
      (C ^ Fintype.card d + (dyadicWhitneyShapes (ι := d)).card *
        (9 * C ^ Fintype.card d * B) : ℝ≥0) * eLpNorm (𝓕⁻ g) (.ofReal p) volume := by
  intro Q
  have hm (i) : MeasurableSet (Q i) := by
    cases i using Fin.cases with
    | zero =>
      simp only [Q, Fin.cons_zero]
      exact measurableSet_dyadicFrequencyCube _
    | succ i =>
      simp only [Q, Fin.cons_succ]
      exact (S i).measurableSet_biUnion fun _ _ ↦ measurableSet_dyadicCube _ _
  have hc (i) := (hg.indicator ((hm i).preimage
    (PiLp.continuous_ofLp 2 _).measurable)).continuous_fourierInv
  refine (eLpNorm_steinhausMoment_le_add hp (ENNReal.one_le_ofReal.mpr hp)
    (fun i ↦ (hc i).aestronglyMeasurable)).trans ?_
  simp only [Q, Fin.cons_zero, Fin.cons_succ, ENNReal.coe_add, add_mul]
  refine add_le_add ?_ (h.eLpNorm_steinhausMoment_biUnion_dyadicWhitney_le hB hp k S hS hk hg hgp)
  have he : (WithLp.ofLp ⁻¹' dyadicFrequencyCube l).indicator g =
      fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X l ξ (g ξ) := by
    funext ξ
    by_cases hξ : WithLp.ofLp ξ ∈ dyadicFrequencyCube l <;> simp [hξ]
  rw [he]
  exact ((h.dyadicFrequencyCubeProjection_of_hilbert
    (ENNReal.one_le_ofReal.mpr hp) l).memLp_and_eLpNorm_le hg hgp).2

/-- Uniform upper bound for **any finite sample of the inhomogeneous shell system**.
Index zero selects the low cube at scale `l`, and index `j + 1` selects shell `l + j`.
The sample can omit zero or put it in any position. -/
theorem FourierMultiplierBound.eLpNorm_steinhausMoment_inhomogeneousDyadicFrequencyShell_le
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 ≤ p)
    (l : ℤ) (b : Fin n → ℕ) (hb : Injective b)
    (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) (.ofReal p) volume) :
    let Q (j : ℕ) : Set (d → ℝ) := if j = 0 then dyadicFrequencyCube l
      else dyadicFrequencyShell (l + j - 1)
    eLpNorm (fun x ↦ steinhausMoment p (fun i ↦
      𝓕⁻ ((WithLp.ofLp ⁻¹' Q (b i)).indicator g) x)) (.ofReal p) volume ≤
      (C ^ Fintype.card d + (dyadicWhitneyShapes (ι := d)).card *
        (9 * C ^ Fintype.card d * B) : ℝ≥0) * eLpNorm (𝓕⁻ g) (.ofReal p) volume := by
  intro Q
  let k (i) := l + (b i : ℤ) - 1
  have hk : Injective k := by
    intro i j hij
    apply hb
    dsimp only [k] at hij
    omega
  let e (i : Fin n) : Fin (n + 1) := if b i = 0 then 0 else i.succ
  have heinj : Injective e := by
    intro i j hij
    by_cases hi : b i = 0 <;> by_cases hj : b j = 0 <;>
      simp only [e, hi, hj, ↓reduceIte, Fin.succ_ne_zero, Fin.succ_inj] at hij
    · exact hb (hi.trans hj.symm)
    · exact (Fin.succ_ne_zero j hij.symm).elim
    · exact hij
  let U : Fin (n + 1) → Set (d → ℝ) := Fin.cons (dyadicFrequencyCube l)
    (fun i ↦ dyadicFrequencyShell (k i))
  have he (i) : Q (b i) = U (e i) := by
    by_cases hi : b i = 0 <;> simp [Q, hi, U, e, k]
  have hm (j) : MeasurableSet (Q j) := by
    dsimp only [Q]
    split
    · exact measurableSet_dyadicFrequencyCube _
    · exact measurableSet_dyadicFrequencyShell _
  have hc : Continuous (fun x ↦ steinhausMoment p (fun i ↦
      𝓕⁻ ((WithLp.ofLp ⁻¹' Q (b i)).indicator g) x)) :=
    (continuous_steinhausMoment hp n).comp (continuous_pi fun i ↦
      (hg.indicator ((hm (b i)).preimage
        (PiLp.continuous_ofLp 2 _).measurable)).continuous_fourierInv)
  have hu := h.eLpNorm_steinhausMoment_cube_biUnion_dyadicWhitney_le hB hp l k
    (fun _ ↦ dyadicWhitneyShapes) (fun _ ↦ Finset.Subset.refl _) (fun _ _ ↦ hk.injOn) hg hgp
  simp only [← dyadicFrequencyShell_eq_biUnion] at hu
  refine (eLpNorm_mono_real hc.aestronglyMeasurable fun x ↦ ?_).trans hu
  rw [Real.norm_of_nonneg (steinhausMoment_nonneg _)]
  simp only [he]
  exact steinhausMoment_comp_embedding_le hp
    (fun j ↦ 𝓕⁻ ((WithLp.ofLp ⁻¹' U j).indicator g) x) ⟨e, heinj⟩

/-- Synthesis for disjoint groups of Whitney cubes with an extra initial piece.
No support condition on the initial piece is needed in this direction. -/
theorem FourierMultiplierBound.eLpNorm_sum_fourierInv_le_steinhausMoment_of_succ_dyadicWhitney
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    (k : Fin n → ℤ) (S : Fin n → Finset (d → Fin 4))
    (hS : ∀ i, S i ⊆ dyadicWhitneyShapes)
    (hk : ∀ s ∈ dyadicWhitneyShapes, InjOn k {i | s ∈ S i})
    (ha : ∀ i, Integrable (a i))
    (hs : ∀ i, ∀ᵐ ξ, WithLp.ofLp ξ ∉ (⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s)) →
      a i.succ ξ = 0)
    (hap : ∀ i, MemLp (𝓕⁻ (a i)) (.ofReal p) volume) :
    eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) (.ofReal p) volume ≤
      (1 + (dyadicWhitneyShapes (ι := d)).card *
        (9 * C ^ Fintype.card d * B) : ℝ≥0) *
          eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (a i) x)) (.ofReal p) volume := by
  have hhi := h.eLpNorm_sum_fourierInv_le_steinhausMoment_of_biUnion_dyadicWhitney hB hp
    k S hS hk (a := fun i ↦ a i.succ) (fun i ↦ ha i.succ) hs (fun i ↦ hap i.succ)
  simp only [Fin.sum_univ_succ]
  rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  refine (eLpNorm_add_le (f := 𝓕⁻ (a 0)) (g := fun x ↦ ∑ i : Fin n, 𝓕⁻ (a i.succ) x)
    (ENNReal.one_le_ofReal.mpr hp.le)).trans (add_le_add ?_ (hhi.trans ?_))
  · exact eLpNorm_le_eLpNorm_steinhausMoment (g := fun i ↦ 𝓕⁻ (a i))
      hp.le (j := 0) (hap 0).aestronglyMeasurable _
  · have hc : Continuous (fun x ↦ steinhausMoment p (fun i : Fin n ↦ 𝓕⁻ (a i.succ) x)) :=
      (continuous_steinhausMoment hp.le n).comp (continuous_pi fun i ↦
        (ha i.succ).continuous_fourierInv)
    refine mul_le_mul_right (eLpNorm_mono_real hc.aestronglyMeasurable fun x ↦ ?_) _
    rw [Real.norm_of_nonneg (steinhausMoment_nonneg _)]
    exact steinhausMoment_comp_embedding_le hp.le (fun i ↦ 𝓕⁻ (a i) x) (Fin.succEmb n)

private theorem inhomogeneousWhitney_bound_le (d : Type*) [Fintype d] [DecidableEq d]
    {H β : ℝ≥0∞} (hβ : 1 ≤ β) :
    H ^ Fintype.card d + (dyadicWhitneyShapes (ι := d)).card *
        (9 * H ^ Fintype.card d * β) ≤
      10 * 8 ^ Fintype.card d * H ^ Fintype.card d * β := by
  have hc : ((dyadicWhitneyShapes (ι := d)).card : ℝ≥0∞) ≤ 8 ^ Fintype.card d := by
    have hc' : (dyadicWhitneyShapes (ι := d)).card ≤ 8 ^ Fintype.card d := by
      rw [card_dyadicWhitneyShapes]
      calc
        _ ≤ 2 ^ Fintype.card d * 2 ^ Fintype.card d :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ _ := by rw [← mul_pow]; gcongr; norm_num
    exact_mod_cast hc'
  have hu : (1 : ℝ≥0∞) ≤ 8 ^ Fintype.card d := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 8 ^ Fintype.card d * H ^ Fintype.card d * β +
        8 ^ Fintype.card d * (9 * H ^ Fintype.card d * β) :=
      add_le_add ((le_mul_of_one_le_left' hu).trans (le_mul_of_one_le_right' hβ))
        (mul_le_mul_left hc _)
    _ = _ := by ring

/-- **Inhomogeneous sharp Littlewood–Paley estimates.** The first summand has frequencies
in the central cube at scale `l`. Each subsequent summand uses any group of Whitney cubes
from one shell at or above `l`, with no cube used twice. The bound is uniform in `l`. -/
theorem eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_cube_biUnion_dyadicWhitney
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞)
    (l : ℤ) (k : Fin n → ℤ) (S : Fin n → Finset (d → Fin 4))
    (hS : ∀ i, S i ⊆ dyadicWhitneyShapes)
    (hk : ∀ s ∈ dyadicWhitneyShapes, InjOn k {i | s ∈ S i}) (hl : ∀ i, l ≤ k i)
    (ha : ∀ i, Integrable (a i))
    (h₀ : ∀ᵐ ξ, WithLp.ofLp ξ ∉ dyadicFrequencyCube l → a 0 ξ = 0)
    (hs : ∀ i, ∀ᵐ ξ, WithLp.ofLp ξ ∉ (⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s)) →
      a i.succ ξ = 0)
    (hap : ∀ i, MemLp (𝓕⁻ (a i)) (.ofReal p) volume) :
    let K := 10 * 8 ^ Fintype.card d * fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X (.ofReal p)
    let T := eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) (.ofReal p) volume
    let R := eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (a i) x)) (.ofReal p) volume
    T ≤ K * R ∧ R ≤ K * T := by
  rcases subsingleton_or_nontrivial X with hX₀ | hX₁
  · have hz (x) : (fun i ↦ 𝓕⁻ (a i) x) = 0 := Subsingleton.elim _ _
    simp [hz]
  have hp1 := ENNReal.one_le_ofReal.mpr hp.le
  have hp0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨hβ, hB, hH, h⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    hp1 ENNReal.ofReal_ne_top hX
  let Q : Fin (n + 1) → Set (d → ℝ) := Fin.cons (dyadicFrequencyCube l)
    (fun i ↦ ⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s))
  have hd : Pairwise (Disjoint on fun i ↦
      (WithLp.ofLp : EuclideanSpace ℝ d → d → ℝ) ⁻¹' Q i) :=
    fun _ _ hij ↦ Disjoint.preimage _ (pairwise_disjoint_cube_biUnion_dyadicWhitney hS hk hl hij)
  have hs' (i) : ∀ᵐ ξ, WithLp.ofLp ξ ∉ Q i → a i ξ = 0 := by
    cases i using Fin.cases with
    | zero => simpa only [Q, Fin.cons_zero] using h₀
    | succ i => simpa only [Q, Fin.cons_succ] using hs i
  have he := Real.fourierInv_finsetSum Finset.univ (g := a) (fun i _ ↦ ha i)
  have hm : MemLp (𝓕⁻ (∑ i, a i)) (.ofReal p) volume := by
    rw [he]
    exact memLp_finsetSum' _ fun i _ ↦ hap i
  have hi : Integrable (∑ i, a i) := integrable_finsetSum' _ fun i _ ↦ ha i
  have hu := h.eLpNorm_steinhausMoment_cube_biUnion_dyadicWhitney_le hB hp.le l k S hS hk hi hm
  have hl' := h.eLpNorm_sum_fourierInv_le_steinhausMoment_of_succ_dyadicWhitney
    hB hp k S hS hk ha hs hap
  have hpiece := Real.fourierInv_indicator_sum_of_pairwise_disjoint hd (a := a) hs'
  dsimp only [Q] at hpiece
  simp only [hpiece, he] at hu
  simp only [Finset.sum_fn, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_mul,
    ENNReal.coe_ofNat, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_toNNReal hH,
    ENNReal.coe_toNNReal hβ] at hu hl'
  have hC := inhomogeneousWhitney_bound_le d (H := fourierMultiplierNorm (.ofReal p)
    (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
    (UMD.one_le_beta (𝕜 := ℂ) (E := X) hp0)
  have h1 : (1 : ℝ≥0∞) ≤ fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) := by
    simpa only [ENNReal.coe_toNNReal hH, ENNReal.coe_one] using
      ENNReal.coe_le_coe.mpr (h.one_le_of_hilbert hp0)
  exact ⟨hl'.trans (mul_le_mul_left ((add_le_add_left (one_le_pow₀ h1) _).trans hC) _),
    hu.trans (mul_le_mul_left hC _)⟩

/-- **Inhomogeneous Whitney cube estimates.** Keep one central cube, and randomize
all higher Whitney cubes independently, including those at the same scale. -/
theorem eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_cube_dyadicWhitney
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞)
    (l : ℤ) (k : Fin n → ℤ) (s : Fin n → d → Fin 4) (hS : ∀ i, s i ∈ dyadicWhitneyShapes)
    (hk : Injective fun i ↦ (k i, s i)) (hl : ∀ i, l ≤ k i) (ha : ∀ i, Integrable (a i))
    (h₀ : ∀ᵐ ξ, WithLp.ofLp ξ ∉ dyadicFrequencyCube l → a 0 ξ = 0)
    (hs : ∀ i, ∀ᵐ ξ, WithLp.ofLp ξ ∉ dyadicCube (k i) (dyadicWhitneyPosition (s i)) →
      a i.succ ξ = 0)
    (hap : ∀ i, MemLp (𝓕⁻ (a i)) (.ofReal p) volume) :
    let K := 10 * 8 ^ Fintype.card d * fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X (.ofReal p)
    let T := eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) (.ofReal p) volume
    let R := eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (a i) x)) (.ofReal p) volume
    T ≤ K * R ∧ R ≤ K * T := by
  refine eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_cube_biUnion_dyadicWhitney
    hp hX l k (fun i ↦ {s i}) (fun i ↦ Finset.singleton_subset_iff.mpr (hS i)) ?_ hl ha h₀ ?_ hap
  · intro r _ i hi j hj he
    exact hk (Prod.ext he ((Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj)))
  · simpa using hs

omit [DecidableEq d] in
/-- **Inhomogeneous shell estimates.** Keep a single low cube at scale `l` and give
each selected shell at or above that scale one independent phase. -/
theorem eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_cube_dyadicFrequencyShell
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞)
    (l : ℤ) (k : Fin n → ℤ) (hk : Injective k) (hl : ∀ i, l ≤ k i) (ha : ∀ i, Integrable (a i))
    (h₀ : ∀ᵐ ξ, WithLp.ofLp ξ ∉ dyadicFrequencyCube l → a 0 ξ = 0)
    (hs : ∀ i, ∀ᵐ ξ, WithLp.ofLp ξ ∉ dyadicFrequencyShell (k i) → a i.succ ξ = 0)
    (hap : ∀ i, MemLp (𝓕⁻ (a i)) (.ofReal p) volume) :
    let K := 10 * 8 ^ Fintype.card d * fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X (.ofReal p)
    let T := eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) (.ofReal p) volume
    let R := eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (a i) x)) (.ofReal p) volume
    T ≤ K * R ∧ R ≤ K * T := by
  classical
  exact eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_cube_biUnion_dyadicWhitney
    hp hX l k (fun _ ↦ dyadicWhitneyShapes) (fun _ ↦ Finset.Subset.refl _)
    (fun _ _ ↦ hk.injOn) hl ha h₀ (by simpa only [dyadicFrequencyShell_eq_biUnion] using hs) hap

end TauCeti
