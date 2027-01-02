/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction.Series
import TauCeti.Analysis.Fourier.LittlewoodPaley.Inhomogeneous
import TauCeti.Analysis.Fourier.Multiplier.ProjectionFamily
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.MeasureTheory.Function.Lp.Curry
import Mathlib.Algebra.Order.Disjointed

/-!
# Inhomogeneous sharp shell series on Bochner spaces

At any integer cutoff, combine all lower frequency shells into one central cube.
The projections reconstruct every input unconditionally, and their randomization
with one independent uniform phase per block converges in the product `Lᵖ` space.
Both norm estimates are uniform in the cutoff.

In positive dimension the deterministic decomposition coarsens the homogeneous one.
In dimension zero the central cube covers the entire frequency space. In either
case the low cube carries a single phase. Once unconditional convergence is known,
it suffices to compare the two series along initial segments, where the finite
inhomogeneous estimates apply directly.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.5.
-/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

variable {d X : Type*} [Fintype d] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

open fourierInvLpDomain in
private theorem unconditional_low_cube_of_isEmpty [IsEmpty d] (l : ℤ)
    (D : ProjectionFamily ℕ ℂ (Lp X (.ofReal p) (volume : Measure (EuclideanSpace ℝ d))))
    (hD : ∀ (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) (.ofReal p) volume), ⇑(D.component 0 (hap.toLp (𝓕⁻ a))) =ᵐ[volume]
        𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicFrequencyCube l).indicator a)) :
    D.Unconditional := by
  refine D.unconditional_iff.mpr fun x ↦ ?_
  have hx : D.component 0 x = x := by
    refine (denseRange_toLp ENNReal.ofReal_ne_top).induction_on x
      (isClosed_eq (D.component 0).continuous continuous_id) fun a ↦ ?_
    have hc : dyadicFrequencyCube (ι := d) l = univ := by ext; simp
    rw [toLp_def]
    apply Lp.ext
    refine (hD a (integrable a) (memLp a)).trans ?_
    rw [hc, preimage_univ, indicator_univ]
    exact (memLp a).coeFn_toLp.symm
  refine (hasSum_ite_eq 0 x).congr_fun fun j ↦ ?_
  by_cases hj : j = 0
  · simp [hj, hx]
  · simpa only [hx, ite_eq_right hj] using D.component_component j 0 x

private theorem exists_low_shell_family
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (l : ℤ)
    (hm : ∀ k : ℤ, MeasurableSet (dyadicFrequencyCube (ι := d) k))
    (Q : ℕ → Set (d → ℝ)) (h₀ : Q 0 = dyadicFrequencyCube l)
    (hs : ∀ n : ℕ, Q (n + 1) = dyadicFrequencyShell (l + n)) :
    let P := ENNReal.ofReal p
    ∃ D : ProjectionFamily ℕ ℂ (Lp X P (volume : Measure (EuclideanSpace ℝ d))),
      (∀ j (a : EuclideanSpace ℝ d → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) P volume),
        ⇑(D.component j (hap.toLp (𝓕⁻ a))) =ᵐ[volume]
          𝓕⁻ ((WithLp.ofLp ⁻¹' Q j).indicator a)) ∧ D.Unconditional := by
  intro P
  let A (n : ℕ) := dyadicFrequencyCube (ι := d) (l + n)
  have hA : Monotone A := fun _ _ hij ↦ dyadicFrequencyCube_mono (by omega)
  have hQ : Q = disjointed A := by
    funext j
    cases j with
    | zero => simp [h₀, A]
    | succ n =>
      rw [hs, hA.disjointed_add_one, dyadicFrequencyShell_eq_sdiff]
      simp [A, add_assoc]
  have hdis : Pairwise (Disjoint on Q) := hQ.symm ▸ disjoint_disjointed A
  have hd : Pairwise (Disjoint on fun j ↦
      (WithLp.ofLp : EuclideanSpace ℝ d → d → ℝ) ⁻¹' Q j) :=
    fun _ _ hij ↦ Disjoint.preimage _ (hdis hij)
  obtain ⟨-, -, -, h⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  let H := (fourierMultiplierNorm P (fun ξ ↦ rieszSymbol (1 : ℝ) ξ •
    ContinuousLinearMap.id ℂ X)).toNNReal
  obtain ⟨D, -, hD⟩ := exists_projectionFamily_of_fourierMultiplierBound_indicator
    (p := P) (X := X) ENNReal.ofReal_ne_top hd.aedisjoint
    (C := fun j ↦ (if j = 0 then 1 else 2) * H ^ Fintype.card d) (by
      classical
      rintro (_ | n)
      · rw [h₀, ite_eq_left rfl, one_mul]
        apply (h.dyadicFrequencyCubeProjection_of_hilbert (d := d) Fact.out l).congr
        exact .of_forall fun ξ ↦ by simp [Set.indicator_apply]
      · rw [hs, ite_eq_right (Nat.succ_ne_zero n)]
        apply (h.dyadicFrequencyShellProjection_of_hilbert (d := d) Fact.out (l + n)).congr
        exact .of_forall fun ξ ↦ by simp [Set.indicator_apply])
  refine ⟨D, hD, ?_⟩
  rcases isEmpty_or_nonempty d with hd' | hd'
  · exact unconditional_low_cube_of_isEmpty l D (by simpa only [h₀] using hD 0)
  obtain ⟨E, hE, hu, -⟩ := exists_unconditional_dyadicFrequencyShell_steinhausSeries (d := d) hp hX
  refine hu.coarsen (fun k ↦ (k + 1 - l).toNat) fun k x ↦ ?_
  have hm' : MeasurableSet ((WithLp.ofLp : EuclideanSpace ℝ d → d → ℝ) ⁻¹'
      dyadicFrequencyShell k) := by
    rw [dyadicFrequencyShell_eq_sdiff]
    exact ((hm (k + 1)).diff (hm k)).preimage (PiLp.volume_preserving_ofLp d).measurable
  refine ContinuousLinearMap.apply_apply_eq_of_fourier_indicator _ _ ENNReal.ofReal_ne_top
    hm'.nullMeasurableSet (.of_forall fun ξ hξ ↦ ?_) (hD _) ?_ x
  · rcases lt_or_ge k l with hk | hk
    · rw [Int.toNat_of_nonpos (by omega), h₀]
      rw [dyadicFrequencyShell_eq_sdiff] at hξ
      exact dyadicFrequencyCube_mono (by omega : k + 1 ≤ l) hξ.1
    · rw [show (k + 1 - l).toNat = (k - l).toNat + 1 by omega, hs,
        show l + ((k - l).toNat : ℤ) = k by omega]
      exact hξ
  · intro a ha hap
    refine (hE k a ha hap).trans (.of_forall (Real.fourierInv_congr_ae (.of_forall fun ξ ↦ ?_)))
    by_cases hξ : WithLp.ofLp ξ ∈ dyadicFrequencyShell k <;> simp [hξ]

open fourierInvLpDomain in
private theorem low_shell_bounds (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞)
    (l : ℤ) (n : ℕ)
    (D : ℕ → Lp X (.ofReal p) (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp X (.ofReal p) (volume : Measure (EuclideanSpace ℝ d)))
    (hm : ∀ k : ℤ, MeasurableSet (dyadicFrequencyCube (ι := d) k))
    (Q : ℕ → Set (d → ℝ)) (h₀ : Q 0 = dyadicFrequencyCube l)
    (hs : ∀ j : ℕ, Q (j + 1) = dyadicFrequencyShell (l + j))
    (hD : ∀ j (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) (.ofReal p) volume),
      ⇑(D j (hap.toLp (𝓕⁻ a))) =ᵐ[volume] 𝓕⁻ ((WithLp.ofLp ⁻¹' Q j).indicator a))
    (f : Lp X (.ofReal p) (volume : Measure (EuclideanSpace ℝ d))) :
    let K := 10 * 8 ^ Fintype.card d * fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X (.ofReal p)
    K ≠ ∞ →
    let T := ‖∑ j : Fin (n + 1), D j f‖ₑ
    let R := ENNReal.ofReal (steinhausMoment p (fun j : Fin (n + 1) ↦ D j f))
    T ≤ K * R ∧ R ≤ K * T := by
  intro K hK
  have ht : Continuous fun x ↦ ‖∑ j : Fin (n + 1), D j x‖ₑ :=
    (continuous_finsetSum _ fun i : Fin (n + 1) ↦ fun _ ↦ (D i).continuous).eNorm
  have hr : Continuous fun x ↦
      ENNReal.ofReal (steinhausMoment p (fun j : Fin (n + 1) ↦ D j x)) :=
    ENNReal.continuous_ofReal.comp ((continuous_steinhausMoment hp.le (n + 1)).comp
      (continuous_pi fun j ↦ (D j.val).continuous))
  refine (denseRange_toLp ENNReal.ofReal_ne_top).induction_on f
    (IsClosed.inter (isClosed_le ht ((ENNReal.continuous_const_mul hK).comp hr))
      (isClosed_le hr ((ENNReal.continuous_const_mul hK).comp ht))) fun a ↦ ?_
  let g (j : Fin (n + 1)) := (WithLp.ofLp ⁻¹' Q j).indicator (a : EuclideanSpace ℝ d → X)
  have he (j : Fin (n + 1)) : ⇑(D j (toLp a)) =ᵐ[volume] 𝓕⁻ (g j) := by
    rw [toLp_def]
    exact hD j a (integrable a) (memLp a)
  have hg (j : Fin (n + 1)) : Integrable (g j) := by
    apply (integrable a).indicator
    refine MeasurableSet.preimage ?_ (PiLp.volume_preserving_ofLp d).measurable
    cases j.val with
    | zero => rw [h₀]; exact hm _
    | succ i => rw [hs, dyadicFrequencyShell_eq_sdiff]; exact (hm _).diff (hm _)
  have h := eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_cube_dyadicFrequencyShell
    hp hX l (fun i : Fin n ↦ l + i.val) (fun _ _ hij ↦ Fin.ext (Int.ofNat_inj.mp
      (add_left_cancel hij))) (by intro i; omega) hg
    (.of_forall fun ξ hξ ↦ by simp [g, h₀, hξ])
    (fun i ↦ .of_forall fun ξ hξ ↦ by simp [g, hs, hξ])
    (fun i ↦ (Lp.memLp _).ae_eq (he i))
  have ht' : ⇑(∑ j : Fin (n + 1), D j (toLp a)) =ᵐ[volume] fun x ↦ ∑ i, 𝓕⁻ (g i) x :=
    (Lp.coeFn_fun_finsetSum _ (fun j : Fin (n + 1) ↦ D j (toLp a))).trans
      ((ae_all_iff.mpr he).mono fun _ hx ↦ Finset.sum_congr rfl fun i _ ↦ hx i)
  have hr' : ENNReal.ofReal (steinhausMoment p (fun j : Fin (n + 1) ↦ D j (toLp a))) =
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (g i) x)) (.ofReal p) volume := by
    rw [ofReal_steinhausMoment_Lp]
    apply eLpNorm_congr_ae
    filter_upwards [ae_all_iff.mpr he] with x hx using congrArg (steinhausMoment p) (funext hx)
  rw [Lp.eNorm_def, eLpNorm_congr_ae ht', hr']
  exact h

/-- **Inhomogeneous sharp shell Littlewood–Paley theorem.** Index zero selects the
central cube of radius `2^l` and index `n+1` selects the shell at scale `l+n`.
On a complex UMD space these projections reconstruct every input unconditionally.
Their independently randomized series converges over arbitrary finite subsets in
product `Lᵖ`, with both bounds independent of the starting scale. -/
theorem exists_unconditional_inhomogeneousDyadicFrequencyShell_steinhausSeries
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (l : ℤ) :
    let P := ENNReal.ofReal p
    let K := 10 * 8 ^ Fintype.card d * fourierMultiplierNorm P
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X P
    let Q (j : ℕ) : Set (d → ℝ) := if j = 0 then dyadicFrequencyCube l
      else dyadicFrequencyShell (l + j - 1)
    let ν := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure (AddCircle (1 : ℝ)))
    let μ := (volume : Measure (EuclideanSpace ℝ d))
    ∃ D : ProjectionFamily ℕ ℂ (Lp X P μ),
      (∀ j (a : EuclideanSpace ℝ d → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) P μ),
        ⇑(D.component j (hap.toLp (𝓕⁻ a))) =ᵐ[μ] 𝓕⁻ ((WithLp.ofLp ⁻¹' Q j).indicator a)) ∧
      D.Unconditional ∧ ∀ f, ∃ F : Lp X P (ν.prod μ),
        Tendsto (fun s : Finset ℕ ↦ eLpNorm (fun z ↦
          (∑ j ∈ s, AddCircle.fourier (1 : ℤ) (z.1 j) • D.component j f z.2) - F z)
            P (ν.prod μ)) atTop (𝓝 0) ∧ ‖F‖ₑ ≤ K * ‖f‖ₑ ∧ ‖f‖ₑ ≤ K * ‖F‖ₑ := by
  intro P K Q ν μ
  have h₀ : Q 0 = dyadicFrequencyCube l := by simp [Q]
  have hs (j : ℕ) : Q (j + 1) = dyadicFrequencyShell (l + j) := by simp [Q, ← add_assoc]
  have hmCube (k : ℤ) : MeasurableSet (dyadicFrequencyCube (ι := d) k) := by
    have he : dyadicFrequencyCube (ι := d) k =
        ⋂ i : d, (fun ξ : d → ℝ ↦ ξ i) ⁻¹' Ico (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k) := by
      ext ξ
      simp
    rw [he]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage (measurable_pi_apply i)
  obtain ⟨D, hD, hu⟩ := exists_low_shell_family hp hX l hmCube Q h₀ hs
  refine ⟨D, hD, hu, fun f ↦ ?_⟩
  have hr := independentPhases_infinitePi_addCircle (ι := ℕ)
  have : IsProbabilityMeasure ν := hr.independent.isProbabilityMeasure
  have hm (i : ℕ) := hr.memLp_comp i (f := fun z ↦ (z : ℂ)) (by fun_prop) P
  let a (i : ℕ) := (hm i).toLp _
  have ha (i : ℕ) : ⇑(a i) =ᵐ[ν] fun ω ↦ ((ω i).toCircle : ℂ) := (hm i).coeFn_toLp
  obtain ⟨G, hG⟩ := (hu.hasSum f).summable.compLp_toSpanSingleton_of_dominated a
    (G := Lp.const P ν (1 : ℝ)) (by
      intro i
      filter_upwards [ha i, Lp.coeFn_const P ν (1 : ℝ)] with ω hω h1
      rw [hω, h1]
      simp)
  refine ⟨(Lp.curryEquiv ℂ X ν μ ENNReal.ofReal_ne_top).symm G, ?_, ?_⟩
  · simp only [AddCircle.fourier_one]
    exact HasSum.tendsto_eLpNorm_sum_smul_prod (f := fun j ↦ D.component j f)
      (r := fun i (ω : ℕ → AddCircle (1 : ℝ)) ↦ ((ω i).toCircle : ℂ))
      hG ENNReal.ofReal_ne_top ha
  rw [LinearIsometryEquiv.eNorm_map]
  obtain ⟨hβ, -, hH, -⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  have hK : K ≠ ∞ := by unfold K P; finiteness
  have ht := (hu.hasSum f).tendsto_sum_nat.eNorm.comp (tendsto_add_atTop_nat 1)
  have hg := hG.tendsto_sum_nat.eNorm.comp (tendsto_add_atTop_nat 1)
  refine ⟨le_of_tendsto_of_tendsto' hg (ENNReal.Tendsto.const_mul ht (.inr hK)) ?_,
    le_of_tendsto_of_tendsto' ht (ENNReal.Tendsto.const_mul hg (.inr hK)) ?_⟩
  all_goals
    intro n
    let e : ↥(Finset.range (n + 1)) ≃ Fin (n + 1) :=
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_range).trans Fin.equivSubtype.symm
    have he_val (j : Fin (n + 1)) : (e.symm j).val = j.val := by
      simp only [e, Equiv.symm_trans_apply, Equiv.symm_symm_apply,
        Equiv.subtypeEquivRight_symm_apply, Fin.equivSubtype_apply]
    have he := hr.norm_sum_toSpanSingleton_compLp e (fun i _ ↦ ha i) (fun i ↦ D.component i f)
    have h := low_shell_bounds hp hX l n D.component hmCube Q h₀ hs hD f hK
    have he' := congrArg ENNReal.ofReal he
    rw [ofReal_norm] at he'
    simp only [Function.comp_apply, he', he_val]
    rw [Finset.sum_range]
    first | exact h.2 | exact h.1

end TauCeti
