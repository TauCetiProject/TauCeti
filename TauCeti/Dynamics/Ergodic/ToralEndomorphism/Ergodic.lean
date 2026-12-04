/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Ergodicity of toral endomorphisms by Fourier series

For an integer matrix `A` with `det A ≠ 0`, the toral endomorphism `T = toralEndomorphism A` of
`UnitAddTorus ι` pulls the Fourier monomial `mFourier n` back to `mFourier (Aᵀ *ᵥ n)`
(`Matrix.mFourier_smulVecHom`). Hence the Fourier coefficients of a `T`-invariant function are
constant along the orbits of the frequency map `n ↦ Aᵀ *ᵥ n` on `ι → ℤ`.

* If no nonzero frequency has a finite orbit, the coefficients of the indicator of an invariant
  set vanish off `0` by Parseval's identity, so the set has measure `0` or `1`, and `T` is ergodic
  (`TauCeti.ergodic_toralEndomorphism_of_forall_infinite`).
* If a nonzero frequency `n` has a finite orbit `O`, the trigonometric polynomial
  `∑ m ∈ O, mFourier m` is invariant and has Fourier coefficient `1` at `n ≠ 0`, so it is not
  almost everywhere constant, and `T` is not ergodic.

Together: `T` is ergodic iff every nonzero frequency has an infinite orbit under `Aᵀ`
(`TauCeti.ergodic_toralEndomorphism_iff`). This is the Fourier criterion of the statement that a
toral endomorphism is ergodic iff no eigenvalue of `A` is a root of unity.

## Main results

* `TauCeti.mFourierCoeff_indicator_transpose_mulVec`: invariance of the Fourier coefficients of
  the indicator of an invariant set along the frequency map.
* `TauCeti.hasSum_sq_mFourierCoeff_indicator`: Parseval's identity for an indicator.
* `TauCeti.ergodic_toralEndomorphism_of_forall_infinite` (no determinant hypothesis: it follows,
  `TauCeti.det_ne_zero_of_forall_infinite`), `TauCeti.not_ergodic_toralEndomorphism_of_finite`,
  `TauCeti.ergodic_toralEndomorphism_iff`.
-/

public section

open MeasureTheory Matrix Set Filter UnitAddTorus

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

/-- The frequency map `n ↦ Aᵀ *ᵥ n` is injective when `det A ≠ 0`. -/
theorem injective_transpose_mulVec (hA : A.det ≠ 0) : Function.Injective (Aᵀ *ᵥ ·) :=
  mulVec_injective_of_det_ne_zero (by rwa [det_transpose])

/-- The Fourier coefficients of the indicator of a set invariant under the toral endomorphism of
`A`, `det A ≠ 0`, are invariant under the frequency map `n ↦ Aᵀ *ᵥ n`. -/
theorem mFourierCoeff_indicator_transpose_mulVec (hA : A.det ≠ 0) {s : Set (UnitAddTorus ι)}
    (hs : MeasurableSet s) (hinv : toralEndomorphism A ⁻¹' s = s) (n : ι → ℤ) :
    mFourierCoeff (s.indicator (1 : UnitAddTorus ι → ℂ)) (Aᵀ *ᵥ n) =
      mFourierCoeff (s.indicator 1) n := by
  have hT := measurePreserving_toralEndomorphism hA
  have hmeas : AEStronglyMeasurable
      (fun y ↦ mFourier (-n) y • s.indicator (1 : UnitAddTorus ι → ℂ) y) volume :=
    (mFourier (-n)).continuous.aestronglyMeasurable.smul
      (aestronglyMeasurable_const.indicator hs)
  simp only [UnitAddTorus.mFourierCoeff_eq_integral_volume]
  conv_rhs => rw [← hT.map_eq]
  rw [integral_map hT.measurable.aemeasurable (by rwa [hT.map_eq])]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hx : toralEndomorphism A x ∈ s ↔ x ∈ s := by rw [← mem_preimage, hinv]
  have hind : s.indicator (1 : UnitAddTorus ι → ℂ) (toralEndomorphism A x) =
      s.indicator 1 x := by
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem (hx.2 hxs), indicator_of_mem hxs, Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem (mt hx.1 hxs), indicator_of_notMem hxs]
  change mFourier (-(Aᵀ *ᵥ n)) x • s.indicator 1 x =
    mFourier (-n) (toralEndomorphism A x) • s.indicator 1 (toralEndomorphism A x)
  rw [hind, toralEndomorphism_def, mFourier_smulVecHom, mulVec_neg]

/-- The Fourier coefficients of the indicator of an invariant set are constant along the orbits of
the frequency map. -/
theorem mFourierCoeff_indicator_iterate_transpose_mulVec (hA : A.det ≠ 0)
    {s : Set (UnitAddTorus ι)} (hs : MeasurableSet s) (hinv : toralEndomorphism A ⁻¹' s = s)
    (n : ι → ℤ) (k : ℕ) :
    mFourierCoeff (s.indicator (1 : UnitAddTorus ι → ℂ)) ((Aᵀ *ᵥ ·)^[k] n) =
      mFourierCoeff (s.indicator 1) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', mFourierCoeff_indicator_transpose_mulVec hA hs hinv, ih]

omit [DecidableEq ι] in
/-- **Parseval for an indicator.** The squared norms of the Fourier coefficients of the indicator
of a measurable set sum to its measure. -/
theorem hasSum_sq_mFourierCoeff_indicator {s : Set (UnitAddTorus ι)} (hs : MeasurableSet s) :
    HasSum (fun n ↦ ‖mFourierCoeff (s.indicator (1 : UnitAddTorus ι → ℂ)) n‖ ^ 2)
      (volume.real s) := by
  set μ₀ : Measure (UnitAddTorus ι) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  have := UnitAddTorus.isProbabilityMeasure_volume (d := ι)
  have hμ : volume = μ₀ := UnitAddTorus.volume_eq_pi_haarAddCircle
  have h := hasSum_sq_mFourierCoeff (d := ι)
    (indicatorConstLp 2 hs (measure_ne_top μ₀ s) (1 : ℂ))
  have hae : ⇑(indicatorConstLp 2 hs (measure_ne_top μ₀ s) (1 : ℂ)) =ᵐ[μ₀]
      s.indicator fun _ ↦ 1 := indicatorConstLp_coeFn
  rw [UnitAddTorus.mFourierCoeff_congr_ae hae] at h
  convert h using 1
  rw [hμ]
  refine (integral_congr_ae (hae.mono fun x hx ↦ by rw [hx])).trans ?_ |>.symm
  rw [← integral_indicator_one hs]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s <;> simp [hx]

/-- If every nonzero frequency has an infinite orbit under `n ↦ Aᵀ *ᵥ n`, then `det A ≠ 0`: a
nonzero kernel vector `n` of `Aᵀ` has orbit `{n, 0}`. -/
theorem det_ne_zero_of_forall_infinite
    (h : ∀ n : ι → ℤ, n ≠ 0 → (range fun k : ℕ ↦ (Aᵀ *ᵥ ·)^[k] n).Infinite) : A.det ≠ 0 := by
  intro hA
  obtain ⟨n, hn, hker⟩ := exists_mulVec_eq_zero_iff.2 (show Aᵀ.det = 0 by rwa [det_transpose])
  refine h n hn (((Set.finite_singleton 0).insert n).subset ?_)
  rintro _ ⟨k, rfl⟩
  rcases k with _ | k
  · exact mem_insert _ _
  · refine mem_insert_of_mem _ (mem_singleton_iff.2 ?_)
    induction k with
    | zero => simpa using hker
    | succ k ih =>
      simp only at ih ⊢
      rw [Function.iterate_succ_apply', ih, mulVec_zero]

omit [DecidableEq ι] in
/-- **Ergodicity from infinite frequency orbits.** If every nonzero frequency `n : ι → ℤ` has an
infinite orbit under `n ↦ Aᵀ *ᵥ n`, the toral endomorphism of `A` is ergodic for the Haar
probability. Such an `A` has `det A ≠ 0` (`TauCeti.det_ne_zero_of_forall_infinite`). -/
theorem ergodic_toralEndomorphism_of_forall_infinite
    (h : ∀ n : ι → ℤ, n ≠ 0 → (range fun k : ℕ ↦ (Aᵀ *ᵥ ·)^[k] n).Infinite) :
    Ergodic (toralEndomorphism A) volume := by
  classical
  have hA : A.det ≠ 0 := det_ne_zero_of_forall_infinite h
  refine Ergodic.of_preimage_eq (measurePreserving_toralEndomorphism hA) fun s hs hinv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  have hP := hasSum_sq_mFourierCoeff_indicator hs
  set c := mFourierCoeff (s.indicator (1 : UnitAddTorus ι → ℂ))
  have hzero (n : ι → ℤ) (hn : n ≠ 0) : c n = 0 := by
    by_contra hc
    have hfin := hP.summable.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (pow_pos (norm_pos_iff.2 hc) 2))
    rw [eventually_cofinite] at hfin
    refine h n hn (hfin.subset ?_)
    rintro _ ⟨k, rfl⟩
    simp [c, mFourierCoeff_indicator_iterate_transpose_mulVec hA hs hinv]
  have hc0 : c 0 = volume.real s := by
    simp only [c, UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero, mFourier_zero,
      ContinuousMap.one_apply, one_smul]
    rw [integral_indicator hs, Pi.one_def, setIntegral_const]
    simp
  have heq := hP.unique (hasSum_single 0 fun n hn ↦ by simp [hzero n hn])
  rw [hc0, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg] at heq
  rcases (show volume.real s = 0 ∨ volume.real s = 1 by
      rcases mul_eq_zero.1 (show volume.real s * (volume.real s - 1) = 0 by nlinarith)
        with h0 | h1
      · exact .inl h0
      · exact .inr (by linarith)) with h0 | h1
  · exact .inl ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0)
  · refine .inr ((prob_compl_eq_zero_iff hs).2 ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top volume s)]
    simp [← measureReal_def, h1]

/-- **Non-ergodicity from a finite frequency orbit.** If `det A ≠ 0` and some nonzero frequency has
a finite orbit under `n ↦ Aᵀ *ᵥ n`, the toral endomorphism of `A` is not ergodic: the sum of the
monomials over the orbit is an invariant function that is not almost everywhere constant. -/
theorem not_ergodic_toralEndomorphism_of_finite (hA : A.det ≠ 0) {n : ι → ℤ} (hn : n ≠ 0)
    (hfin : (range fun k : ℕ ↦ (Aᵀ *ᵥ ·)^[k] n).Finite) :
    ¬ Ergodic (toralEndomorphism A) volume := by
  intro herg
  set F : (ι → ℤ) → ι → ℤ := (Aᵀ *ᵥ ·)
  set O := hfin.toFinset
  have hmem (k : ℕ) : F^[k] n ∈ O := by simp [O]
  have hmaps : ∀ m ∈ O, F m ∈ O := by
    intro m hm
    obtain ⟨k, rfl⟩ : m ∈ range fun k : ℕ ↦ F^[k] n := by simpa [O] using hm
    simpa [Function.iterate_succ_apply'] using hmem (k + 1)
  have himage : O.image F = O :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmaps)
      (Finset.card_image_of_injective O (injective_transpose_mulVec hA)).ge
  set g : UnitAddTorus ι → ℂ := fun x ↦ ∑ m ∈ O, mFourier m x • (1 : ℂ)
  have hg : g ∘ toralEndomorphism A = g := by
    funext x
    simp only [g, Function.comp_apply, toralEndomorphism_def, mFourier_smulVecHom]
    conv_rhs => rw [← himage]
    rw [Finset.sum_image fun a _ b _ hab ↦ injective_transpose_mulVec hA hab]
  have hgm : AEStronglyMeasurable g volume :=
    (continuous_finsetSum _ fun m _ ↦ (mFourier m).continuous.smul continuous_const :
      Continuous g).aestronglyMeasurable
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae hgm (by rw [hg])
  rw [UnitAddTorus.volume_eq_pi_haarAddCircle] at hc
  have h1 := congrFun (UnitAddTorus.mFourierCoeff_congr_ae hc) n
  have hconst : (Function.const (UnitAddTorus ι) c) =
      fun x ↦ ∑ m ∈ ({0} : Finset (ι → ℤ)), mFourier m x • c := by
    funext x
    simp [mFourier_zero]
  rw [hconst, UnitAddTorus.mFourierCoeff_sum_mFourier_smul,
    UnitAddTorus.mFourierCoeff_sum_mFourier_smul] at h1
  have hn0 : n ∈ O := hmem 0
  simp only [Finset.mem_singleton, hn, ite_false, hn0, ite_true] at h1
  exact one_ne_zero h1

/-- **Fourier criterion for ergodicity of toral endomorphisms.** For `det A ≠ 0`, the toral
endomorphism of `A` is ergodic for the Haar probability iff every nonzero frequency `n : ι → ℤ`
has an infinite orbit under `n ↦ Aᵀ *ᵥ n`. -/
theorem ergodic_toralEndomorphism_iff (hA : A.det ≠ 0) :
    Ergodic (toralEndomorphism A) volume ↔
      ∀ n : ι → ℤ, n ≠ 0 → (range fun k : ℕ ↦ (Aᵀ *ᵥ ·)^[k] n).Infinite :=
  ⟨fun h _ hn hfin ↦ not_ergodic_toralEndomorphism_of_finite hA hn hfin h,
    ergodic_toralEndomorphism_of_forall_infinite⟩

end TauCeti
