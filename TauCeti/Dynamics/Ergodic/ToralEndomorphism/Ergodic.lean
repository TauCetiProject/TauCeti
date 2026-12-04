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
(`Matrix.mFourier_smulVecHom`). Since `T` preserves the Haar probability, the Fourier coefficient
of `f ∘ T` at `Aᵀ *ᵥ n` is the coefficient of `f` at `n`. Hence the Fourier coefficients of a
`T`-invariant function are constant along the orbits of the frequency map `n ↦ Aᵀ *ᵥ n` on
`ι → ℤ`.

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

* `TauCeti.mFourierCoeff_comp_toralEndomorphism`: the Fourier coefficients of `f ∘ T` along the
  frequency map, with the invariant forms `TauCeti.mFourierCoeff_transpose_mulVec_of_comp_eq` and
  `TauCeti.mFourierCoeff_iterate_transpose_mulVec_of_comp_eq`.
* `TauCeti.ergodic_toralEndomorphism_of_forall_infinite` (no determinant hypothesis: infinite
  orbits force `det A ≠ 0`), `TauCeti.not_ergodic_toralEndomorphism_of_finite`,
  `TauCeti.ergodic_toralEndomorphism_iff`.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, Chapter 1, §1.5 (ergodicity of endomorphisms of compact abelian groups and of tori).
* M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*, Graduate Texts in
  Mathematics 259, Springer, 2011, Chapter 2.
-/

public section

open MeasureTheory Matrix Set Filter UnitAddTorus

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Fourier coefficients of a pullback by a toral endomorphism.** For `det A ≠ 0`, the Fourier
coefficient of `f ∘ toralEndomorphism A` at `Aᵀ *ᵥ n` is the Fourier coefficient of `f` at `n`. -/
theorem mFourierCoeff_comp_toralEndomorphism (hA : A.det ≠ 0) {f : UnitAddTorus ι → E}
    (hf : AEStronglyMeasurable f volume) (n : ι → ℤ) :
    mFourierCoeff (f ∘ toralEndomorphism A) (Aᵀ *ᵥ n) = mFourierCoeff f n := by
  have hT := measurePreserving_toralEndomorphism hA
  simp only [UnitAddTorus.mFourierCoeff_eq_integral_volume]
  conv_rhs => rw [← hT.map_eq]
  rw [integral_map hT.measurable.aemeasurable
    (by rw [hT.map_eq]; exact (mFourier (-n)).continuous.aestronglyMeasurable.smul hf)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply]
  rw [toralEndomorphism_def, mFourier_smulVecHom, mulVec_neg]

/-- The Fourier coefficients of a function invariant under the toral endomorphism of `A`,
`det A ≠ 0`, are invariant under the frequency map `n ↦ Aᵀ *ᵥ n`. -/
theorem mFourierCoeff_transpose_mulVec_of_comp_eq (hA : A.det ≠ 0) {f : UnitAddTorus ι → E}
    (hf : AEStronglyMeasurable f volume) (hinv : f ∘ toralEndomorphism A = f) (n : ι → ℤ) :
    mFourierCoeff f (Aᵀ *ᵥ n) = mFourierCoeff f n := by
  rw [← mFourierCoeff_comp_toralEndomorphism hA hf n, hinv]

/-- The Fourier coefficients of a function invariant under the toral endomorphism of `A`,
`det A ≠ 0`, are constant along the orbits of the frequency map. -/
theorem mFourierCoeff_iterate_transpose_mulVec_of_comp_eq (hA : A.det ≠ 0)
    {f : UnitAddTorus ι → E} (hf : AEStronglyMeasurable f volume)
    (hinv : f ∘ toralEndomorphism A = f) (n : ι → ℤ) (k : ℕ) :
    mFourierCoeff f ((Aᵀ *ᵥ ·)^[k] n) = mFourierCoeff f n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', mFourierCoeff_transpose_mulVec_of_comp_eq hA hf hinv, ih]

/-- If every nonzero frequency has an infinite orbit under `n ↦ Aᵀ *ᵥ n`, then `det A ≠ 0`: a
nonzero kernel vector `n` of `Aᵀ` has orbit `{n, 0}`. -/
private theorem det_ne_zero_of_forall_infinite
    (h : ∀ n : ι → ℤ, n ≠ 0 → (range fun k : ℕ ↦ (Aᵀ *ᵥ ·)^[k] n).Infinite) : A.det ≠ 0 := by
  intro hA
  obtain ⟨n, hn, hker⟩ := exists_mulVec_eq_zero_iff.2 (show Aᵀ.det = 0 by rwa [det_transpose])
  refine h n hn (((Set.finite_singleton 0).insert n).subset ?_)
  rintro _ ⟨k, rfl⟩
  rcases k with _ | k
  · exact mem_insert _ _
  · refine mem_insert_of_mem _ (mem_singleton_iff.2 ?_)
    simp only [Function.iterate_succ_apply, hker]
    exact Function.iterate_fixed (mulVec_zero _) k

omit [DecidableEq ι] in
/-- **Ergodicity from infinite frequency orbits.** If every nonzero frequency `n : ι → ℤ` has an
infinite orbit under `n ↦ Aᵀ *ᵥ n`, the toral endomorphism of `A` is ergodic for the Haar
probability. Such an `A` has `det A ≠ 0`: a nonzero kernel vector of `Aᵀ` has orbit `{n, 0}`. -/
theorem ergodic_toralEndomorphism_of_forall_infinite
    (h : ∀ n : ι → ℤ, n ≠ 0 → (range fun k : ℕ ↦ (Aᵀ *ᵥ ·)^[k] n).Infinite) :
    Ergodic (toralEndomorphism A) volume := by
  classical
  have hA : A.det ≠ 0 := det_ne_zero_of_forall_infinite h
  refine Ergodic.of_preimage_eq (measurePreserving_toralEndomorphism hA) fun s hs hinv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  have hP := UnitAddTorus.hasSum_sq_mFourierCoeff_indicator hs
  have hfm : AEStronglyMeasurable (s.indicator (1 : UnitAddTorus ι → ℂ)) volume :=
    aestronglyMeasurable_const.indicator hs
  have hfinv : s.indicator (1 : UnitAddTorus ι → ℂ) ∘ toralEndomorphism A = s.indicator 1 := by
    funext x
    rw [Function.comp_apply, ← indicator_comp_right, hinv, Pi.one_comp]
  set c := mFourierCoeff (s.indicator (1 : UnitAddTorus ι → ℂ))
  have hzero (n : ι → ℤ) (hn : n ≠ 0) : c n = 0 := by
    by_contra hc
    have hfin := hP.summable.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (pow_pos (norm_pos_iff.2 hc) 2))
    rw [eventually_cofinite] at hfin
    refine h n hn (hfin.subset ?_)
    rintro _ ⟨k, rfl⟩
    simp [c, mFourierCoeff_iterate_transpose_mulVec_of_comp_eq hA hfm hfinv]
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
  have hinj : Function.Injective F := mulVec_injective_of_det_ne_zero (by rwa [det_transpose])
  set O := hfin.toFinset
  have hmem (k : ℕ) : F^[k] n ∈ O := by simp [O]
  have hmaps : ∀ m ∈ O, F m ∈ O := by
    intro m hm
    obtain ⟨k, rfl⟩ : m ∈ range fun k : ℕ ↦ F^[k] n := by simpa [O] using hm
    simpa [Function.iterate_succ_apply'] using hmem (k + 1)
  have himage : O.image F = O :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmaps)
      (Finset.card_image_of_injective O hinj).ge
  set g : UnitAddTorus ι → ℂ := fun x ↦ ∑ m ∈ O, mFourier m x • (1 : ℂ)
  have hg : g ∘ toralEndomorphism A = g := by
    funext x
    simp only [g, Function.comp_apply, toralEndomorphism_def, mFourier_smulVecHom]
    conv_rhs => rw [← himage]
    rw [Finset.sum_image fun a _ b _ hab ↦ hinj hab]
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
