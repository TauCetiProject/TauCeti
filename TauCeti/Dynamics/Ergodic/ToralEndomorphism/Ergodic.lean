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
import TauCeti.LinearAlgebra.Matrix.ToLinearEquiv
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

Measure preservation alone forces `det A ≠ 0`: a nonzero kernel vector `n` of `Aᵀ` would pull
`mFourier n`, of integral `0`, back to the constant `1`
(`TauCeti.det_ne_zero_of_measurePreserving_toralEndomorphism`, packaged with the converse as
`TauCeti.measurePreserving_toralEndomorphism_iff`). So neither direction needs a determinant
hypothesis.

Together: `T` is ergodic iff every nonzero frequency has an infinite orbit under `Aᵀ`
(`TauCeti.ergodic_toralEndomorphism_iff`). This is the Fourier criterion of the statement that a
toral endomorphism is ergodic iff no eigenvalue of `A` is a root of unity.

## Main results

* `TauCeti.mFourierCoeff_comp_toralEndomorphism`: the Fourier coefficients of `f ∘ T` along the
  frequency map, with the invariant forms `TauCeti.mFourierCoeff_transpose_mulVec_of_comp_eq` and
  `TauCeti.mFourierCoeff_iterate_transpose_mulVec_of_comp_eq`.
* `TauCeti.measurePreserving_toralEndomorphism_iff`: a toral endomorphism preserves the Haar
  probability iff `det A ≠ 0`.
* `TauCeti.ergodic_toralEndomorphism_of_forall_infinite`,
  `TauCeti.not_ergodic_toralEndomorphism_of_finite`, `TauCeti.ergodic_toralEndomorphism_iff`.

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

/-- The Fourier coefficients of a function invariant almost everywhere under the toral
endomorphism of `A`, `det A ≠ 0`, are invariant under the frequency map `n ↦ Aᵀ *ᵥ n`. -/
theorem mFourierCoeff_transpose_mulVec_of_comp_eq (hA : A.det ≠ 0) {f : UnitAddTorus ι → E}
    (hf : AEStronglyMeasurable f volume) (hinv : f ∘ toralEndomorphism A =ᵐ[volume] f)
    (n : ι → ℤ) : mFourierCoeff f (Aᵀ *ᵥ n) = mFourierCoeff f n := by
  rw [UnitAddTorus.volume_eq_pi_haarAddCircle] at hinv
  rw [← mFourierCoeff_comp_toralEndomorphism hA hf n, UnitAddTorus.mFourierCoeff_congr_ae hinv]

/-- The Fourier coefficients of a function invariant almost everywhere under the toral
endomorphism of `A`, `det A ≠ 0`, are constant along the orbits of the frequency map. -/
theorem mFourierCoeff_iterate_transpose_mulVec_of_comp_eq (hA : A.det ≠ 0)
    {f : UnitAddTorus ι → E} (hf : AEStronglyMeasurable f volume)
    (hinv : f ∘ toralEndomorphism A =ᵐ[volume] f) (n : ι → ℤ) (k : ℕ) :
    mFourierCoeff f ((Aᵀ *ᵥ ·)^[k] n) = mFourierCoeff f n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', mFourierCoeff_transpose_mulVec_of_comp_eq hA hf hinv, ih]

/-- **Measure preservation forces `det A ≠ 0`.** If the toral endomorphism of `A` preserves the
Haar probability, then `det A ≠ 0`: a nonzero kernel vector `n` of `Aᵀ` would pull `mFourier n`,
of integral `0`, back to the constant `1`. -/
theorem det_ne_zero_of_measurePreserving_toralEndomorphism
    (hT : MeasurePreserving (toralEndomorphism A) volume volume) : A.det ≠ 0 := by
  intro hA
  obtain ⟨n, hn, hker⟩ := exists_mulVec_eq_zero_iff.2 (show Aᵀ.det = 0 by rwa [det_transpose])
  have h := integral_map (μ := volume) hT.measurable.aemeasurable
    (mFourier n).continuous.aestronglyMeasurable
  rw [hT.map_eq, ← UnitAddTorus.mFourierCoeff_zero_eq_integral,
    UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_of_ne' hn] at h
  simp [toralEndomorphism_def, mFourier_smulVecHom, hker, mFourier_zero] at h

/-- The toral endomorphism of an integer matrix `A` preserves the Haar probability iff
`det A ≠ 0`. -/
theorem measurePreserving_toralEndomorphism_iff :
    MeasurePreserving (toralEndomorphism A) volume volume ↔ A.det ≠ 0 :=
  ⟨det_ne_zero_of_measurePreserving_toralEndomorphism, measurePreserving_toralEndomorphism⟩

omit [DecidableEq ι] in
/-- **Ergodicity from infinite frequency orbits.** If every nonzero frequency `n : ι → ℤ` has an
infinite orbit under `n ↦ Aᵀ *ᵥ n`, the toral endomorphism of `A` is ergodic for the Haar
probability. Such an `A` has `det A ≠ 0`: a nonzero kernel vector of `Aᵀ` has orbit `{n, 0}`. -/
theorem ergodic_toralEndomorphism_of_forall_infinite
    (h : ∀ n : ι → ℤ, n ≠ 0 → (range fun k : ℕ ↦ (Aᵀ *ᵥ ·)^[k] n).Infinite) :
    Ergodic (toralEndomorphism A) volume := by
  classical
  have hA : A.det ≠ 0 := by
    simpa using Matrix.det_ne_zero_of_forall_infinite_orbit h
  refine Ergodic.of_preimage_eq (measurePreserving_toralEndomorphism hA) fun s hs hinv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  have hP : HasSum (fun n ↦ ‖mFourierCoeff (s.indicator (1 : UnitAddTorus ι → ℂ)) n‖ ^ 2)
      (volume.real s) := by
    convert UnitAddTorus.hasSum_sq_mFourierCoeff_of_memLp
      (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (.inr (measure_ne_top _ s))) using 1
    rw [← integral_indicator_one hs]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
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
    simp [c, mFourierCoeff_iterate_transpose_mulVec_of_comp_eq hA hfm (.of_eq hfinv)]
  have hc0 : c 0 = volume.real s := by
    simp [c, UnitAddTorus.mFourierCoeff_zero_eq_integral, integral_indicator hs]
  have heq := hP.unique (hasSum_single 0 fun n hn ↦ by simp [hzero n hn])
  rw [hc0, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg] at heq
  have h01 : volume.real s = 0 ∨ volume.real s = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.1 (by rw [IsIdempotentElem, ← sq, ← heq])
  rcases h01 with h0 | h1
  · exact .inl ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0)
  · exact .inr ((prob_compl_eq_zero_iff hs).2 ((ENNReal.toReal_eq_one_iff _).1 h1))

omit [DecidableEq ι] in
/-- **Non-ergodicity from a finite frequency orbit.** If some nonzero frequency has a finite orbit
under `n ↦ Aᵀ *ᵥ n`, the toral endomorphism of `A` is not ergodic: the sum of the monomials over
the orbit is an invariant function that is not almost everywhere constant. -/
theorem not_ergodic_toralEndomorphism_of_finite {n : ι → ℤ} (hn : n ≠ 0)
    (hfin : (range fun k : ℕ ↦ (Aᵀ *ᵥ ·)^[k] n).Finite) :
    ¬ Ergodic (toralEndomorphism A) volume := by
  classical
  intro herg
  have hA := det_ne_zero_of_measurePreserving_toralEndomorphism herg.toMeasurePreserving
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
  have hn0 : n ∈ O := hmem 0
  rw [UnitAddTorus.mFourierCoeff_sum_mFourier_smul,
    ← Function.const_def,
    UnitAddTorus.mFourierCoeff_const, Pi.single_eq_of_ne hn] at h1
  simp only [hn0, ite_true] at h1
  exact one_ne_zero h1

omit [DecidableEq ι] in
/-- **Fourier criterion for ergodicity of toral endomorphisms.** The toral endomorphism of an
integer matrix `A` is ergodic for the Haar probability iff every nonzero frequency `n : ι → ℤ` has
an infinite orbit under `n ↦ Aᵀ *ᵥ n`. -/
theorem ergodic_toralEndomorphism_iff :
    Ergodic (toralEndomorphism A) volume ↔
      ∀ n : ι → ℤ, n ≠ 0 → (range fun k : ℕ ↦ (Aᵀ *ᵥ ·)^[k] n).Infinite :=
  ⟨fun h _ hn hfin ↦ not_ergodic_toralEndomorphism_of_finite hn hfin h,
    ergodic_toralEndomorphism_of_forall_infinite⟩

end TauCeti
