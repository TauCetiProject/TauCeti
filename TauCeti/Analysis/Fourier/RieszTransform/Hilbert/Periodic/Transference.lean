/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Extension
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Norm
import TauCeti.Analysis.Fourier.Multiplier.Homogeneous
import TauCeti.Analysis.Fourier.Multiplier.LinearChangeOfVariables
import TauCeti.Analysis.Fourier.Torus.TrigonometricSeries

/-!
# Equality of line and circle Hilbert bounds

The line Hilbert multiplier, the periodic Hilbert transform on all trigonometric
polynomials, and its restriction to mean-zero polynomials have the same admissible
constants for `1 < p < ∞`. Consequently any bounded periodic Hilbert realization has
operator norm equal to the extended line multiplier norm. No UMD, reflexivity or
separability assumption is needed on the complex Banach fibre.

The zero Fourier mode is zero. It is the midpoint of the two values of the line
symbol off the origin, which allows homogeneous transference despite the jump at zero.

## References

* K. de Leeuw, *On Lᵖ multipliers*, Ann. of Math. (2) 81 (1965), 364–379.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2 and 5.7.
-/

public section

open MeasureTheory Set
open Int (periodicHilbertSymbol)
open Finset (periodicHilbertSum)
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} {C : ℝ≥0}

private noncomputable abbrev hilbertTorusSymbol (ξ : EuclideanSpace ℝ Unit) : ℂ :=
  rieszSymbol (1 : ℝ) ((OrthonormalBasis.singleton Unit ℝ).repr.symm ξ)

private theorem hilbertSymbol_lattice (n : Unit → ℤ) :
    hilbertTorusSymbol (latticePoint n) = periodicHilbertSymbol (n default) := by
  have he : (OrthonormalBasis.singleton Unit ℝ).repr.symm (latticePoint n) = (n () : ℝ) := by
    apply (OrthonormalBasis.singleton Unit ℝ).repr.injective
    ext i
    simp
  rw [hilbertTorusSymbol, he]
  rcases lt_trichotomy (n ()) 0 with hn | hn | hn
  · have hn' : (n () : ℝ) < 0 := by exact_mod_cast hn
    simp [Int.periodicHilbertSymbol_of_neg hn, Real.sign_of_neg hn']
  · simp [hn]
  · simp [Int.periodicHilbertSymbol_of_pos hn, Real.sign_of_pos (Int.cast_pos.mpr hn)]

omit [CompleteSpace X] in
private theorem hilbertSymbol_continuous (x : X) :
    ContinuousOn (fun ξ ↦ hilbertTorusSymbol ξ • x) {0}ᶜ := by
  refine ContinuousOn.smul (ContinuousOn.comp
    (contDiffOn_rieszSymbol (1 : ℝ)).continuousOn
    (OrthonormalBasis.singleton Unit ℝ).repr.symm.continuous.continuousOn ?_) continuousOn_const
  intro ξ hξ
  simpa using hξ

omit [CompleteSpace X] in
private theorem hilbertSymbol_zero_mem (x : X) :
    (0 : X) ∈ closedConvexHull ℝ
      ((fun ξ ↦ hilbertTorusSymbol ξ • x) '' {0}ᶜ) := by
  have hpos : -Complex.I • x ∈ closedConvexHull ℝ
      ((fun ξ ↦ hilbertTorusSymbol ξ • x) '' {0}ᶜ) := by
    apply subset_closedConvexHull
    refine ⟨(OrthonormalBasis.singleton Unit ℝ).repr 1, by simp, ?_⟩
    simp [hilbertTorusSymbol]
  have hneg : Complex.I • x ∈ closedConvexHull ℝ
      ((fun ξ ↦ hilbertTorusSymbol ξ • x) '' {0}ᶜ) := by
    apply subset_closedConvexHull
    refine ⟨(OrthonormalBasis.singleton Unit ℝ).repr (-1), by simp, ?_⟩
    simp [hilbertTorusSymbol]
  simpa only [neg_smul, midpoint_neg_self] using
    (convex_closedConvexHull (𝕜 := ℝ)).midpoint_mem hpos hneg

omit [CompleteSpace X] in
private theorem eLpNorm_hilbert_torus (s : Finset (Unit → ℤ)) (c : (Unit → ℤ) → X) :
    eLpNorm (fun t : _root_.UnitAddTorus Unit ↦ ∑ n ∈ s,
      _root_.UnitAddTorus.mFourier n t • hilbertTorusSymbol (latticePoint n) • c n) p volume =
      eLpNorm (periodicHilbertSum (T := (1 : ℝ))
        (s.map (Equiv.funUnique Unit ℤ).toEmbedding)
        (c ∘ (Equiv.funUnique Unit ℤ).symm)) p AddCircle.haarAddCircle := by
  rw [UnitAddTorus.eLpNorm_sum_mFourier_smul_unique]
  congr 1
  funext t
  simp only [Finset.periodicHilbertSum_def, Finset.sum_map, Function.comp_apply,
    Equiv.coe_toEmbedding, hilbertSymbol_lattice, Equiv.funUnique_apply,
    Equiv.funUnique_symm_apply, uniqueElim_const]

omit [CompleteSpace X] in
private theorem hilbert_torus_tests_iff (omitZero : Prop) :
    (∀ (s : Finset (Unit → ℤ)), (omitZero → 0 ∉ s) → ∀ c : (Unit → ℤ) → X,
      eLpNorm (fun t : _root_.UnitAddTorus Unit ↦ ∑ n ∈ s,
        _root_.UnitAddTorus.mFourier n t • hilbertTorusSymbol (latticePoint n) • c n) p volume ≤
        C * eLpNorm (fun t : _root_.UnitAddTorus Unit ↦
          ∑ n ∈ s, _root_.UnitAddTorus.mFourier n t • c n) p volume) ↔
    ∀ (s : Finset ℤ), (omitZero → 0 ∉ s) → ∀ c : ℤ → X,
      eLpNorm (periodicHilbertSum (T := (1 : ℝ)) s c) p AddCircle.haarAddCircle ≤
        C * eLpNorm (fun t : AddCircle (1 : ℝ) ↦
          ∑ n ∈ s, AddCircle.fourier n t • c n) p AddCircle.haarAddCircle := by
  classical
  simp_rw [eLpNorm_hilbert_torus, UnitAddTorus.eLpNorm_sum_mFourier_smul_unique]
  constructor
  · intro h s hs c
    have hs' : omitZero → 0 ∉ s.map (Equiv.funUnique Unit ℤ).symm.toEmbedding := by
      intro hz
      simpa [Equiv.funUnique_apply, Equiv.funUnique_symm_apply] using hs hz
    simpa only [Finset.map_map, Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding,
      Finset.map_refl, Function.comp_def, Equiv.apply_symm_apply] using
      h (s.map (Equiv.funUnique Unit ℤ).symm.toEmbedding) hs' (c ∘ (Equiv.funUnique Unit ℤ))
  · intro h s hs c
    have h0 : (Equiv.funUnique Unit ℤ).symm 0 = (0 : Unit → ℤ) := by
      ext
      simp [Equiv.funUnique_symm_apply]
    apply h _ (fun hz ↦ ?_)
    simpa only [Finset.mem_map_equiv, h0] using hs hz

/-- The line Hilbert multiplier and its periodic polynomial realization have exactly the
same admissible bounds, including the zero constant mode. -/
theorem fourierMultiplierBound_hilbert_iff_periodicHilbertSum (hp1 : 1 < p) (hp : p ≠ ∞) :
    FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ↔
    ∀ (s : Finset ℤ) (c : ℤ → X),
      eLpNorm (periodicHilbertSum (T := (1 : ℝ)) s c) p AddCircle.haarAddCircle ≤
        C * eLpNorm (fun t : AddCircle (1 : ℝ) ↦
          ∑ n ∈ s, AddCircle.fourier n t • c n) p AddCircle.haarAddCircle := by
  classical
  let A := (OrthonormalBasis.singleton Unit ℝ).repr.symm
  let m : EuclideanSpace ℝ Unit → X →L[ℂ] X :=
    (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ∘ A
  have ht := fourierMultiplierBound_iff_forall_eLpNorm_sum_mFourier_smul_le
    (m := m) (C := C) hp1 hp
    (fun r hr ξ ↦ by simp only [m, Function.comp_apply, map_smul, rieszSymbol_smul_right hr])
    (fun x ↦ hilbertSymbol_continuous x)
    (fun x ↦ by simpa [m, A] using hilbertSymbol_zero_mem x)
  rw [fourierMultiplierBound_comp_linearIsometryEquiv_iff] at ht
  rw [ht]
  simpa only [m, A, hilbertTorusSymbol, Function.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, false_implies, forall_true_left] using
    hilbert_torus_tests_iff (X := X) (p := p) (C := C) False

/-- The same line Hilbert bound can be tested using only periodic polynomials without a
constant frequency. The constant is unchanged. -/
theorem fourierMultiplierBound_hilbert_iff_mean_zero_periodicHilbertSum
    (hp1 : 1 < p) (hp : p ≠ ∞) :
    FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ↔
    ∀ (s : Finset ℤ), 0 ∉ s → ∀ c : ℤ → X,
      eLpNorm (periodicHilbertSum (T := (1 : ℝ)) s c) p AddCircle.haarAddCircle ≤
        C * eLpNorm (fun t : AddCircle (1 : ℝ) ↦
          ∑ n ∈ s, AddCircle.fourier n t • c n) p AddCircle.haarAddCircle := by
  classical
  let A := (OrthonormalBasis.singleton Unit ℝ).repr.symm
  let m : EuclideanSpace ℝ Unit → X →L[ℂ] X :=
    (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ∘ A
  have ht := fourierMultiplierBound_iff_forall_zero_notMem_eLpNorm_sum_mFourier_smul_le
    (m := m) (C := C) hp1 hp
    (fun r hr ξ ↦ by simp only [m, Function.comp_apply, map_smul, rieszSymbol_smul_right hr])
    (fun x ↦ hilbertSymbol_continuous x)
  rw [fourierMultiplierBound_comp_linearIsometryEquiv_iff] at ht
  rw [ht]
  simpa only [m, A, hilbertTorusSymbol, Function.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, true_implies] using
    hilbert_torus_tests_iff (X := X) (p := p) (C := C) True

end TauCeti

namespace ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The operator norm of every periodic Hilbert realization equals the extended Fourier
multiplier norm of the line Hilbert transform. -/
theorem enorm_eq_fourierMultiplierNorm_of_periodicHilbert
    (H : Lp X p (AddCircle.haarAddCircle (T := (1 : ℝ))) →L[ℂ]
      Lp X p (AddCircle.haarAddCircle (T := (1 : ℝ))))
    (hp1 : 1 < p) (hp : p ≠ ∞)
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n) :
    ‖H‖ₑ = TauCeti.fourierMultiplierNorm p
      (fun ξ : ℝ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) := by
  apply le_antisymm
  · refine TauCeti.le_fourierMultiplierNorm_iff.mpr fun C hC ↦ ?_
    have h := (H.norm_le_iff_periodicHilbertSum hp hH C).mpr
      ((TauCeti.fourierMultiplierBound_hilbert_iff_periodicHilbertSum hp1 hp).mp hC)
    simp only [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact_mod_cast h
  · have h := (TauCeti.fourierMultiplierBound_hilbert_iff_periodicHilbertSum hp1 hp).mpr
      ((H.norm_le_iff_periodicHilbertSum hp hH ‖H‖₊).mp le_rfl)
    simpa only [eNorm_eq_nnNorm] using h.norm_le

/-- Restricting a periodic Hilbert realization to functions with mean zero preserves every
operator norm bound. The Fourier coefficient at zero is the mean. -/
theorem norm_le_iff_mean_zero_of_periodicHilbert
    (H : Lp X p (AddCircle.haarAddCircle (T := (1 : ℝ))) →L[ℂ]
      Lp X p (AddCircle.haarAddCircle (T := (1 : ℝ))))
    (hp1 : 1 < p) (hp : p ≠ ∞)
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n) (C : ℝ≥0) :
    ‖H‖ ≤ C ↔ ∀ f : Lp X p (AddCircle.haarAddCircle (T := (1 : ℝ))),
      AddCircle.fourierCoeff f 0 = 0 → ‖H f‖ ≤ C * ‖f‖ := by
  constructor
  · intro h f _
    exact H.le_of_opNorm_le h f
  · intro h
    apply (H.norm_le_iff_periodicHilbertSum hp hH C).mpr
    apply (TauCeti.fourierMultiplierBound_hilbert_iff_periodicHilbertSum hp1 hp).mp
    apply (TauCeti.fourierMultiplierBound_hilbert_iff_mean_zero_periodicHilbertSum hp1 hp).mpr
    intro s hs c
    have hzero : AddCircle.fourierCoeff
        (∑ n ∈ s, TauCeti.fourierModeLp p n (c n) :
          Lp X p (AddCircle.haarAddCircle (T := (1 : ℝ)))) 0 = 0 := by
      rw [AddCircle.fourierCoeff_congr_ae (TauCeti.coeFn_sum_fourierModeLp s (fun n ↦ n) c),
        TauCeti.fourierCoeff_sum_fourier_smul]
      simp [hs]
    have hmode (n : ℤ) (x : X) : H (TauCeti.fourierModeLp p n x) =
        TauCeti.fourierModeLp p n (periodicHilbertSymbol n • x) :=
      H.toLinearMap.apply_fourierModeLp_of_fourierCoeff
        (m := fun n ↦ periodicHilbertSymbol n • ContinuousLinearMap.id ℂ X) hH n x
    have hbound := h _ hzero
    simp only [map_sum, hmode] at hbound
    have henorm :
        ‖∑ n ∈ s, TauCeti.fourierModeLp (T := (1 : ℝ)) p n (periodicHilbertSymbol n • c n)‖ₑ ≤
        C * ‖∑ n ∈ s, TauCeti.fourierModeLp (T := (1 : ℝ)) p n (c n)‖ₑ := by
      simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      exact_mod_cast hbound
    rw [Lp.eNorm_def, Lp.eNorm_def,
      eLpNorm_congr_ae (TauCeti.coeFn_sum_fourierModeLp s (fun n ↦ n) _),
      eLpNorm_congr_ae (TauCeti.coeFn_sum_fourierModeLp s (fun n ↦ n) _)] at henorm
    simpa only [Finset.periodicHilbertSum_def] using henorm

end ContinuousLinearMap
