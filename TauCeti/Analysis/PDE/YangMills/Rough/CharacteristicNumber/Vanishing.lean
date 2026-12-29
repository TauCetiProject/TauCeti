/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.InvariantForm
public import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Basic
public import TauCeti.Analysis.Sobolev.VectorD1p.Membership
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Perturbation
import TauCeti.Analysis.PDE.YangMills.Transgression
import TauCeti.Analysis.Sobolev.VectorD1p.Embedding
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Vanishing of characteristic numbers for global potentials in `\dot W^{1,d/2}`

Let `S` be a compact matrix structure group with Lie algebra `𝔤`, let `f` be an `Ad(G)`-invariant
`k`-linear form on `𝔤` with `k > 0`, and let `A` be a global potential on a space `E` of dimension
`d = 2k`. If `A` lies in `\dot W^{1,k}(E)`, that is, if `A ∈ L^{2k}` has a weak derivative in `L^k`
(`TauCeti.MemD1p`), then its characteristic number `χ_f(A) = ∫ f(F ∧ ⋯ ∧ F)` is `0`
(`TauCeti.CompactMatrixStructureGroup.characteristicNumber_eq_zero_of_memD1p`). In dimension four,
for `f = -⟨·,·⟩`, this says that `χ(A) = -∫ ⟨F ∧ F⟩` vanishes for `A ∈ \dot H¹`. So a connection
with a characteristic number `χ_f ≠ 0` has no global potential in `\dot W^{1,k}`.

For a smooth compactly supported potential and a symmetric `f`, the form `f(F ∧ ⋯ ∧ F)` is the
exterior derivative of the transgression form `T_f(A)`, which is compactly supported, so its
integral is `0`. The number `χ_f` depends only on the symmetrization of `f`, so symmetry is not
needed. The general case follows by density of the test functions in `\dot W^{1,k}`, because the
curvature depends continuously in `L^k` on `A ∈ L^{2k}` and its derivative in `L^k`.

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `exists_seq_tendsto_characteristicNumber_of_memD1p`: a potential in `\dot W^{1,k}` is approximated
  by test functions whose characteristic numbers converge, for every `k`-linear form.
* `characteristicNumber_eq_zero_of_memD1p`: characteristic numbers of `Ad(G)`-invariant forms vanish
  on `\dot W^{1,k}`.
* `characteristicNumber_negInner_eq_zero_of_memD1p`: `χ = 0` on `\dot H¹` in dimension four.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 6.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open ContinuousMultilinearMap (symmetric symmetrize)
open scoped ContDiff Distributions ENNReal Manifold Topology

namespace TauCeti

namespace CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : E → E →L[ℝ] S.NormedLieAlgebra} {k : ℕ}

/-! ### Compactly supported smooth potentials -/

/-- **The transgression formula on `E`**: for a smooth compactly supported potential, the form
`f(F ∧ ⋯ ∧ F)` is the exterior derivative of a smooth compactly supported form. -/
private theorem exists_extDeriv_eq_bilinearWedgePow {f : S.NormedLieAlgebra [×(k + 1)]→L[ℝ] ℝ}
    (hf : f ∈ symmetric ℝ S.NormedLieAlgebra ℝ (Fin (k + 1)))
    (hfAd : ∀ (g : S.group) (X : Fin (k + 1) → S.NormedLieAlgebra),
      f (fun i ↦ S.Ad g (X i)) = f X)
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) :
    ∃ T : E → E [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ, ContDiff ℝ ∞ T ∧ HasCompactSupport T ∧
      ∀ x, extDeriv T x = f.bilinearWedgePow (S.curvatureOfFDeriv (A x) (fderiv ℝ A x)) := by
  let β := lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra
  let a : SmoothForm 𝓘(ℝ, E) (⊤ : Opens E) S.NormedLieAlgebra 1 :=
    smoothOneFormOfContDiffOn hA.contDiffOn
  have ha (x : (⊤ : Opens E)) (v : E) : a.val x ![v] = A x v :=
    smoothOneFormOfContDiffOn_apply hA.contDiffOn x v
  obtain ⟨T, hT, hTT⟩ := (gaugeTransgression β f a).isSmoothForm.exists_contDiffOn_opens
  refine ⟨T, contDiffOn_univ.1 (by simpa only [Opens.coe_top] using hT),
    hc.mono fun x hx hAx => hx ?_, fun x => ?_⟩
  · -- `T_f(A)` vanishes where `A` does.
    have ha0 : a.val ⟨x, mem_univ x⟩ = 0 := by
      refine ContinuousAlternatingMap.ext fun v => ?_
      have hv : v = ![v 0] := funext fun i => by rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
      rw [hv]
      exact (ha _ _).trans (congrArg (fun B : E →L[ℝ] S.NormedLieAlgebra => B (v 0)) hAx)
    rw [← hTT ⟨x, mem_univ x⟩]
    refine ContinuousAlternatingMap.ext fun v => (gaugeTransgression_apply β hf a _ v).trans ?_
    refine (congrArg _ (intervalIntegral.integral_congr (g := fun _ => 0) fun t _ => ?_)).trans
      ((congrArg _ intervalIntegral.integral_zero).trans (smul_zero _))
    simp only [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', ha0]
    exact DFunLike.congr_fun (ContinuousAlternatingMap.pairedWedge_zero_right (E := E) _
      (ContinuousLinearMap.continuous₂ _) _) v
  · rw [← mextDeriv_opens_eq_extDeriv hTT ⟨x, mem_univ x⟩, ← mextDerivₗ_apply,
      mextDerivₗ_gaugeTransgression hf hfAd, SmoothForm.multilinearWedgePow_apply]
    refine (f.bilinearWedgePow_eq_multilinearWedgePow (E := E) fun v w => ?_).symm
    refine (gaugeCurvature_val β (fun X Y => ?_) a _ v w).trans ?_
    · simp only [β, lieL_apply, lie_skew]
    · rw [mextDeriv_smoothOneFormOfContDiffOn_apply, ha, ha, curvatureOfFDeriv_apply]
      simp only [β, lieL_apply]

variable [MeasurableSpace E] {μ : Measure E} [BorelSpace E] [μ.IsAddHaarMeasure]
  {e : OrthonormalBasis (Fin (2 * k)) ℝ E} {f : S.NormedLieAlgebra [×k]→L[ℝ] ℝ}

private theorem characteristicNumber_eq_zero_of_contDiff_infty (hk : k ≠ 0)
    (hf : ∀ (g : S.group) (X : Fin k → S.NormedLieAlgebra), f (fun i ↦ S.Ad g (X i)) = f X)
    (hA : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) :
    S.characteristicNumber ⊤ e f A μ = 0 := by
  have : FiniteDimensional ℝ E := e.toBasis.finiteDimensional_of_finite
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [← characteristicNumber_symmetrize]
  obtain ⟨T, hT, hTc, hdT⟩ := exists_extDeriv_eq_bilinearWedgePow (S := S)
    (f := symmetrize ℝ (Fin (k + 1)) S.NormedLieAlgebra ℝ f)
    (ContinuousMultilinearMap.mem_symmetric.2 f.symmetrize_apply_comp_perm) (fun g X => by
      simp only [ContinuousMultilinearMap.symmetrize_apply]
      exact congrArg _ (Finset.sum_congr rfl fun σ _ => hf g (X ∘ σ))) hA hc
  have hcurv : S.HasCurvatureOn ⊤ A (fun x => S.curvatureOfFDeriv (A x) (fderiv ℝ A x)) μ :=
    ContDiffOn.hasCurvatureOn (hA.of_le (by simp)).contDiffOn
  have h0 := (Module.Basis.integral_extDeriv_eq_zero (n := 2 * k + 1) e.toBasis
    (hT.of_le (by simp)) hTc).2
  rw [hcurv.characteristicNumber_eq, Measure.restrict_coe_opens_top,
    Measure.isAddLeftInvariant_eq_smul μ e.toBasis.addHaar, integral_smul_nnreal_measure]
  simp only [← hdT]
  rw [← e.coe_toBasis]
  exact (congrArg _ h0).trans (smul_zero _)

/-! ### Potentials in `\dot W^{1,k}` -/

/-- **Approximation of characteristic numbers.** On a space of dimension `2k`, a global potential
`A ∈ L^{2k}` with a weak derivative in `L^k` has a sequence of test functions `φⱼ` with
`χ_f(φⱼ) → χ_f(A)` for every `k`-linear form `f`. -/
theorem exists_seq_tendsto_characteristicNumber_of_memD1p (hA : MemD1p (2 * k) k ⊤ A μ) :
    ∃ φ : ℕ → 𝓓(⊤, E →L[ℝ] S.NormedLieAlgebra), ∀ f : S.NormedLieAlgebra [×k]→L[ℝ] ℝ,
      Tendsto (fun j => S.characteristicNumber ⊤ e f (φ j) μ) atTop
        (𝓝 (S.characteristicNumber ⊤ e f A μ)) := by
  have : FiniteDimensional ℝ E := e.toBasis.finiteDimensional_of_finite
  have hE : finrank ℝ E = 2 * k := by simp [finrank_eq_card_basis e.toBasis]
  rcases eq_or_ne k 0 with rfl | hk
  · have : Subsingleton E := finrank_zero_iff.1 hE
    refine ⟨0, fun f => ?_⟩
    have hA0 : A = ⇑(0 : 𝓓(⊤, E →L[ℝ] S.NormedLieAlgebra)) :=
      funext fun x => ContinuousLinearMap.ext fun v => by simp [Subsingleton.elim v 0]
    rw [hA0]
    exact tendsto_const_nhds
  have hk1 : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have : Fact ((1 : ℝ≥0∞) ≤ k) := ⟨hk1⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2 * k) := ⟨hk1.trans (le_mul_of_one_le_left' one_le_two)⟩
  have hexp : (2 * k : ℝ≥0∞)⁻¹ + (2 * k : ℝ≥0∞)⁻¹ = (k : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have : ENNReal.HolderTriple (2 * k) (2 * k) k := ⟨hexp⟩
  obtain ⟨hA', D, hD, hDk⟩ := memD1p_top_iff.1 hA
  obtain ⟨φ, hφ, hφD⟩ := hA.exists_seq_tendsto_eLpNorm_sub
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top k))
    (by rw [hE]; push_cast; exact hexp) hD
  have hφ1 (j : ℕ) : ContDiff ℝ 1 (φ j) := (φ j).contDiff.of_le (by simp)
  have hlim := tendsto_eLpNorm_curvatureOfFDeriv_sub (S := S) hk1 hA' hDk.aestronglyMeasurable
    (fun j => (hφ1 j).continuous.aestronglyMeasurable)
    (fun j => ((hφ1 j).continuous_fderiv one_ne_zero).aestronglyMeasurable) hφ hφD
  refine ⟨φ, fun f => hD.hasCurvatureOn.tendsto_characteristicNumber
    (G := fun j x => S.curvatureOfFDeriv (φ j x) (fderiv ℝ (φ j) x))
    (.of_forall fun j => ContDiffOn.hasCurvatureOn (hφ1 j).contDiffOn) ?_ ?_⟩
  · rw [Measure.restrict_coe_opens_top]
    exact memLp_curvatureOfFDeriv hA' hDk
  · rw [Measure.restrict_coe_opens_top]
    exact hlim

/-- **Characteristic numbers vanish on `\dot W^{1,k}(ℝ^{2k})`**: let `f` be an `Ad(G)`-invariant
`k`-linear form with `k > 0`. A global potential `A ∈ L^{2k}` with a weak derivative in `L^k` has
`χ_f(A) = ∫ f(F ∧ ⋯ ∧ F) = 0`. For `k = 0` the characteristic number is `f 0` times the mass of the
point `E`. -/
theorem characteristicNumber_eq_zero_of_memD1p (hk : k ≠ 0)
    (hf : ∀ (g : S.group) (X : Fin k → S.NormedLieAlgebra), f (fun i ↦ S.Ad g (X i)) = f X)
    (hA : MemD1p (2 * k) k ⊤ A μ) : S.characteristicNumber ⊤ e f A μ = 0 := by
  obtain ⟨φ, hφ⟩ := exists_seq_tendsto_characteristicNumber_of_memD1p (e := e) hA
  refine tendsto_nhds_unique (hφ f) (tendsto_const_nhds.congr fun j => ?_)
  exact (characteristicNumber_eq_zero_of_contDiff_infty hk hf ((φ j).contDiff.of_le (by simp))
    (φ j).hasCompactSupport).symm

/-- A global potential of class `C¹` with compact support on a space of dimension `2k > 0` has
characteristic number `χ_f(A) = 0`, for every `Ad(G)`-invariant `k`-linear form `f`. -/
theorem characteristicNumber_eq_zero_of_hasCompactSupport (hk : k ≠ 0)
    (hf : ∀ (g : S.group) (X : Fin k → S.NormedLieAlgebra), f (fun i ↦ S.Ad g (X i)) = f X)
    (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A) : S.characteristicNumber ⊤ e f A μ = 0 :=
  have : FiniteDimensional ℝ E := e.toBasis.finiteDimensional_of_finite
  characteristicNumber_eq_zero_of_memD1p hk hf (hA.memD1p hc)

/-- **The characteristic number vanishes on `\dot H¹(ℝ⁴)`**: a global potential `A ∈ L⁴` with a weak
derivative in `L²` has `χ(A) = -∫ ⟨F ∧ F⟩ = 0`. -/
theorem characteristicNumber_negInner_eq_zero_of_memD1p {e : OrthonormalBasis (Fin 4) ℝ E}
    (hA : MemD1p 4 2 ⊤ A μ) : S.characteristicNumber (k := 2) ⊤ e S.negInner A μ = 0 := by
  refine characteristicNumber_eq_zero_of_memD1p two_ne_zero S.negInner_Ad ?_
  have h4 : (2 * (2 : ℕ) : ℝ≥0∞) = 4 := by norm_num
  rwa [h4, Nat.cast_ofNat]

end CompactMatrixStructureGroup

end TauCeti
