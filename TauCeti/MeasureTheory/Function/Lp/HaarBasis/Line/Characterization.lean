/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Convergence
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Affine
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.UnitInterval
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.PaleyWalsh
import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# The exact unconditional Haar constant on shifted grids

On every compatible dyadic grid of the line, finite phase bounds for the cancellative
Haar projections have exactly the admissible constants of the Paley–Walsh cube tests.
For `1 < p < ∞`, the projection family is therefore unconditional exactly when the
UMD constant is finite, and its bilinear multiplier map has extended norm equal to
that constant.

The converse uses only cancellative Haar polynomials on the unit interval. Extend such
a polynomial by zero and translate it into a root cell of the chosen grid. Compatibility
identifies its descendants with the standard dyadic cells, so no change of constant is
needed. The multiplier and unconditionality constructions are those of
`TauCeti.ProjectionFamily`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, Theorem 4.2.13, pp. 287–290.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace TauCeti.UMD

open TauCeti.unitInterval

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

private theorem standard_gridPiece_phase_bound {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    (h : ∀ (s : Finset (ℤ × ℤ)) (f : Lp E p (volume : Measure ℝ)) (a : ℤ × ℤ → 𝕜),
      (∀ i, ‖a i‖ = 1) →
      ‖∑ i ∈ s, a i • (gridHaarProjectionFamily 𝕜 E p hb).component i f‖ ≤
        C * ‖(gridHaarProjectionFamily 𝕜 E p hb).partialSum s f‖)
    (s : Finset (ℕ × ℕ)) {f : ℝ → E} (hf : MemLp f p volume)
    (a : ℕ × ℕ → 𝕜) (ha : ∀ i, ‖a i‖ = 1) :
    eLpNorm (fun x ↦ ∑ i ∈ s, a i •
      gridPiece (fun _ ↦ 0) ((i.1 : ℤ), (i.2 : ℤ)) f x) p volume ≤
      C * eLpNorm (fun x ↦ ∑ i ∈ s,
        gridPiece (fun _ ↦ 0) ((i.1 : ℤ), (i.2 : ℤ)) f x) p volume := by
  classical
  let g : ℝ → E := fun x ↦ f (x + -b 0)
  have hg : MemLp g p volume := hf.comp_measurePreserving
    (measurePreserving_add_right volume (-b 0))
  let F := hg.toLp g
  have hFg : (F : ℝ → E) =ᵐ[volume] g := hg.coeFn_toLp
  let i (j : ℕ × ℕ) : ℤ × ℤ :=
    (j.1, dyadicGridIndex b j.1 (b 0) + j.2)
  have hi : Function.Injective i := by
    intro j k h
    have h₁ : j.1 = k.1 := by
      have hfst : (j.1 : ℤ) = k.1 := congrArg Prod.fst h
      exact_mod_cast hfst
    have h₂ : j.2 = k.2 := by
      have := congrArg Prod.snd h
      simp only [i, h₁, add_right_inj] at this
      exact_mod_cast this
    exact Prod.ext h₁ h₂
  let c (j : ℤ × ℤ) := a (j.1.toNat, (j.2 - dyadicGridIndex b j.1 (b 0)).toNat)
  have hc (j : ℕ × ℕ) : c (i j) = a j := by simp [c, i]
  have ht := ENNReal.ofReal_le_ofReal (h (s.image i) F c (fun j ↦ ha _))
  simp only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ofReal_norm, Lp.eNorm_def] at ht
  rw [eLpNorm_congr_ae (gridHaarProjectionFamily_sum_smul_component_ae_eq hb _ F c),
    eLpNorm_congr_ae (gridHaarProjectionFamily_partialSum_ae_eq (𝕜 := 𝕜) hb _ F)] at ht
  simp only [gridPiece_congr_ae hFg, Finset.sum_image hi.injOn, hc] at ht
  have hgcomp : (fun t ↦ g (b 0 + t)) = f := by
    funext t
    dsimp only [g]
    congr 1
    ring
  have he (j : ℕ × ℕ) (x : ℝ) :
      gridPiece (fun _ ↦ 0) ((j.1 : ℤ), (j.2 : ℤ)) f x =
        gridPiece b (i j) g (b 0 + x) := by
    simpa only [dyadicGridPoint_def, Int.cast_zero, zero_mul, add_zero,
      neg_zero, zpow_zero, one_mul, zero_add, hgcomp] using
      hb.gridPiece_comp_root g 0 0 j.1 j.2 x
  have ht' := (Measure.eLpNorm_comp_add_smul_le_iff volume
    (fun x ↦ ∑ j ∈ s, a j • gridPiece b (i j) g x)
    (fun x ↦ ∑ j ∈ s, gridPiece b (i j) g x) (b 0) (r := 1) (by norm_num) p C).mpr ht
  simpa only [smul_eq_mul, one_mul, ← he] using ht'

omit [CompleteSpace E] [Fact (1 ≤ p)] in
private theorem exists_line_haar_polynomial (s : Finset ℕ) (v : ℕ → E) :
    ∃ f : ℝ → E, MemLp f p volume ∧
      ∀ x : I, f x = ∑ n ∈ s, haarFun n x • v n := by
  classical
  let P : I → E := fun x ↦ ∑ n ∈ s, haarFun n x • v n
  let f := Function.extend (Subtype.val : I → ℝ) P (fun _ ↦ 0)
  have he (x : I) : f x = P x := Subtype.val_injective.extend_apply _ _ x
  have hz : f =ᵐ[volume.restrict (Icc 0 1)ᶜ] 0 := by
    apply ae_restrict_of_forall_mem measurableSet_Icc.compl
    intro x hx
    exact Function.extend_apply' _ _ _ (by rintro ⟨y, rfl⟩; exact hx y.property)
  refine ⟨f, ?_, he⟩
  rw [memLp_iff_comap_subtypeVal_of_ae_eq_zero measurableSet_Icc hz,
    ← _root_.unitInterval.volume_def]
  simpa only [he, P, Finset.sum_fn, Pi.smul_apply'] using (memLp_finsetSum s fun n _ ↦
    (memLp_haarFun ∞ n).smul (memLp_const (p := p) (v n)))

omit [Fact (1 ≤ p)] in
private theorem cubeBound_of_standard_gridPiece_phase_bound
    (h : ∀ (s : Finset (ℕ × ℕ)) (f : ℝ → E), MemLp f p volume →
      ∀ a : ℕ × ℕ → 𝕜, (∀ i, ‖a i‖ = 1) →
      eLpNorm (fun x ↦ ∑ i ∈ s, a i •
        gridPiece (fun _ ↦ 0) ((i.1 : ℤ), (i.2 : ℤ)) f x) p volume ≤
        C * eLpNorm (fun x ↦ ∑ i ∈ s,
          gridPiece (fun _ ↦ 0) ((i.1 : ℤ), (i.2 : ℤ)) f x) p volume) :
    CubeBound 𝕜 E p C := by
  classical
  apply cubeBound_of_haar_multiplier_bound
  intro s hs v a ha
  obtain ⟨f, hf, he⟩ := exists_line_haar_polynomial (p := p) s v
  let q (n : ℕ) := (Nat.log 2 n, n - 2 ^ Nat.log 2 n)
  have hq (n : ℕ) (hn : n ∈ s) : 2 ^ (q n).1 + (q n).2 = n ∧ (q n).2 < 2 ^ (q n).1 := by
    have hlo := Nat.pow_log_le_self 2 (hs n hn).ne'
    have hhi := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    dsimp only [q]
    rw [pow_succ] at hhi
    omega
  have hqi : Set.InjOn q s := fun n hn m hm hnm ↦ by
    have := congrArg (fun j : ℕ × ℕ ↦ 2 ^ j.1 + j.2) hnm
    simpa only [(hq n hn).1, (hq m hm).1] using this
  have hcoeff (n : ℕ) (hn : n ∈ s) : haarCoeff (fun x : I ↦ f x) n = v n := by
    rw [show (fun x : I ↦ f x) = (fun x ↦ ∑ j ∈ s, haarFun j x • v j) from funext he]
    exact haarCoeff_finsetSum_haarFun_smul s v hn
  let c (j : ℕ × ℕ) : 𝕜 := if 2 ^ j.1 + j.2 ∈ s then a (2 ^ j.1 + j.2) else 1
  have hc (j : ℕ × ℕ) : ‖c j‖ = 1 := by
    dsimp only [c]
    split_ifs with hj <;> simp [ha, hj]
  have hnorm (d : ℕ × ℕ → 𝕜) :
      eLpNorm (fun x ↦ ∑ j ∈ s.image q, d j •
        gridPiece (fun _ ↦ 0) ((j.1 : ℤ), (j.2 : ℤ)) f x) p volume =
        eLpNorm (fun x : I ↦ ∑ n ∈ s, haarFun n x • (d (q n) • v n)) p volume := by
    rw [eLpNorm_sum_smul_gridPiece_eq_eLpNorm_sum_haarFun_smul _
      (by rintro j hj; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj; exact (hq n hn).2)]
    congr 1
    funext x
    rw [Finset.sum_image hqi]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [(hq n hn).1, hcoeff n hn]
  have ht := h (s.image q) f hf c hc
  have hplain := hnorm (fun _ ↦ 1)
  simp only [one_smul] at hplain
  rw [hnorm c, hplain] at ht
  convert ht using 1
  congr 1
  funext x
  exact Finset.sum_congr rfl fun n hn ↦ by simp only [c, (hq n hn).1, ite_eq_left hn]

/-- Finite phase bounds on any one compatible grid of the line have exactly the
same admissible constants as the Paley–Walsh cube tests. The denominator is the
unweighted sum over the same finite selection of cancellative projections. -/
theorem cubeBound_iff_gridHaarProjectionFamily_phase_bound (hp : p ≠ ∞)
    {b : ℤ → ℝ} (hb : IsDyadicOffset b) :
    CubeBound 𝕜 E p C ↔
      ∀ (s : Finset (ℤ × ℤ)) (f : Lp E p (volume : Measure ℝ)) (a : ℤ × ℤ → 𝕜),
        (∀ i, ‖a i‖ = 1) →
        ‖∑ i ∈ s, a i • (gridHaarProjectionFamily 𝕜 E p hb).component i f‖ ≤
          C * ‖(gridHaarProjectionFamily 𝕜 E p hb).partialSum s f‖ := by
  constructor
  · intro hC s f a ha
    let D := gridHaarProjectionFamily 𝕜 E p hb
    have ht := (∑ i ∈ s, a i • gridHaarProjection 𝕜 E p b i).le_of_opNorm_le
      (hC.norm_sum_smul_gridHaarProjection_le hp hb s a zero_le_one
        (fun i _ ↦ (ha i).le)) (D.partialSum s f)
    simp only [mul_one, sum_apply, smul_apply, ← gridHaarProjectionFamily_component hb] at ht
    rw [← D.sum_smul_component_partialSum s a f]
    exact ht
  · intro h
    apply cubeBound_of_standard_gridPiece_phase_bound
    exact fun s f hf a ha ↦ standard_gridPiece_phase_bound hb h s hf a ha

/-- For `1 < p < ∞`, the cancellative Haar projections of any compatible shifted grid
form an unconditional decomposition exactly when the fibre has finite UMD constant. -/
theorem beta_ne_top_iff_gridHaarProjectionFamily_unconditional (hp1 : 1 < p) (hp : p ≠ ∞)
    {b : ℤ → ℝ} (hb : IsDyadicOffset b) :
    beta 𝕜 E p ≠ ∞ ↔ (gridHaarProjectionFamily 𝕜 E p hb).Unconditional := by
  constructor
  · exact fun h ↦ (cubeBound_beta_toNNReal h).gridHaarProjectionFamily_unconditional hp1 hp hb
  · intro h
    obtain ⟨_, C, hC⟩ :=
      (gridHaarProjectionFamily 𝕜 E p hb).unconditional_iff_dense_and_phase_bound.mp h
    exact beta_ne_top_iff.mpr
      ⟨C, (cubeBound_iff_gridHaarProjectionFamily_phase_bound hp hb).mpr hC⟩

/-- The norm of the bounded Haar multiplier map on a compatible grid and the cube
tests have exactly the same admissible constants, including on the zero fibre. -/
theorem cubeBound_iff_norm_gridHaarProjectionFamily_multiplier_le (hp : p ≠ ∞)
    {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    (hD : (gridHaarProjectionFamily 𝕜 E p hb).Unconditional) :
    CubeBound 𝕜 E p C ↔ ‖hD.multiplier‖ ≤ C :=
  (cubeBound_iff_gridHaarProjectionFamily_phase_bound hp hb).trans
    hD.norm_multiplier_le_iff_phase_bound.symm

/-- The extended operator norm of the bilinear Haar multiplier map on any compatible
grid of the line equals the optimal UMD cube constant. -/
theorem enorm_gridHaarProjectionFamily_multiplier (hp : p ≠ ∞)
    {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    (hD : (gridHaarProjectionFamily 𝕜 E p hb).Unconditional) :
    ‖hD.multiplier‖ₑ = beta 𝕜 E p := by
  apply le_antisymm
  · rw [le_beta_iff]
    intro C hC
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_coe.mpr
      ((cubeBound_iff_norm_gridHaarProjectionFamily_multiplier_le hp hb hD).mp hC)
  · have hC : CubeBound 𝕜 E p ‖hD.multiplier‖₊ :=
      (cubeBound_iff_norm_gridHaarProjectionFamily_multiplier_le hp hb hD).mpr le_rfl
    simpa only [eNorm_eq_nnNorm] using hC.beta_le

end TauCeti.UMD
