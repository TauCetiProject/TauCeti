/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Moments
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang
public import TauCeti.NumericalAnalysis.FiniteElement.TraceEstimate
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Scaled bounds for polynomial moments on shape-regular cells

The Scott–Zhang degrees of freedom replace the value at a node `a` by a moment `∫_F g u` over a
cell or facet `F` containing `a`, where the weight `g` is a polynomial of degree at most `k` that
reproduces evaluation at `a` on such polynomials. Their stability, and with it the stability and
approximation estimates of the Scott–Zhang operator, rests on the size of these moments on
shape-regular cells. This file proves it for every reproducing weight, without fixing a choice of
weight:

* `Affine.Simplex.exists_sq_le_mul_setIntegral_sq`: on a closed `m`-simplex, `q(x)² ≤ C ∫ q²` for
  polynomials `q` of degree at most `k`, with `m`-dimensional Hausdorff measure;
* `Affine.Simplex.exists_abs_le_div_pow_of_forall_setIntegral_mul_eq`: if `F = F_K(S)` is the image
  of a fixed `m`-simplex `S` under the cell map of a cell with `h_K ≤ σ ρ_K`, a reproducing weight
  satisfies `|g| ≤ C h_K⁻ᵐ` on `F`;
* `Affine.Simplex.exists_abs_setIntegral_mul_le`: consequently
  `|∫_F g w| ≤ C h_K^(-m/p) ‖w‖_{Lᵖ(F)}`;
* `TauCeti.exists_abs_setIntegral_mul_facetTrace_le` and
  `TauCeti.exists_abs_setIntegral_cellOpen_mul_le`: the facet moments of traces and the cell
  moments are bounded by `C h_K^(-d/p) (‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)})` in dimension `d`;
* `TauCeti.SimplicialMesh.exists_abs_le_of_isScottZhangNodeFunctional`: hence every Scott–Zhang
  nodal functional of a mesh with shape-regular cells obeys this bound on a cell containing its
  node.

The weight bound uses `g` itself as a test polynomial. Writing `ĝ = g ∘ F_K` and `M = max |ĝ|` on
`S`, the reference estimate gives `M² ≤ C ∫_S ĝ²`, the cell map changes the `L²` norm by at most
`‖J_K⁻¹‖ᵐ` because it is `‖J_K⁻¹‖`-antilipschitz, and reproduction gives `∫_F g² = g(a) / c ≤ M / c`
for the measure `c μH[m]`. Hence `M ≤ C ‖J_K⁻¹‖ᵐ / c`, and `‖J_K⁻¹‖ ≲ h_K⁻¹` under shape
regularity.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 4.8.
-/

public section

noncomputable section

open Affine MeasureTheory Set Metric TauCeti
open scoped ENNReal NNReal

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- On a closed simplex of dimension `m`, the square of the value of a polynomial of degree at
most `k` at any point is bounded by a constant multiple of its squared `L²` norm for
`m`-dimensional Hausdorff measure. -/
theorem exists_sq_le_mul_setIntegral_sq (S : Simplex ℝ (EuclideanSpace ℝ ι) m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ polynomialsDegLE ι k, ∀ x ∈ S.closedInterior,
      q x ^ 2 ≤ C * ∫ y in S.closedInterior, q y ^ 2 ∂μH[(m : ℝ)] := by
  set s := S.closedInterior
  have : CompactSpace s := isCompact_iff_compactSpace.mp S.isCompact_closedInterior
  let V := polynomialsDegLE ι k
  have hmem (q : V) : MemLp (q : EuclideanSpace ℝ ι → ℝ) 2 (μH[(m : ℝ)].restrict s) :=
    S.memLp_hausdorffMeasure_of_mem_polynomialsDegLE q.property 2
  have hcont (q : V) : Continuous (q : EuclideanSpace ℝ ι → ℝ) :=
    (contDiff_of_mem_polynomialsDegLE (n := 0) q.property).continuous
  -- Both `q ↦ q|_s` (sup norm) and `q ↦ q` in `L²(μ)` are linear, and the second one only kills
  -- polynomials vanishing on `s`, so it dominates the first on the finite-dimensional space `V`.
  let D : V →ₗ[ℝ] Lp ℝ 2 (μH[(m : ℝ)].restrict s) :=
    { toFun q := (hmem q).toLp q
      map_add' q r := MemLp.toLp_add (hmem q) (hmem r)
      map_smul' c q := MemLp.toLp_const_smul c (hmem q) }
  let L : V →ₗ[ℝ] C(s, ℝ) :=
    { toFun q := ⟨fun x ↦ (q : EuclideanSpace ℝ ι → ℝ) x, (hcont q).comp continuous_subtypeVal⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hker : ⊤ ⊓ LinearMap.ker D ≤ LinearMap.ker L := by
    intro q hq
    rw [Submodule.mem_inf, LinearMap.mem_ker] at hq
    have hae : (q : EuclideanSpace ℝ ι → ℝ) =ᵐ[μH[(m : ℝ)].restrict s] 0 :=
      (hmem q).coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 hq.2)
    have heq := S.eqOn_closedInterior_of_ae_eq_hausdorffMeasure (hcont q).continuousOn
      continuousOn_const hae
    rw [LinearMap.mem_ker]
    ext x
    exact heq x.property
  obtain ⟨C, hC⟩ := L.exists_norm_le_mul_norm_of_inf_ker_le hker
  refine ⟨C ^ 2, sq_nonneg C, fun q hq x hx ↦ ?_⟩
  have h₁ : |q x| ≤ ‖L ⟨q, hq⟩‖ := (L ⟨q, hq⟩).norm_coe_le_norm ⟨x, hx⟩
  have h₂ : ‖D ⟨q, hq⟩‖ ^ 2 = ∫ y in s, q y ^ 2 ∂μH[(m : ℝ)] := by
    -- `D` is defined by `MemLp.toLp`.
    rw [show D ⟨q, hq⟩ = (hmem ⟨q, hq⟩).toLp q from rfl, Lp.norm_toLp,
      (hmem ⟨q, hq⟩).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun y ↦ sq_nonneg (q y))]
    norm_num
  have h₃ := hC ⟨q, hq⟩ trivial
  calc q x ^ 2 = |q x| ^ 2 := (sq_abs _).symm
    _ ≤ (C * ‖D ⟨q, hq⟩‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h₁.trans h₃) 2
    _ = C ^ 2 * ∫ y in s, q y ^ 2 ∂μH[(m : ℝ)] := by rw [mul_pow, h₂]

/-- Composition with the cell map enlarges the `L²` norm for `m`-dimensional Hausdorff measure by
at most `‖J_K⁻¹‖ᵐ`: `∫_s (g ∘ F_K)² ≤ ‖J_K⁻¹‖ᵐ ∫_{F_K(s)} g²`. -/
private theorem setIntegral_sq_comp_cellMap_le {d : ℕ} (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (s : Set (EuclideanSpace ℝ (Fin d))) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : MemLp g 2 (μH[(m : ℝ)].restrict (K.cellMap '' s))) :
    ∫ z in s, (g ∘ K.cellMap) z ^ 2 ∂μH[(m : ℝ)] ≤
      ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m *
        ∫ z in K.cellMap '' s, g z ^ 2 ∂μH[(m : ℝ)] := by
  have hFc : Continuous K.cellMap := K.cellMap.continuous_of_finiteDimensional
  have hmap := (K.antilipschitzWith_cellMap.domRestrict s).map_restrict_hausdorffMeasure_le
    hFc.aemeasurable (d := m) m.cast_nonneg
  rw [show ∫ z in s, (g ∘ K.cellMap) z ^ 2 ∂μH[(m : ℝ)] =
      ∫ z, g z ^ 2 ∂((μH[(m : ℝ)].restrict s).map K.cellMap) from
    (integral_map hFc.aemeasurable ((hT.aestronglyMeasurable.mono_ac
      (Measure.absolutelyContinuous_of_le_smul hmap)).pow 2)).symm]
  refine (integral_mono_measure hmap (ae_of_all _ fun z ↦ sq_nonneg (g z))
    ((MemLp.integrable_sq hT).smul_measure (by simp))).trans_eq ?_
  rw [integral_smul_measure]
  simp

/-- **The weight bound on one cell.** If `q(x)² ≤ C₀ ∫_S q²` on the `m`-simplex `S` for polynomials
`q` of degree at most `k`, then every polynomial weight `g` of degree at most `k` reproducing
evaluation at a point of `F_K(S)` for `c μH[m]` on `F_K(S)` satisfies `|g| ≤ C₀ c⁻¹ ‖J_K⁻¹‖ᵐ` on
`F_K(S)`. -/
private theorem abs_le_mul_norm_cellJacobian_symm_pow {d k : ℕ}
    (S : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) {C₀ : ℝ}
    (hS : ∀ q ∈ polynomialsDegLE (Fin d) k, ∀ x ∈ S.closedInterior,
      q x ^ 2 ≤ C₀ * ∫ y in S.closedInterior, q y ^ 2 ∂μH[(m : ℝ)])
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {c : ℝ≥0} {a : EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (ha : a ∈ S.closedInterior)
    (hg : g ∈ polynomialsDegLE (Fin d) k)
    (hrep : ∀ f ∈ polynomialsDegLE (Fin d) k,
      ∫ x in K.cellMap '' S.closedInterior, g x * f x ∂(c • μH[(m : ℝ)]) = f (K.cellMap a))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.closedInterior) :
    |g (K.cellMap x)| ≤
      C₀ * (c : ℝ)⁻¹ *
        ‖(K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m := by
  -- Testing `hS` with the constant `1` shows `0 ≤ C₀`.
  have hC₀ : 0 ≤ C₀ := by
    have h := hS _ (const_mem_polynomialsDegLE (ι := Fin d) k 1) x hx
    simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one] at h
    nlinarith [measureReal_nonneg (μ := μH[(m : ℝ)]) (s := S.closedInterior)]
  set s := S.closedInterior
  set T := K.cellMap '' s
  set J := (K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hgc : Continuous g := (contDiff_of_mem_polynomialsDegLE (n := 0) hg).continuous
  have hFc : Continuous K.cellMap := K.cellMap.continuous_of_finiteDimensional
  have hĝ : g ∘ K.cellMap ∈ polynomialsDegLE (Fin d) k := comp_affineMap_mem_polynomialsDegLE hg _
  have hT : MemLp g 2 (μH[(m : ℝ)].restrict T) := by
    have h := (S.map K.cellMap K.cellMap_injective).memLp_hausdorffMeasure_of_mem_polynomialsDegLE
      hg 2
    rwa [closedInterior_map] at h
  -- `M` is the maximum of `|g|` on `T = F_K(S)`, attained at `F_K y`.
  obtain ⟨y, hy, hmax⟩ := S.isCompact_closedInterior.exists_isMaxOn ⟨a, ha⟩
    (continuous_abs.comp (hgc.comp hFc)).continuousOn
  set M := |g (K.cellMap y)|
  have hle {z} (hz : z ∈ s) : |g (K.cellMap z)| ≤ M := hmax hz
  -- The reproducing property with `f = g` gives `∫_T g² dμH = g a / c`.
  have hc : c ≠ 0 := by
    rintro rfl
    simpa using hrep _ (const_mem_polynomialsDegLE (ι := Fin d) k 1)
  have hsq : ∫ z in T, g z ^ 2 ∂μH[(m : ℝ)] = (c : ℝ)⁻¹ * g (K.cellMap a) := by
    have h := hrep g hg
    simp only [Measure.restrict_smul, integral_smul_nnreal_measure, ← sq] at h
    rw [← h, NNReal.smul_def, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hc), one_mul]
  -- Transport to `S`: `F_K` is `‖J_K⁻¹‖`-antilipschitz, which costs a factor `‖J_K⁻¹‖ᵐ`.
  have htransfer := K.setIntegral_sq_comp_cellMap_le s hT
  have hM : M ≤ C₀ * (c : ℝ)⁻¹ * ‖J‖ ^ m := by
    have _ : 0 ≤ M := abs_nonneg _
    have hga : g (K.cellMap a) ≤ M := (le_abs_self _).trans (hle ha)
    have h := calc M ^ 2 = (g ∘ K.cellMap) y ^ 2 := sq_abs _
      _ ≤ C₀ * ∫ z in s, (g ∘ K.cellMap) z ^ 2 ∂μH[(m : ℝ)] := hS _ hĝ y hy
      _ ≤ C₀ * (‖J‖ ^ m * ((c : ℝ)⁻¹ * g (K.cellMap a))) := by
          rw [← hsq]; gcongr
      _ ≤ C₀ * (‖J‖ ^ m * ((c : ℝ)⁻¹ * M)) := by gcongr
    nlinarith [mul_nonneg (mul_nonneg hC₀ (inv_nonneg.2 c.coe_nonneg))
      (pow_nonneg (norm_nonneg J) m)]
  exact (hle hx).trans hM

variable {d : ℕ} [NeZero d]

/-- **Scaling of reproducing weights.** Fix an `m`-simplex `S` of `ℝᵈ`, a degree `k`, a scalar
`c` and `σ`. There is `C ≥ 0` such that for every `d`-simplex `K` of `ℝᵈ` with
`h_K ≤ σ ρ_K`, every point `a` of the image `F_K(S)` of `S` under the cell map, and every
polynomial weight `g` of degree at most `k` reproducing evaluation at `a` on polynomials of
degree at most `k` for `c` times `m`-dimensional Hausdorff measure on `F_K(S)`, we have
`|g x| ≤ C / h_Kᵐ` on `F_K(S)`. For `c = 0` no weight is reproducing. With `S` a face of the
reference simplex, `F_K(S)` is the corresponding face of `K`. -/
theorem exists_abs_le_div_pow_of_forall_setIntegral_mul_eq
    (S : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ) (c : ℝ≥0) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball →
      ∀ {a : EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ},
        a ∈ K.cellMap '' S.closedInterior → g ∈ polynomialsDegLE (Fin d) k →
        (∀ f ∈ polynomialsDegLE (Fin d) k,
          ∫ x in K.cellMap '' S.closedInterior, g x * f x ∂(c • μH[(m : ℝ)]) = f a) →
        ∀ x ∈ K.cellMap '' S.closedInterior, |g x| ≤ C / K.cellDiam ^ m := by
  obtain ⟨C₀, hC₀, hS⟩ := S.exists_sq_le_mul_setIntegral_sq k
  set b := 4 * diam (fullSimplex d) * |σ|
  refine ⟨C₀ * (c : ℝ)⁻¹ * b ^ m, by positivity, ?_⟩
  rintro K hK _ g ⟨a, ha, rfl⟩ hg hrep _ ⟨x, hx, rfl⟩
  set J := (K.cellJacobian.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hh := K.cellDiam_pos
  have hJ : ‖J‖ ≤ b / K.cellDiam :=
    (K.norm_cellJacobian_symm_le_of_cellDiam_le hK).trans (by
      gcongr
      exact mul_le_mul_of_nonneg_left (le_abs_self σ)
        (by positivity [diam_nonneg (s := fullSimplex d)]))
  calc |g (K.cellMap x)| ≤ C₀ * (c : ℝ)⁻¹ * ‖J‖ ^ m :=
        S.abs_le_mul_norm_cellJacobian_symm_pow hS K ha hg hrep hx
    _ ≤ C₀ * (c : ℝ)⁻¹ * (b / K.cellDiam) ^ m := by gcongr
    _ = C₀ * (c : ℝ)⁻¹ * b ^ m / K.cellDiam ^ m := by rw [div_pow, mul_div_assoc]

/-- On a finite measure, a function bounded by `B` integrates against `w ∈ Lᵖ(ν)`, `1 ≤ p`, to at
most `B ν(X)^(1 - 1/p) ‖w‖_{Lᵖ(ν)}`. -/
private theorem abs_integral_mul_le_of_ae_abs_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g w : X → ℝ} {B : ℝ}
    (hg : ∀ᵐ x ∂ν, |g x| ≤ B) (hw : MemLp w p ν) :
    |∫ x, g x * w x ∂ν| ≤
      B * (ν univ).toReal ^ (1 - (1 / p).toReal) * (eLpNorm w p ν).toReal := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  have : (ae ν).NeBot := ae_neBot.2 hν
  have hB : 0 ≤ B := (abs_nonneg _).trans hg.exists.choose_spec
  have ht : (1 / p).toReal ≤ 1 := by
    simpa using ENNReal.toReal_inv_sub_toReal_inv_le_one (Fact.out : 1 ≤ p) ⊤
  have key : ‖∫ x, g x * w x ∂ν‖ₑ ≤
      ENNReal.ofReal B * (eLpNorm w p ν * ν univ ^ (1 - (1 / p).toReal)) := calc
    _ ≤ ∫⁻ x, ‖g x * w x‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, ENNReal.ofReal B * ‖w x‖ₑ ∂ν := by
        refine lintegral_mono_ae (hg.mono fun x hx ↦ ?_)
        rw [eNorm_mul, ← ofReal_norm (g x), Real.norm_eq_abs]
        gcongr
    _ = ENNReal.ofReal B * eLpNorm w 1 ν := by
        rw [eLpNorm_one_eq_lintegral_eNorm hw.aestronglyMeasurable,
          lintegral_const_mul'' _ hw.aestronglyMeasurable.eNorm]
    _ ≤ _ := by
        gcongr
        simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
          hw.aestronglyMeasurable
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hw.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 ht) (measure_ne_top ν univ)))) key
  rwa [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hB, ← ENNReal.toReal_rpow, mul_comm (eLpNorm w p ν).toReal,
    ← mul_assoc] at this

/-- **Scaling of polynomial moments.** Fix an `m`-simplex `S` of `ℝᵈ`, a degree `k`, a scalar
`c`, an exponent `1 ≤ p ≤ ∞` and `σ`. There is `C ≥ 0` such that for every `d`-simplex `K` of
`ℝᵈ` with `h_K ≤ σ ρ_K` and every polynomial weight `g` of degree at most `k` reproducing evaluation
at a point of `F_K(S)` on polynomials of degree at most `k` for `ν = c μH[m]` on `F_K(S)`, the
moment of every `w ∈ Lᵖ(ν, F_K(S))` satisfies
`|∫_{F_K(S)} g w dν| ≤ C h_K^(-m/p) ‖w‖_{Lᵖ(ν, F_K(S))}`. -/
theorem exists_abs_setIntegral_mul_le (S : Simplex ℝ (EuclideanSpace ℝ (Fin d)) m) (k : ℕ)
    (c : ℝ≥0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball →
      ∀ {a : EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ},
        a ∈ K.cellMap '' S.closedInterior → g ∈ polynomialsDegLE (Fin d) k →
        (∀ f ∈ polynomialsDegLE (Fin d) k,
          ∫ x in K.cellMap '' S.closedInterior, g x * f x ∂(c • μH[(m : ℝ)]) = f a) →
        ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ},
          MemLp w p ((c • μH[(m : ℝ)]).restrict (K.cellMap '' S.closedInterior)) →
          |∫ x in K.cellMap '' S.closedInterior, g x * w x ∂(c • μH[(m : ℝ)])| ≤
            C * K.cellDiam ^ (-(m * (1 / p).toReal)) * (eLpNorm w p
              ((c • μH[(m : ℝ)]).restrict (K.cellMap '' S.closedInterior))).toReal := by
  obtain ⟨C₁, hC₁, hW⟩ := S.exists_abs_le_div_pow_of_forall_setIntegral_mul_eq k c σ
  set t := (1 / p).toReal
  have ht : t ≤ 1 := by
    simpa [t] using ENNReal.toReal_inv_sub_toReal_inv_le_one (Fact.out : 1 ≤ p) ⊤
  set A := (μH[(m : ℝ)] S.closedInterior).toReal
  refine ⟨C₁ * (c * d ^ m * A) ^ (1 - t), by positivity, ?_⟩
  intro K hK a g ha hg hrep w hw
  set T := K.cellMap '' S.closedInterior
  set ν := (c • μH[(m : ℝ)]).restrict T
  set h := K.cellDiam
  have hh : 0 < h := K.cellDiam_pos
  have hT : MeasurableSet T :=
    (S.isCompact_closedInterior.image K.cellMap.continuous_of_finiteDimensional).isClosed
      |>.measurableSet
  have hνT : ν univ ≤ ENNReal.ofReal (c * (d * h) ^ m * A) := by
    rw [Measure.restrict_apply_univ, smul_apply, ENNReal.smul_def, smul_eq_mul,
      ← ENNReal.ofReal_coe_nnreal, mul_assoc, ENNReal.ofReal_mul c.coe_nonneg,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal
        (S.hausdorffMeasure_closedInterior_lt_top le_rfl).ne, ← Real.rpow_natCast]
    gcongr
    exact K.hausdorffMeasure_cellMap_image_le m.cast_nonneg _
  have : IsFiniteMeasure ν := ⟨hνT.trans_lt ENNReal.ofReal_lt_top⟩
  -- `(h ^ m) ^ (1 - t) / h ^ m = h ^ (-m t)`.
  have hconst : C₁ / h ^ m * (c * (d * h) ^ m * A) ^ (1 - t) =
      C₁ * (c * d ^ m * A) ^ (1 - t) * h ^ (-(m * t)) := by
    rw [mul_pow, show (c : ℝ) * (d ^ m * h ^ m) * A = c * d ^ m * A * h ^ m by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast h m,
      ← Real.rpow_mul hh.le, div_eq_mul_inv, ← Real.rpow_neg hh.le,
      show -(m * t) = (m : ℝ) * (1 - t) + -m by ring, Real.rpow_add hh]
    ring
  -- Bound `|g|` on `T`, then compare `L¹(ν)` with `Lᵖ(ν)` on the finite measure `ν`.
  refine (abs_integral_mul_le_of_ae_abs_le (B := C₁ / h ^ m)
    ((ae_restrict_iff' hT).2 (ae_of_all _ fun x hx ↦ hW K hK ha hg hrep x hx)) hw).trans ?_
  rw [← hconst]
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hνT

end Affine.Simplex

namespace TauCeti

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Scaled bound for facet moments of traces.** Let `1 ≤ p < ∞`, `k` and `σ` be given. There is
`C ≥ 0` such that for every `(n + 1)`-simplex `K` of `ℝⁿ⁺¹` with `h_K ≤ σ ρ_K`, every facet `F` of
`K`, and every polynomial weight `g` of degree at most `k` reproducing evaluation at a point of `F`
on polynomials of degree at most `k` for `n`-dimensional Hausdorff measure on `F`, the moment of
the trace of every `u ∈ W^{1,p}(int K)` satisfies
`|∫_F g u| ≤ C h_K^(-(n + 1)/p) (‖u‖_{Lᵖ} + h_K ‖∇u‖_{Lᵖ})`. -/
theorem exists_abs_setIntegral_mul_facetTrace_le (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1),
      K.cellDiam ≤ σ * K.cellInball → ∀ (j : Fin (n + 2))
      {a : EuclideanSpace ℝ (Fin (n + 1))} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        a ∈ (K.faceOpposite j).closedInterior → g ∈ polynomialsDegLE (Fin (n + 1)) k →
        (∀ f ∈ polynomialsDegLE (Fin (n + 1)) k,
          ∫ x in (K.faceOpposite j).closedInterior, g x * f x ∂μHE[n] = f a) →
        ∀ u : W1p volume K.cellOpen p,
          |∫ x in (K.faceOpposite j).closedInterior,
              g x * K.facetTrace finrank_euclideanSpace_fin hp j u x ∂μHE[n]| ≤
            C * K.cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
              (‖W1p.value u‖ + K.cellDiam * ‖W1p.gradient u‖) := by
  set c := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)]
  obtain ⟨Ct, hCt, htrace⟩ := exists_norm_facetTrace_le (n := n) hp σ
  choose Cm hCm hmoment using fun j : Fin (n + 2) ↦
    ((refSimplex (n + 1)).faceOpposite j).exists_abs_setIntegral_mul_le k c p σ
  refine ⟨(∑ j, Cm j) * Ct, mul_nonneg (Finset.sum_nonneg fun j _ ↦ hCm j) hCt,
    fun K hK j a g ha hg hrep u ↦ ?_⟩
  set t := (1 / p).toReal
  set h := K.cellDiam
  have hh : 0 < h := K.cellDiam_pos
  set F := (K.faceOpposite j).closedInterior
  have hF : K.cellMap '' ((refSimplex (n + 1)).faceOpposite j).closedInterior = F :=
    K.cellMap_image_closedInterior_faceOpposite j
  have hμ : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))) = c • μH[(n : ℝ)] :=
    Measure.euclideanHausdorffMeasure_def n
  have hμ' : (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
      Measure (EuclideanSpace ℝ (Fin (n + 1)))) = μHE[n] := by simp
  set w := K.facetTrace finrank_euclideanSpace_fin hp j u
  have hw : MemLp w p ((c • μH[(n : ℝ)]).restrict
      (K.cellMap '' ((refSimplex (n + 1)).faceOpposite j).closedInterior)) := by
    rw [hF, ← hμ, ← hμ']
    exact Lp.memLp w
  have hm := hmoment j K hK (a := a) (g := g) (hF ▸ ha) hg
    (by simpa only [Nat.add_sub_cancel, hF, ← hμ] using hrep) hw
  simp only [Nat.add_sub_cancel, hF, ← hμ] at hm
  have he : eLpNorm (w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) p (μHE[n].restrict F) =
      eLpNorm (w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) p
        ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
          Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict F) :=
    congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin (n + 1))) ↦
      eLpNorm (w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) p (ν.restrict F)) hμ'.symm
  rw [he, ← Lp.norm_def] at hm
  have hCj : Cm j ≤ ∑ j, Cm j := Finset.single_le_sum (fun j _ ↦ hCm j) (Finset.mem_univ j)
  calc _ ≤ Cm j * h ^ (-(n * t)) * ‖w‖ := hm
    _ ≤ Cm j * h ^ (-(n * t)) * (Ct * h ^ (-t) * (‖W1p.value u‖ + h * ‖W1p.gradient u‖)) := by
        gcongr
        · exact mul_nonneg (hCm j) (Real.rpow_nonneg hh.le _)
        · exact htrace K hK j u
    _ = Cm j * Ct * h ^ (-((n + 1) * t)) * (‖W1p.value u‖ + h * ‖W1p.gradient u‖) := by
        rw [show -((n + 1) * t) = -(n * t) + -t by ring, Real.rpow_add hh]
        ring
    _ ≤ _ := by gcongr

/-- **Scaled bound for cell moments.** Let `1 ≤ p ≤ ∞`, `k` and `σ` be given and `d ≥ 1`. There is
`C ≥ 0` such that for every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K` and every polynomial
weight `g` of degree at most `k` reproducing evaluation at a point of `K` on polynomials of degree
at most `k` for Lebesgue measure on `K`, the moment of every `v ∈ Lᵖ(int K)` satisfies
`|∫_K g v| ≤ C h_K^(-d/p) ‖v‖_{Lᵖ}`. -/
theorem exists_abs_setIntegral_cellOpen_mul_le {d : ℕ} [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball →
      ∀ {a : EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ},
        a ∈ K.closedInterior → g ∈ polynomialsDegLE (Fin d) k →
        (∀ f ∈ polynomialsDegLE (Fin d) k,
          ∫ x in (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))), g x * f x = f a) →
        ∀ v : Lp ℝ p (volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))),
          |∫ x in (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))), g x * v x| ≤
            C * K.cellDiam ^ (-(d * (1 / p).toReal)) * ‖v‖ := by
  set c := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[(d : ℝ)]
  obtain ⟨C, hC, hmoment⟩ := (refSimplex d).exists_abs_setIntegral_mul_le k c p σ
  refine ⟨C, hC, fun K hK a g ha hg hrep v ↦ ?_⟩
  -- Lebesgue measure on the open cell is `c μH[d]` on the closed cell `F_K(K̂)`.
  have hμ : volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))) =
      (c • μH[(d : ℝ)]).restrict (K.cellMap '' (refSimplex d).closedInterior) := by
    rw [closedInterior_refSimplex, K.cellMap_image_fullSimplex, Simplex.coe_cellOpen,
      ← K.convex_closedInterior.restrict_eq_restrict_interior volume,
      ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.euclideanHausdorffMeasure_def]
  have hK' : K.closedInterior = K.cellMap '' (refSimplex d).closedInterior := by
    rw [closedInterior_refSimplex, K.cellMap_image_fullSimplex]
  have hm := hmoment K hK (a := a) (g := g) (hK' ▸ ha) hg (fun f hf ↦ by rw [← hμ]; exact hrep f hf)
    (w := v) (hμ ▸ Lp.memLp v)
  rwa [← hμ, ← Lp.norm_def] at hm

/-- A polynomial is, on every open simplex, the value of a first-order Sobolev function. -/
private theorem exists_value_ae_eq_of_mem_polynomialsDegLE {d k : ℕ}
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ polynomialsDegLE (Fin d) k) :
    ∃ w : W1p volume K.cellOpen p,
      W1p.value w =ᵐ[volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
    (contDiff_of_mem_polynomialsDegLE hf).contDiffOn K.isCompact_closedInterior
    K.cellOpen_subset_closedInterior (subset_univ _)).imp fun _ h ↦ h.1

namespace SimplicialMesh

/-- **Stability of the Scott–Zhang degrees of freedom.** Let `1 ≤ p < ∞`, `k` and `σ` be given.
There is `C ≥ 0` such that on every mesh of `ℝⁿ⁺¹` whose cells satisfy `h_K ≤ σ ρ_K`, every
Scott–Zhang nodal functional `L` at a node `a` is controlled by a cell `K ∋ a` carrying its
moment: `|L u| ≤ C h_K^(-(n + 1)/p) (‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)})` for every `u ∈ W^{1,p}`. -/
theorem exists_abs_le_of_isScottZhangNodeFunctional (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)},
        M.IsScottZhangNodeFunctional hp a L → ∃ i, a.val ∈ (M.cell i).closedInterior ∧
          ∀ u, |L u| ≤ C * (M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
            (‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ + (M.cell i).cellDiam *
              ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖) := by
  obtain ⟨Cf, hCf, hfacet⟩ := exists_abs_setIntegral_mul_facetTrace_le (n := n) hp k σ
  obtain ⟨Cc, hCc, hcell⟩ := exists_abs_setIntegral_cellOpen_mul_le (d := n + 1) (p := p) k σ
  refine ⟨Cf + Cc, by positivity, fun M hM a L hL ↦ ?_⟩
  cases hL with
  | facet i j ha _ g T hT hrep =>
    refine ⟨i, (M.cell i).closedInterior_faceOpposite_subset_closedInterior j ha, fun u ↦ ?_⟩
    set F := ((M.cell i).faceOpposite j).closedInterior
    have hμ' : (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
        Measure (EuclideanSpace ℝ (Fin (n + 1)))) = μHE[n] := by simp
    -- The weight reproduces polynomial values at `a` on the facet.
    have hrep' (f) (hf : f ∈ polynomialsDegLE (Fin (n + 1)) k) :
        ∫ x in F, g.val x * f x ∂μHE[n] = f a := by
      obtain ⟨w, hw⟩ := exists_value_ae_eq_of_mem_polynomialsDegLE (p := p) (M.cell i) hf
      have htr := (M.cell i).facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp j
        (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousOn hw
      have htr' := (congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin (n + 1))) ↦
        ∀ᵐ x ∂ν.restrict F, ((M.cell i).facetTrace finrank_euclideanSpace_fin hp j w :
          EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x = f x) hμ').mp htr
      exact (integral_congr_ae (htr'.mono fun x hx ↦ by rw [hx])).trans
        ((hT w).symm.trans (hrep ⟨f, hf⟩ w hw))
    rw [ContinuousLinearMap.comp_apply, hT]
    refine (hfacet _ (hM i) j ha g.property hrep' _).trans ?_
    have hh := (M.cell i).cellDiam_nonneg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg hh _)) (by positivity)
  | cell i ha _ g T hT hrep =>
    refine ⟨i, ha, fun u ↦ ?_⟩
    have hrep' (f) (hf : f ∈ polynomialsDegLE (Fin (n + 1)) k) :
        ∫ x in ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))), g.val x * f x =
          f a := by
      obtain ⟨w, hw⟩ := exists_value_ae_eq_of_mem_polynomialsDegLE (p := p) (M.cell i) hf
      exact (integral_congr_ae (hw.mono fun x hx ↦ by rw [hx])).trans
        ((hT (W1p.value w)).symm.trans (hrep ⟨f, hf⟩ (W1p.value w) hw))
    set v := W1p.restrictL (M.cellOpen_le_domainOpens i) u
    simp only [ContinuousLinearMap.comp_apply]
    rw [hT]
    have h := hcell _ (hM i) ha g.property hrep' (W1p.value v)
    push_cast at h
    refine h.trans ?_
    have hh := (M.cell i).cellDiam_nonneg
    have : 0 ≤ (M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) := Real.rpow_nonneg hh _
    calc Cc * (M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) * ‖W1p.value v‖
        ≤ (Cf + Cc) * (M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
          (‖W1p.value v‖ + (M.cell i).cellDiam * ‖W1p.gradient v‖) := by
          gcongr
          · linarith
          · exact le_add_of_nonneg_right (by positivity)

end SimplicialMesh

end TauCeti
