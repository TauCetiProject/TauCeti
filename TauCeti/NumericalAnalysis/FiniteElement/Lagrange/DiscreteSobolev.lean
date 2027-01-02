/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Potential
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.InverseEstimate

/-!
# The discrete Sobolev inequality for Lagrange finite elements

In dimension `d ≥ 2` a function with gradient in `L^d` need not be bounded. For Lagrange finite
element functions the failure is only logarithmic. Let `V` be a convex union of closed cells `K` of
a simplicial mesh with `h_K ≤ σ ρ_K` and `0 < h ≤ h_K`, where `h_K` is the diameter of the cell and
`ρ_K` that of its inscribed ball, and let `H` be the diameter of `V`. This file proves the
**discrete Sobolev inequality**

`|v x - ⨍_V v| ≤ C (H ^ d / |V|) (1 + log (H / h)) ^ (1 - 1/d) ‖∇v‖_{L^d(V)}`

at every point `x` of `V`, for every Lagrange function `v` of degree at most `k`, with a constant
depending only on `d`, `k` and `σ`. In the plane this bounds the deviation from the mean in the
maximum norm by `(H ^ 2 / |V|) (1 + log (H / h)) ^ (1/2)` times the energy norm. The factor
`H ^ d / |V|` is not bounded in terms of `σ`, since `V` may be long and thin; when `V` is itself a
simplex with `H ≤ σ ρ_V`, it is (`Affine.Simplex.cellDiam_pow_div_measureReal_closedInterior_le`).

In a nonoverlapping domain decomposition `V` is one of the subdomains, and the inequality is what
makes the condition numbers of the two-level substructuring methods grow only like a power of
`1 + log (H / h)`. The coarse component of such a method interpolates `v` at the vertices of the
subdomains. When `V` is a simplex with `H ≤ σ ρ_V`, the affine interpolant `A` of `v` at its
vertices satisfies

`‖∇A‖_{L^d(V)} ≤ C (1 + log (H / h)) ^ (1 - 1/d) ‖∇v‖_{L^d(V)}`,

so that for `d = 2` its energy is at most `C (1 + log (H / h))` times the energy of `v`.

The proof splits the potential that represents `v x - ⨍_V v` at distance `h` from `x`
(`TauCeti.W1p.ae_enorm_value_sub_setAverage_le_log_of_convex`). The part near `x` is bounded by
`h ‖∇v‖_{L^∞(V)}`, and the inverse estimate `TauCeti.exists_eLpNorm_gradient_top_le` bounds this by
`‖∇v‖_{L^d(V)}`.

## Main declarations

* `TauCeti.exists_abs_sub_setAverage_le_log`: the discrete Sobolev inequality.
* `TauCeti.exists_abs_sub_le_log`: the same bound for the oscillation `|v x - v y|`.
* `TauCeti.exists_lpNorm_gradient_affine_le_log`: stability of the affine interpolation at the
  vertices of a coarse simplex.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 4.9.2 for the discrete Sobolev inequality and Section 7.6 for its use in
  the BPS preconditioner.
* J. H. Bramble, J. E. Pasciak and A. H. Schatz, *The construction of preconditioners for elliptic
  problems by substructuring, I*, Math. Comp. 47 (1986), 103–134.
-/

public section

open Affine MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient

namespace TauCeti

variable {d : ℕ}

/-- The logarithmic bound for the deviation of a Lagrange function from its mean over a closed
convex subset `V` of the mesh region, with the maximum norm of the gradient, at every point of
`V`. -/
private theorem enorm_sub_setAverage_le_log {k : ℕ} (M : SimplicialMesh d)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ M.lagrangeSpace k)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hVc : IsClosed V) (hV : Convex ℝ V)
    (hne : (interior V).Nonempty) (hsub : V ⊆ M.domain) {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ V) :
    ‖v x - ⨍ y in V, v y‖ₑ ≤ ENNReal.ofReal (diam V ^ d / d) / volume V *
      (ENNReal.ofReal (d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ε) *
          eLpNorm (∇ v) ∞ (volume.restrict V) +
        ENNReal.ofReal ((d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          Real.log (diam V / ε)) ^ (1 - (d : ℝ)⁻¹)) * eLpNorm (∇ v) d (volume.restrict V)) := by
  have hcl : closure (interior V) = V :=
    (hV.closure_interior_eq_closure_of_nonempty_interior hne).trans hVc.closure_eq
  have hres : volume.restrict (interior V) = volume.restrict V :=
    (hV.restrict_eq_restrict_interior volume).symm
  have hvol : volume (interior V) = volume V := by
    simpa using congrArg (fun μ => μ univ) hres
  obtain ⟨w, hwv, hwg⟩ : ∃ w : W1p volume ⟨interior V, isOpen_interior⟩ 1,
      W1p.value w =ᵐ[volume.restrict (interior V)] v ∧
        W1p.gradient w =ᵐ[volume.restrict (interior V)] ∇ v :=
    M.exists_W1p_of_mem_lagrangeSpace_of_le
      (by simpa [← SetLike.coe_subset_coe] using interior_mono hsub) hv
  have key := W1p.ae_enorm_value_sub_setAverage_le_log_of_convex
    (Omega := ⟨interior V, isOpen_interior⟩) hV.interior
    (M.isCompact_domain.isBounded.subset (interior_subset.trans hsub)) subset_rfl
    (isOpen_interior.measure_pos _ hne).ne' (r := ∞) (by simp) hε w
  simp only [Opens.coe_mk, finrank_euclideanSpace_fin, ENNReal.toReal_top, inv_zero, sub_zero,
    mul_zero, div_one, rieszDiamConst_self, Real.rpow_one] at key
  rw [average_congr hwv, eLpNorm_congr_ae hwg, eLpNorm_congr_ae hwg, ← diam_closure (interior V),
    hcl, hvol] at key
  have hcont : ContinuousOn (fun x => v x - ⨍ y in V, v y) V :=
    ((M.continuousOn_of_mem_lagrangeSpace k hv).mono hsub).sub continuousOn_const
  refine ((hcont x hx).eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior (μ := volume)
    (hcl.symm ▸ hx)).trans ?_
  rw [eLpNorm_exponent_top (hcont.aestronglyMeasurable hVc.measurableSet)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  rw [← hres]
  filter_upwards [key, hwv] with y hy hyv
  rwa [hyv] at hy

/-- The arithmetic of the discrete Sobolev inequality: the near part `a h · C h⁻¹` and the far part
`(a log t) ^ e` of the potential are both controlled by `(1 + log t) ^ e`. -/
private theorem mul_add_mul_log_rpow_le {a C h t e : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hh : 0 < h)
    (ht : 1 ≤ t) (he : 0 ≤ e) :
    a * h * (C * h⁻¹) + (a * Real.log t) ^ e ≤ (a * C + a ^ e) * (1 + Real.log t) ^ e := by
  have hlog := Real.log_nonneg ht
  have h1 : 1 ≤ (1 + Real.log t) ^ e := Real.one_le_rpow (by linarith) he
  rw [Real.mul_rpow ha hlog, add_mul]
  refine add_le_add ?_ (by gcongr; linarith)
  calc a * h * (C * h⁻¹) = a * C := by field_simp
    _ ≤ a * C * (1 + Real.log t) ^ e := le_mul_of_one_le_right (by positivity) h1

variable [NeZero d]

/-- **The discrete Sobolev inequality.** There is a constant `C`, depending only on `d`, `k` and
`σ`, with the following property. Let `V` be a convex union of closed cells of a simplicial mesh
with `h_K ≤ σ ρ_K` and `0 < h ≤ h_K`, and let `H` be its diameter. Every Lagrange function `v` of
degree at most `k` on the mesh satisfies

`|v x - ⨍_V v| ≤ C (H ^ d / |V|) (1 + log (H / h)) ^ (1 - 1/d) ‖∇v‖_{L^d(V)}`

at every point `x` of `V`. -/
theorem exists_abs_sub_setAverage_le_log (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (s : Set (Fin M.numCells))
      (V : Set (EuclideanSpace ℝ (Fin d))), V = ⋃ i ∈ s, (M.cell i).closedInterior →
      Convex ℝ V → (∀ i ∈ s, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ h : ℝ, 0 < h → (∀ i ∈ s, h ≤ (M.cell i).cellDiam) → ∀ v ∈ M.lagrangeSpace k,
      ∀ x ∈ V, |v x - ⨍ y in V, v y| ≤
        C * (diam V ^ d / volume.real V) * (1 + Real.log (diam V / h)) ^ (1 - (d : ℝ)⁻¹) *
          lpNorm (∇ v) d (volume.restrict V) := by
  have hd : 1 ≤ d := NeZero.one_le
  have hd' : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast hd
  obtain ⟨C₁, hC₁, hinv⟩ := exists_eLpNorm_gradient_top_le (d := d) k hd' σ
  set a : ℝ := d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have ha0 : 0 ≤ a := by positivity
  refine ⟨(a * C₁ + a ^ (1 - (d : ℝ)⁻¹)) / d, by positivity,
    fun M s V hVs hV hσ h hh hhs v hv x hx => ?_⟩
  have hVc : IsCompact V := hVs ▸ s.toFinite.isCompact_biUnion fun i _ =>
    (M.cell i).isCompact_closedInterior
  have hsub : V ⊆ M.domain := hVs ▸ iUnion₂_subset fun i _ => M.closedInterior_subset_domain i
  obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hVs ▸ hx)
  have hne : (interior V).Nonempty := hVs ▸ M.nonempty_interior_biUnion_closedInterior ⟨i, hi⟩
  have hhV : h ≤ diam V := (hhs i hi).trans (hVs ▸ M.cellDiam_le_diam_biUnion_closedInterior hi)
  have hhD : 1 ≤ diam V / h := (one_le_div hh).2 hhV
  have hinf := hinv M s hσ h hh hhs v hv
  rw [← hVs, ENNReal.toReal_natCast, div_self (by positivity), Real.rpow_neg_one] at hinf
  have hV0 : 0 < volume.real V := ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume hne).ne' hVc.measure_lt_top.ne
  have hlog := Real.log_nonneg hhD
  have hfin := (ofReal_lpNorm ((M.memLp_gradient_of_mem_lagrangeSpace hv d).mono_measure
    (Measure.restrict_mono_set _ hsub))).symm
  set G := lpNorm (∇ v) d (volume.restrict V)
  have hG : 0 ≤ G := lpNorm_nonneg
  have _hD : 0 ≤ diam V := diam_nonneg
  have key := (enorm_sub_setAverage_le_log M hv hVc.isClosed hV hne hsub hh hx).trans
    (mul_le_mul_right (add_le_add_left (mul_le_mul_right hinf _) _) _)
  -- Collect the right-hand side into one `ENNReal.ofReal`, then compare real numbers.
  simp (disch := positivity) only [hfin, ← ofReal_measureReal hVc.measure_lt_top.ne,
    ← ENNReal.ofReal_div_of_pos, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add,
    ← ofReal_norm (v x - _), Real.norm_eq_abs] at key
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  calc |v x - ⨍ y in V, v y|
      ≤ diam V ^ d / d / volume.real V *
          ((a * h * (C₁ * h⁻¹) + (a * Real.log (diam V / h)) ^ (1 - (d : ℝ)⁻¹)) * G) :=
        key.trans_eq (by ring)
    _ ≤ diam V ^ d / d / volume.real V *
          ((a * C₁ + a ^ (1 - (d : ℝ)⁻¹)) *
            (1 + Real.log (diam V / h)) ^ (1 - (d : ℝ)⁻¹) * G) := by
        gcongr
        exact mul_add_mul_log_rpow_le ha0 hC₁ hh hhD
          (sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast hd)))
    _ = _ := by ring

/-- **The discrete Sobolev inequality for the oscillation.** Under the assumptions of
`TauCeti.exists_abs_sub_setAverage_le_log`, any two values of a Lagrange function `v` on `V` satisfy
`|v x - v y| ≤ C (H ^ d / |V|) (1 + log (H / h)) ^ (1 - 1/d) ‖∇v‖_{L^d(V)}`. -/
theorem exists_abs_sub_le_log (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (s : Set (Fin M.numCells))
      (V : Set (EuclideanSpace ℝ (Fin d))), V = ⋃ i ∈ s, (M.cell i).closedInterior →
      Convex ℝ V → (∀ i ∈ s, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ h : ℝ, 0 < h → (∀ i ∈ s, h ≤ (M.cell i).cellDiam) → ∀ v ∈ M.lagrangeSpace k,
      ∀ x ∈ V, ∀ y ∈ V, |v x - v y| ≤
        C * (diam V ^ d / volume.real V) * (1 + Real.log (diam V / h)) ^ (1 - (d : ℝ)⁻¹) *
          lpNorm (∇ v) d (volume.restrict V) := by
  obtain ⟨C, hC, hCV⟩ := exists_abs_sub_setAverage_le_log (d := d) k σ
  refine ⟨2 * C, by positivity, fun M s V hVs hV hσ h hh hhs v hv x hx y hy => ?_⟩
  have h₁ := hCV M s V hVs hV hσ h hh hhs v hv x hx
  have h₂ := hCV M s V hVs hV hσ h hh hhs v hv y hy
  rw [abs_sub_comm] at h₂
  linarith [abs_sub_le (v x) (⨍ z in V, v z) (v y)]

/-- **Logarithmic stability of the interpolation at the vertices of a coarse simplex.** There is a
constant `C`, depending only on `d`, `k` and `σ`, with the following property. Let `K` be a simplex
with `h_K ≤ σ ρ_K` that is a union of cells of a mesh, which also satisfy this bound and have
diameter at least `h > 0`, and let `H` be the diameter of `K`. If `v` is a Lagrange function of
degree at most `k` on the mesh and `A` is the affine function with the same values as `v` at the
vertices of `K`, then `‖∇A‖_{L^d(K)} ≤ C (1 + log (H / h)) ^ (1 - 1/d) ‖∇v‖_{L^d(K)}`. -/
theorem exists_lpNorm_gradient_affine_le_log (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (s : Set (Fin M.numCells))
      (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d), K.cellDiam ≤ σ * K.cellInball →
      K.closedInterior = ⋃ i ∈ s, (M.cell i).closedInterior →
      (∀ i ∈ s, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ h : ℝ, 0 < h → (∀ i ∈ s, h ≤ (M.cell i).cellDiam) → ∀ v ∈ M.lagrangeSpace k,
      ∀ A : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, (∀ j, A (K.points j) = v (K.points j)) →
        lpNorm (∇ A) d (volume.restrict K.closedInterior) ≤
          C * (1 + Real.log (K.cellDiam / h)) ^ (1 - (d : ℝ)⁻¹) *
            lpNorm (∇ v) d (volume.restrict K.closedInterior) := by
  obtain ⟨C₀, hC₀, hsob⟩ := exists_abs_sub_setAverage_le_log (d := d) k σ
  obtain ⟨C₁, hC₁, hinv⟩ := exists_lpNorm_gradient_affine_le (d := d) σ
  refine ⟨C₁ * (C₀ * ((2 * |σ|) ^ d / volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))),
    by positivity, fun M s K hK hKs hσ h hh hhs v hv A hA => ?_⟩
  have hosc (j) := hsob M s K.closedInterior hKs K.convex_closedInterior hσ h hh hhs v hv
    (K.points j) (K.point_mem_closedInterior j)
  simp only [← K.cellDiam_def, ← hA] at hosc
  have hhK : h ≤ K.cellDiam := by
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hKs ▸ K.point_mem_closedInterior 0)
    rw [K.cellDiam_def, hKs]
    exact (hhs i hi).trans (M.cellDiam_le_diam_biUnion_closedInterior hi)
  have hlog : 0 ≤ Real.log (K.cellDiam / h) := Real.log_nonneg ((one_le_div hh).2 hhK)
  refine (hinv K hK A _ _ hosc).trans ?_
  have hG : 0 ≤ lpNorm (∇ v) d (volume.restrict K.closedInterior) := lpNorm_nonneg
  calc
    _ ≤ C₁ * (C₀ * ((2 * |σ|) ^ d / volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
          (1 + Real.log (K.cellDiam / h)) ^ (1 - (d : ℝ)⁻¹) *
            lpNorm (∇ v) d (volume.restrict K.closedInterior)) := by
        have hσ := K.pos_of_cellDiam_le_mul_cellInball hK
        gcongr C₁ * (C₀ * ?_ * _ * _)
        simpa only [abs_of_pos hσ] using
          K.cellDiam_pow_div_measureReal_closedInterior_le volume hK
    _ = _ := by ring

end TauCeti
