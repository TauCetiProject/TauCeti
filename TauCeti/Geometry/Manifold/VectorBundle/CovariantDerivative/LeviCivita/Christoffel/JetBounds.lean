/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Quantitative bounds on Christoffel derivatives

The Koszul covector is a bounded linear operation on the first metric derivative. The
Leibniz rule combines this estimate with derivative bounds for the inverse musical map.
Uniform ellipticity supplies the needed inverse-norm bound.

On a single metric first jet `(g, Dg)` the Christoffel formula is bounded explicitly:
`‖Γ‖ ≤ (3/2) ‖g⁻¹‖ ‖Dg‖`, hence `‖Γ‖ ≤ 3 / (2 a) ‖Dg‖` when `a ‖v‖² ≤ g(v, v)`, in particular when
`g` is within `c < 1` of an inner product.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 3–4.
* The Ricci-flow coordinate estimates in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section
noncomputable section

open ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Supply the canonical operator-space instances before constructing the third operator layer.
/-- The normed additive group of continuous bilinear forms. -/
local instance metricJetNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  inferInstance

/-- The real normed space of continuous bilinear forms. -/
local instance metricJetNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  inferInstance

/-- The fixed-direction linear combination giving the first-kind Koszul covector. -/
private def koszulCovectorLinear (u v : E) :
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) where
  toFun A := (2⁻¹ : ℝ) • (A u v + A v u - (A.flip u).flip v)
  map_add' A B := by
    ext w
    simp only [smul_apply, sub_apply, add_apply, flip_apply, smul_eq_mul]
    ring
  map_smul' c A := by
    ext w
    simp only [smul_apply, sub_apply, add_apply, flip_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The three terms in the Koszul formula cost at most three halves of the metric-jet norm. -/
private theorem norm_koszulCovectorLinear_apply_le (u v : E)
    (A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    ‖koszulCovectorLinear u v A‖ ≤ (3 / 2 : ℝ) * ‖u‖ * ‖v‖ * ‖A‖ := by
  have h₁ := A.le_opNorm₂ u v
  have h₂ := A.le_opNorm₂ v u
  have h₃ : ‖(A.flip u).flip v‖ ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖(A.flip u).flip‖ * ‖v‖ := (A.flip u).flip.le_opNorm v
      _ = ‖A.flip u‖ * ‖v‖ := by rw [opNorm_flip]
      _ ≤ ‖A.flip‖ * ‖u‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (A.flip.le_opNorm u) (norm_nonneg v)
      _ = _ := by rw [opNorm_flip]
  have hsum := (norm_sub_le (A u v + A v u) ((A.flip u).flip v)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hA : koszulCovectorLinear u v A =
      (2⁻¹ : ℝ) • (A u v + A v u - (A.flip u).flip v) := rfl
  rw [hA, norm_smul]
  norm_num only [Real.norm_eq_abs, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- The fixed-direction Koszul operator with the norm bound from its three terms. -/
private def koszulCovectorCLM (u v : E) :
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (koszulCovectorLinear u v).mkContinuous ((3 / 2 : ℝ) * ‖u‖ * ‖v‖)
    (norm_koszulCovectorLinear_apply_le u v)

/-- Evaluation of the fixed-direction Koszul operator on a metric derivative. -/
private theorem koszulCovectorCLM_fderiv (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v : E) :
    koszulCovectorCLM u v (fderiv ℝ G x) = christoffelFirstKind G x u v := by
  ext w
  simp [koszulCovectorCLM, koszulCovectorLinear, christoffelFirstKind_apply, div_eq_inv_mul]

/-- The fixed-direction Koszul operator inherits the bound of its linear formula. -/
private theorem norm_koszulCovectorCLM_le (u v : E) :
    ‖koszulCovectorCLM u v‖ ≤ (3 / 2 : ℝ) * ‖u‖ * ‖v‖ :=
  LinearMap.mkContinuous_norm_le (koszulCovectorLinear u v) (by positivity)
    (norm_koszulCovectorLinear_apply_le u v)

/-- The Christoffel formula on a metric first jet `(g, Dg)` is bounded by
`‖Γ‖ ≤ (3 / 2) ‖g⁻¹‖ ‖Dg‖`, where `g⁻¹` is the inverse of the musical map. -/
theorem norm_christoffelSecondKindOfJet_le
    (j : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) :
    ‖christoffelSecondKindOfJet j‖ ≤ 3 / 2 * ‖j.1.inverse‖ * ‖j.2‖ := by
  refine opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
  rw [christoffelSecondKindOfJet_apply]
  calc ‖j.1.inverse (koszulCovectorLinear u v j.2)‖
      ≤ ‖j.1.inverse‖ * ((3 / 2 : ℝ) * ‖u‖ * ‖v‖ * ‖j.2‖) :=
        (le_opNorm _ _).trans (by gcongr; exact norm_koszulCovectorLinear_apply_le u v j.2)
    _ = 3 / 2 * ‖j.1.inverse‖ * ‖j.2‖ * ‖u‖ * ‖v‖ := by ring

/-- The order-`q` derivative of the first-kind Christoffel covector is bounded by the
order-`q + 1` derivative of the metric. -/
theorem norm_iteratedFDeriv_christoffelFirstKind_le
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (q : ℕ)
    (hG : ContDiffAt ℝ (q + 1) G x) (u v : E) :
    ‖iteratedFDeriv ℝ q (fun y ↦ christoffelFirstKind G y u v) x‖ ≤
      (3 / 2 : ℝ) * ‖iteratedFDeriv ℝ (q + 1) G x‖ * ‖u‖ * ‖v‖ := by
  have h := (koszulCovectorCLM u v).norm_iteratedFDeriv_comp_left hG.fderiv_right_succ
    (n := q) le_rfl
  simp only [Function.comp_def, koszulCovectorCLM_fderiv, norm_iteratedFDeriv_fderiv] at h
  calc
    _ ≤ ‖koszulCovectorCLM u v‖ * ‖iteratedFDeriv ℝ (q + 1) G x‖ := h
    _ ≤ ((3 / 2 : ℝ) * ‖u‖ * ‖v‖) * ‖iteratedFDeriv ℝ (q + 1) G x‖ :=
      mul_le_mul_of_nonneg_right (norm_koszulCovectorCLM_le u v) (norm_nonneg _)
    _ = _ := by ring

/-- The Leibniz bound for the derivatives of the second-kind Christoffel coefficients. -/
theorem norm_iteratedFDeriv_christoffelSecondKind_apply_le [CompleteSpace E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (q : ℕ)
    (hG : ContDiffAt ℝ (q + 1) G x) (hinv : (G x).IsInvertible) (u v : E) :
    ‖iteratedFDeriv ℝ q (fun y ↦ christoffelSecondKind G y u v) x‖ ≤
      (3 / 2 : ℝ) * (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y ↦ (G y).inverse) x‖ *
        ‖iteratedFDeriv ℝ (q - i + 1) G x‖) * ‖u‖ * ‖v‖ := by
  have hInv : ContDiffAt ℝ q (fun y ↦ (G y).inverse) x :=
    hinv.contDiffAt_map_inverse.comp x (hG.of_le le_self_add)
  have hK : ContDiffAt ℝ q (fun y ↦ christoffelFirstKind G y u v) x := by
    simpa only [Function.comp_def, koszulCovectorCLM_fderiv] using
      (koszulCovectorCLM u v).contDiff.contDiffAt.comp x hG.fderiv_right_succ
  have h := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt
    (ContinuousLinearMap.id ℝ ((E →L[ℝ] ℝ) →L[ℝ] E)) hInv hK (n := q) le_rfl
  simp only [id_apply, ← christoffelSecondKind_apply] at h
  have hsum : 0 ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun y ↦ (G y).inverse) x‖ *
      ‖iteratedFDeriv ℝ (q - i) (fun y ↦ christoffelFirstKind G y u v) x‖ :=
    Finset.sum_nonneg (fun _ _ ↦ by positivity)
  refine (h.trans (mul_le_of_le_one_left hsum norm_id_le)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    _ ≤ (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ (G y).inverse) x‖ *
        ((3 / 2 : ℝ) * ‖iteratedFDeriv ℝ (q - i + 1) G x‖ * ‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_christoffelFirstKind_le (q - i)
        (hG.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.sub_le q i))) u v)
        (by positivity)
    _ = _ := by ring

variable [FiniteDimensional ℝ E]

/-- If the metric value of a first jet satisfies `a ‖v‖² ≤ g(v, v)` with `a > 0`, the Christoffel
formula is bounded by `‖Γ‖ ≤ 3 / (2 a) ‖Dg‖`. -/
theorem norm_christoffelSecondKindOfJet_le_of_mul_norm_sq_le
    {j : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)} {a : ℝ} (ha : 0 < a)
    (hj : ∀ v, a * ‖v‖ ^ 2 ≤ j.1 v v) :
    ‖christoffelSecondKindOfJet j‖ ≤ 3 / (2 * a) * ‖j.2‖ := by
  calc ‖christoffelSecondKindOfJet j‖ ≤ 3 / 2 * ‖j.1.inverse‖ * ‖j.2‖ :=
        norm_christoffelSecondKindOfJet_le j
    _ ≤ 3 / 2 * a⁻¹ * ‖j.2‖ := by
        gcongr
        exact norm_inverse_le_of_mul_norm_sq_le ha hj
    _ = 3 / (2 * a) * ‖j.2‖ := by field_simp

/-- If the metric value of a first jet on a finite-dimensional inner product space is within
`c < 1` of the inner product, the Christoffel formula is bounded by
`‖Γ‖ ≤ 3 / (2 (1 - c)) ‖Dg‖`. -/
theorem norm_christoffelSecondKindOfJet_le_of_dist_innerSL_le {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {j : (F →L[ℝ] F →L[ℝ] ℝ) × (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)} {c : ℝ}
    (hj : dist j.1 (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) ≤ c) (hc : c < 1) :
    ‖christoffelSecondKindOfJet j‖ ≤ 3 / (2 * (1 - c)) * ‖j.2‖ := by
  set ι : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  rw [dist_eq_norm] at hj
  refine norm_christoffelSecondKindOfJet_le_of_mul_norm_sq_le (sub_pos.2 hc) fun v ↦ ?_
  have h : |j.1 v v - ⟪v, v⟫_ℝ| ≤ c * ‖v‖ ^ 2 := by
    calc |j.1 v v - ⟪v, v⟫_ℝ| = ‖(j.1 - ι) v v‖ := by
          rw [sub_apply, sub_apply, Real.norm_eq_abs, innerSL_apply_apply]
      _ ≤ ‖j.1 - ι‖ * ‖v‖ * ‖v‖ := le_opNorm₂ _ v v
      _ ≤ c * ‖v‖ ^ 2 := by
        rw [mul_assoc, ← sq]
        gcongr
  rw [real_inner_self_eq_norm_sq] at h
  linarith [neg_abs_le (j.1 v v - ‖v‖ ^ 2)]

/-- With a uniform ellipticity constant and bounds on the metric jets through order
`q + 1`, the same constant bounds every Christoffel derivative through order `q`. -/
theorem exists_norm_iteratedFDeriv_christoffelSecondKind_le (q : ℕ) {a A : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (G : E → E →L[ℝ] E →L[ℝ] ℝ) {x : E},
        ContDiffAt ℝ (q + 1) G x →
        (∀ v, a * ‖v‖ ^ 2 ≤ G x v v) →
        (∀ j ≤ q + 1, ‖iteratedFDeriv ℝ j G x‖ ≤ A) →
        ∀ j ≤ q, ∀ u v : E,
          ‖iteratedFDeriv ℝ j (fun y ↦ christoffelSecondKind G y u v) x‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨K, hK⟩ := exists_norm_iteratedFDeriv_clm_inverse_le (𝕜 := ℝ) (E := E)
    (V := E) (W := E →L[ℝ] ℝ) q A a⁻¹
  let C := (3 / 2 : ℝ) * ((2 : ℝ) ^ q * max K 0 * max A 0)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro G x hG hEll hA j hj u v
  have hInv : (G x).IsInvertible := isInvertible_of_mul_norm_sq_le ha hEll
  have hInvJet (i : ℕ) (hi : i ≤ q) :
      ‖iteratedFDeriv ℝ i (fun y ↦ (G y).inverse) x‖ ≤ max K 0 := by
    have hi' := hK G x 1 one_pos (hG.of_le le_self_add) hInv (fun k hk ↦ by
      simpa only [mul_one] using hA k (hk.trans q.le_succ))
      (by simpa only [div_one] using norm_inverse_le_of_mul_norm_sq_le ha hEll) i hi
    have hi'' : ‖iteratedFDeriv ℝ i (fun y ↦ (G y).inverse) x‖ ≤ K := by
      simpa only [div_one] using hi'
    exact hi''.trans (le_max_left _ _)
  have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun y ↦ (G y).inverse) x‖ *
      ‖iteratedFDeriv ℝ (j - i + 1) G x‖) ≤ (2 : ℝ) ^ q * max K 0 * max A 0 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * max K 0 * max A 0 := by
        apply Finset.sum_le_sum
        intro i hi
        have hiq : i ≤ q := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
        have hij : j - i + 1 ≤ q + 1 := by omega
        gcongr
        · exact hInvJet i hiq
        · exact (hA _ hij).trans (le_max_left _ _)
      _ = (2 : ℝ) ^ j * max K 0 * max A 0 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
        norm_num
      _ ≤ _ := by
        gcongr
        norm_num
  refine (norm_iteratedFDeriv_christoffelSecondKind_apply_le j
    (hG.of_le (by exact_mod_cast Nat.succ_le_succ hj)) hInv u v).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (by norm_num)) (norm_nonneg u)) (norm_nonneg v)

/-- Under uniform ellipticity, the bilinear-operator norm of each Christoffel derivative
through order `q` is bounded in terms of the metric derivatives through order `q + 1`. -/
theorem exists_norm_iteratedFDeriv_christoffelSecondKind_opNorm_le
    (q : ℕ) {a A : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (G : E → E →L[ℝ] E →L[ℝ] ℝ) {x : E},
        ContDiffAt ℝ (q + 1) G x →
        (∀ v, a * ‖v‖ ^ 2 ≤ G x v v) →
        (∀ j ≤ q + 1, ‖iteratedFDeriv ℝ j G x‖ ≤ A) →
        ∀ j ≤ q, ‖iteratedFDeriv ℝ j (christoffelSecondKind G) x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_christoffelSecondKind_le
    (E := E) q (A := A) ha
  refine ⟨C, hC, ?_⟩
  intro G x hG hEll hJets j hj
  have hΓ := contDiffAt_christoffelSecondKind (n := j)
    hG (by exact_mod_cast Nat.succ_le_succ hj)
    (isInvertible_iff_nondegenerate_toBilinForm.mp (isInvertible_of_mul_norm_sq_le ha hEll))
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun m ↦ ?_
  refine opNorm_le_bound _ (mul_nonneg hC (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) fun u ↦ ?_
  refine opNorm_le_bound _ (mul_nonneg (mul_nonneg hC
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)) fun v ↦ ?_
  let L := (apply ℝ E v).comp (apply ℝ (E →L[ℝ] E) u)
  have heq : (iteratedFDeriv ℝ j (fun y ↦ christoffelSecondKind G y u v) x) m =
      (iteratedFDeriv ℝ j (christoffelSecondKind G) x) m u v :=
    congrArg (fun f ↦ f m) (L.iteratedFDeriv_comp_left hΓ le_rfl)
  rw [← heq]
  refine ((ContinuousMultilinearMap.le_opNorm _ m).trans
    (mul_le_mul_of_nonneg_right (hbound G hG hEll hJets j hj u v)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq ?_
  ring

end TauCeti.Manifold
