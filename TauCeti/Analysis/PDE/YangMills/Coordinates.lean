/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.PDE.YangMills.GaugeIdentities

/-!
# Coordinate calculus for Yang–Mills potentials

For a potential on `EuclideanSpace ℝ ι` valued in a normed `ℝ`-algebra, this file defines
`TauCeti.GeometricWaveEquations.partialDeriv`, `TauCeti.GeometricWaveEquations.ymCurvature`
and `TauCeti.GeometricWaveEquations.covDeriv`. An example is the matrix algebra
`Matrix (Fin r) (Fin r) ℂ`, whose skew-Hermitian part is the Lie algebra `𝔲(r)`.

The Ricci identity `TauCeti.GeometricWaveEquations.covDeriv_covDeriv_sub_covDeriv_covDeriv`
is obtained from `TauCeti.connectionCovariantDerivative_sub_connectionCovariantDerivative_swap`.
Together with antisymmetry of the curvature, it gives the compatibility identity
`TauCeti.GeometricWaveEquations.sum_covDeriv_sum_covDeriv_ymCurvature_eq_zero`:
`∑_k D_k(∑_j D_jF_{jk}) = 0` for a potential of regularity at least `C³`.

## References

* D. M. Eardley and V. Moncrief, *The global existence of Yang–Mills–Higgs fields in
  4-dimensional Minkowski space. I. Local existence and smoothness properties*, Comm. Math. Phys.
  83 (1982), 171–191, (2.14)–(2.15).
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace TauCeti.GeometricWaveEquations

variable {ι : Type*} [DecidableEq ι]

/-! ### Partial derivatives, curvature and covariant derivatives -/

/-- Space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The partial derivative `∂_jf` on `EuclideanSpace ℝ ι`. -/
def partialDeriv {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] (j : ι)
    (f : EuclideanSpace ℝ ι → M) (x : EuclideanSpace ℝ ι) : M :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

theorem partialDeriv_def {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] (j : ι)
    (f : EuclideanSpace ℝ ι → M) (x : EuclideanSpace ℝ ι) :
    partialDeriv j f x = fderiv ℝ f x (EuclideanSpace.single j 1) :=
  (rfl)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [Fintype ι]

/-- The magnetic part `F_{jk} = ∂_jA_k − ∂_kA_j + [A_j, A_k]` of the curvature of a potential
on `EuclideanSpace ℝ ι` with values in a normed algebra. -/
def ymCurvature (A : EuclideanSpace ℝ ι → ι → 𝔸) (x : EuclideanSpace ℝ ι) (j k : ι) : 𝔸 :=
  partialDeriv j (fun y ↦ A y k) x - partialDeriv k (fun y ↦ A y j) x +
    (A x j * A x k - A x k * A x j)

/-- The covariant derivative `D_jB = ∂_jB + [A_j, B]` of a function `B` with values in a normed
algebra. -/
def covDeriv (A : EuclideanSpace ℝ ι → ι → 𝔸) (j : ι) (B : EuclideanSpace ℝ ι → 𝔸)
    (x : EuclideanSpace ℝ ι) : 𝔸 :=
  partialDeriv j B x + (A x j * B x - B x * A x j)

omit [Fintype ι] in
theorem ymCurvature_def (A : EuclideanSpace ℝ ι → ι → 𝔸) (x : EuclideanSpace ℝ ι) (j k : ι) :
    ymCurvature A x j k = partialDeriv j (fun y ↦ A y k) x - partialDeriv k (fun y ↦ A y j) x +
      (A x j * A x k - A x k * A x j) :=
  (rfl)

omit [Fintype ι] in
theorem covDeriv_def (A : EuclideanSpace ℝ ι → ι → 𝔸) (j : ι) (B : EuclideanSpace ℝ ι → 𝔸)
    (x : EuclideanSpace ℝ ι) :
    covDeriv A j B x = partialDeriv j B x + (A x j * B x - B x * A x j) :=
  (rfl)

omit [Fintype ι] in
/-- The curvature is antisymmetric: `F_{kj} = −F_{jk}`. -/
theorem ymCurvature_swap (A : EuclideanSpace ℝ ι → ι → 𝔸) (x : EuclideanSpace ℝ ι) (j k : ι) :
    ymCurvature A x k j = -ymCurvature A x j k := by
  simp only [ymCurvature_def]
  abel

omit [Fintype ι] in
/-- The covariant derivative commutes with negation. -/
@[simp] theorem covDeriv_neg [Finite ι] (A : EuclideanSpace ℝ ι → ι → 𝔸) (j : ι)
    (B : EuclideanSpace ℝ ι → 𝔸) (x : EuclideanSpace ℝ ι) :
    covDeriv A j (fun y ↦ -B y) x = -covDeriv A j B x := by
  have := Fintype.ofFinite ι
  simp only [covDeriv_def, partialDeriv_def, fderiv_fun_neg, neg_apply, neg_mul, mul_neg]
  abel

omit [Fintype ι] in
/-- The covariant derivative of a finite sum of functions differentiable at `x` is the sum of
their covariant derivatives. -/
theorem covDeriv_sum [Finite ι] {κ : Type*} (s : Finset κ) (A : EuclideanSpace ℝ ι → ι → 𝔸) (j : ι)
    {B : κ → EuclideanSpace ℝ ι → 𝔸} {x : EuclideanSpace ℝ ι}
    (hB : ∀ i ∈ s, DifferentiableAt ℝ (B i) x) :
    covDeriv A j (fun y ↦ ∑ i ∈ s, B i y) x = ∑ i ∈ s, covDeriv A j (B i) x := by
  have := Fintype.ofFinite ι
  simp only [covDeriv_def, partialDeriv_def, fderiv_fun_sum hB, sum_apply,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The covariant derivative of a `C^n` function by a `C^m` potential is `C^m` when
`m + 1 ≤ n`. -/
theorem _root_.ContDiffAt.covDeriv {m n : WithTop ℕ∞} {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {B : EuclideanSpace ℝ ι → 𝔸} {x : EuclideanSpace ℝ ι} (hA : ContDiffAt ℝ m A x)
    (hB : ContDiffAt ℝ n B x) (hmn : m + 1 ≤ n) (j : ι) :
    ContDiffAt ℝ m (fun y ↦ covDeriv A j B y) x := by
  have hAj := contDiffAt_pi.1 hA j
  have hB' : ContDiffAt ℝ m B x := hB.of_le (le_self_add.trans hmn)
  exact ((hB.fderiv_right hmn).clm_apply contDiffAt_const).add
    ((hAj.mul hB').sub (hB'.mul hAj))

/-- The curvature of a `C^n` potential is `C^m` when `m + 1 ≤ n`. -/
theorem _root_.ContDiffAt.ymCurvature {m n : WithTop ℕ∞} {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {x : EuclideanSpace ℝ ι} (hA : ContDiffAt ℝ n A x) (hmn : m + 1 ≤ n) (j k : ι) :
    ContDiffAt ℝ m (fun y ↦ ymCurvature A y j k) x := by
  have hA' : ContDiffAt ℝ m A x := hA.of_le (le_self_add.trans hmn)
  have hd := hA.fderiv_right hmn
  have hpart (i l : ι) : ContDiffAt ℝ m (fun y ↦ partialDeriv i (fun z ↦ A z l) y) x := by
    have h := contDiffAt_pi.1 (hd.clm_apply (contDiffAt_const (c := EuclideanSpace.single i 1))) l
    refine h.congr_of_eventuallyEq ?_
    have h1 : ContDiffAt ℝ 1 A x :=
      hA.of_le ((by simp : (1 : WithTop ℕ∞) ≤ m + 1).trans hmn)
    filter_upwards [h1.eventually (by simp)] with y hy
    simp [partialDeriv_def, fderiv_apply (hy.differentiableAt one_ne_zero) l,
      ContinuousLinearMap.comp_apply]
  exact ((hpart j k).sub (hpart k j)).add
    (((contDiffAt_pi.1 hA' j).mul (contDiffAt_pi.1 hA' k)).sub
      ((contDiffAt_pi.1 hA' k).mul (contDiffAt_pi.1 hA' j)))

/-! ### The Ricci identity in coordinates -/

/-- The one-form `v ↦ ∑ j, v_j A_j(y)` of a potential. -/
private def oneForm (A : EuclideanSpace ℝ ι → ι → 𝔸) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] 𝔸 :=
  ∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).smulRight (A y j)

private theorem oneForm_apply_single (A : EuclideanSpace ℝ ι → ι → 𝔸) (y : EuclideanSpace ℝ ι)
    (j : ι) : oneForm A y (EuclideanSpace.single j 1) = A y j := by
  simp [oneForm]

omit [DecidableEq ι] in
private theorem differentiableAt_oneForm {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {x : EuclideanSpace ℝ ι} (hA : DifferentiableAt ℝ A x) : DifferentiableAt ℝ (oneForm A) x := by
  have h (j : ι) : DifferentiableAt ℝ
      (fun y ↦ (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).smulRight (A y j)) x :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ ι) 𝔸
      (EuclideanSpace.proj j)).differentiableAt.comp x (differentiableAt_pi.1 hA j)
  have hs := DifferentiableAt.sum (u := Finset.univ) fun j _ ↦ h j
  rw [Finset.sum_fn] at hs
  exact hs

private theorem covDeriv_eq_connectionCovariantDerivative (A : EuclideanSpace ℝ ι → ι → 𝔸)
    (j : ι) (B : EuclideanSpace ℝ ι → 𝔸) (y : EuclideanSpace ℝ ι) :
    covDeriv A j B y =
      connectionCovariantDerivative ℝ (oneForm A) B y (EuclideanSpace.single j 1) := by
  rw [connectionCovariantDerivative_apply, oneForm_apply_single, Ring.lie_def, covDeriv_def,
    partialDeriv_def]

private theorem ymCurvature_eq_connectionCurvature {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {y : EuclideanSpace ℝ ι} (hA : DifferentiableAt ℝ A y) (j k : ι) :
    ymCurvature A y j k = connectionCurvature ℝ (oneForm A) y (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1) := by
  have hpart (i l : ι) : partialDeriv i (fun z ↦ A z l) y =
      fderiv ℝ (oneForm A) y (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) := by
    have hfun : (fun z ↦ A z l) = fun z ↦ oneForm A z (EuclideanSpace.single l 1) :=
      funext fun z ↦ (oneForm_apply_single A z l).symm
    rw [partialDeriv_def, hfun, fderiv_clm_apply (differentiableAt_oneForm hA)
      (differentiableAt_const _)]
    simp
  rw [connectionCurvature_apply, oneForm_apply_single, oneForm_apply_single, Ring.lie_def,
    ymCurvature_def, hpart, hpart]

/-- **The Ricci identity** `D_jD_kB − D_kD_jB = [F_{jk}, B]`, for a potential differentiable at
`x` and a function `B` that is `C²` at `x`. -/
theorem covDeriv_covDeriv_sub_covDeriv_covDeriv {n : WithTop ℕ∞} {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {B : EuclideanSpace ℝ ι → 𝔸} {x : EuclideanSpace ℝ ι} (hA : DifferentiableAt ℝ A x)
    (hB : ContDiffAt ℝ n B x) (hn : 2 ≤ n) (j k : ι) :
    covDeriv A j (fun y ↦ covDeriv A k B y) x - covDeriv A k (fun y ↦ covDeriv A j B y) x =
      ymCurvature A x j k * B x - B x * ymCurvature A x j k := by
  have h := connectionCovariantDerivative_sub_connectionCovariantDerivative_swap hB
    (by simpa [minSmoothness_of_isRCLikeNormedField] using hn) (differentiableAt_oneForm hA)
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  simp only [← covDeriv_eq_connectionCovariantDerivative, ← ymCurvature_eq_connectionCurvature hA,
    Ring.lie_def] at h
  exact h

/-- **The compatibility identity** `∑_k D_k(∑_j D_jF_{jk}) = 0` for a potential that is `C³` at
`x`: the divergence of the Yang–Mills operator vanishes identically. -/
theorem sum_covDeriv_sum_covDeriv_ymCurvature_eq_zero {n : WithTop ℕ∞}
    {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {x : EuclideanSpace ℝ ι} (hA : ContDiffAt ℝ n A x) (hn : 3 ≤ n) :
    ∑ k, covDeriv A k (fun y ↦ ∑ j, covDeriv A j (fun z ↦ ymCurvature A z j k) y) x = 0 := by
  have hA := hA.of_le hn
  have hA1 : DifferentiableAt ℝ A x := hA.differentiableAt (by simp)
  have hF (j k : ι) : ContDiffAt ℝ 2 (fun z ↦ ymCurvature A z j k) x :=
    hA.ymCurvature (by norm_num) j k
  have hDF (j k : ι) : DifferentiableAt ℝ (fun y ↦ covDeriv A j (fun z ↦ ymCurvature A z j k) y)
      x :=
    ((hA.of_le (by norm_num)).covDeriv (m := 1) (hF j k) (by norm_num) j).differentiableAt (by simp)
  simp only [covDeriv_sum _ _ _ fun j _ ↦ hDF j _]
  -- By the Ricci identity and `F_{kj} = -F_{jk}`, `D_kD_jF_{jk} = D_jD_kF_{jk}`.
  have hcomm (j k : ι) : covDeriv A k (fun y ↦ covDeriv A j (fun z ↦ ymCurvature A z j k) y) x =
      covDeriv A j (fun y ↦ covDeriv A k (fun z ↦ ymCurvature A z j k) y) x := by
    have h := covDeriv_covDeriv_sub_covDeriv_covDeriv hA1 (hF j k) le_rfl k j
    rw [ymCurvature_swap A x k j] at h
    simpa [sub_eq_zero] using h
  -- Exchanging the names of the indices turns the sum into its negative.
  have hneg (j k : ι) : covDeriv A j (fun y ↦ covDeriv A k (fun z ↦ ymCurvature A z j k) y) x =
      -covDeriv A j (fun y ↦ covDeriv A k (fun z ↦ ymCurvature A z k j) y) x := by
    simp only [ymCurvature_swap A _ k j, covDeriv_neg]
  set S := ∑ k, ∑ j, covDeriv A k (fun y ↦ covDeriv A j (fun z ↦ ymCurvature A z j k) y) x
  have hS : S = -S := by
    calc S = ∑ k, ∑ j, covDeriv A j (fun y ↦ covDeriv A k (fun z ↦ ymCurvature A z j k) y) x :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hcomm j k
      _ = ∑ k, ∑ j, -covDeriv A j (fun y ↦ covDeriv A k (fun z ↦ ymCurvature A z k j) y) x :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hneg j k
      _ = -S := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_neg_distrib, S]
  have h2 : (2 : ℝ) • S = 0 := by
    simpa only [two_smul, add_eq_zero_iff_eq_neg] using hS
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end TauCeti.GeometricWaveEquations
