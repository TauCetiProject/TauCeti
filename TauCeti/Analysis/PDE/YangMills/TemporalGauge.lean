/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.FDeriv.MixedPartial
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.PDE.YangMills.GaugeIdentities

/-!
# Yang–Mills fields in the temporal gauge: propagation of the constraint

Let `A = (A_1, …, A_d)` be a potential on `ℝ^d` with values in a normed `ℝ`-algebra `𝔸`, such as
the matrices `𝔲(r)`. Its magnetic curvature is `F_{jk} = ∂_jA_k − ∂_kA_j + [A_j, A_k]`
(`TauCeti.GeometricWaveEquations.ymCurvature`) and its covariant derivative of an `𝔸`-valued
function is `D_jB = ∂_jB + [A_j, B]` (`TauCeti.GeometricWaveEquations.covDeriv`), where
`∂_j` is the partial derivative on `EuclideanSpace ℝ ι`
(`TauCeti.GeometricWaveEquations.partialDeriv`). These are the coordinate forms of main's
`TauCeti.connectionCurvature` and `TauCeti.connectionCovariantDerivative`, through which the
Ricci identity is obtained.

In the temporal gauge `A_0 = 0` the Yang–Mills equation is the evolution system
`∂_t²A_k = ∑_j D_jF_{jk}` together with the constraint `𝒞 = ∑_j D_j∂_tA_j = 0`. The constraint is
propagated: for a potential that is `C³` on `I × ℝ^d` and satisfies the evolution system,
`∂_t𝒞 = ∑_j D_j∂_t²A_j = ∑_{j,k} D_jD_kF_{kj} = 0`, the last identity by the Ricci identity and
the antisymmetry of `F`. So if `I` is an open interval (open and preconnected), the constraint holds
on `I` as soon as it holds at one time, pointwise in space.

## Main results

* `TauCeti.GeometricWaveEquations.covDeriv_covDeriv_sub_covDeriv_covDeriv`: the Ricci identity
  `D_jD_kB − D_kD_jB = [F_{jk}, B]`.
* `TauCeti.GeometricWaveEquations.sum_covDeriv_sum_covDeriv_ymCurvature_eq_zero`: the
  compatibility identity `∑_k D_k(∑_j D_jF_{jk}) = 0` for a `C³` potential.
* `TauCeti.GeometricWaveEquations.hasDerivAt_sum_covDeriv_deriv`: for a `C³` potential,
  `∂_t(∑_j D_j∂_tA_j) = ∑_j D_j∂_t²A_j`.
* `TauCeti.GeometricWaveEquations.sum_covDeriv_deriv_eq_zero_of_evolution`: propagation of the
  constraint for solutions of the evolution system.
* `TauCeti.GeometricWaveEquations.IsTemporalYangMills`: a smooth `U(r)` Yang–Mills field on
  `I × ℝ³` in the temporal gauge, with matrices carrying the Frobenius norm, and
  `TauCeti.GeometricWaveEquations.isTemporalYangMills_iff`: on an open preconnected `I`, it is a
  smooth skew-Hermitian solution of the evolution system that satisfies the constraint at one
  time.

## References

* D. M. Eardley and V. Moncrief, *The global existence of Yang–Mills–Higgs fields in
  4-dimensional Minkowski space. I. Local existence and smoothness properties*, Comm. Math. Phys.
  83 (1982), 171–191: the evolution system and the constraint, (2.14)–(2.15).
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix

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
theorem covDeriv_neg [Finite ι] (A : EuclideanSpace ℝ ι → ι → 𝔸) (j : ι)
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

/-- The covariant derivative of a `C^{n+1}` function by a `C^n` potential is `C^n`. -/
theorem _root_.ContDiffAt.covDeriv {n : ℕ} {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {B : EuclideanSpace ℝ ι → 𝔸} {x : EuclideanSpace ℝ ι} (hA : ContDiffAt ℝ n A x)
    (hB : ContDiffAt ℝ (n + 1) B x) (j : ι) : ContDiffAt ℝ n (fun y ↦ covDeriv A j B y) x := by
  have hAj := contDiffAt_pi.1 hA j
  have hB' : ContDiffAt ℝ n B x := hB.of_le (by norm_cast; omega)
  exact ((hB.fderiv_right le_rfl).clm_apply contDiffAt_const).add
    ((hAj.mul hB').sub (hB'.mul hAj))

/-- The curvature of a `C^{n+1}` potential is `C^n`. -/
theorem _root_.ContDiffAt.ymCurvature {n : ℕ} {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {x : EuclideanSpace ℝ ι} (hA : ContDiffAt ℝ (n + 1) A x) (j k : ι) :
    ContDiffAt ℝ n (fun y ↦ ymCurvature A y j k) x := by
  have hA' : ContDiffAt ℝ n A x := hA.of_le (by norm_cast; omega)
  have hd := hA.fderiv_right le_rfl
  have hpart (i l : ι) : ContDiffAt ℝ n (fun y ↦ partialDeriv i (fun z ↦ A z l) y) x := by
    have h := contDiffAt_pi.1 (hd.clm_apply (contDiffAt_const (c := EuclideanSpace.single i 1))) l
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(hA.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)]
      with y hy
    rw [partialDeriv_def, fderiv_apply hy l]
    rfl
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
theorem covDeriv_covDeriv_sub_covDeriv_covDeriv {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {B : EuclideanSpace ℝ ι → 𝔸} {x : EuclideanSpace ℝ ι} (hA : DifferentiableAt ℝ A x)
    (hB : ContDiffAt ℝ 2 B x) (j k : ι) :
    covDeriv A j (fun y ↦ covDeriv A k B y) x - covDeriv A k (fun y ↦ covDeriv A j B y) x =
      ymCurvature A x j k * B x - B x * ymCurvature A x j k := by
  have h := connectionCovariantDerivative_sub_connectionCovariantDerivative_swap hB
    (by simp [minSmoothness_of_isRCLikeNormedField]) (differentiableAt_oneForm hA)
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  simp only [← covDeriv_eq_connectionCovariantDerivative, ← ymCurvature_eq_connectionCurvature hA,
    Ring.lie_def] at h
  exact h

/-- **The compatibility identity** `∑_k D_k(∑_j D_jF_{jk}) = 0` for a potential that is `C³` at
`x`: the divergence of the Yang–Mills operator vanishes identically. -/
theorem sum_covDeriv_sum_covDeriv_ymCurvature_eq_zero {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {x : EuclideanSpace ℝ ι} (hA : ContDiffAt ℝ 3 A x) :
    ∑ k, covDeriv A k (fun y ↦ ∑ j, covDeriv A j (fun z ↦ ymCurvature A z j k) y) x = 0 := by
  have hA1 : DifferentiableAt ℝ A x := hA.differentiableAt (by simp)
  have hF (j k : ι) : ContDiffAt ℝ 2 (fun z ↦ ymCurvature A z j k) x := hA.ymCurvature j k
  have hDF (j k : ι) : DifferentiableAt ℝ (fun y ↦ covDeriv A j (fun z ↦ ymCurvature A z j k) y)
      x :=
    ((hA.of_le (by norm_num)).covDeriv (n := 1) (hF j k) j).differentiableAt (by simp)
  simp only [covDeriv_sum _ _ _ fun j _ ↦ hDF j _]
  -- By the Ricci identity and `F_{kj} = -F_{jk}`, `D_kD_jF_{jk} = D_jD_kF_{jk}`.
  have hcomm (j k : ι) : covDeriv A k (fun y ↦ covDeriv A j (fun z ↦ ymCurvature A z j k) y) x =
      covDeriv A j (fun y ↦ covDeriv A k (fun z ↦ ymCurvature A z j k) y) x := by
    have h := covDeriv_covDeriv_sub_covDeriv_covDeriv hA1 (hF j k) k j
    rw [ymCurvature_swap A x k j, neg_mul, mul_neg, sub_neg_eq_add, neg_add_cancel,
      sub_eq_zero] at h
    exact h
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
    rw [two_smul]
    nth_rewrite 2 [hS]
    exact add_neg_cancel S
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ### Propagation of the constraint -/

section Propagation

variable {I : Set ℝ} {A : ℝ → EuclideanSpace ℝ ι → ι → 𝔸}

omit [DecidableEq ι] [Fintype ι] in
/-- The time derivative `∂_tA_j(s, y)` of a potential differentiable on `I × ℝ^d` is the
derivative of the uncurried potential in the direction `(1, 0)`. -/
private theorem deriv_eq_fderiv_uncurry [Finite ι] {s : ℝ} {y : EuclideanSpace ℝ ι} (j : ι)
    (hA : DifferentiableAt ℝ (Function.uncurry A) (s, y)) :
    deriv (fun σ ↦ A σ y j) s = fderiv ℝ (Function.uncurry A) (s, y) (1, 0) j := by
  have := Fintype.ofFinite ι
  have hj : DifferentiableAt ℝ (Function.uncurry fun σ z ↦ A σ z j) (s, y) :=
    differentiableAt_pi.1 hA j
  have h := fderiv_uncurry_apply hj (1, 0)
  have h2 : fderiv ℝ (Function.uncurry fun σ z ↦ A σ z j) (s, y) =
      (ContinuousLinearMap.proj j).comp (fderiv ℝ (Function.uncurry A) (s, y)) :=
    fderiv_apply hA j
  rw [h2] at h
  simpa using h.symm

omit [DecidableEq ι] in
/-- For a potential that is `C³` on `I × ℝ^d`, `I` open, the time derivative
`(s, y) ↦ ∂_tA_j(s, y)` is `C²` at every point of `I × ℝ^d`. -/
private theorem contDiffAt_uncurry_deriv (hI : IsOpen I)
    (hA : ContDiffOn ℝ 3 (Function.uncurry A) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    ContDiffAt ℝ 2 (Function.uncurry fun s y ↦ deriv (fun σ ↦ A σ y j) s) (t, x) := by
  have hU : I ×ˢ (univ : Set (EuclideanSpace ℝ ι)) ∈ 𝓝 (t, x) :=
    (hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
  have h3 := hA.contDiffAt hU
  have h := contDiffAt_pi.1 ((h3.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((1 : ℝ), (0 : EuclideanSpace ℝ ι))))) j
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩] with p hp
  exact deriv_eq_fderiv_uncurry j ((hA.contDiffAt ((hI.prod isOpen_univ).mem_nhds hp))
    |>.differentiableAt (by simp))

/-- For a potential that is `C³` on `I × ℝ^d`, `I` open, the time derivative of the constraint
term `D_j∂_tA_j` is `D_j∂_t²A_j`. -/
theorem hasDerivAt_covDeriv_deriv (hI : IsOpen I)
    (hA : ContDiffOn ℝ 3 (Function.uncurry A) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    HasDerivAt (fun s ↦ covDeriv (A s) j (fun y ↦ deriv (fun σ ↦ A σ y j) s) x)
      (covDeriv (A t) j (fun y ↦ deriv (deriv fun σ ↦ A σ y j) t) x) t := by
  have hU : I ×ˢ (univ : Set (EuclideanSpace ℝ ι)) ∈ 𝓝 (t, x) :=
    (hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
  have he := contDiffAt_uncurry_deriv hI hA ht x j
  -- The spatial derivative of `∂_tA_j` and the time derivative commute.
  have h1 := hasDerivAt_fderiv_apply_of_contDiffAt_uncurry he le_rfl (EuclideanSpace.single j 1)
  -- The time derivatives of `A_j(·, x)` and `∂_tA_j(·, x)`.
  have hAj : HasDerivAt (fun s ↦ A s x j) (deriv (fun σ ↦ A σ x j) t) t := by
    refine (DifferentiableAt.hasDerivAt ?_)
    exact (differentiableAt_pi.1 ((hA.contDiffAt hU).differentiableAt (by simp)) j).comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
  have hEj : HasDerivAt (fun s ↦ deriv (fun σ ↦ A σ x j) s)
      (deriv (deriv fun σ ↦ A σ x j) t) t := by
    refine (DifferentiableAt.hasDerivAt ?_)
    exact (he.differentiableAt (by simp)).comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
  have h2 := (hAj.fun_mul hEj).fun_sub (hEj.fun_mul hAj)
  have hfun : (fun s ↦ covDeriv (A s) j (fun y ↦ deriv (fun σ ↦ A σ y j) s) x) =
      fun s ↦ fderiv ℝ (fun y ↦ deriv (fun σ ↦ A σ y j) s) x (EuclideanSpace.single j 1) +
        (A s x j * deriv (fun σ ↦ A σ x j) s - deriv (fun σ ↦ A σ x j) s * A s x j) := by
    funext s
    rw [covDeriv_def, partialDeriv_def]
  rw [hfun]
  convert h1.fun_add h2 using 1
  rw [covDeriv_def, partialDeriv_def]
  noncomm_ring

/-- For a potential that is `C³` on `I × ℝ^d`, `I` open, the constraint
`𝒞 = ∑_j D_j∂_tA_j` has time derivative `∑_j D_j∂_t²A_j`. -/
theorem hasDerivAt_sum_covDeriv_deriv (hI : IsOpen I)
    (hA : ContDiffOn ℝ 3 (Function.uncurry A) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
    (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ ∑ j, covDeriv (A s) j (fun y ↦ deriv (fun σ ↦ A σ y j) s) x)
      (∑ j, covDeriv (A t) j (fun y ↦ deriv (deriv fun σ ↦ A σ y j) t) x) t :=
  HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_covDeriv_deriv hI hA ht x j

/-- **Propagation of the constraint.** Let `I` be open and preconnected and let the potential
`A` be `C³` on `I × ℝ^d` and satisfy the evolution system `∂_t²A_k = ∑_j D_jF_{jk}` of the
Yang–Mills equation in the temporal gauge. If the constraint `∑_j D_j∂_tA_j = 0` holds at a point
`x` at one time `t₀ ∈ I`, it holds at `x` at every time of `I`. -/
theorem sum_covDeriv_deriv_eq_zero_of_evolution (hI : IsOpen I) (hI' : IsPreconnected I)
    (hA : ContDiffOn ℝ 3 (Function.uncurry A) (I ×ˢ univ))
    (hev : ∀ t ∈ I, ∀ x k, deriv (deriv fun s ↦ A s x k) t =
      ∑ j, covDeriv (A t) j (fun y ↦ ymCurvature (A t) y j k) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x : EuclideanSpace ℝ ι}
    (h₀ : ∑ j, covDeriv (A t₀) j (fun y ↦ deriv (fun s ↦ A s y j) t₀) x = 0) {t : ℝ}
    (ht : t ∈ I) : ∑ j, covDeriv (A t) j (fun y ↦ deriv (fun s ↦ A s y j) t) x = 0 := by
  have hderiv (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (fun s ↦ ∑ j, covDeriv (A s) j (fun y ↦ deriv (fun σ ↦ A σ y j) s) x) 0 s := by
    have h := hasDerivAt_sum_covDeriv_deriv hI hA hs x
    have hAs : ContDiffAt ℝ 3 (A s) x :=
      (hA.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    simp only [hev s hs] at h
    rwa [sum_covDeriv_sum_covDeriv_ymCurvature_eq_zero hAs] at h
  rw [← h₀]
  exact hI.is_const_of_deriv_eq_zero hI' (fun s hs ↦ (hderiv s hs).differentiableAt
    |>.differentiableWithinAt) (fun s hs ↦ (hderiv s hs).deriv) ht ht₀

end Propagation

/-! ### Yang–Mills fields with structure group `U(r)` -/

section UnitaryGroup

attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra

variable (r : ℕ) in
/-- A smooth solution on `I × ℝ³` of the Yang–Mills equation with structure group `U(r)` in the
temporal gauge `A₀ = 0`: the potential is skew-Hermitian, `∂_t²A_k = Σ_j D_jF_{jk}`, and the
constraint `Σ_j D_j∂_tA_j = 0` holds. Matrices carry the Frobenius norm. Time derivatives are
two-sided, so `I` should be open. -/
def IsTemporalYangMills (I : Set ℝ) (A : ℝ → E3 → Fin 3 → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry A) (I ×ˢ univ) ∧ ∀ t ∈ I, ∀ x,
    (∀ j, (A t x j)ᴴ = -A t x j) ∧
    (∀ k, deriv (deriv fun s ↦ A s x k) t =
      ∑ j, covDeriv (A t) j (fun y ↦ ymCurvature (A t) y j k) x) ∧
    ∑ j, covDeriv (A t) j (fun y ↦ deriv (fun s ↦ A s y j) t) x = 0

variable {r : ℕ}

theorem isTemporalYangMills_def (I : Set ℝ) (A : ℝ → E3 → Fin 3 → Matrix (Fin r) (Fin r) ℂ) :
    IsTemporalYangMills r I A ↔ ContDiffOn ℝ ∞ (Function.uncurry A) (I ×ˢ univ) ∧ ∀ t ∈ I, ∀ x,
      (∀ j, (A t x j)ᴴ = -A t x j) ∧
      (∀ k, deriv (deriv fun s ↦ A s x k) t =
        ∑ j, covDeriv (A t) j (fun y ↦ ymCurvature (A t) y j k) x) ∧
      ∑ j, covDeriv (A t) j (fun y ↦ deriv (fun s ↦ A s y j) t) x = 0 :=
  Iff.rfl

/-- On an open preconnected set of times `I`, a smooth skew-Hermitian solution of the evolution
system `∂_t²A_k = Σ_j D_jF_{jk}` is a Yang–Mills field in the temporal gauge as soon as the
constraint `Σ_j D_j∂_tA_j = 0` holds at one time `t₀ ∈ I`. -/
theorem isTemporalYangMills_iff {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {A : ℝ → E3 → Fin 3 → Matrix (Fin r) (Fin r) ℂ} :
    IsTemporalYangMills r I A ↔ ContDiffOn ℝ ∞ (Function.uncurry A) (I ×ˢ univ) ∧
      (∀ t ∈ I, ∀ x, (∀ j, (A t x j)ᴴ = -A t x j) ∧
        ∀ k, deriv (deriv fun s ↦ A s x k) t =
          ∑ j, covDeriv (A t) j (fun y ↦ ymCurvature (A t) y j k) x) ∧
      ∀ x, ∑ j, covDeriv (A t₀) j (fun y ↦ deriv (fun s ↦ A s y j) t₀) x = 0 := by
  constructor
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun t ht x ↦ ⟨(h t ht x).1, (h t ht x).2.1⟩, fun x ↦ (h t₀ ht₀ x).2.2⟩
  · rintro ⟨hA, h, h₀⟩
    refine ⟨hA, fun t ht x ↦ ⟨(h t ht x).1, (h t ht x).2, ?_⟩⟩
    exact sum_covDeriv_deriv_eq_zero_of_evolution hI hI' (hA.of_le (by norm_cast))
      (fun t ht x ↦ (h t ht x).2) ht₀ (h₀ x) ht

end UnitaryGroup

end TauCeti.GeometricWaveEquations
