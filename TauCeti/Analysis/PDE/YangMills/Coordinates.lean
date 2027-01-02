/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.YangMills.Calculus
import TauCeti.Analysis.PDE.YangMills.Divergence

/-!
# Coordinate calculus for Yang–Mills potentials

For a potential on `EuclideanSpace ℝ ι` valued in a normed `ℝ`-algebra, this file defines
`TauCeti.GeometricWaveEquations.partialDeriv`, `TauCeti.GeometricWaveEquations.ymCurvature`
and `TauCeti.GeometricWaveEquations.covDeriv`. An example is the matrix algebra
`Matrix (Fin r) (Fin r) ℂ`, whose skew-Hermitian part is the Lie algebra `𝔲(r)`.

The one-form `TauCeti.GeometricWaveEquations.potentialOneForm` of such a potential connects these
operators with the calculus of connections on a normed space:
`TauCeti.GeometricWaveEquations.covDeriv_eq_connectionCovariantDerivative` and
`TauCeti.GeometricWaveEquations.ymCurvature_eq_connectionCurvature`. Linearity of `covDeriv` in the
differentiated function, and regularity of `covDeriv` and `ymCurvature`, follow from the rules for
`TauCeti.connectionCovariantDerivative` and `TauCeti.connectionCurvature`.

The Ricci identity `TauCeti.GeometricWaveEquations.covDeriv_covDeriv_sub_covDeriv_covDeriv`
is obtained from `TauCeti.connectionCovariantDerivative_sub_connectionCovariantDerivative_swap`.
The compatibility identity
`TauCeti.GeometricWaveEquations.sum_covDeriv_sum_covDeriv_ymCurvature_eq_zero`,
`∑_k D_k(∑_j D_jF_{jk}) = 0` for a potential of regularity at least `C³`, is the case of the
standard basis in `TauCeti.sum_connectionCovariantDerivative_curvatureDivergence_eq_zero`.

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

/-! ### Comparison with the calculus of one-forms -/

/-- The one-form `v ↦ ∑ j, v_j A_j(y)` of a potential `A` given by its components `A_j`. -/
def potentialOneForm (A : EuclideanSpace ℝ ι → ι → 𝔸) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] 𝔸 :=
  ∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).smulRight (A y j)

omit [DecidableEq ι] in
/-- The value of the one-form of a potential on a vector. -/
theorem potentialOneForm_apply (A : EuclideanSpace ℝ ι → ι → 𝔸) (y v : EuclideanSpace ℝ ι) :
    potentialOneForm A y v = ∑ j, v j • A y j := by
  simp [potentialOneForm]

/-- The components of the one-form of a potential are the components of the potential. -/
@[simp]
theorem potentialOneForm_apply_single (A : EuclideanSpace ℝ ι → ι → 𝔸) (y : EuclideanSpace ℝ ι)
    (j : ι) : potentialOneForm A y (EuclideanSpace.single j 1) = A y j := by
  simp [potentialOneForm_apply]

omit [DecidableEq ι] in
/-- The one-form of a potential is as regular as the potential. -/
theorem _root_.ContDiffAt.potentialOneForm {n : WithTop ℕ∞} {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {x : EuclideanSpace ℝ ι} (hA : ContDiffAt ℝ n A x) : ContDiffAt ℝ n (potentialOneForm A) x :=
  ContDiffAt.sum fun j _ ↦ (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ ι) 𝔸
    (EuclideanSpace.proj j)).contDiff.contDiffAt.comp x (contDiffAt_pi.1 hA j)

omit [DecidableEq ι] in
/-- The one-form of a potential is differentiable where the potential is. -/
theorem _root_.DifferentiableAt.potentialOneForm {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {x : EuclideanSpace ℝ ι} (hA : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (potentialOneForm A) x := by
  have h (j : ι) : DifferentiableAt ℝ
      (fun y ↦ (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).smulRight (A y j)) x :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ ι) 𝔸
      (EuclideanSpace.proj j)).differentiableAt.comp x (differentiableAt_pi.1 hA j)
  have hs := DifferentiableAt.sum (u := Finset.univ) fun j _ ↦ h j
  rw [Finset.sum_fn] at hs
  exact hs

/-- The coordinate covariant derivative `D_j` is the covariant derivative of the one-form of the
potential in the direction of the `j`-th standard basis vector. -/
theorem covDeriv_eq_connectionCovariantDerivative (A : EuclideanSpace ℝ ι → ι → 𝔸)
    (j : ι) (B : EuclideanSpace ℝ ι → 𝔸) (y : EuclideanSpace ℝ ι) :
    covDeriv A j B y =
      connectionCovariantDerivative ℝ (potentialOneForm A) B y (EuclideanSpace.single j 1) := by
  rw [connectionCovariantDerivative_apply, potentialOneForm_apply_single, Ring.lie_def,
    covDeriv_def, partialDeriv_def]

/-- Where the potential is differentiable, the coordinate curvature `F_{jk}` is the curvature of the
one-form of the potential on the `j`-th and `k`-th standard basis vectors. -/
theorem ymCurvature_eq_connectionCurvature {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {y : EuclideanSpace ℝ ι} (hA : DifferentiableAt ℝ A y) (j k : ι) :
    ymCurvature A y j k = connectionCurvature ℝ (potentialOneForm A) y (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1) := by
  have hpart (i l : ι) : partialDeriv i (fun z ↦ A z l) y =
      fderiv ℝ (potentialOneForm A) y (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) := by
    have hfun : (fun z ↦ A z l) = fun z ↦ potentialOneForm A z (EuclideanSpace.single l 1) :=
      funext fun z ↦ (potentialOneForm_apply_single A z l).symm
    rw [partialDeriv_def, hfun, fderiv_clm_apply (hA.potentialOneForm)
      (differentiableAt_const _)]
    simp
  rw [connectionCurvature_apply, potentialOneForm_apply_single, potentialOneForm_apply_single,
    Ring.lie_def, ymCurvature_def, hpart, hpart]

/-! ### The Ricci identity in coordinates -/

/-- **The Ricci identity** `D_jD_kB − D_kD_jB = [F_{jk}, B]`, for a potential differentiable at
`x` and a function `B` that is `C²` at `x`. -/
theorem covDeriv_covDeriv_sub_covDeriv_covDeriv {n : WithTop ℕ∞} {A : EuclideanSpace ℝ ι → ι → 𝔸}
    {B : EuclideanSpace ℝ ι → 𝔸} {x : EuclideanSpace ℝ ι} (hA : DifferentiableAt ℝ A x)
    (hB : ContDiffAt ℝ n B x) (hn : 2 ≤ n) (j k : ι) :
    covDeriv A j (fun y ↦ covDeriv A k B y) x - covDeriv A k (fun y ↦ covDeriv A j B y) x =
      ymCurvature A x j k * B x - B x * ymCurvature A x j k := by
  have h := connectionCovariantDerivative_sub_connectionCovariantDerivative_swap hB
    (by simpa [minSmoothness_of_isRCLikeNormedField] using hn) (hA.potentialOneForm)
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
  have hF {y : EuclideanSpace ℝ ι} (hy : ContDiffAt ℝ 3 A y) (k : ι) :
      ∑ j, covDeriv A j (fun z ↦ ymCurvature A z j k) y =
        curvatureDivergence (fun j ↦ EuclideanSpace.single j 1) (potentialOneForm A) y
          (EuclideanSpace.single k 1) := by
    rw [curvatureDivergence_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covDeriv_eq_connectionCovariantDerivative, connectionCovariantDerivative_congr rfl]
    filter_upwards [hy.eventually (by simp)] with z hz
    exact ymCurvature_eq_connectionCurvature (hz.differentiableAt three_ne_zero) j k
  rw [← sum_connectionCovariantDerivative_curvatureDivergence_eq_zero
    (e := fun j ↦ EuclideanSpace.single j 1) (hA.potentialOneForm)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [covDeriv_eq_connectionCovariantDerivative, connectionCovariantDerivative_congr rfl]
  filter_upwards [hA.eventually (by simp)] with y hy using hF hy k

end TauCeti.GeometricWaveEquations
