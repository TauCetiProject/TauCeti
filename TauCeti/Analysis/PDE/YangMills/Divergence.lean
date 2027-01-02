/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.YangMills.Calculus
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# The covariant divergence of the curvature

Let `A : W → W →L[ℝ] 𝔸` be a connection on a real normed space `W` with values in a normed algebra,
with curvature `F`, and let `e` be a finite family of vectors of `W`. This file studies the
operator

`(D^ℓ F_ℓ)_v = ∑ ℓ, D_{e ℓ} F_{e ℓ, v}`,

the left-hand side of the Yang–Mills equation when `e` is an orthonormal basis of a Euclidean space
`W`. The family is not required to span `W`, so that the operator can also be taken along the space
variables of a connection on space-time, as in the Yang–Mills heat flow. No inner product on `W` is
used; for the image of an orthonormal basis under a linear map the operator does not depend on
the basis.

The linearisations in the direction of an `𝔸`-valued one-form `B` are
`(d_A B)_{vw} = D_vB_w - D_wB_v` for the curvature, and
`∑ ℓ, (D_{e ℓ} (d_A B)_{e ℓ, v} + [B_{e ℓ}, F_{e ℓ, v}])` for the divergence. All identities below
are pointwise, under the differentiability hypotheses at the point which each theorem states. The
formula for the curl of `D^ℓ F_ℓ`, the identity `D^k D^ℓ F_{ℓk} = 0` and the
formulas for the variations in the directions `B = D C` and `B = F_{u ·}` follow from the Ricci and
Bianchi identities.

## Main definitions

* `TauCeti.connectionLaplacian`: `Δ_A B = ∑ ℓ, D_{e ℓ} D_{e ℓ} B`.
* `TauCeti.curvatureDivergence`: `(D^ℓ F_ℓ)_v`.
* `TauCeti.curvatureVariation`: `(d_A B)_{vw} = D_vB_w - D_wB_v`.
* `TauCeti.curvatureDivergenceVariation`: the linearisation of `D^ℓ F_ℓ`.

## Main results

* `TauCeti.curvatureDivergence_eq_connectionLaplacian_sub`: `D^ℓF_{ℓv} = D^ℓD_ℓA_v - D^ℓ∂_vA_ℓ`.
* `TauCeti.connectionLaplacian_gaugeAction`, `TauCeti.curvatureDivergence_gaugeAction`: `Δ_A` and
  `D^ℓ F_ℓ` transform by `Ad(O)`.
* `TauCeti.connectionCovariantDerivative_curvatureDivergence_sub_swap`: the identity
  `D_v(D^ℓ F_{ℓw}) - D_w(D^ℓ F_{ℓv}) = Δ_A F_{vw} - 2 ∑ ℓ, [F_{vℓ}, F_{wℓ}]`.
* `TauCeti.sum_connectionCovariantDerivative_curvatureDivergence_eq_zero`: `D^k D^ℓ F_{ℓk} = 0`.
* `TauCeti.curvatureDivergence_eq_zero_of_connectionCurvature_eventuallyEq_zero`: `D^ℓ F_ℓ` vanishes
  where the connection is flat in a neighbourhood.
* `ContDiffAt.connectionLaplacian`, `ContDiffAt.curvatureDivergence`,
  `ContDiffAt.curvatureVariation`, `ContDiffAt.curvatureDivergenceVariation`: regularity.
* `TauCeti.connectionLaplacian_smul_family`, `TauCeti.curvatureDivergence_smul_family`,
  `TauCeti.curvatureDivergenceVariation_smul_family`: rescaling the family `e` by `c` multiplies
  the operators by `c ^ 2`.
* `TauCeti.curvatureVariation_swap`, `TauCeti.curvatureVariation_add_right`,
  `TauCeti.curvatureVariation_smul_right`, `TauCeti.curvatureDivergenceVariation_add_right`,
  `TauCeti.curvatureDivergenceVariation_smul_right`: the variations are antisymmetric, respectively
  linear, in their vector arguments.
* `TauCeti.curvatureVariation_gaugeAction`, `TauCeti.curvatureDivergenceVariation_gaugeAction`: the
  variations transform by `Ad(O)` if both the connection and the direction are transformed.
* `TauCeti.hasDerivAt_connectionCurvature_add_smul`,
  `TauCeti.hasDerivAt_curvatureDivergence_add_smul`: the variations are derivatives along `A + t B`.
* `TauCeti.curvatureVariation_connectionCovariantDerivative`,
  `TauCeti.curvatureDivergenceVariation_connectionCovariantDerivative`: the variations in the
  infinitesimal gauge direction `B = D C` are `[F_{vw}, C]` and `[(D^ℓ F_ℓ)_v, C]`.
* `TauCeti.curvatureVariation_connectionCurvature`,
  `TauCeti.curvatureDivergenceVariation_connectionCurvature`: the variations in the direction
  `B = F_{u ·}` are `D_u F_{vw}` and `D_u (D^ℓ F_ℓ)_v`.
* `TauCeti.connectionLaplacian_comp_orthonormalBasis`,
  `TauCeti.curvatureDivergence_comp_orthonormalBasis`,
  `TauCeti.curvatureDivergenceVariation_comp_orthonormalBasis`: the operators do not depend on the
  orthonormal basis.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Sections 1 and 5.
-/

public section

noncomputable section

open ContinuousLinearMap Filter
open scoped ContDiff Ring Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι W W' 𝔸 : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-! ### Definitions -/

/-- The **covariant Laplacian** `Δ_A B = ∑ ℓ, D_{e ℓ} D_{e ℓ} B` along a finite family of
vectors `e`. -/
def connectionLaplacian (e : ι → W) (A : W → W →L[ℝ] 𝔸) (B : W → 𝔸) (x : W) : 𝔸 :=
  ∑ ℓ, connectionCovariantDerivative ℝ A
    (fun y ↦ connectionCovariantDerivative ℝ A B y (e ℓ)) x (e ℓ)

/-- The **covariant divergence of the curvature** `(D^ℓ F_ℓ)_v = ∑ ℓ, D_{e ℓ} F_{e ℓ, v}` along a
finite family of vectors `e`. -/
def curvatureDivergence (e : ι → W) (A : W → W →L[ℝ] 𝔸) (x v : W) : 𝔸 :=
  ∑ ℓ, connectionCovariantDerivative ℝ A
    (fun y ↦ connectionCurvature ℝ A y (e ℓ) v) x (e ℓ)

/-- The **first variation of the curvature** `(d_A B)_{vw} = D_vB_w - D_wB_v` in the direction of
a one-form `B`. -/
def curvatureVariation (A B : W → W →L[ℝ] 𝔸) (x v w : W) : 𝔸 :=
  connectionCovariantDerivative ℝ A (fun y ↦ B y w) x v -
    connectionCovariantDerivative ℝ A (fun y ↦ B y v) x w

/-- The **first variation of the covariant divergence of the curvature** in the direction of a
one-form `B`, which is `∑ ℓ, (D_{e ℓ} (d_A B)_{e ℓ, v} + [B_{e ℓ}, F_{e ℓ, v}])`. -/
def curvatureDivergenceVariation (e : ι → W) (A B : W → W →L[ℝ] 𝔸) (x v : W) : 𝔸 :=
  ∑ ℓ, (connectionCovariantDerivative ℝ A (fun y ↦ curvatureVariation A B y (e ℓ) v) x (e ℓ) +
    ⁅B x (e ℓ), connectionCurvature ℝ A x (e ℓ) v⁆)

variable {e : ι → W} {A A' B B' : W → W →L[ℝ] 𝔸} {C C' : W → 𝔸} {x : W}

theorem connectionLaplacian_def (e : ι → W) (A : W → W →L[ℝ] 𝔸) (C : W → 𝔸) (x : W) :
    connectionLaplacian e A C x = ∑ ℓ, connectionCovariantDerivative ℝ A
      (fun y ↦ connectionCovariantDerivative ℝ A C y (e ℓ)) x (e ℓ) :=
  (rfl)

theorem curvatureDivergence_def (e : ι → W) (A : W → W →L[ℝ] 𝔸) (x v : W) :
    curvatureDivergence e A x v = ∑ ℓ, connectionCovariantDerivative ℝ A
      (fun y ↦ connectionCurvature ℝ A y (e ℓ) v) x (e ℓ) :=
  (rfl)

theorem curvatureVariation_def (A B : W → W →L[ℝ] 𝔸) (x v w : W) :
    curvatureVariation A B x v w =
      connectionCovariantDerivative ℝ A (fun y ↦ B y w) x v -
        connectionCovariantDerivative ℝ A (fun y ↦ B y v) x w :=
  (rfl)

theorem curvatureDivergenceVariation_def (e : ι → W) (A B : W → W →L[ℝ] 𝔸) (x v : W) :
    curvatureDivergenceVariation e A B x v =
      ∑ ℓ, (connectionCovariantDerivative ℝ A
        (fun y ↦ curvatureVariation A B y (e ℓ) v) x (e ℓ) +
          ⁅B x (e ℓ), connectionCurvature ℝ A x (e ℓ) v⁆) :=
  (rfl)

/-! ### Regularity and locality -/

section Regularity

omit [Fintype ι]

/-- The components of the first variation of the curvature are `C^m` for a `C^m` connection and a
`C^n` variation when `m + 1 ≤ n`. -/
theorem _root_.ContDiffAt.curvatureVariation {m n : ℕ∞ω} (hA : ContDiffAt ℝ m A x)
    (hB : ContDiffAt ℝ n B x) (hmn : m + 1 ≤ n) (v w : W) :
    ContDiffAt ℝ m (fun y ↦ curvatureVariation A B y v w) x := by
  simp only [curvatureVariation_def]
  exact (hA.connectionCovariantDerivative_apply (hB.clm_apply contDiffAt_const) hmn v).sub
    (hA.connectionCovariantDerivative_apply (hB.clm_apply contDiffAt_const) hmn w)

private theorem differentiableAt_connectionCovariantDerivative (hA : DifferentiableAt ℝ A x)
    (hC : ContDiffAt ℝ 2 C x) (v : W) :
    DifferentiableAt ℝ (fun y ↦ connectionCovariantDerivative ℝ A C y v) x :=
  hA.connectionCovariantDerivative_apply (hC.differentiableAt two_ne_zero)
    ((hC.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) v

/-- The components of the first variation of the curvature are differentiable where the connection
is differentiable and the variation is `C²`. -/
theorem _root_.DifferentiableAt.curvatureVariation (hA : DifferentiableAt ℝ A x)
    (hB : ContDiffAt ℝ 2 B x) (v w : W) :
    DifferentiableAt ℝ (fun y ↦ curvatureVariation A B y v w) x := by
  simp only [curvatureVariation_def]
  have h (u a : W) := differentiableAt_connectionCovariantDerivative hA
    (hB.clm_apply (contDiffAt_const (c := u))) a
  exact (h w v).fun_sub (h v w)

end Regularity

/-- The covariant divergence of the curvature of a `C^n` connection is `C^m` when `m + 2 ≤ n`. -/
theorem _root_.ContDiffAt.curvatureDivergence {m n : ℕ∞ω} (hA : ContDiffAt ℝ n A x)
    (hmn : m + 2 ≤ n) (v : W) : ContDiffAt ℝ m (fun y ↦ curvatureDivergence e A y v) x := by
  have h : m + 1 + 1 ≤ n := by rwa [add_assoc, one_add_one_eq_two]
  simp only [curvatureDivergence_def]
  exact ContDiffAt.sum fun ℓ _ ↦ (hA.of_le
    (le_self_add.trans hmn)).connectionCovariantDerivative_apply
      (hA.connectionCurvature_apply h (e ℓ) v) le_rfl (e ℓ)

/-- The covariant Laplacian of a `C^n` function for a `C^(m + 1)` connection is `C^m` when
`m + 2 ≤ n`. -/
theorem _root_.ContDiffAt.connectionLaplacian {m n : ℕ∞ω} (hA : ContDiffAt ℝ (m + 1) A x)
    (hC : ContDiffAt ℝ n C x) (hmn : m + 2 ≤ n) :
    ContDiffAt ℝ m (connectionLaplacian e A C) x := by
  have h : m + 1 + 1 ≤ n := by rwa [add_assoc, one_add_one_eq_two]
  rw [funext (connectionLaplacian_def e A C)]
  exact ContDiffAt.sum fun ℓ _ ↦ (hA.of_le le_self_add).connectionCovariantDerivative_apply
    (hA.connectionCovariantDerivative_apply hC h (e ℓ)) le_rfl (e ℓ)

/-- The first variation of `D^ℓ F_ℓ` is `C^m` for a `C^(m + 1)` connection and a `C^n` variation
when `m + 2 ≤ n`. -/
theorem _root_.ContDiffAt.curvatureDivergenceVariation {m n : ℕ∞ω}
    (hA : ContDiffAt ℝ (m + 1) A x) (hB : ContDiffAt ℝ n B x) (hmn : m + 2 ≤ n) (v : W) :
    ContDiffAt ℝ m (fun y ↦ curvatureDivergenceVariation e A B y v) x := by
  have h : m + 1 + 1 ≤ n := by rwa [add_assoc, one_add_one_eq_two]
  simp only [curvatureDivergenceVariation_def, Ring.lie_def]
  refine ContDiffAt.sum fun ℓ _ ↦ ((hA.of_le le_self_add).connectionCovariantDerivative_apply
    (hA.curvatureVariation hB h (e ℓ) v) le_rfl (e ℓ)).add ?_
  have hB' : ContDiffAt ℝ m (fun y ↦ B y (e ℓ)) x :=
    (hB.of_le (le_self_add.trans hmn)).clm_apply contDiffAt_const
  have hF := hA.connectionCurvature_apply le_rfl (e ℓ) v
  exact (hB'.mul hF).sub (hF.mul hB')

/-- The covariant divergence of the curvature at `x` depends only on the germ of the connection
at `x`. -/
theorem _root_.Filter.EventuallyEq.curvatureDivergence_eq (hA : A =ᶠ[𝓝 x] A') (v : W) :
    curvatureDivergence e A x v = curvatureDivergence e A' x v := by
  simp only [curvatureDivergence_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [connectionCovariantDerivative_congr hA.self_of_nhds
    (hA.eventuallyEq_nhds.mono fun y hy ↦ by rw [hy.connectionCurvature_eq])]

/-- The covariant divergence of the curvature is additive in its free argument, at a point where the
curvature is differentiable. -/
theorem curvatureDivergence_add_right (hA : DifferentiableAt ℝ (connectionCurvature ℝ A) x)
    (v w : W) : curvatureDivergence e A x (v + w) =
      curvatureDivergence e A x v + curvatureDivergence e A x w := by
  simp only [curvatureDivergence_def, ← Finset.sum_add_distrib, map_add]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [connectionCovariantDerivative_add (by fun_prop) (by fun_prop), add_apply]

/-- The covariant divergence of the curvature is homogeneous in its free argument. -/
@[simp]
theorem curvatureDivergence_smul_right (c : ℝ) (v : W) :
    curvatureDivergence e A x (c • v) = c • curvatureDivergence e A x v := by
  simp only [curvatureDivergence_def, Finset.smul_sum, map_smul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [connectionCovariantDerivative_const_smul c, smul_apply]

/-- The covariant divergence of the curvature vanishes at `x` if the connection is flat near `x`. -/
theorem curvatureDivergence_eq_zero_of_connectionCurvature_eventuallyEq_zero
    (hA : connectionCurvature ℝ A =ᶠ[𝓝 x] 0) (v : W) : curvatureDivergence e A x v = 0 := by
  rw [curvatureDivergence_def]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  have hev : (fun y ↦ connectionCurvature ℝ A y (e ℓ) v) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    hA.mono fun y hy ↦ by simp only [hy, Pi.zero_apply, zero_apply]
  rw [connectionCovariantDerivative_congr rfl hev, connectionCovariantDerivative_zero, zero_apply]

/-- Rescaling the family of vectors by `c` multiplies the covariant divergence of the curvature by
`c ^ 2`. -/
theorem curvatureDivergence_smul_family (c : ℝ) (v : W) :
    curvatureDivergence (fun ℓ ↦ c • e ℓ) A x v = c ^ 2 • curvatureDivergence e A x v := by
  simp only [curvatureDivergence_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [map_smul, smul_apply]
  rw [connectionCovariantDerivative_const_smul c, smul_apply, smul_smul, pow_two]

/-- The covariant divergence `∑ i, D_{L (b i)} G_{L (b i)}` of a one-form `G`, linear in its vector
argument near `x`, does not depend on the orthonormal basis `b`. -/
private theorem sum_connectionCovariantDerivative_comp_orthonormalBasis {E κ κ' : Type*} [Fintype κ]
    [Fintype κ'] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis κ ℝ E)
    (b' : OrthonormalBasis κ' ℝ E) (L : E →ₗ[ℝ] W) {G : W → W → 𝔸}
    (hG : ∀ u, DifferentiableAt ℝ (fun y ↦ G y u) x)
    (hadd : ∀ u₁ u₂, ∀ᶠ y in 𝓝 x, G y (u₁ + u₂) = G y u₁ + G y u₂)
    (hsmul : ∀ (c : ℝ) (u y : W), G y (c • u) = c • G y u) :
    ∑ i, connectionCovariantDerivative ℝ A (fun y ↦ G y (L (b i))) x (L (b i)) =
      ∑ i, connectionCovariantDerivative ℝ A (fun y ↦ G y (L (b' i))) x (L (b' i)) := by
  have := Module.Finite.of_basis b.toBasis
  -- The summand is a bilinear form `T` evaluated twice at the same basis vector.
  let T : E →ₗ[ℝ] E →ₗ[ℝ] 𝔸 := LinearMap.mk₂ ℝ
    (fun u u' ↦ connectionCovariantDerivative ℝ A (fun y ↦ G y (L u)) x (L u'))
    (fun u₁ u₂ u' ↦ by
      rw [map_add, connectionCovariantDerivative_congr rfl (hadd _ _),
        connectionCovariantDerivative_add (hG _) (hG _), add_apply])
    (fun c u u' ↦ by
      simp only [map_smul, hsmul, connectionCovariantDerivative_const_smul, smul_apply])
    (fun u u₁ u₂ ↦ by simp only [map_add])
    (fun c u u' ↦ by simp only [map_smul])
  exact (LinearMap.BilinMap.metricTrace_eq_sum T b).symm.trans
    (LinearMap.BilinMap.metricTrace_eq_sum T b')

/-- **Independence of the orthonormal basis.** At a point where the curvature is differentiable, its
covariant divergence along the image of an orthonormal basis of a Euclidean space under a linear map
does not depend on the basis. -/
theorem curvatureDivergence_comp_orthonormalBasis {E κ κ' : Type*} [Fintype κ] [Fintype κ']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis κ ℝ E)
    (b' : OrthonormalBasis κ' ℝ E) (L : E →ₗ[ℝ] W)
    (hA : DifferentiableAt ℝ (connectionCurvature ℝ A) x) (v : W) :
    curvatureDivergence (fun i ↦ L (b i)) A x v = curvatureDivergence (fun i ↦ L (b' i)) A x v := by
  simp only [curvatureDivergence_def]
  exact sum_connectionCovariantDerivative_comp_orthonormalBasis b b' L
    (G := fun y u ↦ connectionCurvature ℝ A y u v) (fun u ↦ by fun_prop)
    (fun u₁ u₂ ↦ .of_forall fun y ↦ by rw [map_add, add_apply])
    (fun c u y ↦ by rw [map_smul, smul_apply])

/-- The covariant divergence of the curvature in terms of the connection, where it is `C²`:
`D^ℓF_{ℓv} = D^ℓD_ℓA_v - D^ℓ∂_vA_ℓ`. -/
theorem curvatureDivergence_eq_connectionLaplacian_sub (hA : ContDiffAt ℝ 2 A x) (v : W) :
    curvatureDivergence e A x v = connectionLaplacian e A (fun y ↦ A y v) x -
      ∑ ℓ, connectionCovariantDerivative ℝ A (fun y ↦ fderiv ℝ A y v (e ℓ)) x (e ℓ) := by
  rw [curvatureDivergence_def, connectionLaplacian_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hev : (fun y ↦ connectionCurvature ℝ A y (e ℓ) v) =ᶠ[𝓝 x]
      fun y ↦ connectionCovariantDerivative ℝ A (fun z ↦ A z v) y (e ℓ) -
        fderiv ℝ A y v (e ℓ) := by
    filter_upwards [hA.eventually (by simp)] with y hy
    rw [connectionCurvature_apply_swap A y v (e ℓ), connectionCurvature_apply_eq_fderiv_sub
      (hy.differentiableAt two_ne_zero), neg_sub]
  rw [connectionCovariantDerivative_congr rfl hev, connectionCovariantDerivative_sub
    (((hA.of_le (by norm_num)).connectionCovariantDerivative_apply (m := 1)
      (hA.clm_apply contDiffAt_const) (by norm_num) _).differentiableAt one_ne_zero)
    ((((hA.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero), sub_apply]

/-! ### The covariant Laplacian -/

/-- The covariant Laplacian at `x` depends only on the germs at `x` of the connection and of the
function. -/
theorem _root_.Filter.EventuallyEq.connectionLaplacian_eq (hA : A =ᶠ[𝓝 x] A')
    (hC : C =ᶠ[𝓝 x] C') : connectionLaplacian e A C x = connectionLaplacian e A' C' x := by
  simp only [connectionLaplacian_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [connectionCovariantDerivative_congr hA.self_of_nhds
    ((hA.and hC.eventuallyEq_nhds).mono fun y hy ↦ by
      rw [connectionCovariantDerivative_congr hy.1 hy.2])]

/-- The covariant Laplacian of the zero function vanishes. -/
@[simp]
theorem connectionLaplacian_zero : connectionLaplacian e A (fun _ ↦ 0) x = 0 := by
  simp only [connectionLaplacian_def, connectionCovariantDerivative_zero, zero_apply,
    Finset.sum_const_zero]

/-- The covariant Laplacian commutes with negation. -/
@[simp]
theorem connectionLaplacian_neg :
    connectionLaplacian e A (fun y ↦ -C y) x = -connectionLaplacian e A C x := by
  simp only [connectionLaplacian_def, connectionCovariantDerivative_neg, neg_apply,
    Finset.sum_neg_distrib]

/-- The covariant Laplacian commutes with multiplication by real constants. -/
@[simp]
theorem connectionLaplacian_const_smul (c : ℝ) :
    connectionLaplacian e A (fun y ↦ c • C y) x = c • connectionLaplacian e A C x := by
  simp only [connectionLaplacian_def, connectionCovariantDerivative_const_smul, smul_apply,
    Finset.smul_sum]

/-- Rescaling the family of vectors by `c` multiplies the covariant Laplacian by `c ^ 2`. -/
theorem connectionLaplacian_smul_family (c : ℝ) :
    connectionLaplacian (fun ℓ ↦ c • e ℓ) A C x = c ^ 2 • connectionLaplacian e A C x := by
  simp only [connectionLaplacian_def, map_smul, connectionCovariantDerivative_const_smul,
    smul_apply, smul_smul, pow_two, Finset.smul_sum]

/-- The covariant Laplacian is additive on `C²` functions, for a differentiable connection. -/
theorem connectionLaplacian_add (hA : DifferentiableAt ℝ A x) (hC : ContDiffAt ℝ 2 C x)
    (hC' : ContDiffAt ℝ 2 C' x) : connectionLaplacian e A (fun y ↦ C y + C' y) x =
      connectionLaplacian e A C x + connectionLaplacian e A C' x := by
  simp only [connectionLaplacian_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hev : (fun y ↦ connectionCovariantDerivative ℝ A (fun y ↦ C y + C' y) y (e ℓ)) =ᶠ[𝓝 x]
      fun y ↦ connectionCovariantDerivative ℝ A C y (e ℓ) +
        connectionCovariantDerivative ℝ A C' y (e ℓ) := by
    filter_upwards [hC.eventually (by simp), hC'.eventually (by simp)] with y hy hy'
    rw [connectionCovariantDerivative_add (hy.differentiableAt two_ne_zero)
      (hy'.differentiableAt two_ne_zero), add_apply]
  rw [connectionCovariantDerivative_congr rfl hev, connectionCovariantDerivative_add
    (differentiableAt_connectionCovariantDerivative hA hC _)
    (differentiableAt_connectionCovariantDerivative hA hC' _), add_apply]

/-- The covariant Laplacian of a difference of `C²` functions, for a differentiable connection. -/
theorem connectionLaplacian_sub (hA : DifferentiableAt ℝ A x) (hC : ContDiffAt ℝ 2 C x)
    (hC' : ContDiffAt ℝ 2 C' x) : connectionLaplacian e A (fun y ↦ C y - C' y) x =
      connectionLaplacian e A C x - connectionLaplacian e A C' x := by
  simp only [sub_eq_add_neg, connectionLaplacian_add hA hC hC'.neg, connectionLaplacian_neg]

/-- **Independence of the orthonormal basis.** Along the image of an orthonormal basis of a
Euclidean space under a linear map, the covariant Laplacian of a `C²` function for a differentiable
connection does not depend on the basis. -/
theorem connectionLaplacian_comp_orthonormalBasis {E κ κ' : Type*} [Fintype κ] [Fintype κ']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis κ ℝ E)
    (b' : OrthonormalBasis κ' ℝ E) (L : E →ₗ[ℝ] W) (hA : DifferentiableAt ℝ A x)
    (hC : ContDiffAt ℝ 2 C x) :
    connectionLaplacian (fun i ↦ L (b i)) A C x = connectionLaplacian (fun i ↦ L (b' i)) A C x := by
  simp only [connectionLaplacian_def]
  exact sum_connectionCovariantDerivative_comp_orthonormalBasis b b' L
    (fun u ↦ differentiableAt_connectionCovariantDerivative hA hC u)
    (fun u₁ u₂ ↦ .of_forall fun y ↦ map_add _ _ _) (fun c u y ↦ map_smul _ _ _)

/-! ### Covariance under gauge transformations -/

/-- **The covariant Laplacian transforms by the adjoint action**,
`Δ_{O·A} (Ad(O) C) = Ad(O) (Δ_A C)`, at a point where `O` is `C¹` with invertible value, `A` is
differentiable and `C` is `C²`. -/
theorem connectionLaplacian_gaugeAction [HasSummableGeomSeries 𝔸] {O : W → 𝔸}
    (hO : ContDiffAt ℝ 1 O x) (hOx : IsUnit (O x)) (hA : DifferentiableAt ℝ A x)
    (hC : ContDiffAt ℝ 2 C x) :
    connectionLaplacian e (gaugeAction ℝ O A) (fun y ↦ O y * C y * (O y)⁻¹ʳ) x =
      O x * connectionLaplacian e A C x * (O x)⁻¹ʳ := by
  have hO1 : DifferentiableAt ℝ O x := hO.differentiableAt one_ne_zero
  have hev (ℓ : ι) : (fun y ↦ connectionCovariantDerivative ℝ (gaugeAction ℝ O A)
      (fun y ↦ O y * C y * (O y)⁻¹ʳ) y (e ℓ)) =ᶠ[𝓝 x]
      fun y ↦ O y * connectionCovariantDerivative ℝ A C y (e ℓ) * (O y)⁻¹ʳ := by
    filter_upwards [hO.eventually (by simp), hC.eventually (by simp),
      hO1.continuousAt.eventually (Units.isOpen.eventually_mem hOx)] with y hOy hCy huy
    rw [connectionCovariantDerivative_gaugeAction (hOy.differentiableAt one_ne_zero) huy
      (hCy.differentiableAt two_ne_zero)]
    simp
  simp only [connectionLaplacian_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [connectionCovariantDerivative_congr rfl (hev ℓ), connectionCovariantDerivative_gaugeAction
    hO1 hOx (differentiableAt_connectionCovariantDerivative hA hC _)]
  simp

/-- **The covariant divergence of the curvature transforms by the adjoint action**,
`D^ℓ F[O·A]_ℓ = Ad(O) D^ℓ F[A]_ℓ`, at a point where `O` and `A` are `C²` and the value of `O` is
invertible. -/
theorem curvatureDivergence_gaugeAction [HasSummableGeomSeries 𝔸] {O : W → 𝔸}
    (hO : ContDiffAt ℝ 2 O x) (hOx : IsUnit (O x)) (hA : ContDiffAt ℝ 2 A x) (v : W) :
    curvatureDivergence e (gaugeAction ℝ O A) x v =
      O x * curvatureDivergence e A x v * (O x)⁻¹ʳ := by
  have hO1 : DifferentiableAt ℝ O x := hO.differentiableAt two_ne_zero
  have hev (ℓ : ι) : (fun y ↦ connectionCurvature ℝ (gaugeAction ℝ O A) y (e ℓ) v) =ᶠ[𝓝 x]
      fun y ↦ O y * connectionCurvature ℝ A y (e ℓ) v * (O y)⁻¹ʳ := by
    filter_upwards [hO.eventually (by simp), hA.eventually (by simp),
      hO1.continuousAt.eventually (Units.isOpen.eventually_mem hOx)] with y hOy hAy huy
    exact connectionCurvature_gaugeAction hOy
      (by simp [minSmoothness_of_isRCLikeNormedField]) huy (hAy.differentiableAt two_ne_zero) _ _
  simp only [curvatureDivergence_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [connectionCovariantDerivative_congr rfl (hev ℓ), connectionCovariantDerivative_gaugeAction
    hO1 hOx ((hA.connectionCurvature_apply (m := 1) (by norm_num) _ _).differentiableAt
      one_ne_zero)]
  simp

/-! ### Consequences of the Ricci and Bianchi identities -/

/-- The Ricci identity over `ℝ`, for the components of the curvature of a `C³` connection. -/
private theorem connectionCovariantDerivative_connectionCovariantDerivative_connectionCurvature
    (hA : ContDiffAt ℝ 3 A x) (u v w a : W) :
    connectionCovariantDerivative ℝ A (fun y ↦ connectionCovariantDerivative ℝ A
        (fun z ↦ connectionCurvature ℝ A z w a) y v) x u =
      connectionCovariantDerivative ℝ A (fun y ↦ connectionCovariantDerivative ℝ A
        (fun z ↦ connectionCurvature ℝ A z w a) y u) x v +
        ⁅connectionCurvature ℝ A x u v, connectionCurvature ℝ A x w a⁆ := by
  rw [← connectionCovariantDerivative_sub_connectionCovariantDerivative_swap
    (hA.connectionCurvature_apply (m := 2) (by norm_num) w a)
    (by simp [minSmoothness_of_isRCLikeNormedField]) (hA.differentiableAt three_ne_zero)]
  abel

private theorem differentiableAt_connectionCovariantDerivative_connectionCurvature
    (hA : ContDiffAt ℝ 3 A x) (u v w : W) :
    DifferentiableAt ℝ (fun y ↦ connectionCovariantDerivative ℝ A
      (fun z ↦ connectionCurvature ℝ A z v w) y u) x :=
  ((hA.of_le (by norm_num)).connectionCovariantDerivative_apply (m := 1)
    (hA.connectionCurvature_apply (m := 2) (by norm_num) v w) (by norm_num) u).differentiableAt
      one_ne_zero

/-- **The variation of the curvature in the direction `F_{u ·}`** is `D_u F_{vw}` for a `C²`
connection: this is the Bianchi identity. -/
theorem curvatureVariation_connectionCurvature (hA : ContDiffAt ℝ 2 A x) (u v w : W) :
    curvatureVariation A (fun y ↦ connectionCurvature ℝ A y u) x v w =
      connectionCovariantDerivative ℝ A (fun y ↦ connectionCurvature ℝ A y v w) x u := by
  have h := connectionCurvature_bianchi hA
    (by simp [minSmoothness_of_isRCLikeNormedField]) u v w
  rw [show (fun y ↦ connectionCurvature ℝ A y w u) = fun y ↦ -connectionCurvature ℝ A y u w from
    funext fun y ↦ connectionCurvature_apply_swap A y u w, connectionCovariantDerivative_neg,
    neg_apply] at h
  rw [curvatureVariation_def]
  linear_combination (norm := abel) -h

/-- The covariant derivative of `D^ℓ F_ℓ` for a `C³` connection, with the derivatives exchanged:
`D_v (D^ℓ F_ℓ)_w = ∑ ℓ, (D_{e ℓ} D_v F_{e ℓ, w} + [F_{v, e ℓ}, F_{e ℓ, w}])`. -/
theorem connectionCovariantDerivative_curvatureDivergence (hA : ContDiffAt ℝ 3 A x) (v w : W) :
    connectionCovariantDerivative ℝ A (fun y ↦ curvatureDivergence e A y w) x v =
      ∑ ℓ, (connectionCovariantDerivative ℝ A (fun y ↦ connectionCovariantDerivative ℝ A
        (fun z ↦ connectionCurvature ℝ A z (e ℓ) w) y v) x (e ℓ) +
          ⁅connectionCurvature ℝ A x v (e ℓ), connectionCurvature ℝ A x (e ℓ) w⁆) := by
  simp only [curvatureDivergence_def]
  rw [connectionCovariantDerivative_sum fun ℓ _ ↦
    differentiableAt_connectionCovariantDerivative_connectionCurvature hA _ _ _, sum_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦
    connectionCovariantDerivative_connectionCovariantDerivative_connectionCurvature hA _ _ _ _

/-- **The variation of `D^ℓ F_ℓ` in the direction `F_{u ·}`** is `D_u (D^ℓ F_ℓ)_v` for a `C³`
connection. -/
theorem curvatureDivergenceVariation_connectionCurvature (hA : ContDiffAt ℝ 3 A x) (u v : W) :
    curvatureDivergenceVariation e A (fun y ↦ connectionCurvature ℝ A y u) x v =
      connectionCovariantDerivative ℝ A (fun y ↦ curvatureDivergence e A y v) x u := by
  rw [connectionCovariantDerivative_curvatureDivergence hA, curvatureDivergenceVariation_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [connectionCovariantDerivative_congr rfl ((hA.eventually (by simp)).mono fun y hy ↦
    curvatureVariation_connectionCurvature (hy.of_le (by norm_num)) u (e ℓ) v)]

/-- **The curl of the covariant divergence of the curvature** of a `C³` connection:
`D_v(D^ℓ F_{ℓw}) - D_w(D^ℓ F_{ℓv}) = Δ_A F_{vw} - 2 ∑ ℓ, [F_{vℓ}, F_{wℓ}]`. -/
theorem connectionCovariantDerivative_curvatureDivergence_sub_swap (hA : ContDiffAt ℝ 3 A x)
    (v w : W) :
    connectionCovariantDerivative ℝ A (fun y ↦ curvatureDivergence e A y w) x v -
        connectionCovariantDerivative ℝ A (fun y ↦ curvatureDivergence e A y v) x w =
      connectionLaplacian e A (fun y ↦ connectionCurvature ℝ A y v w) x -
        2 • ∑ ℓ, ⁅connectionCurvature ℝ A x v (e ℓ), connectionCurvature ℝ A x w (e ℓ)⁆ := by
  rw [connectionCovariantDerivative_curvatureDivergence hA,
    connectionCovariantDerivative_curvatureDivergence hA, connectionLaplacian_def,
    Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have h := connectionCovariantDerivative_sub (A := A)
    (differentiableAt_connectionCovariantDerivative_connectionCurvature hA v (e ℓ) w)
    (differentiableAt_connectionCovariantDerivative_connectionCurvature hA w (e ℓ) v)
  have hev : (fun y ↦ connectionCovariantDerivative ℝ A
        (fun z ↦ connectionCurvature ℝ A z (e ℓ) w) y v -
      connectionCovariantDerivative ℝ A (fun z ↦ connectionCurvature ℝ A z (e ℓ) v) y w) =ᶠ[𝓝 x]
      fun y ↦ connectionCovariantDerivative ℝ A
        (fun z ↦ connectionCurvature ℝ A z v w) y (e ℓ) := by
    filter_upwards [hA.eventually (by simp)] with y hy
    rw [← curvatureVariation_connectionCurvature (hy.of_le (by norm_num)) (e ℓ) v w,
      curvatureVariation_def]
  rw [← connectionCovariantDerivative_congr rfl hev, h, sub_apply,
    connectionCurvature_apply_swap A x v (e ℓ), connectionCurvature_apply_swap A x w (e ℓ)]
  simp only [Ring.lie_def]
  noncomm_ring

/-- **The covariant divergence of `D^ℓ F_ℓ` vanishes** for a `C³` connection:
`D^k D^ℓ F_{ℓk} = 0`. -/
theorem sum_connectionCovariantDerivative_curvatureDivergence_eq_zero (hA : ContDiffAt ℝ 3 A x) :
    ∑ k, connectionCovariantDerivative ℝ A (fun y ↦ curvatureDivergence e A y (e k)) x (e k) =
      0 := by
  let T (k ℓ : ι) : 𝔸 := connectionCovariantDerivative ℝ A (fun y ↦
    connectionCovariantDerivative ℝ A (fun z ↦ connectionCurvature ℝ A z (e ℓ) (e k)) y (e k)) x
      (e ℓ)
  have hT (k ℓ : ι) : T k ℓ = -connectionCovariantDerivative ℝ A (fun y ↦
      connectionCovariantDerivative ℝ A (fun z ↦ connectionCurvature ℝ A z (e k) (e ℓ)) y (e k)) x
        (e ℓ) := by
    simp only [T, connectionCurvature_apply_swap A _ (e k) (e ℓ),
      connectionCovariantDerivative_neg, neg_apply]
  have h (k : ι) : connectionCovariantDerivative ℝ A
      (fun y ↦ curvatureDivergence e A y (e k)) x (e k) = ∑ ℓ, T k ℓ := by
    rw [connectionCovariantDerivative_curvatureDivergence hA]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [connectionCurvature_apply_swap A x (e ℓ) (e k), neg_lie, lie_self, neg_zero, add_zero]
  have h' : ∑ k, connectionCovariantDerivative ℝ A
      (fun y ↦ curvatureDivergence e A y (e k)) x (e k) = -∑ k, ∑ ℓ, T k ℓ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    simp only [curvatureDivergence_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [connectionCovariantDerivative_sum fun ℓ _ ↦
      differentiableAt_connectionCovariantDerivative_connectionCurvature hA _ _ _, sum_apply,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hT ℓ k, neg_neg]
  rw [Finset.sum_congr rfl fun k _ ↦ h k] at h' ⊢
  have h2 : (2 : ℝ) • ∑ k, ∑ ℓ, T k ℓ = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero, ← h']
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ### The first variations -/

omit [Fintype ι] in
/-- The first variation of the curvature at `x` depends only on the value of the connection at `x`
and on the germ at `x` of its variation. -/
theorem curvatureVariation_congr (hA : A x = A' x) (hB : B =ᶠ[𝓝 x] B') (v w : W) :
    curvatureVariation A B x v w = curvatureVariation A' B' x v w := by
  simp only [curvatureVariation_def]
  rw [connectionCovariantDerivative_congr hA (hB.mono fun y hy ↦ congrArg (· w) hy),
    connectionCovariantDerivative_congr hA (hB.mono fun y hy ↦ congrArg (· v) hy)]

/-! The first variation of the curvature is an alternating bilinear form in the two vectors. -/

omit [Fintype ι] in
/-- The first variation of the curvature is antisymmetric: `(d_A B)_{wv} = -(d_A B)_{vw}`. -/
theorem curvatureVariation_swap (A B : W → W →L[ℝ] 𝔸) (x v w : W) :
    curvatureVariation A B x w v = -curvatureVariation A B x v w := by
  simp only [curvatureVariation_def, neg_sub]

omit [Fintype ι] in
/-- The first variation of the curvature vanishes on equal vectors. -/
@[simp]
theorem curvatureVariation_self (A B : W → W →L[ℝ] 𝔸) (x v : W) :
    curvatureVariation A B x v v = 0 := by
  rw [curvatureVariation_def, sub_self]

omit [Fintype ι] in
/-- The first variation of the curvature is additive in its second vector argument, for a
differentiable direction `B`. -/
theorem curvatureVariation_add_right (hB : DifferentiableAt ℝ B x) (v w₁ w₂ : W) :
    curvatureVariation A B x v (w₁ + w₂) =
      curvatureVariation A B x v w₁ + curvatureVariation A B x v w₂ := by
  simp only [curvatureVariation_def, map_add]
  rw [connectionCovariantDerivative_add (by fun_prop) (by fun_prop), add_apply]
  abel

omit [Fintype ι] in
/-- The first variation of the curvature is additive in its first vector argument, for a
differentiable direction `B`. -/
theorem curvatureVariation_add_left (hB : DifferentiableAt ℝ B x) (v₁ v₂ w : W) :
    curvatureVariation A B x (v₁ + v₂) w =
      curvatureVariation A B x v₁ w + curvatureVariation A B x v₂ w := by
  simp only [curvatureVariation_swap A B x w, curvatureVariation_add_right hB, neg_add]

omit [Fintype ι] in
/-- The first variation of the curvature is homogeneous in its second vector argument. -/
@[simp]
theorem curvatureVariation_smul_right (c : ℝ) (v w : W) :
    curvatureVariation A B x v (c • w) = c • curvatureVariation A B x v w := by
  simp only [curvatureVariation_def, map_smul, smul_sub]
  rw [connectionCovariantDerivative_const_smul c, smul_apply]

omit [Fintype ι] in
/-- The first variation of the curvature is homogeneous in its first vector argument. -/
@[simp]
theorem curvatureVariation_smul_left (c : ℝ) (v w : W) :
    curvatureVariation A B x (c • v) w = c • curvatureVariation A B x v w := by
  simp only [curvatureVariation_swap A B x w, curvatureVariation_smul_right, smul_neg]

/-- The first variation of `D^ℓ F_ℓ` is additive in its free argument, for a differentiable
connection and a `C²` direction. -/
theorem curvatureDivergenceVariation_add_right (hA : DifferentiableAt ℝ A x)
    (hB : ContDiffAt ℝ 2 B x) (v w : W) : curvatureDivergenceVariation e A B x (v + w) =
      curvatureDivergenceVariation e A B x v + curvatureDivergenceVariation e A B x w := by
  simp only [curvatureDivergenceVariation_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hev : (fun y ↦ curvatureVariation A B y (e ℓ) (v + w)) =ᶠ[𝓝 x]
      fun y ↦ curvatureVariation A B y (e ℓ) v + curvatureVariation A B y (e ℓ) w := by
    filter_upwards [hB.eventually (by simp)] with y hy
    exact curvatureVariation_add_right (hy.differentiableAt two_ne_zero) _ _ _
  rw [connectionCovariantDerivative_congr rfl hev, connectionCovariantDerivative_add
    (hA.curvatureVariation hB _ _) (hA.curvatureVariation hB _ _), map_add, lie_add, add_apply]
  abel

/-- The first variation of `D^ℓ F_ℓ` is homogeneous in its free argument. -/
@[simp]
theorem curvatureDivergenceVariation_smul_right (c : ℝ) (v : W) :
    curvatureDivergenceVariation e A B x (c • v) = c • curvatureDivergenceVariation e A B x v := by
  simp only [curvatureDivergenceVariation_def, curvatureVariation_smul_right,
    connectionCovariantDerivative_const_smul, map_smul, smul_apply, lie_smul, ← smul_add,
    Finset.smul_sum]

/-- Rescaling the family of vectors by `c` multiplies the first variation of `D^ℓ F_ℓ` by
`c ^ 2`. -/
theorem curvatureDivergenceVariation_smul_family (c : ℝ) (v : W) :
    curvatureDivergenceVariation (fun ℓ ↦ c • e ℓ) A B x v =
      c ^ 2 • curvatureDivergenceVariation e A B x v := by
  simp only [curvatureDivergenceVariation_def, curvatureVariation_smul_left,
    connectionCovariantDerivative_const_smul, map_smul, smul_apply, smul_lie, lie_smul, smul_smul,
    ← smul_add, pow_two, Finset.smul_sum]

/-- The first variation of `D^ℓ F_ℓ` at `x` depends only on the germs at `x` of the connection and
of its variation. -/
theorem _root_.Filter.EventuallyEq.curvatureDivergenceVariation_eq (hA : A =ᶠ[𝓝 x] A')
    (hB : B =ᶠ[𝓝 x] B') (v : W) :
    curvatureDivergenceVariation e A B x v = curvatureDivergenceVariation e A' B' x v := by
  simp only [curvatureDivergenceVariation_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [connectionCovariantDerivative_congr hA.self_of_nhds
    ((hA.and hB.eventuallyEq_nhds).mono fun y hy ↦ curvatureVariation_congr hy.1 hy.2 (e ℓ) v),
    hB.self_of_nhds, hA.connectionCurvature_eq]

omit [Fintype ι] in
/-- The first variation of the curvature in the direction `B = 0` vanishes. -/
@[simp]
theorem curvatureVariation_zero (v w : W) : curvatureVariation A (fun _ ↦ 0) x v w = 0 := by
  simp only [curvatureVariation_def, zero_apply, connectionCovariantDerivative_zero, sub_zero]

omit [Fintype ι] in
/-- The first variation of the curvature is odd in the direction `B`. -/
@[simp]
theorem curvatureVariation_neg (v w : W) :
    curvatureVariation A (fun y ↦ -B y) x v w = -curvatureVariation A B x v w := by
  simp only [curvatureVariation_def, neg_apply, connectionCovariantDerivative_neg]
  abel

omit [Fintype ι] in
/-- The first variation of the curvature is homogeneous in the direction `B`. -/
@[simp]
theorem curvatureVariation_const_smul (c : ℝ) (v w : W) :
    curvatureVariation A (fun y ↦ c • B y) x v w = c • curvatureVariation A B x v w := by
  simp only [curvatureVariation_def, smul_apply, connectionCovariantDerivative_const_smul, smul_sub]

omit [Fintype ι] in
/-- The first variation of the curvature is additive in the direction, for differentiable
directions. -/
theorem curvatureVariation_add (hB : DifferentiableAt ℝ B x) (hB' : DifferentiableAt ℝ B' x)
    (v w : W) : curvatureVariation A (fun y ↦ B y + B' y) x v w =
      curvatureVariation A B x v w + curvatureVariation A B' x v w := by
  simp only [curvatureVariation_def, add_apply]
  rw [connectionCovariantDerivative_add (by fun_prop) (by fun_prop),
    connectionCovariantDerivative_add (by fun_prop) (by fun_prop)]
  simp only [add_apply]
  abel

omit [Fintype ι] in
/-- The first variation of the curvature in the direction of a difference of differentiable
one-forms. -/
theorem curvatureVariation_sub (hB : DifferentiableAt ℝ B x) (hB' : DifferentiableAt ℝ B' x)
    (v w : W) : curvatureVariation A (fun y ↦ B y - B' y) x v w =
      curvatureVariation A B x v w - curvatureVariation A B' x v w := by
  simp only [sub_eq_add_neg, curvatureVariation_add hB hB'.fun_neg, curvatureVariation_neg]

/-- The first variation of `D^ℓ F_ℓ` in the direction `B = 0` vanishes. -/
@[simp]
theorem curvatureDivergenceVariation_zero (v : W) :
    curvatureDivergenceVariation e A (fun _ ↦ 0) x v = 0 := by
  simp only [curvatureDivergenceVariation_def, curvatureVariation_zero,
    connectionCovariantDerivative_zero, zero_apply, zero_lie, add_zero, Finset.sum_const_zero]

/-- The first variation of `D^ℓ F_ℓ` is odd in the direction `B`. -/
@[simp]
theorem curvatureDivergenceVariation_neg (v : W) :
    curvatureDivergenceVariation e A (fun y ↦ -B y) x v =
      -curvatureDivergenceVariation e A B x v := by
  simp only [curvatureDivergenceVariation_def, curvatureVariation_neg,
    connectionCovariantDerivative_neg, neg_apply, neg_lie, ← neg_add, Finset.sum_neg_distrib]

/-- The first variation of `D^ℓ F_ℓ` is homogeneous in the direction `B`. -/
@[simp]
theorem curvatureDivergenceVariation_const_smul (c : ℝ) (v : W) :
    curvatureDivergenceVariation e A (fun y ↦ c • B y) x v =
      c • curvatureDivergenceVariation e A B x v := by
  simp only [curvatureDivergenceVariation_def, curvatureVariation_const_smul,
    connectionCovariantDerivative_const_smul, smul_apply, smul_lie, ← smul_add, Finset.smul_sum]

/-- The first variation of `D^ℓ F_ℓ` is additive in the direction, for a differentiable connection
and `C²` directions. -/
theorem curvatureDivergenceVariation_add (hA : DifferentiableAt ℝ A x) (hB : ContDiffAt ℝ 2 B x)
    (hB' : ContDiffAt ℝ 2 B' x) (v : W) :
    curvatureDivergenceVariation e A (fun y ↦ B y + B' y) x v =
      curvatureDivergenceVariation e A B x v + curvatureDivergenceVariation e A B' x v := by
  simp only [curvatureDivergenceVariation_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hev : (fun y ↦ curvatureVariation A (fun y ↦ B y + B' y) y (e ℓ) v) =ᶠ[𝓝 x]
      fun y ↦ curvatureVariation A B y (e ℓ) v + curvatureVariation A B' y (e ℓ) v := by
    filter_upwards [hB.eventually (by simp), hB'.eventually (by simp)] with y hy hy'
    exact curvatureVariation_add (hy.differentiableAt two_ne_zero)
      (hy'.differentiableAt two_ne_zero) _ _
  rw [connectionCovariantDerivative_congr rfl hev, connectionCovariantDerivative_add
    (hA.curvatureVariation hB _ _) (hA.curvatureVariation hB' _ _)]
  simp only [add_apply, add_lie]
  abel

/-- The first variation of `D^ℓ F_ℓ` in the direction of a difference of `C²` one-forms, for a
differentiable connection. -/
theorem curvatureDivergenceVariation_sub (hA : DifferentiableAt ℝ A x) (hB : ContDiffAt ℝ 2 B x)
    (hB' : ContDiffAt ℝ 2 B' x) (v : W) :
    curvatureDivergenceVariation e A (fun y ↦ B y - B' y) x v =
      curvatureDivergenceVariation e A B x v - curvatureDivergenceVariation e A B' x v := by
  simp only [sub_eq_add_neg, curvatureDivergenceVariation_add hA hB hB'.neg,
    curvatureDivergenceVariation_neg]

/-- **The variation of the curvature in an infinitesimal gauge direction**: for a differentiable
connection and the one-form `v ↦ D_v C` of a `C²` function `C` it is `[F_{vw}, C]`, by the Ricci
identity. -/
theorem curvatureVariation_connectionCovariantDerivative (hA : DifferentiableAt ℝ A x)
    (hC : ContDiffAt ℝ 2 C x) (v w : W) :
    curvatureVariation A (connectionCovariantDerivative ℝ A C) x v w =
      ⁅connectionCurvature ℝ A x v w, C x⁆ := by
  rw [curvatureVariation_def]
  exact connectionCovariantDerivative_sub_connectionCovariantDerivative_swap hC
    (by simp [minSmoothness_of_isRCLikeNormedField]) hA v w

/-- **The variation of `D^ℓ F_ℓ` in an infinitesimal gauge direction**: for a `C²` connection and
the one-form `v ↦ D_v C` of a `C²` function `C` it is `[(D^ℓ F_ℓ)_v, C]`. -/
theorem curvatureDivergenceVariation_connectionCovariantDerivative (hA : ContDiffAt ℝ 2 A x)
    (hC : ContDiffAt ℝ 2 C x) (v : W) :
    curvatureDivergenceVariation e A (connectionCovariantDerivative ℝ A C) x v =
      ⁅curvatureDivergence e A x v, C x⁆ := by
  rw [curvatureDivergenceVariation_def, curvatureDivergence_def, sum_lie]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hev : (fun y ↦ curvatureVariation A (connectionCovariantDerivative ℝ A C) y (e ℓ) v) =ᶠ[𝓝 x]
      fun y ↦ ⁅connectionCurvature ℝ A y (e ℓ) v, C y⁆ := by
    filter_upwards [hA.eventually (by simp), hC.eventually (by simp)] with y hAy hCy
    exact curvatureVariation_connectionCovariantDerivative (hAy.differentiableAt two_ne_zero) hCy
      _ _
  rw [connectionCovariantDerivative_congr rfl hev, connectionCovariantDerivative_lie
    ((hA.connectionCurvature_apply (m := 1) (by norm_num) _ _).differentiableAt one_ne_zero)
    (hC.differentiableAt two_ne_zero), ← lie_skew (connectionCovariantDerivative ℝ A C x (e ℓ))]
  abel

/-- The curvature along the line `A + t B`, where the connection `A` and the one-form `B` are
differentiable: `F[A + t B]_{vw} = F[A]_{vw} + t (d_A B)_{vw} + t² [B_v, B_w]`. -/
theorem connectionCurvature_add_smul (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (t : ℝ) (v w : W) :
    connectionCurvature ℝ (fun y ↦ A y + t • B y) x v w =
      connectionCurvature ℝ A x v w + t • curvatureVariation A B x v w +
        t ^ 2 • ⁅B x v, B x w⁆ := by
  simp only [connectionCurvature_apply, curvatureVariation_def,
    connectionCovariantDerivative_apply, fderiv_clm_apply_const_apply hB,
    fderiv_fun_add hA (hB.fun_const_smul t), fderiv_fun_const_smul hB, add_apply, smul_apply,
    Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, pow_two,
    mul_smul]
  abel

/-- **`d_A B` is the derivative of the curvature** along `t ↦ A + t B` at `t = 0`, where `A` and `B`
are differentiable. -/
theorem hasDerivAt_connectionCurvature_add_smul (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B x) (v w : W) :
    HasDerivAt (fun t : ℝ ↦ connectionCurvature ℝ (fun y ↦ A y + t • B y) x v w)
      (curvatureVariation A B x v w) 0 := by
  simp only [connectionCurvature_add_smul hA hB]
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const ⁅B x v, B x w⁆)

/-- **The variation of `D^ℓ F_ℓ` is its derivative** along `t ↦ A + t B` at `t = 0`, where `A` and
`B` are `C²`. -/
theorem hasDerivAt_curvatureDivergence_add_smul (hA : ContDiffAt ℝ 2 A x)
    (hB : ContDiffAt ℝ 2 B x) (v : W) :
    HasDerivAt (fun t : ℝ ↦ curvatureDivergence e (fun y ↦ A y + t • B y) x v)
      (curvatureDivergenceVariation e A B x v) 0 := by
  simp only [curvatureDivergence_def, curvatureDivergenceVariation_def]
  refine HasDerivAt.fun_sum fun ℓ _ ↦ ?_
  have hF : DifferentiableAt ℝ (fun y ↦ connectionCurvature ℝ A y (e ℓ) v) x :=
    (hA.connectionCurvature_apply (m := 1) (by norm_num) _ _).differentiableAt one_ne_zero
  have hV : DifferentiableAt ℝ (fun y ↦ curvatureVariation A B y (e ℓ) v) x :=
    (hA.differentiableAt two_ne_zero).curvatureVariation hB _ _
  have hQ : DifferentiableAt ℝ (fun y ↦ ⁅B y (e ℓ), B y v⁆) x := by
    have h (w : W) : DifferentiableAt ℝ (fun y ↦ B y w) x :=
      (hB.differentiableAt two_ne_zero).clm_apply (differentiableAt_const w)
    simp only [Ring.lie_def]
    exact ((h _).fun_mul (h _)).fun_sub ((h _).fun_mul (h _))
  -- The covariant derivative for `A + t B` differs from that for `A` by `t [B, ·]`, so the summand
  -- is a polynomial in `t`.
  have hpoly (t : ℝ) : connectionCovariantDerivative ℝ (fun y ↦ A y + t • B y)
      (fun y ↦ connectionCurvature ℝ (fun y ↦ A y + t • B y) y (e ℓ) v) x (e ℓ) =
      connectionCovariantDerivative ℝ A (fun y ↦ connectionCurvature ℝ A y (e ℓ) v) x (e ℓ) +
        t • (connectionCovariantDerivative ℝ A (fun y ↦ curvatureVariation A B y (e ℓ) v) x (e ℓ) +
          ⁅B x (e ℓ), connectionCurvature ℝ A x (e ℓ) v⁆) +
        t ^ 2 • (connectionCovariantDerivative ℝ A (fun y ↦ ⁅B y (e ℓ), B y v⁆) x (e ℓ) +
          ⁅B x (e ℓ), curvatureVariation A B x (e ℓ) v⁆) +
        t ^ 3 • ⁅B x (e ℓ), ⁅B x (e ℓ), B x v⁆⁆ := by
    have hev : (fun y ↦ connectionCurvature ℝ (fun y ↦ A y + t • B y) y (e ℓ) v) =ᶠ[𝓝 x]
        fun y ↦ connectionCurvature ℝ A y (e ℓ) v + t • curvatureVariation A B y (e ℓ) v +
          t ^ 2 • ⁅B y (e ℓ), B y v⁆ := by
      filter_upwards [hA.eventually (by simp), hB.eventually (by simp)] with y hAy hBy
      exact connectionCurvature_add_smul (hAy.differentiableAt two_ne_zero)
        (hBy.differentiableAt two_ne_zero) _ _ _
    have hsplit (G : W → 𝔸) : connectionCovariantDerivative ℝ (fun y ↦ A y + t • B y) G x (e ℓ) =
        connectionCovariantDerivative ℝ A G x (e ℓ) + t • ⁅B x (e ℓ), G x⁆ := by
      simp only [connectionCovariantDerivative_apply, add_apply, smul_apply, Ring.lie_def,
        add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    rw [connectionCovariantDerivative_congr rfl hev, hsplit, connectionCovariantDerivative_add
      (hF.fun_add (hV.fun_const_smul t)) (hQ.fun_const_smul (t ^ 2)),
      connectionCovariantDerivative_add hF (hV.fun_const_smul t),
      connectionCovariantDerivative_const_smul, connectionCovariantDerivative_const_smul]
    simp only [add_apply, smul_apply, lie_add, lie_smul, smul_add, smul_smul, pow_succ, pow_zero,
      one_mul, mul_assoc]
    abel
  simp only [hpoly]
  exact HasDerivAt.congr_deriv ((((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const _) |>.fun_add
      ((hasDerivAt_pow 3 (0 : ℝ)).smul_const _)) (by simp)

/-- **Independence of the orthonormal basis.** Along the image of an orthonormal basis of a
Euclidean space under a linear map, the variation of `D^ℓ F_ℓ` does not depend on the basis, for a
differentiable connection and a `C²` direction. -/
theorem curvatureDivergenceVariation_comp_orthonormalBasis {E κ κ' : Type*} [Fintype κ]
    [Fintype κ'] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis κ ℝ E)
    (b' : OrthonormalBasis κ' ℝ E) (L : E →ₗ[ℝ] W) (hA : DifferentiableAt ℝ A x)
    (hB : ContDiffAt ℝ 2 B x) (v : W) :
    curvatureDivergenceVariation (fun i ↦ L (b i)) A B x v =
      curvatureDivergenceVariation (fun i ↦ L (b' i)) A B x v := by
  have := Module.Finite.of_basis b.toBasis
  let T : E →ₗ[ℝ] E →ₗ[ℝ] 𝔸 := LinearMap.mk₂ ℝ
    (fun u u' ↦ ⁅B x (L u), connectionCurvature ℝ A x (L u') v⁆)
    (fun u₁ u₂ u' ↦ by simp only [map_add, add_lie])
    (fun c u u' ↦ by simp only [map_smul, smul_lie])
    (fun u u₁ u₂ ↦ by simp only [map_add, add_apply, lie_add])
    (fun c u u' ↦ by simp only [map_smul, smul_apply, lie_smul])
  simp only [curvatureDivergenceVariation_def, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_connectionCovariantDerivative_comp_orthonormalBasis b b' L
    (G := fun y u ↦ curvatureVariation A B y u v)
    (fun u ↦ hA.curvatureVariation hB u v)
    (fun u₁ u₂ ↦ (hB.eventually (by simp)).mono fun y hy ↦
      curvatureVariation_add_left (hy.differentiableAt two_ne_zero) u₁ u₂ v)
    (fun c u y ↦ curvatureVariation_smul_left c u v))
    ((LinearMap.BilinMap.metricTrace_eq_sum T b).symm.trans
      (LinearMap.BilinMap.metricTrace_eq_sum T b'))

/-! ### Covariance of the first variations under gauge transformations -/

section Gauge

variable [HasSummableGeomSeries 𝔸] {O : W → 𝔸}

omit [Fintype ι] in
/-- **The first variation of the curvature transforms by the adjoint action**,
`d_{O·A} (Ad(O) B) = Ad(O) (d_A B)`, at a point where `O` and `B` are differentiable and the value
of `O` is invertible. -/
theorem curvatureVariation_gaugeAction (hO : DifferentiableAt ℝ O x) (hOx : IsUnit (O x))
    (hB : DifferentiableAt ℝ B x) (v w : W) :
    curvatureVariation (gaugeAction ℝ O A) (fun y ↦ mulLeftRight ℝ 𝔸 (O y) (O y)⁻¹ʳ ∘L B y) x v w =
      O x * curvatureVariation A B x v w * (O x)⁻¹ʳ := by
  simp only [curvatureVariation_def, comp_apply, mulLeftRight_apply]
  rw [connectionCovariantDerivative_gaugeAction hO hOx (by fun_prop),
    connectionCovariantDerivative_gaugeAction hO hOx (by fun_prop)]
  simp only [comp_apply, mulLeftRight_apply, mul_sub, sub_mul]

/-- **The first variation of `D^ℓ F_ℓ` transforms by the adjoint action**: at `O·A` in the direction
`Ad(O) B` it is `Ad(O)` of the variation at `A` in the direction `B`. This holds at a point where
`O` is `C²` with invertible value, `A` is differentiable and `B` is `C²`. -/
theorem curvatureDivergenceVariation_gaugeAction (hO : ContDiffAt ℝ 2 O x) (hOx : IsUnit (O x))
    (hA : DifferentiableAt ℝ A x) (hB : ContDiffAt ℝ 2 B x) (v : W) :
    curvatureDivergenceVariation e (gaugeAction ℝ O A)
        (fun y ↦ mulLeftRight ℝ 𝔸 (O y) (O y)⁻¹ʳ ∘L B y) x v =
      O x * curvatureDivergenceVariation e A B x v * (O x)⁻¹ʳ := by
  have hO1 : DifferentiableAt ℝ O x := hO.differentiableAt two_ne_zero
  have hev (ℓ : ι) : (fun y ↦ curvatureVariation (gaugeAction ℝ O A)
      (fun y ↦ mulLeftRight ℝ 𝔸 (O y) (O y)⁻¹ʳ ∘L B y) y (e ℓ) v) =ᶠ[𝓝 x]
      fun y ↦ O y * curvatureVariation A B y (e ℓ) v * (O y)⁻¹ʳ := by
    filter_upwards [hO.eventually (by simp), hB.eventually (by simp),
      hO1.continuousAt.eventually (Units.isOpen.eventually_mem hOx)] with y hOy hBy huy
    exact curvatureVariation_gaugeAction (hOy.differentiableAt two_ne_zero) huy
      (hBy.differentiableAt two_ne_zero) _ _
  simp only [curvatureDivergenceVariation_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [connectionCovariantDerivative_congr rfl (hev ℓ), connectionCovariantDerivative_gaugeAction
    hO1 hOx (hA.curvatureVariation hB _ _), connectionCurvature_gaugeAction hO
      (by simp [minSmoothness_of_isRCLikeNormedField]) hOx hA]
  simp only [comp_apply, mulLeftRight_apply, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul,
    mul_assoc, Ring.inverse_mul_cancel_left _ _ hOx]

end Gauge

/-! ### Pullback by affine maps -/

section Affine

variable (L : W' →L[ℝ] W) (b : W) {z : W'}

/-- **Naturality of `D^ℓ F_ℓ` under affine maps.** For the affine map `φ z = L z + b`, if `A` is
`C²` at `φ z`, the covariant divergence of the curvature of `φ^* A` along `e` is the pullback of
that of `A` along the image family `L ∘ e`. -/
theorem curvatureDivergence_comp_affine (e : ι → W') (hA : ContDiffAt ℝ 2 A (L z + b)) (v : W') :
    curvatureDivergence e (fun y ↦ A (L y + b) ∘L L) z v =
      curvatureDivergence (fun ℓ ↦ L (e ℓ)) A (L z + b) (L v) := by
  simp only [curvatureDivergence_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hev : (fun y ↦ connectionCurvature ℝ (fun y ↦ A (L y + b) ∘L L) y (e ℓ) v) =ᶠ[𝓝 z]
      fun y ↦ connectionCurvature ℝ A (L y + b) (L (e ℓ)) (L v) := by
    filter_upwards [(L.continuous.add_const b).continuousAt.eventually
      (hA.eventually (by simp))] with y hy
    exact connectionCurvature_comp_affine L b (hy.differentiableAt two_ne_zero) _ _
  rw [connectionCovariantDerivative_congr rfl hev, connectionCovariantDerivative_comp_affine L b
    (B := fun y ↦ connectionCurvature ℝ A y (L (e ℓ)) (L v))
    ((hA.connectionCurvature_apply (m := 1) (by norm_num) _ _).differentiableAt one_ne_zero)]

/-- **Naturality of the covariant Laplacian under affine maps.** For the affine map `φ z = L z + b`,
if `A` is differentiable and `C` is `C²` at `φ z`, the covariant Laplacian of `C ∘ φ` for `φ^* A`
along `e` is that of `C` for `A` along the image family `L ∘ e`. -/
theorem connectionLaplacian_comp_affine (e : ι → W') (hA : DifferentiableAt ℝ A (L z + b))
    (hC : ContDiffAt ℝ 2 C (L z + b)) :
    connectionLaplacian e (fun y ↦ A (L y + b) ∘L L) (fun y ↦ C (L y + b)) z =
      connectionLaplacian (fun ℓ ↦ L (e ℓ)) A C (L z + b) := by
  simp only [connectionLaplacian_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hev : (fun y ↦ connectionCovariantDerivative ℝ (fun y ↦ A (L y + b) ∘L L)
      (fun y ↦ C (L y + b)) y (e ℓ)) =ᶠ[𝓝 z]
      fun y ↦ connectionCovariantDerivative ℝ A C (L y + b) (L (e ℓ)) := by
    filter_upwards [(L.continuous.add_const b).continuousAt.eventually
      (hC.eventually (by simp))] with y hy
    exact connectionCovariantDerivative_comp_affine L b (hy.differentiableAt two_ne_zero) _
  rw [connectionCovariantDerivative_congr rfl hev, connectionCovariantDerivative_comp_affine L b
    (B := fun y ↦ connectionCovariantDerivative ℝ A C y (L (e ℓ)))
    (differentiableAt_connectionCovariantDerivative hA hC _)]

omit [Fintype ι] in
/-- Naturality of the first variation of the curvature under affine maps, in the direction of a
differentiable one-form. -/
theorem curvatureVariation_comp_affine (hB : DifferentiableAt ℝ B (L z + b)) (v w : W') :
    curvatureVariation (fun y ↦ A (L y + b) ∘L L) (fun y ↦ B (L y + b) ∘L L) z v w =
      curvatureVariation A B (L z + b) (L v) (L w) := by
  simp only [curvatureVariation_def, comp_apply]
  rw [connectionCovariantDerivative_comp_affine L b (B := fun y ↦ B y (L w)) (by fun_prop),
    connectionCovariantDerivative_comp_affine L b (B := fun y ↦ B y (L v)) (by fun_prop)]

/-- Naturality of the first variation of `D^ℓ F_ℓ` under affine maps, for a differentiable
connection and a `C²` direction. -/
theorem curvatureDivergenceVariation_comp_affine (e : ι → W') (hA : DifferentiableAt ℝ A (L z + b))
    (hB : ContDiffAt ℝ 2 B (L z + b)) (v : W') :
    curvatureDivergenceVariation e (fun y ↦ A (L y + b) ∘L L) (fun y ↦ B (L y + b) ∘L L) z v =
      curvatureDivergenceVariation (fun ℓ ↦ L (e ℓ)) A B (L z + b) (L v) := by
  simp only [curvatureDivergenceVariation_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hev : (fun y ↦ curvatureVariation (fun y ↦ A (L y + b) ∘L L) (fun y ↦ B (L y + b) ∘L L) y
      (e ℓ) v) =ᶠ[𝓝 z] fun y ↦ curvatureVariation A B (L y + b) (L (e ℓ)) (L v) := by
    filter_upwards [(L.continuous.add_const b).continuousAt.eventually
      (hB.eventually (by simp))] with y hy
    exact curvatureVariation_comp_affine L b (hy.differentiableAt two_ne_zero) _ _
  rw [connectionCovariantDerivative_congr rfl hev, connectionCovariantDerivative_comp_affine L b
    (B := fun y ↦ curvatureVariation A B y (L (e ℓ)) (L v))
    (hA.curvatureVariation hB _ _),
    connectionCurvature_comp_affine L b hA, comp_apply]

end Affine

end TauCeti
