/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.GaugeIdentities
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Calculus rules for covariant derivatives and curvature

For a connection `A : E → E →L[𝕜] 𝔸` with values in a normed algebra `𝔸`, the covariant
derivative `D_v B = ∂ᵥB + [A_v, B]` and the curvature `F_{vw} = ∂ᵥA_w - ∂_wA_v + [A_v, A_w]` are
defined in `TauCeti.Analysis.PDE.YangMills.GaugeIdentities`. This file collects the rules needed to
compute with them: linearity of `B ↦ D_v B`, the Leibniz rule for commutators, regularity,
dependence only on the germs of `A` and `B`, and naturality under pullback by a map `φ`, the
pulled back connection being `(φ^* A)_v = A_{∂ᵥφ}`.

## Main results

* `TauCeti.connectionCovariantDerivative_lie`: `D_v[B, C] = [D_vB, C] + [B, D_vC]`.
* `ContDiffAt.connectionCovariantDerivative`, `ContDiffAt.connectionCurvature`: regularity.
* `TauCeti.connectionCurvature_apply_eq_fderiv_sub`: `F_{vw} = ∂ᵥA_w - D_wA_v`.
* `TauCeti.connectionCurvature_apply_of_eventually_eq_zero`: `F_{uv} = ∂ᵤA_v` if `A_u = 0`
  near the point.
* `TauCeti.connectionCovariantDerivative_pullback`, `TauCeti.connectionCurvature_pullback`:
  naturality under pullback, with the affine cases
  `TauCeti.connectionCovariantDerivative_comp_affine` and `TauCeti.connectionCurvature_comp_affine`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Set
open scoped ContDiff Ring Topology

namespace TauCeti

variable {𝕜 E E' 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedRing 𝔸]
  [NormedAlgebra 𝕜 𝔸]

variable {A A' : E → E →L[𝕜] 𝔸} {B C : E → 𝔸} {x : E}

/-! ### Linearity and the Leibniz rule -/

/-- The covariant derivative of the zero function vanishes. -/
@[simp]
theorem connectionCovariantDerivative_zero :
    connectionCovariantDerivative 𝕜 A (fun _ ↦ 0) x = 0 := by
  ext v
  simp [Ring.lie_def]

/-- The covariant derivative commutes with negation. -/
@[simp]
theorem connectionCovariantDerivative_neg :
    connectionCovariantDerivative 𝕜 A (fun y ↦ -B y) x =
      -connectionCovariantDerivative 𝕜 A B x := by
  ext v
  simp only [connectionCovariantDerivative_apply, fderiv_fun_neg, neg_apply, Ring.lie_def]
  noncomm_ring

/-- The covariant derivative is additive on differentiable functions. -/
theorem connectionCovariantDerivative_add (hB : DifferentiableAt 𝕜 B x)
    (hC : DifferentiableAt 𝕜 C x) :
    connectionCovariantDerivative 𝕜 A (fun y ↦ B y + C y) x =
      connectionCovariantDerivative 𝕜 A B x + connectionCovariantDerivative 𝕜 A C x := by
  ext v
  simp only [connectionCovariantDerivative_apply, fderiv_fun_add hB hC, add_apply, Ring.lie_def]
  noncomm_ring

/-- The covariant derivative of a difference of differentiable functions. -/
theorem connectionCovariantDerivative_sub (hB : DifferentiableAt 𝕜 B x)
    (hC : DifferentiableAt 𝕜 C x) :
    connectionCovariantDerivative 𝕜 A (fun y ↦ B y - C y) x =
      connectionCovariantDerivative 𝕜 A B x - connectionCovariantDerivative 𝕜 A C x := by
  simp only [sub_eq_add_neg, connectionCovariantDerivative_add hB hC.fun_neg,
    connectionCovariantDerivative_neg]

/-- The covariant derivative commutes with multiplication by constants. -/
@[simp]
theorem connectionCovariantDerivative_const_smul (c : 𝕜) :
    connectionCovariantDerivative 𝕜 A (fun y ↦ c • B y) x =
      c • connectionCovariantDerivative 𝕜 A B x := by
  ext v
  have h : fderiv 𝕜 (fun y ↦ c • B y) x = c • fderiv 𝕜 B x :=
    congrFun (fderiv_const_smul_field (𝕜 := 𝕜) (f := B) c) x
  simp [h, Ring.lie_def, smul_sub]

/-- The covariant derivative of a finite sum of differentiable functions. -/
theorem connectionCovariantDerivative_sum {κ : Type*} {s : Finset κ} {B : κ → E → 𝔸}
    (hB : ∀ i ∈ s, DifferentiableAt 𝕜 (B i) x) :
    connectionCovariantDerivative 𝕜 A (fun y ↦ ∑ i ∈ s, B i y) x =
      ∑ i ∈ s, connectionCovariantDerivative 𝕜 A (B i) x := by
  ext v
  simp [fderiv_fun_sum hB, Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]

/-- **The Leibniz rule for commutators** of differentiable functions:
`D_v[B, C] = [D_vB, C] + [B, D_vC]`. -/
theorem connectionCovariantDerivative_lie (hB : DifferentiableAt 𝕜 B x)
    (hC : DifferentiableAt 𝕜 C x) (v : E) :
    connectionCovariantDerivative 𝕜 A (fun y ↦ ⁅B y, C y⁆) x v =
      ⁅connectionCovariantDerivative 𝕜 A B x v, C x⁆ +
        ⁅B x, connectionCovariantDerivative 𝕜 A C x v⁆ := by
  have h := ((hB.hasFDerivAt.fun_mul' hC.hasFDerivAt).fun_sub
    (hC.hasFDerivAt.fun_mul' hB.hasFDerivAt)).fderiv
  simp only [connectionCovariantDerivative_apply, Ring.lie_def] at h ⊢
  rw [h]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  noncomm_ring

/-- The curvature of a differentiable connection in terms of one covariant derivative:
`F_{vw} = ∂ᵥA_w - D_wA_v`. -/
theorem connectionCurvature_apply_eq_fderiv_sub (hA : DifferentiableAt 𝕜 A x) (v w : E) :
    connectionCurvature 𝕜 A x v w =
      fderiv 𝕜 A x v w - connectionCovariantDerivative 𝕜 A (fun y ↦ A y v) x w := by
  rw [connectionCurvature_apply, connectionCovariantDerivative_apply,
    fderiv_clm_apply_const_apply hA, Ring.lie_def, Ring.lie_def]
  noncomm_ring

/-- If `A` is differentiable at `x` and `A_u = 0` near `x`, then `F_{uv} = ∂ᵤA_v` at `x`. -/
theorem connectionCurvature_apply_of_eventually_eq_zero (hA : DifferentiableAt 𝕜 A x) {u : E}
    (hu : ∀ᶠ y in 𝓝 x, A y u = 0) (v : E) :
    connectionCurvature 𝕜 A x u v = fderiv 𝕜 A x u v := by
  have hu' : (fun y ↦ A y u) =ᶠ[𝓝 x] fun _ ↦ 0 := hu
  rw [connectionCurvature_apply_eq_fderiv_sub hA, connectionCovariantDerivative_apply,
    hu'.fderiv_eq, hu.self_of_nhds]
  simp [Ring.lie_def]

/-- The curvature vanishes on equal vectors: `F_{vv} = 0`. -/
@[simp high]
theorem connectionCurvature_apply_self (A : E → E →L[𝕜] 𝔸) (x v : E) :
    connectionCurvature 𝕜 A x v v = 0 := by
  simp [Ring.lie_def]

/-! ### Locality -/

/-- The covariant derivative at `x` depends only on the value of the connection at `x` and on the
germ of the differentiated function at `x`. -/
theorem connectionCovariantDerivative_congr (hA : A x = A' x) (hB : B =ᶠ[𝓝 x] C) :
    connectionCovariantDerivative 𝕜 A B x = connectionCovariantDerivative 𝕜 A' C x := by
  ext v
  simp [hA, hB.fderiv_eq, hB.self_of_nhds]

/-- The curvature at `x` depends only on the germ of the connection at `x`. -/
theorem _root_.Filter.EventuallyEq.connectionCurvature_eq (hA : A =ᶠ[𝓝 x] A') :
    connectionCurvature 𝕜 A x = connectionCurvature 𝕜 A' x := by
  ext v w
  simp [hA.fderiv_eq, hA.self_of_nhds]

/-! ### Regularity -/

/-- The covariant derivative of a `C^n` function for a `C^m` connection is `C^m` when
`m + 1 ≤ n`. -/
theorem _root_.ContDiffAt.connectionCovariantDerivative {m n : ℕ∞ω} (hA : ContDiffAt 𝕜 m A x)
    (hB : ContDiffAt 𝕜 n B x) (hmn : m + 1 ≤ n) :
    ContDiffAt 𝕜 m (connectionCovariantDerivative 𝕜 A B) x := by
  have hB' : ContDiffAt 𝕜 m B x := hB.of_le (le_self_add.trans hmn)
  rw [connectionCovariantDerivative_def]
  exact (hB.fderiv_right hmn).add ((((mul 𝕜 𝔸).flip.contDiff.contDiffAt.comp x hB').sub
    ((mul 𝕜 𝔸).contDiff.contDiffAt.comp x hB')).clm_comp hA)

/-- The components of the covariant derivative of a `C^n` function for a `C^m` connection are `C^m`
when `m + 1 ≤ n`. -/
theorem _root_.ContDiffAt.connectionCovariantDerivative_apply {m n : ℕ∞ω}
    (hA : ContDiffAt 𝕜 m A x) (hB : ContDiffAt 𝕜 n B x) (hmn : m + 1 ≤ n) (v : E) :
    ContDiffAt 𝕜 m (fun y ↦ connectionCovariantDerivative 𝕜 A B y v) x :=
  (hA.connectionCovariantDerivative hB hmn).clm_apply contDiffAt_const

/-- The components of the covariant derivative of a function `B` are differentiable where the
connection, `B` and the derivative of `B` are. -/
theorem _root_.DifferentiableAt.connectionCovariantDerivative_apply (hA : DifferentiableAt 𝕜 A x)
    (hB : DifferentiableAt 𝕜 B x) (hB' : DifferentiableAt 𝕜 (fderiv 𝕜 B) x) (v : E) :
    DifferentiableAt 𝕜 (fun y ↦ connectionCovariantDerivative 𝕜 A B y v) x := by
  rw [connectionCovariantDerivative_def]
  fun_prop

/-- The curvature of a `C^n` connection is `C^m` when `m + 1 ≤ n`. -/
theorem _root_.ContDiffAt.connectionCurvature {m n : ℕ∞ω} (hA : ContDiffAt 𝕜 n A x)
    (hmn : m + 1 ≤ n) : ContDiffAt 𝕜 m (connectionCurvature 𝕜 A) x := by
  have hA' : ContDiffAt 𝕜 m A x := hA.of_le (le_self_add.trans hmn)
  have hd := hA.fderiv_right hmn
  have hL : ContDiff 𝕜 m fun L : E →L[𝕜] E →L[𝕜] 𝔸 ↦ L.flip :=
    LinearIsometryEquiv.contDiff (𝕜 := 𝕜) (E := E →L[𝕜] E →L[𝕜] 𝔸) (F := E →L[𝕜] E →L[𝕜] 𝔸)
      (flipₗᵢ 𝕜 E E 𝔸)
  have hflip {G : E → E →L[𝕜] E →L[𝕜] 𝔸} (hG : ContDiffAt 𝕜 m G x) :
      ContDiffAt 𝕜 m (fun y ↦ (G y).flip) x := hL.contDiffAt.comp x hG
  have hmul : ContDiffAt 𝕜 m (fun y ↦ (mul 𝕜 𝔸).bilinearComp (A y) (A y)) x :=
    (contDiffOn_univ.1 (contDiffOn_const.clm_bilinearComp contDiffOn_id
      contDiffOn_id)).contDiffAt.comp x hA'
  rw [connectionCurvature_def]
  exact (hd.sub (hflip hd)).add (hmul.sub (hflip hmul))

/-- The components of the curvature of a `C^n` connection are `C^m` when `m + 1 ≤ n`. -/
theorem _root_.ContDiffAt.connectionCurvature_apply {m n : ℕ∞ω} (hA : ContDiffAt 𝕜 n A x)
    (hmn : m + 1 ≤ n) (v w : E) :
    ContDiffAt 𝕜 m (fun y ↦ connectionCurvature 𝕜 A y v w) x :=
  ((hA.connectionCurvature hmn).clm_apply contDiffAt_const).clm_apply contDiffAt_const

/-! ### Naturality under pullback -/

/-- **Naturality of the covariant derivative**: for a map `φ` differentiable at `z` and a function
`B` differentiable at `φ z`, the covariant derivative of `B ∘ φ` for the pulled back connection
`φ^* A` is the pullback of the covariant derivative of `B`. -/
theorem connectionCovariantDerivative_pullback {φ : E' → E} {z : E'}
    (hφ : DifferentiableAt 𝕜 φ z) (hB : DifferentiableAt 𝕜 B (φ z)) :
    connectionCovariantDerivative 𝕜 (fun y ↦ A (φ y) ∘L fderiv 𝕜 φ y) (fun y ↦ B (φ y)) z =
      connectionCovariantDerivative 𝕜 A B (φ z) ∘L fderiv 𝕜 φ z := by
  ext v
  simp [fderiv_fun_comp z hB hφ]

/-- **Naturality of the curvature**: if `φ` is of class `minSmoothness 𝕜 2` at `z` and `A` is
differentiable at `φ z`, the curvature of the pulled back connection `φ^* A` is the pullback of the
curvature of `A`, `F[φ^* A]_{vw} = F[A]_{∂ᵥφ ∂_wφ}`. -/
theorem connectionCurvature_pullback {n : ℕ∞ω} {φ : E' → E} {z : E'} (hφ : ContDiffAt 𝕜 n φ z)
    (hn : minSmoothness 𝕜 2 ≤ n) (hA : DifferentiableAt 𝕜 A (φ z)) (v w : E') :
    connectionCurvature 𝕜 (fun y ↦ A (φ y) ∘L fderiv 𝕜 φ y) z v w =
      connectionCurvature 𝕜 A (φ z) (fderiv 𝕜 φ z v) (fderiv 𝕜 φ z w) := by
  have hn2 : (2 : ℕ∞ω) ≤ n := le_minSmoothness.trans hn
  have hφ1 : DifferentiableAt 𝕜 φ z := hφ.differentiableAt (zero_lt_two.trans_le hn2).ne'
  have h := ((hA.hasFDerivAt.comp z hφ1.hasFDerivAt).clm_comp (hφ.hasFDerivAt_fderiv hn2)).fderiv
  simp only [connectionCurvature_apply, Function.comp_def] at h ⊢
  rw [h]
  -- The second derivatives of `φ` cancel by symmetry.
  simp [hφ.isSymmSndFDerivAt hn w v]

section Affine

variable (L : E' →L[𝕜] E) (b : E) {z : E'}

/-- **Naturality of the covariant derivative under affine maps.** For the affine map
`φ z = L z + b`, the pulled back connection `φ^* A` and a function `B` differentiable at `φ z`, the
covariant derivative of `B ∘ φ` is that of `B` at `φ z`, evaluated on the images of the vectors
under `L`. -/
theorem connectionCovariantDerivative_comp_affine (hB : DifferentiableAt 𝕜 B (L z + b))
    (v : E') :
    connectionCovariantDerivative 𝕜 (fun y ↦ A (L y + b) ∘L L) (fun y ↦ B (L y + b)) z v =
      connectionCovariantDerivative 𝕜 A B (L z + b) (L v) := by
  have hφ (y : E') : HasFDerivAt (fun y ↦ L y + b) L y := L.hasFDerivAt.add_const b
  have h := connectionCovariantDerivative_pullback (A := A) (hφ z).differentiableAt hB
  simp only [(hφ _).fderiv] at h
  rw [h, comp_apply]

/-- **Naturality of the curvature under affine maps.** If `A` is differentiable at `φ z`, where
`φ z = L z + b`, the curvature of the pullback `φ^* A` is `F[A]` at `φ z`, evaluated on the images
of the vectors under `L`. -/
theorem connectionCurvature_comp_affine (hA : DifferentiableAt 𝕜 A (L z + b)) (v w : E') :
    connectionCurvature 𝕜 (fun y ↦ A (L y + b) ∘L L) z v w =
      connectionCurvature 𝕜 A (L z + b) (L v) (L w) := by
  have hφ (y : E') : HasFDerivAt (fun y ↦ L y + b) L y := L.hasFDerivAt.add_const b
  have h := connectionCurvature_pullback (n := minSmoothness 𝕜 2)
    (L.contDiff.contDiffAt.add (contDiffAt_const (c := b))) le_rfl hA v w
  simpa only [(hφ _).fderiv] using h

end Affine

end TauCeti
