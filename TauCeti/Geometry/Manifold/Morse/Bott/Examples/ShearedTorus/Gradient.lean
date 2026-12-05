/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.Calculus.Morse.ShearedTorus
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Geometry.Manifold.Riemannian.Coercive

/-!
# The sheared metric on the torus and the negative gradient flow of `cos θ`

On the torus `𝕋 = ℝ² / (2πℤ)²` with angular coordinates `(θ, φ)` (the orbit space of the lattice
`TauCeti.angleTorusLattice`, a smooth manifold modelled on `ℝ × ℝ`), the height function
`f = cos θ` (`TauCeti.angleTorusHeight`) is Morse–Bott, with the maximum circle `C₁ = {θ = 0}` and
the minimum circle `C₀ = {θ = π}`. This file equips `𝕋` with the sheared metric

`g = h(θ) dθ² + (dφ - a(θ) dθ)²`

for `C^n` profiles `h > 0` and `a` of period `2π`, and identifies the negative gradient flow of `f`
for `g` on the torus itself with the flow of the field `(sin θ / h θ) (∂_θ + a θ ∂_φ)` computed on
the plane in `TauCeti.Analysis.Calculus.Morse.ShearedTorus`.

* **The metric.** On the plane, `g` is a `C^n` Riemannian metric
  (`TauCeti.shearedPlaneRiemannianMetric`), built from the field of coercive bilinear forms
  `TauCeti.shearedTorusMetric`. It is invariant under the translations by `(2πℤ)²`, so it descends
  to a `C^n` metric on `𝕋` (`TauCeti.shearedTorusRiemannianMetric`), which in the charts of `𝕋`
  is `g` again (`TauCeti.shearedTorusRiemannianMetric_inner_mk`).
* **The gradient.** At the image of `x`, the gradient of `cos θ` for this metric, read in the
  chart, is `-(sin θ / h θ) (1, a θ)` (`TauCeti.mgradient_angleTorusHeight_mk`); it vanishes
  exactly on the two critical circles `sin θ = 0`
  (`TauCeti.mgradient_angleTorusHeight_mk_eq_zero_iff`). Independently of the metric, these are
  the critical points of `cos θ`, where it takes its extreme values `±1`
  (`TauCeti.mfderiv_angleTorusHeight_eq_zero_iff`).
* **The flow.** Integral curves of the field on the plane project to negative gradient
  trajectories on `𝕋`
  (`TauCeti.isMIntegralCurve_quotientMk_comp_of_hasDerivAt_shearedTorusField`), so the negative
  gradient flow on `𝕋` is complete when `n ≥ 1`
  (`TauCeti.exists_isMIntegralCurve_neg_mgradient_angleTorusHeight`).
  For a `C¹` metric, the gradient field is `C¹` and its trajectories are unique, so every
  trajectory on `𝕋` is the projection of the integral curve on the plane through any lift of its
  initial point (`TauCeti.eq_quotientMk_comp_of_isMIntegralCurve`).
* **The trajectories.** A trajectory through a point of a critical circle is constant
  (`TauCeti.eq_const_of_isMIntegralCurve_of_sin_eq_zero`). A trajectory through the image of
  `(θ, φ)` with `0 < θ < π` runs from `[0, c]` on `C₁` to `[π, c + ∫₀^π a]` on `C₀`, and one with
  `-π < θ < 0` from `[0, c]` to `[-π, c - ∫_{-π}^0 a]`, where `c = φ - ∫₀^θ a`
  (`TauCeti.tendsto_of_isMIntegralCurve_of_mem_Ioo_zero_pi`,
  `TauCeti.tendsto_of_isMIntegralCurve_of_mem_Ioo_neg_pi_zero`). For a shear `a` supported in the
  upper semicircle with `∫₀^π a = A`, the upper family thus rotates its source angle by `A` and
  the lower one does not. These are the two endpoint maps whose signed difference `(R_A)_* - id`
  is the correspondence of the algebraic Bott model `TauCeti.BottChainData.shearedTorus`; the
  comparison of that model with chains of trajectories is not made here.

The explicit profiles of `TauCeti.Analysis.Calculus.Morse.ShearedTorus.Standard`, for which `g` is
the standard metric in Morse–Bott coordinates near the critical circles, are smooth, positive and
`2π`-periodic, so they are instances of this construction. The Morse–Bott regularity of the
negative gradient field and the transversality of the stable and unstable manifolds of the critical
circles are proved in `TauCeti.Geometry.Manifold.Morse.Bott.Examples.ShearedTorus.PseudoGradient`
(`TauCeti.isBottAdaptedPseudoGradient_inv_two_smul_neg_mgradient_angleTorusHeight`,
`TauCeti.IsBottAdaptedPseudoGradient.span_mtangentConeAt_sup_eq_top_angleTorusHeight`).

## Main definitions

* `TauCeti.angleTorusLattice`: the lattice `(2πℤ)²` of `ℝ × ℝ`.
* `TauCeti.shearedPlaneRiemannianMetric`: the sheared metric on the plane.
* `TauCeti.shearedTorusRiemannianMetric`: the sheared metric on the torus `ℝ² / (2πℤ)²`.
* `TauCeti.angleTorusHeight`: the height function `cos θ` on the torus.

## Main results

* `TauCeti.mfderiv_angleTorusHeight_eq_zero_iff`: the critical points of `cos θ`.
* `TauCeti.mgradient_angleTorusHeight_mk`: the gradient of `cos θ` for the sheared metric.
* `TauCeti.exists_isMIntegralCurve_neg_mgradient_angleTorusHeight`: the flow is complete.
* `TauCeti.eq_quotientMk_comp_of_isMIntegralCurve`: trajectories on the torus lift to the plane.
* `TauCeti.tendsto_of_isMIntegralCurve_of_mem_Ioo_zero_pi`,
  `TauCeti.tendsto_of_isMIntegralCurve_of_mem_Ioo_neg_pi_zero`: the sources and targets of the
  two families of trajectories.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (Morse–Bott homology via trajectory correspondences
  between critical submanifolds).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (Riemannian coverings and quotients by isometric group actions).
-/

public section

noncomputable section

open Real Set Filter Topology Function Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

open TauCeti.Manifold

/-- The lattice `(2πℤ)²` of `ℝ × ℝ`, spanned by `(2π, 0)` and `(0, 2π)`. -/
def angleTorusLattice : Submodule ℤ (ℝ × ℝ) :=
  Submodule.span ℤ (range ((Basis.finTwoProd ℝ).isUnitSMul fun _ ↦ two_pi_pos.ne'.isUnit))

/-- The lattice `(2πℤ)²` is discrete, so that the quotient `ℝ² / (2πℤ)²` is a smooth manifold. -/
instance : DiscreteTopology angleTorusLattice :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range _)))

/-- The lattice `(2πℤ)²` spans the plane, so that the torus `ℝ² / (2πℤ)²` is compact. -/
instance : IsZLattice ℝ angleTorusLattice :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (range _)))

/-- The points of the lattice `(2πℤ)²` are the pairs of integer multiples of `2π`. -/
theorem mem_angleTorusLattice_iff {x : ℝ × ℝ} :
    x ∈ angleTorusLattice ↔ (∃ m : ℤ, m * (2 * π) = x.1) ∧ ∃ n : ℤ, n * (2 * π) = x.2 := by
  rw [angleTorusLattice, Basis.mem_span_iff_repr_mem, Fin.forall_fin_two]
  simp only [Basis.repr_isUnitSMul, Basis.coe_finTwoProd_repr, Units.smul_def,
    Units.val_inv_eq_inv_val, IsUnit.unit_spec, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ two_pi_pos.ne',
    mul_comm (2 * π), Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_range, eq_intCast]

variable {h a : ℝ → ℝ}

private theorem contDiff_toContinuousBilinearMap_shearedTorusMetric {n : ℕ∞ω}
    (hh : ContDiff ℝ n h) (ha : ContDiff ℝ n a) :
    ContDiff ℝ n fun x : ℝ × ℝ ↦ (shearedTorusMetric h a x.1).toContinuousBilinearMap := by
  -- A family of bilinear forms on a finite-dimensional space is `C^n` when its entries are.
  refine contDiff_clm_apply_iff.2 fun v ↦ contDiff_clm_apply_iff.2 fun w ↦ ?_
  simp only [LinearMap.toContinuousBilinearMap_apply, shearedTorusMetric_apply]
  fun_prop

private theorem isCoercive_toContinuousBilinearMap_shearedTorusMetric (hpos : ∀ θ, 0 < h θ)
    (θ : ℝ) : IsCoercive (shearedTorusMetric h a θ).toContinuousBilinearMap := by
  obtain ⟨c, hc, hle⟩ := (isCompact_singleton (x := θ)).exists_pos_forall_mul_norm_sq_le
    (b := fun θ ↦ (shearedTorusMetric h a θ).toContinuousBilinearMap)
    (continuousOn_singleton _ _) fun _ _ v hv ↦ shearedTorusMetric_self_pos (hpos _) hv
  exact ⟨c, hc, fun v ↦ by simpa [mul_assoc, sq] using hle θ rfl v⟩

/-- **The sheared metric on the plane.** For `C^n` profiles `h > 0` and `a`, the sheared metric
`h(θ) dθ² + (dφ - a(θ) dθ)²` (`TauCeti.shearedTorusMetric`) is a `C^n` Riemannian metric on the
plane `ℝ × ℝ` of the angular coordinates `(θ, φ)`. -/
def shearedPlaneRiemannianMetric {n : ℕ∞ω} (hh : ContDiff ℝ n h) (ha : ContDiff ℝ n a)
    (hpos : ∀ θ, 0 < h θ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) n (ℝ × ℝ) (fun x : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
  coerciveRiemannianMetric (fun x ↦ (shearedTorusMetric h a x.1).toContinuousBilinearMap)
    (contDiff_toContinuousBilinearMap_shearedTorusMetric hh ha)
    (fun x v w ↦ (isSymm_shearedTorusMetric x.1).eq v w)
    fun x ↦ isCoercive_toContinuousBilinearMap_shearedTorusMetric hpos x.1

/-- The sheared metric on the plane pairs `v` and `w` at `x` to
`h(θ) v_θ w_θ + (v_φ - a(θ) v_θ) (w_φ - a(θ) w_θ)`, where `θ = x.1`. -/
@[simp]
theorem shearedPlaneRiemannianMetric_inner {n : ℕ∞ω} (hh : ContDiff ℝ n h)
    (ha : ContDiff ℝ n a) (hpos : ∀ θ, 0 < h θ) (x v w : ℝ × ℝ) :
    (shearedPlaneRiemannianMetric hh ha hpos).inner x v w = shearedTorusMetric h a x.1 v w :=
  coerciveRiemannianMetric_inner _ _ _ _ x v w

/-! ### The sheared metric on the torus -/

local notation "𝕋" => AddAction.orbitRel.Quotient angleTorusLattice (ℝ × ℝ)
local notation "q" => _root_.Quotient.mk (AddAction.orbitRel angleTorusLattice (ℝ × ℝ))

/-- Two points of the plane with the same image in the torus have angles `θ` differing by an
integer multiple of `2π`. -/
private theorem exists_int_fst_eq_of_quotientMk_eq {x x' : ℝ × ℝ} (hxx' : q x = q x') :
    ∃ m : ℤ, x.1 = x'.1 + m * (2 * π) := by
  obtain ⟨⟨m, hm⟩, -⟩ := mem_angleTorusLattice_iff.1
    ((Submodule.orbitRelQuotient_mk_eq_mk_iff angleTorusLattice).1 hxx')
  exact ⟨m, by rw [hm, Prod.fst_sub]; ring⟩

variable {n : ℕ∞ω} (hh : ContDiff ℝ n h) (ha : ContDiff ℝ n a) (hpos : ∀ θ, 0 < h θ)
  (hhp : Periodic h (2 * π)) (hap : Periodic a (2 * π))

include hhp hap in
private theorem shearedPlaneRiemannianMetric_compatible (x x' : ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) (v' w' : TangentSpace 𝓘(ℝ, ℝ × ℝ) x') (hxx' : q x = q x')
    (hv : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) q x v = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) q x' v')
    (hw : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) q x w = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) q x' w') :
    (shearedPlaneRiemannianMetric hh ha hpos).inner x v w =
      (shearedPlaneRiemannianMetric hh ha hpos).inner x' v' w' := by
  simp only [Submodule.mfderiv_orbitRelQuotient_mk] at hv hw
  obtain ⟨m, hm⟩ := exists_int_fst_eq_of_quotientMk_eq hxx'
  have hθ : shearedTorusMetric h a x.1 = shearedTorusMetric h a x'.1 := by
    refine LinearMap.ext₂ fun v w ↦ ?_
    simp only [shearedTorusMetric_apply, hm, hhp.int_mul m x'.1, hap.int_mul m x'.1]
  calc (shearedPlaneRiemannianMetric hh ha hpos).inner x v w = shearedTorusMetric h a x.1 v w :=
        shearedPlaneRiemannianMetric_inner hh ha hpos x v w
    _ = shearedTorusMetric h a x'.1 v' w' := by
        rw [hθ]
        exact congrArg₂ (fun v w : ℝ × ℝ ↦ shearedTorusMetric h a x'.1 v w) hv hw
    _ = (shearedPlaneRiemannianMetric hh ha hpos).inner x' v' w' :=
        (shearedPlaneRiemannianMetric_inner hh ha hpos x' v' w').symm

/-- **The sheared metric on the torus.** For `C^n` profiles `h > 0` and `a` of period `2π`, the
sheared metric `h(θ) dθ² + (dφ - a(θ) dθ)²` descends from the plane to the torus
`ℝ² / (2πℤ)²` with angular coordinates `(θ, φ)`. -/
def shearedTorusRiemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) n (ℝ × ℝ) (fun y : 𝕋 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :=
  (shearedPlaneRiemannianMetric hh ha hpos).descend TauCeti.isLocalDiffeomorph_addQuotientMk
    _root_.Quotient.mk_surjective (shearedPlaneRiemannianMetric_compatible hh ha hpos hhp hap)

/-- In the charts of the torus, the sheared metric at the image of `x` is the sheared metric at
`x`. -/
@[simp]
theorem shearedTorusRiemannianMetric_inner_mk (x v w : ℝ × ℝ) :
    (shearedTorusRiemannianMetric hh ha hpos hhp hap).inner (q x) v w =
      shearedTorusMetric h a x.1 v w := by
  have hdesc := (shearedPlaneRiemannianMetric hh ha hpos).descend_inner_mfderiv
    TauCeti.isLocalDiffeomorph_addQuotientMk _root_.Quotient.mk_surjective
    (shearedPlaneRiemannianMetric_compatible hh ha hpos hhp hap) x v w
  rw [Submodule.mfderiv_orbitRelQuotient_mk] at hdesc
  exact hdesc.trans (shearedPlaneRiemannianMetric_inner hh ha hpos x v w)

/-- The tangent bundle of the torus with the sheared metric. -/
abbrev shearedTorusRiemannianBundle : RiemannianBundle (fun y : 𝕋 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :=
  ⟨(shearedTorusRiemannianMetric hh ha hpos hhp hap).toRiemannianMetric⟩

/-! ### The height function and its gradient -/

/-- The Morse–Bott height function `cos θ` on the torus `ℝ² / (2πℤ)²`. -/
def angleTorusHeight : 𝕋 → ℝ :=
  _root_.Quotient.lift (fun x : ℝ × ℝ ↦ cos x.1) fun _ _ hxx' ↦ by
    obtain ⟨m, hm⟩ := exists_int_fst_eq_of_quotientMk_eq (_root_.Quotient.sound hxx')
    rw [hm, cos_add_int_mul_two_pi]

/-- The height of the image of `(θ, φ)` is `cos θ`. -/
@[simp]
theorem angleTorusHeight_mk (x : ℝ × ℝ) : angleTorusHeight (q x) = cos x.1 := (rfl)

/-- The height composed with the projection to the torus is `cos θ` on the plane. -/
theorem angleTorusHeight_comp_mk : angleTorusHeight ∘ q = fun x : ℝ × ℝ ↦ cos x.1 :=
  funext angleTorusHeight_mk

/-- The height function `cos θ` is smooth on the torus. -/
theorem contMDiff_angleTorusHeight {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) k angleTorusHeight := by
  refine ((TauCeti.isLocalDiffeomorph_addQuotientMk (n := k)).contMDiff_comp_iff
    _root_.Quotient.mk_surjective le_rfl).1 ?_
  rw [angleTorusHeight_comp_mk]
  exact (contDiff_cos.comp contDiff_fst).contMDiff

/-- The differential of the height `cos θ` at the image of `x`, read in the chart of the torus,
is the differential of `cos θ` on the plane at `x`. -/
theorem mvfderiv_angleTorusHeight_mk (x v : ℝ × ℝ) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) angleTorusHeight (q x) v = fderiv ℝ (fun y : ℝ × ℝ ↦ cos y.1) x v := by
  have hq : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) q x :=
    (TauCeti.isLocalDiffeomorph_addQuotientMk (n := 1) x).mdifferentiableAt one_ne_zero
  have hd := mvfderiv_comp_apply x
    ((contMDiff_angleTorusHeight (k := 1)).mdifferentiableAt one_ne_zero) hq v
  rw [Submodule.mfderiv_orbitRelQuotient_mk, angleTorusHeight_comp_mk] at hd
  exact hd.symm.trans (mvfderiv_eq_fderiv_apply (fun y : ℝ × ℝ ↦ cos y.1) x v)

/-- The height `cos θ` takes its values in `[-1, 1]`. -/
theorem angleTorusHeight_mem_Icc (y : 𝕋) : angleTorusHeight y ∈ Icc (-1) 1 := by
  obtain ⟨x, rfl⟩ := _root_.Quotient.mk_surjective y
  rw [angleTorusHeight_mk]
  exact ⟨neg_one_le_cos x.1, cos_le_one x.1⟩

/-- The image of `(θ, φ)` is a critical point of the height `cos θ` exactly when `sin θ = 0`. -/
theorem mfderiv_angleTorusHeight_mk_eq_zero_iff (x : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) angleTorusHeight (q x) = 0 ↔ sin x.1 = 0 := by
  have hd (v : ℝ × ℝ) : mvfderiv 𝓘(ℝ, ℝ × ℝ) angleTorusHeight (q x) v = -sin x.1 * v.1 := by
    rw [mvfderiv_angleTorusHeight_mk, ((hasFDerivAt_fst (p := x)).cos).fderiv]
    simp
  rw [← mvfderiv_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun v ↦ (hd v).trans ?_⟩
  · -- The zero map vanishes on `(1, 0)`; its tangent-space typing defeats `zero_apply`.
    have h1 : mvfderiv 𝓘(ℝ, ℝ × ℝ) angleTorusHeight (q x) (1, 0) = 0 := by rw [h]; rfl
    simpa [hd] using h1
  · -- As above, `0 v = 0` holds by definition of the zero map on the tangent space.
    rw [h, neg_zero, zero_mul]
    rfl

/-- **The critical circles.** The critical points of the height `cos θ` on the torus are the points
of the maximum circle `cos θ = 1` and of the minimum circle `cos θ = -1`. -/
theorem mfderiv_angleTorusHeight_eq_zero_iff (y : 𝕋) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) angleTorusHeight y = 0 ↔
      angleTorusHeight y = 1 ∨ angleTorusHeight y = -1 := by
  obtain ⟨x, rfl⟩ := _root_.Quotient.mk_surjective y
  rw [mfderiv_angleTorusHeight_mk_eq_zero_iff, angleTorusHeight_mk, sin_eq_zero_iff_cos_eq]

/-- **The negative gradient of the height.** For the sheared metric on the torus, the gradient of
`cos θ` at the image of `x` is `-shearedTorusField h a x`, read in the chart of the torus: the
negative gradient is `(sin θ / h θ) (∂_θ + a θ ∂_φ)`. -/
theorem mgradient_angleTorusHeight_mk (x : ℝ × ℝ) :
    letI := shearedTorusRiemannianBundle hh ha hpos hhp hap
    mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight (q x) = -shearedTorusField h a x := by
  let := shearedTorusRiemannianBundle hh ha hpos hhp hap
  have hneg (w : ℝ × ℝ) : shearedTorusMetric h a x.1 (-shearedTorusField h a x) w =
      fderiv ℝ (fun y : ℝ × ℝ ↦ cos y.1) x w := by
    rw [map_neg, LinearMap.neg_apply, shearedTorusMetric_shearedTorusField (hpos x.1).ne', neg_neg]
  refine (eq_mgradient_iff.2 fun v ↦ ?_).symm
  calc _ = shearedTorusMetric h a x.1 (-shearedTorusField h a x) v :=
        ((shearedTorusRiemannianMetric hh ha hpos hhp hap).inner_eq (q x) _ v).trans
          (shearedTorusRiemannianMetric_inner_mk hh ha hpos hhp hap x _ v)
    _ = fderiv ℝ (fun y : ℝ × ℝ ↦ cos y.1) x v := hneg v
    _ = mvfderiv 𝓘(ℝ, ℝ × ℝ) angleTorusHeight (q x) v := (mvfderiv_angleTorusHeight_mk x v).symm

/-- The gradient of the height vanishes exactly on the two critical circles `sin θ = 0`. -/
theorem mgradient_angleTorusHeight_mk_eq_zero_iff (x : ℝ × ℝ) :
    letI := shearedTorusRiemannianBundle hh ha hpos hhp hap
    mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight (q x) = 0 ↔ sin x.1 = 0 := by
  have key : shearedTorusField h a x = 0 ↔ sin x.1 = 0 := by
    rw [shearedTorusField_apply, Prod.mk_eq_zero]
    simp +contextual [(hpos x.1).ne']
  rw [mgradient_angleTorusHeight_mk]
  exact neg_eq_zero.trans key

/-! ### Trajectories -/

/-- **Trajectories descend.** The image in the torus of an integral curve of
`shearedTorusField h a` on the plane is a negative gradient trajectory of `cos θ` for the sheared
metric. -/
theorem isMIntegralCurve_quotientMk_comp_of_hasDerivAt_shearedTorusField {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (shearedTorusField h a (γ t)) t) :
    letI := shearedTorusRiemannianBundle hh ha hpos hhp hap
    IsMIntegralCurve (q ∘ γ) (-mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight) := by
  let := shearedTorusRiemannianBundle hh ha hpos hhp hap
  have hγ' : IsMIntegralCurveOn γ
      (fun x : ℝ × ℝ ↦ (shearedTorusField h a x : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)) univ :=
    isMIntegralCurveOn_iff_isIntegralCurveOn.2 fun t _ ↦ (hγ t).hasDerivWithinAt
  rw [isMIntegralCurve_iff_isMIntegralCurveOn]
  refine hγ'.map_of_mfderiv_eq (fun t _ ↦
    (TauCeti.isLocalDiffeomorph_addQuotientMk (n := 1) (γ t)).mdifferentiableAt one_ne_zero)
    fun t _ ↦ ?_
  rw [Submodule.mfderiv_orbitRelQuotient_mk, Pi.neg_apply, mgradient_angleTorusHeight_mk]
  exact (neg_neg _).symm

/-- **The flow is complete.** For a `C¹` sheared metric, through every point of the torus passes
a negative gradient trajectory of `cos θ` defined for all times. -/
theorem exists_isMIntegralCurve_neg_mgradient_angleTorusHeight (hn : 1 ≤ n) (y : 𝕋) :
    letI := shearedTorusRiemannianBundle hh ha hpos hhp hap
    ∃ γ : ℝ → 𝕋, γ 0 = y ∧ IsMIntegralCurve γ (-mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight) := by
  obtain ⟨x, rfl⟩ := _root_.Quotient.mk_surjective y
  obtain ⟨γ, hγ0, hγ⟩ := exists_hasDerivAt_shearedTorusField (hh.of_le hn) hhp hpos ha.continuous x
  exact ⟨q ∘ γ, by rw [comp_apply, hγ0],
    isMIntegralCurve_quotientMk_comp_of_hasDerivAt_shearedTorusField hh ha hpos hhp hap hγ⟩

/-- **Lifting trajectories.** For a `C¹` sheared metric, a negative gradient trajectory `γ` of
`cos θ` on the torus is the image of the integral curve of `shearedTorusField h a` on the plane
starting at any lift of `γ 0`. -/
theorem eq_quotientMk_comp_of_isMIntegralCurve (hn : 1 ≤ n) {γ : ℝ → 𝕋}
    (hγ : letI := shearedTorusRiemannianBundle hh ha hpos hhp hap
      IsMIntegralCurve γ (-mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight))
    {γ' : ℝ → ℝ × ℝ} (hγ' : ∀ t, HasDerivAt γ' (shearedTorusField h a (γ' t)) t)
    (h0 : γ 0 = q (γ' 0)) : γ = q ∘ γ' := by
  let := shearedTorusRiemannianBundle hh ha hpos hhp hap
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
      (fun y : 𝕋 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :=
    IsContMDiffRiemannianBundle.of_le (n := n) hn
  exact isMIntegralCurve_eq_of_contMDiff (t₀ := 0) (fun _ ↦ BoundarylessManifold.isInteriorPoint)
    (contMDiff_neg_mgradient_one contMDiff_angleTorusHeight) hγ
    (isMIntegralCurve_quotientMk_comp_of_hasDerivAt_shearedTorusField hh ha hpos hhp hap hγ') h0

/-- **Trajectories through the critical circles are constant.** For a `C¹` sheared metric, a
negative gradient trajectory of `cos θ` on the torus through a point of the maximum circle
`θ = 0` or the minimum circle `θ = π` stays at that point. -/
theorem eq_const_of_isMIntegralCurve_of_sin_eq_zero (hn : 1 ≤ n) {γ : ℝ → 𝕋}
    (hγ : letI := shearedTorusRiemannianBundle hh ha hpos hhp hap
      IsMIntegralCurve γ (-mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight))
    {x : ℝ × ℝ} (hx : sin x.1 = 0) (h0 : γ 0 = q x) : γ = fun _ ↦ q x :=
  eq_quotientMk_comp_of_isMIntegralCurve hh ha hpos hhp hap hn hγ (γ' := fun _ ↦ x)
    (fun t ↦ (hasDerivAt_const t x).congr_deriv <| by
      rw [shearedTorusField_apply, hx]
      simp only [zero_div, mul_zero, Prod.mk_zero_zero]) h0

/-- A negative gradient trajectory of `cos θ` on the torus through the image of `x` has as limits
the images of the limits shared by the integral curves of `shearedTorusField h a` through `x`. -/
private theorem tendsto_of_isMIntegralCurve_of_tendsto (hn : 1 ≤ n) {γ : ℝ → 𝕋}
    (hγ : letI := shearedTorusRiemannianBundle hh ha hpos hhp hap
      IsMIntegralCurve γ (-mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight))
    {x : ℝ × ℝ} (h0 : γ 0 = q x) {pBot pTop : ℝ × ℝ}
    (hlim : ∀ γ' : ℝ → ℝ × ℝ, γ' 0 = x → (∀ t, HasDerivAt γ' (shearedTorusField h a (γ' t)) t) →
      Tendsto γ' atBot (𝓝 pBot) ∧ Tendsto γ' atTop (𝓝 pTop)) :
    Tendsto γ atBot (𝓝 (q pBot)) ∧ Tendsto γ atTop (𝓝 (q pTop)) := by
  obtain ⟨γ', hγ'0, hγ'⟩ :=
    exists_hasDerivAt_shearedTorusField (hh.of_le hn) hhp hpos ha.continuous x
  rw [eq_quotientMk_comp_of_isMIntegralCurve hh ha hpos hhp hap hn hγ hγ' (by rw [hγ'0, h0])]
  have hq : Continuous q := continuous_quotient_mk'
  exact (hlim γ' hγ'0 hγ').imp ((hq.tendsto _).comp ·) ((hq.tendsto _).comp ·)

/-- **Trajectories through the upper half.** For a `C¹` sheared metric, a negative gradient
trajectory of `cos θ` on the torus through the image of a point `x` with `0 < θ < π` comes from
the image of `(0, c)` on the maximum circle and goes to the image of `(π, c + ∫₀^π a)` on the
minimum circle, where `c = φ - ∫₀^θ a` at `x`. -/
theorem tendsto_of_isMIntegralCurve_of_mem_Ioo_zero_pi (hn : 1 ≤ n) {γ : ℝ → 𝕋}
    (hγ : letI := shearedTorusRiemannianBundle hh ha hpos hhp hap
      IsMIntegralCurve γ (-mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight))
    {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) (h0 : γ 0 = q x) :
    Tendsto γ atBot (𝓝 (q (0, x.2 - ∫ s in (0 : ℝ)..x.1, a s))) ∧
      Tendsto γ atTop
        (𝓝 (q (π, x.2 - (∫ s in (0 : ℝ)..x.1, a s) + ∫ s in (0 : ℝ)..π, a s))) :=
  tendsto_of_isMIntegralCurve_of_tendsto hh ha hpos hhp hap hn hγ h0 fun γ' hγ'0 hγ' ↦ by
    subst hγ'0
    exact ⟨tendsto_atBot_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi (hh.of_le hn) hhp hpos
        ha.continuous hγ' hx,
      tendsto_atTop_of_hasDerivAt_shearedTorusField_of_mem_Ioo_zero_pi (hh.of_le hn) hhp hpos
        ha.continuous hγ' hx⟩

/-- **Trajectories through the lower half.** For a `C¹` sheared metric, a negative gradient
trajectory of `cos θ` on the torus through the image of a point `x` with `-π < θ < 0` comes from
the image of `(0, c)` on the maximum circle and goes to the image of `(-π, c - ∫_{-π}^0 a)` on
the minimum circle, where `c = φ - ∫₀^θ a` at `x`. -/
theorem tendsto_of_isMIntegralCurve_of_mem_Ioo_neg_pi_zero (hn : 1 ≤ n) {γ : ℝ → 𝕋}
    (hγ : letI := shearedTorusRiemannianBundle hh ha hpos hhp hap
      IsMIntegralCurve γ (-mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight))
    {x : ℝ × ℝ} (hx : x.1 ∈ Ioo (-π) 0) (h0 : γ 0 = q x) :
    Tendsto γ atBot (𝓝 (q (0, x.2 - ∫ s in (0 : ℝ)..x.1, a s))) ∧
      Tendsto γ atTop
        (𝓝 (q (-π, x.2 - (∫ s in (0 : ℝ)..x.1, a s) - ∫ s in (-π)..0, a s))) :=
  tendsto_of_isMIntegralCurve_of_tendsto hh ha hpos hhp hap hn hγ h0 fun γ' hγ'0 hγ' ↦ by
    subst hγ'0
    exact ⟨tendsto_atBot_of_hasDerivAt_shearedTorusField_of_mem_Ioo_neg_pi_zero (hh.of_le hn) hhp
        hpos ha.continuous hγ' hx,
      tendsto_atTop_of_hasDerivAt_shearedTorusField_of_mem_Ioo_neg_pi_zero (hh.of_le hn) hhp
        hpos ha.continuous hγ' hx⟩

end TauCeti
