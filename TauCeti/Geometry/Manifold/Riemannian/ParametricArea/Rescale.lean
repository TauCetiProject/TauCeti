/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Analysis.Matrix.Determinant.Sqrt

/-!
# Parametric Jacobians for rescaled metrics

For maps from an `n`-dimensional real vector space, rescaling the target metric multiplies
the Jacobian by the `n`th power of the square root of the scale at the image point.
For a planar parametrization, this gives a factor equal to the scale itself.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

open Bundle
open scoped ContDiff Manifold

public section

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

section Jacobian

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

open Classical in
/-- A positive rescaling of the target metric multiplies the Jacobian by the
square root of the scale at the image point raised to the source dimension. -/
theorem riemannianJacobian_rescale {n : ℕ∞ω} {ι : Type*} [Fintype ι]
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (a : M → ℝ) (ha : ContMDiff I 𝓘(ℝ) n a) (ha_pos : ∀ y, 0 < a y)
    (b : Module.Basis ι ℝ F) (f : F → M) (x : F) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g.rescale a ha ha_pos).toRiemannianMetric⟩
     riemannianJacobian (I := I) b f x) =
      Real.sqrt (a (f x)) ^ Fintype.card ι *
        (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
       riemannianJacobian (I := I) b f x) := by
  let v (i : ι) := mfderiv 𝓘(ℝ, F) I f x (b i)
  have hjac (h : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) :
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
       riemannianJacobian (I := I) b f x) =
        Real.sqrt (Matrix.of (fun i j ↦ h.inner (f x) (v i) (v j))).det := by
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
    have hgram : Matrix.gram ℝ v = Matrix.of (fun i j ↦ h.inner (f x) (v i) (v j)) :=
      Matrix.ext fun i j ↦ h.inner_eq (f x) (v i) (v j)
    exact (riemannianJacobian_eq_sqrt_det_gram (I := I) b f x).trans
      (congrArg (fun A : Matrix ι ι ℝ ↦ Real.sqrt A.det) hgram)
  have hgram :
      Matrix.of (fun i j ↦ (g.rescale a ha ha_pos).inner (f x) (v i) (v j)) =
        a (f x) • Matrix.of (fun i j ↦ g.inner (f x) (v i) (v j)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      rescale_inner]
  rw [hjac, hjac, hgram]
  exact Matrix.sqrt_det_smul _ (ha_pos (f x)).le

/-- A positive rescaling of the target metric multiplies the Jacobian of a map from a plane
by the scale at the image point. -/
theorem riemannianJacobian_rescale_fin_two {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (a : M → ℝ) (ha : ContMDiff I 𝓘(ℝ) n a) (ha_pos : ∀ y, 0 < a y)
    (b : Module.Basis (Fin 2) ℝ F) (f : F → M) (x : F) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g.rescale a ha ha_pos).toRiemannianMetric⟩
     riemannianJacobian (I := I) b f x) =
      a (f x) * (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
       riemannianJacobian (I := I) b f x) := by
  rw [Subsingleton.elim (instDecidableEqFin 2) (Classical.decEq (Fin 2))]
  simpa only [Fintype.card_fin, Real.sq_sqrt (ha_pos (f x)).le] using
    g.riemannianJacobian_rescale a ha ha_pos b f x

end Jacobian

section Area

open MeasureTheory Set
open scoped ENNReal

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

open Classical in
/-- Rescaling the target metric weights the area density by the square root of the
scale at the image raised to the source dimension. -/
theorem parametricAreaOn_rescale {n : ℕ∞ω} {ι : Type*} [Fintype ι]
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (a : M → ℝ) (ha : ContMDiff I 𝓘(ℝ) n a) (ha_pos : ∀ y, 0 < a y)
    (b : OrthonormalBasis ι ℝ F) (f : F → M) (s : Set F) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g.rescale a ha ha_pos).toRiemannianMetric⟩
     parametricAreaOn I f s) =
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∫⁻ x in s, ENNReal.ofReal (Real.sqrt (a (f x)) ^ Fintype.card ι) *
        ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) := by
  calc
    _ = ∫⁻ x in s, (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
          ⟨(g.rescale a ha ha_pos).toRiemannianMetric⟩
        ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)) := by
      let _ : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨(g.rescale a ha ha_pos).toRiemannianMetric⟩
      exact parametricAreaOn_eq_lintegral b f s
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [g.riemannianJacobian_rescale a ha ha_pos b.toBasis f x,
        ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _)]

/-- Rescaling the target metric weights the planar area density by the scale at the image. -/
theorem parametricAreaOn_rescale_fin_two {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (a : M → ℝ) (ha : ContMDiff I 𝓘(ℝ) n a) (ha_pos : ∀ y, 0 < a y)
    (b : OrthonormalBasis (Fin 2) ℝ F) (f : F → M) (s : Set F) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g.rescale a ha ha_pos).toRiemannianMetric⟩
     parametricAreaOn I f s) =
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∫⁻ x in s, ENNReal.ofReal (a (f x)) *
        ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) := by
  simpa only [Fintype.card_fin, Real.sq_sqrt (ha_pos _).le, riemannianJacobian_eq_normDet] using
    g.parametricAreaOn_rescale a ha ha_pos b f s

/-- Scaling a Riemannian metric by a positive constant scales planar parametric area
by the same constant. -/
theorem parametricAreaOn_rescale_const_fin_two {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) {c : ℝ} (hc : 0 < c)
    (b : OrthonormalBasis (Fin 2) ℝ F) (f : F → M) (s : Set F) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).toRiemannianMetric⟩
     parametricAreaOn I f s) =
      ENNReal.ofReal c * (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
       parametricAreaOn I f s) := by
  calc
    _ = (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
        ∫⁻ x in s, ENNReal.ofReal c *
          ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)) :=
      g.parametricAreaOn_rescale_fin_two (fun _ ↦ c) contMDiff_const (fun _ ↦ hc) b f s
    _ = _ := by
      let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, parametricAreaOn_eq_lintegral b]
      simp only [riemannianJacobian_eq_normDet]

end Area

end Bundle.ContMDiffRiemannianMetric
