/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.ApplyEq
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Gaussian.Polya
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The Herschel–Maxwell theorem

Let `X` be a random vector in `EuclideanSpace ℝ ι` with independent coordinates, where `ι` has at
least two elements. The law of `X` is invariant under every linear isometry of
`EuclideanSpace ℝ ι` if and only if its coordinates are centered normal with a common variance
(`ProbabilityTheory.iIndepFun.map_linearIsometryEquiv_comp_eq_iff`). The variance may be zero, in
which case `X = 0` almost surely. No moment is assumed.

For the forward direction, a permutation of coordinates shows that all coordinates have the same
law, and a linear isometry sending the unit vector `(e i + e j) / √2` to the basis vector `e i`
(`TauCeti.exists_linearIsometryEquiv_apply_eq`) shows that `(X i + X j) / √2` has the law of
`X i`. Pólya's theorem
(`ProbabilityTheory.IndepFun.hasLaw_gaussianReal_of_identDistrib_add_div_sqrt_two`) then makes
the common law centered normal. For the backward direction, independent centered normal
coordinates with variance `v` make the law of `X` the image of the standard Gaussian under
scaling by `√v`, and linear isometries preserve that measure
(`ProbabilityTheory.iIndepFun.map_linearIsometryEquiv_comp_eq_of_hasLaw`).

The hypothesis that `ι` has at least two elements cannot be dropped: for a single coordinate the
only isometries are `± 1`, and the law with mass `1 / 2` at `± 1` is invariant.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995, Theorem 0.0.1 (revised version of 2008, pp. 1–2), stated there
  for the plane and attributed to J. F. W. Herschel and J. C. Maxwell.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Real

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- For distinct coordinates `i` and `j`, some linear isometry of `EuclideanSpace ℝ ι` has
`i`-th coordinate `(x i + x j) / √2`: any isometry sending the unit vector `(e i + e j) / √2`
to the basis vector `e i`. -/
private theorem exists_linearIsometryEquiv_apply_eq_add_div_sqrt_two {i j : ι} (hij : i ≠ j) :
    ∃ R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      ∀ x, R x i = (x i + x j) / √2 := by
  classical
  set e : ι → EuclideanSpace ℝ ι := fun k ↦ EuclideanSpace.single k 1
  have he (k : ι) (x : EuclideanSpace ℝ ι) : inner ℝ (e k) x = x k := by
    simp [e, EuclideanSpace.inner_single_left]
  set w : EuclideanSpace ℝ ι := (√2)⁻¹ • (e i + e j)
  have hw (x : EuclideanSpace ℝ ι) : inner ℝ w x = (x i + x j) / √2 := by
    rw [real_inner_smul_left, inner_add_left, he, he, inv_mul_eq_div]
  have hnorm : ‖e i‖ = ‖w‖ := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hw]
      simp only [w, e, smul_add, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
        PiLp.single_eq_of_ne, ne_eq, hij, hij.symm, not_false_eq_true, smul_eq_mul, mul_one,
        mul_zero, add_zero, zero_add]
      field_simp
      norm_num
    rw [show ‖e i‖ = 1 by simp [e], ← sq_eq_sq₀ zero_le_one (norm_nonneg w), one_pow, hsq]
  obtain ⟨R, hR⟩ := TauCeti.exists_linearIsometryEquiv_apply_eq rfl hnorm.symm
  refine ⟨R, fun x ↦ ?_⟩
  rw [← he, ← hR, R.inner_map_map, hw]

end EuclideanSpace

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
  {X : Ω → EuclideanSpace ℝ ι}

/-- **The Herschel–Maxwell theorem, backward direction.** A random vector whose coordinates are
independent centered normal variables with a common variance has a law invariant under every
linear isometry. The variance may be zero. -/
theorem map_linearIsometryEquiv_comp_eq_of_hasLaw (hind : iIndepFun (fun i ω ↦ X ω i) P)
    {v : ℝ≥0} (hv : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 v) P)
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    P.map (fun ω ↦ L (X ω)) = P.map X := by
  classical
  have hX : HasLaw X (multivariateGaussian 0 (Matrix.diagonal fun _ : ι ↦ (v : ℝ))) P :=
    TauCeti.Probability.hasLaw_multivariateGaussian_diagonal_iff.2 ⟨hind, by simpa using hv⟩
  rw [← Matrix.smul_one_eq_diagonal, ← Real.sq_sqrt v.coe_nonneg,
    EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian] at hX
  simp only [zero_add] at hX
  have hmap := AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hX.aemeasurable
  rw [Function.comp_def] at hmap
  rw [← hmap, hX.map_eq, TauCeti.Probability.map_linearIsometryEquiv_map_smul_stdGaussian]

/-- **The Herschel–Maxwell theorem, forward direction.** If a random vector in
`EuclideanSpace ℝ ι`, with `ι` of at least two elements, has independent coordinates and a law
invariant under every linear isometry, then its coordinates are centered normal with a common
variance. -/
theorem exists_hasLaw_gaussianReal_of_map_linearIsometryEquiv_comp_eq [Nontrivial ι]
    (hind : iIndepFun (fun i ω ↦ X ω i) P) (hX : AEMeasurable X P)
    (h : ∀ L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      P.map (fun ω ↦ L (X ω)) = P.map X) :
    ∃ v : ℝ≥0, ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 v) P := by
  classical
  have := hind.isProbabilityMeasure
  -- Each coordinate of an isometric image of `X` has the law of that coordinate of `X`.
  have hcoord (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (i : ι) :
      IdentDistrib (fun ω ↦ L (X ω) i) (fun ω ↦ X ω i) P P :=
    (IdentDistrib.mk (L.continuous.measurable.comp_aemeasurable hX) hX (h L)).comp
      (PiLp.continuous_apply 2 _ i).measurable
  obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne ι
  -- A transposition of coordinates gives every coordinate the law of the `i₀`-th one.
  have hswap (i : ι) : IdentDistrib (fun ω ↦ X ω i) (fun ω ↦ X ω i₀) P P := by
    simpa [Equiv.swap_apply_right] using
      hcoord (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i i₀)) i₀
  -- A linear isometry gives `(X i₀ + X j₀) / √2` the law of `X i₀`.
  obtain ⟨R, hR⟩ := EuclideanSpace.exists_linearIsometryEquiv_apply_eq_add_div_sqrt_two hij
  have hstab : IdentDistrib (fun ω ↦ (X ω i₀ + X ω j₀) / √2) (fun ω ↦ X ω i₀) P P := by
    simpa only [hR] using hcoord R i₀
  have hpolya := (hind.indepFun hij).hasLaw_gaussianReal_of_identDistrib_add_div_sqrt_two
    (hswap j₀).symm hstab
  exact ⟨_, fun i ↦ ⟨(hswap i).aemeasurable_fst, (hswap i).map_eq.trans hpolya.map_eq⟩⟩

/-- **The Herschel–Maxwell theorem.** Let `X` be a random vector in `EuclideanSpace ℝ ι` with
independent coordinates, where `ι` has at least two elements. The law of `X` is invariant under
every linear isometry exactly when its coordinates are centered normal with a common variance.
The variance may be zero, and no moment is assumed. -/
theorem map_linearIsometryEquiv_comp_eq_iff [Nontrivial ι] (hind : iIndepFun (fun i ω ↦ X ω i) P)
    (hX : AEMeasurable X P) :
    (∀ L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
        P.map (fun ω ↦ L (X ω)) = P.map X) ↔
      ∃ v : ℝ≥0, ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 v) P :=
  ⟨hind.exists_hasLaw_gaussianReal_of_map_linearIsometryEquiv_comp_eq hX,
    fun ⟨_, hv⟩ ↦ hind.map_linearIsometryEquiv_comp_eq_of_hasLaw hv⟩

end ProbabilityTheory.iIndepFun
