/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Convex.MixedVolume.Basic
public import TauCeti.Analysis.Convex.SupportFunction
public import TauCeti.LinearAlgebra.Matrix.Determinant.MixedDiscriminant
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.SupportFunction
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.MongeAmpere.SupportFunction

/-!
# Minkowski's theorem on mixed volumes

Minkowski's theorem says that the volume of a Minkowski combination `∑ c i • P i` of nonempty
bounded convex sets with `c i ≥ 0` is a homogeneous polynomial of degree `n` in the `c i`. In the
normalization used here, `n!` times the volume is the sum over all ordered `n`-tuples `w` of indices
of the products `∏ k, c (w k)` weighted by the mixed volumes of the tuples `P ∘ w`
(`TauCeti.factorial_mul_volume_sum_smul`). These weights are not the coefficients of the monomials:
tuples that are permutations of each other give the same monomial, so collecting them multiplies the
mixed volume by a multinomial coefficient. It follows that on nonempty bounded convex sets the
mixed volume is additive and positively homogeneous in each argument
(`TauCeti.mixedVolume_update_add_smul`), and it is nonnegative (`TauCeti.mixedVolume_nonneg`). In
particular all this holds for polytopes, the convex hulls of nonempty finite sets.

The proof represents the mixed volume as an integral. Let `φ i` be a convex, twice differentiable
function on `ℝⁿ` at bounded distance from the support function of `P i`. For every `c i ≥ 0` the
function `∑ c i φ i` is convex and at bounded distance from the support function of
`∑ c i • P i`, whose volume is therefore `∫ det (∑ c i D²(φ i))`
(`MeasureTheory.Measure.integral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le`).
Polarizing the determinant gives

  `mixedVolume P = ∫ mixedDiscriminant (D²(φ 1), …, D²(φ n))`

(`TauCeti.mixedVolume_eq_integral_mixedDiscriminant`), and the properties of the mixed volume are
those of the mixed discriminant of positive semidefinite matrices.

## Main results

* `TauCeti.mixedVolume_eq_integral_mixedDiscriminant`: the mixed volume is the integral of the
  mixed discriminant of the Hessians of functions near the support functions.
* `TauCeti.integrable_mixedDiscriminant_hessianOperator`: the integrand of that formula is
  integrable.
* `TauCeti.factorial_mul_volume_sum_smul`: Minkowski's theorem.
* `Convex.exists_polynomial_volume_add_smul`: for bounded convex sets `K ≠ ∅` and `L`, the volume
  of `K + ε • L` is a polynomial in `ε ≥ 0` of degree at most `n` whose coefficient of `ε ^ n` is
  the volume of `L`.
* `TauCeti.mixedVolume_update_add_smul`: multiadditivity and positive homogeneity.
* `TauCeti.mixedVolume_nonneg`: nonnegativity.

## References

* H. Minkowski, *Theorie der konvexen Körper, insbesondere Begründung ihres Oberflächenbegriffs*,
  Gesammelte Abhandlungen II, Teubner, 1911, 131–229.
* M. Gromov, *Convex sets and Kähler manifolds*, in *Advances in Differential Geometry and
  Topology*, World Scientific, 1990, 1–38, for the proof through gradient images of sums of convex
  functions.
* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Theorem D.8, for the statement for polytopes.
* The statements for convex bodies, in the normalization `V(K, …, K) = vol K`, are also formalized
  in google-deepmind/formal-papers (`PaperLib/Geometry/Convex/MixedVolume/`).
-/

public section

open Bornology MeasureTheory Set
open scoped Finset Gradient Pointwise

namespace TauCeti

variable {n : ℕ}

/-- The matrix of the Hessian of `φ` at `x` in the standard basis. -/
private noncomputable def hessMatrix (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (hessianOperator φ x).toLinearMap

private theorem hessMatrix_sum {ι : Type*} {s : Finset ι} {φ : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ i ∈ s, Differentiable ℝ (φ i)) (hφ₂ : ∀ i ∈ s, Differentiable ℝ (∇ (φ i)))
    (x : EuclideanSpace ℝ (Fin n)) :
    hessMatrix (∑ i ∈ s, φ i) x = ∑ i ∈ s, hessMatrix (φ i) x := by
  simp [hessMatrix, hessianOperator_sum (fun i hi => .of_forall (hφ i hi)) fun i hi => hφ₂ i hi x,
    ContinuousLinearMap.toLinearMap_sum]

/-- `φ` is a potential of `P`: a convex, twice differentiable function at bounded distance from the
support function of the nonempty bounded convex set `P`, read in Euclidean space. -/
private structure IsPotential (φ : EuclideanSpace ℝ (Fin n) → ℝ) (P : Set (Fin n → ℝ)) :
    Prop where
  convex : Convex ℝ P
  nonempty : P.Nonempty
  isBounded : IsBounded P
  differentiable : Differentiable ℝ φ
  differentiable_gradient : Differentiable ℝ (∇ φ)
  convexOn : ConvexOn ℝ univ φ
  exists_bound : ∃ C, ∀ x, |φ x - realSupportFunction (WithLp.toLp 2 '' P) x| ≤ C

private theorem exists_isPotential {P : Set (Fin n → ℝ)} (hP : Convex ℝ P) (hne : P.Nonempty)
    (hb : IsBounded P) : ∃ φ, IsPotential φ P := by
  obtain ⟨φ, hφ, hconv, hd⟩ := ((PiLp.lipschitzWith_toLp 2 _).isBounded_image
    hb).exists_contDiff_convexOn_abs_sub_realSupportFunction_le one_pos
  exact ⟨φ, hP, hne, hb, hφ.differentiable (by simp),
    (hφ.gradient_right (m := 1) (by norm_cast)).differentiable one_ne_zero, hconv, 1, hd⟩

namespace IsPotential

variable {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {P Q : Set (Fin n → ℝ)}

private theorem zero : IsPotential (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 where
  convex := convex_singleton 0
  nonempty := singleton_nonempty 0
  isBounded := isBounded_singleton
  differentiable := differentiable_zero
  differentiable_gradient := by
    rw [← Function.const_zero, gradient_const']
    exact differentiable_zero
  convexOn := convexOn_const 0 convex_univ
  exists_bound := ⟨0, fun x => by simp [← singleton_zero]⟩

private theorem add (hφ : IsPotential φ P) (hψ : IsPotential ψ Q) :
    IsPotential (φ + ψ) (P + Q) where
  convex := hφ.convex.add hψ.convex
  nonempty := hφ.nonempty.add hψ.nonempty
  isBounded := hφ.isBounded.add hψ.isBounded
  differentiable := hφ.differentiable.add hψ.differentiable
  differentiable_gradient := by
    rw [show ∇ (φ + ψ) = ∇ φ + ∇ ψ from
      funext fun x => gradient_add (hφ.differentiable x) (hψ.differentiable x)]
    exact hφ.differentiable_gradient.add hψ.differentiable_gradient
  convexOn := hφ.convexOn.add hψ.convexOn
  exists_bound := by
    obtain ⟨C, hC⟩ := hφ.exists_bound
    obtain ⟨D, hD⟩ := hψ.exists_bound
    refine ⟨C + D, fun x => ?_⟩
    have himage : (WithLp.toLp 2 '' (P + Q) : Set (EuclideanSpace ℝ (Fin n))) =
        WithLp.toLp 2 '' P + WithLp.toLp 2 '' Q := by
      rw [← PiLp.coe_symm_continuousLinearEquiv 2 ℝ, image_add]
    rw [himage, realSupportFunction_add_of_bddAbove (hφ.nonempty.image _) (hψ.nonempty.image _) x
      (((PiLp.lipschitzWith_toLp 2 _).isBounded_image hφ.isBounded).image_inner x).bddAbove
      (((PiLp.lipschitzWith_toLp 2 _).isBounded_image hψ.isBounded).image_inner x).bddAbove,
      Pi.add_apply, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hC x) (hD x))

private theorem smul (hφ : IsPotential φ P) {c : ℝ} (hc : 0 ≤ c) :
    IsPotential (c • φ) (c • P) where
  convex := hφ.convex.smul c
  nonempty := hφ.nonempty.smul_set
  isBounded := hφ.isBounded.smul₀ c
  differentiable := hφ.differentiable.const_smul c
  differentiable_gradient := by
    rw [show ∇ (c • φ) = c • ∇ φ from funext fun x => by simp [gradient_const_smul]]
    exact hφ.differentiable_gradient.const_smul c
  convexOn := hφ.convexOn.smul hc
  exists_bound := by
    obtain ⟨C, hC⟩ := hφ.exists_bound
    refine ⟨c * C, fun x => ?_⟩
    have himage : (WithLp.toLp 2 '' (c • P) : Set (EuclideanSpace ℝ (Fin n))) =
        c • WithLp.toLp 2 '' P := by
      rw [← PiLp.coe_symm_continuousLinearEquiv 2 ℝ, image_smul_set]
    rw [himage, realSupportFunction_smul _ x hc, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hC x) hc

private theorem sum {ι : Type*} {s : Finset ι} {φ : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ι → Set (Fin n → ℝ)} (h : ∀ i ∈ s, IsPotential (φ i) (P i)) :
    IsPotential (∑ i ∈ s, φ i) (∑ i ∈ s, P i) := by
  rw [← Finset.sum_attach s φ, ← Finset.sum_attach s P]
  exact Finset.sum_hom_rel (r := IsPotential) zero fun i _ _ ih => (h i i.property).add ih

private theorem convex_image (hφ : IsPotential φ P) :
    Convex ℝ (WithLp.toLp 2 '' P : Set (EuclideanSpace ℝ (Fin n))) :=
  hφ.convex.is_linear_image ⟨WithLp.toLp_add 2, WithLp.toLp_smul 2⟩

private theorem posSemidef (hφ : IsPotential φ P) (x : EuclideanSpace ℝ (Fin n)) :
    (hessMatrix φ x).PosSemidef :=
  (LinearMap.posSemidef_toMatrix_iff _).2 (hφ.convexOn.isPositive_hessianOperator Filter.univ_mem
    (.of_forall hφ.differentiable))

private theorem integrable_det (hφ : IsPotential φ P) :
    Integrable fun x => (hessMatrix φ x).det := by
  obtain ⟨C, hC⟩ := hφ.exists_bound
  simpa only [hessMatrix, LinearMap.det_toMatrix, ContinuousLinearMap.det] using
    Measure.integrable_det_hessianOperator_of_le_realSupportFunction_add volume
      ((PiLp.lipschitzWith_toLp 2 _).isBounded_image hφ.isBounded) hφ.convexOn
      hφ.differentiable hφ.differentiable_gradient fun x => by linarith [(abs_le.1 (hC x)).2]

private theorem integral_det (hφ : IsPotential φ P) :
    ∫ x, (hessMatrix φ x).det = volume.real P := by
  obtain ⟨C, hC⟩ := hφ.exists_bound
  simp only [hessMatrix, LinearMap.det_toMatrix]
  rw [Measure.integral_det_hessianOperator_eq_of_abs_sub_realSupportFunction_le volume
    hφ.convex_image (hφ.nonempty.image _)
    ((PiLp.lipschitzWith_toLp 2 _).isBounded_image hφ.isBounded) hφ.convexOn
    hφ.differentiable hφ.differentiable_gradient hC]
  rw [measureReal_def, measureReal_def, ← MeasurableEquiv.coe_toLp,
    MeasurableEquiv.image_eq_preimage_symm,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv]

end IsPotential

section Integral

variable {φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {P : Fin n → Set (Fin n → ℝ)}

/-- The mixed discriminant of the Hessians of twice differentiable functions, as a signed sum of
determinants of Hessians of partial sums. -/
private theorem mixedDiscriminant_hessMatrix (hφ : ∀ i, Differentiable ℝ (φ i))
    (hφ₂ : ∀ i, Differentiable ℝ (∇ (φ i))) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.mixedDiscriminant (Fin n) ℝ (fun i => hessMatrix (φ i) x) =
      ∑ I : Finset (Fin n), (-1) ^ (n + #I) * (hessMatrix (∑ i ∈ I, φ i) x).det := by
  simp only [Matrix.mixedDiscriminant_eq_sum_neg_one_pow, Fintype.card_fin,
    hessMatrix_sum (fun i _ => hφ i) fun i _ => hφ₂ i]

/-- The integrand of `TauCeti.mixedVolume_eq_integral_mixedDiscriminant` is integrable, and an
upper bound on the `φ i` is enough: for bounded sets `P i`, not necessarily convex, and convex,
twice differentiable functions `φ i` on `ℝⁿ` that exceed their support functions by at most
constants, the mixed discriminant of the Hessian matrices of the `φ i` is integrable over `ℝⁿ`. -/
theorem integrable_mixedDiscriminant_hessianOperator (hb : ∀ i, IsBounded (P i))
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (∇ (φ i)))
    (hconv : ∀ i, ConvexOn ℝ univ (φ i))
    (hd : ∀ i, ∃ C, ∀ x, φ i x ≤ realSupportFunction (WithLp.toLp 2 '' P i) x + C) :
    Integrable fun x => Matrix.mixedDiscriminant (Fin n) ℝ fun i =>
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (hessianOperator (φ i) x).toLinearMap := by
  choose C hC using hd
  choose L hL using fun i =>
    ((PiLp.lipschitzWith_toLp 2 _).isBounded_image (hb i)).exists_lipschitzWith_realSupportFunction
  -- Each `φ i` grows at most linearly, so a partial sum is bounded by the support function of a
  -- ball, up to a constant.
  have hgrow (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : φ i x ≤ L i * ‖x‖ + C i :=
    (hC i x).trans <| add_le_add_left
      ((Real.le_norm_self _).trans ((hL i).norm_le_mul (realSupportFunction_zero_right _) x)) _
  have hint (I : Finset (Fin n)) : Integrable fun x => (hessMatrix (∑ i ∈ I, φ i) x).det := by
    have hgrad : ∇ (∑ i ∈ I, φ i) = ∑ i ∈ I, ∇ (φ i) := funext fun x => by
      rw [gradient_sum fun i _ => hφ i x, Finset.sum_apply]
    have hsum : ConvexOn ℝ univ (∑ i ∈ I, φ i) := by
      simpa only [Finset.sum_fn] using convexOn_sum convex_univ fun i (_ : i ∈ I) => hconv i
    simpa only [hessMatrix, LinearMap.det_toMatrix, ContinuousLinearMap.det] using
      Measure.integrable_det_hessianOperator_of_le_realSupportFunction_add volume
        (K := Metric.closedBall 0 (∑ i ∈ I, (L i : ℝ))) (C := ∑ i ∈ I, C i)
        Metric.isBounded_closedBall hsum
        (Differentiable.sum fun i _ => hφ i) (hgrad ▸ Differentiable.sum fun i _ => hφ₂ i)
        fun x => by
          rw [realSupportFunction_closedBall _ _ (by positivity), inner_zero_left, zero_add,
            Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_apply]
          exact Finset.sum_le_sum fun i _ => hgrow i x
  have h : Integrable fun x =>
      Matrix.mixedDiscriminant (Fin n) ℝ fun i => hessMatrix (φ i) x := by
    simp only [mixedDiscriminant_hessMatrix hφ hφ₂]
    exact integrable_finsetSum _ fun I _ => (hint I).const_mul _
  simpa only [hessMatrix] using h

private theorem integrable_mixedDiscriminant (h : ∀ i, IsPotential (φ i) (P i)) :
    Integrable fun x => Matrix.mixedDiscriminant (Fin n) ℝ fun i => hessMatrix (φ i) x := by
  simpa only [hessMatrix] using
    integrable_mixedDiscriminant_hessianOperator (fun i => (h i).isBounded)
      (fun i => (h i).differentiable) (fun i => (h i).differentiable_gradient)
      (fun i => (h i).convexOn) fun i => (h i).exists_bound.imp fun C hC x => by
        linarith [(abs_le.1 (hC x)).2]

private theorem mixedVolume_eq_integral (h : ∀ i, IsPotential (φ i) (P i)) :
    mixedVolume P =
      ∫ x, Matrix.mixedDiscriminant (Fin n) ℝ fun i => hessMatrix (φ i) x := by
  have hs (I : Finset (Fin n)) := IsPotential.sum (s := I) fun i _ => h i
  simp only [mixedDiscriminant_hessMatrix (fun i => (h i).differentiable)
    fun i => (h i).differentiable_gradient]
  rw [integral_finsetSum _ fun I _ => (hs I).integrable_det.const_mul _, mixedVolume_def]
  exact Finset.sum_congr rfl fun I _ => by rw [integral_const_mul, (hs I).integral_det]

/-- **The mixed volume as an integral of mixed discriminants.** Let `P i` be nonempty bounded convex
sets and let `φ i` be convex, twice differentiable functions on `ℝⁿ` at bounded distance from their
support functions. Then the mixed volume of the `P i` is the integral over `ℝⁿ` of the mixed
discriminant of the Hessian matrices of the `φ i`. -/
theorem mixedVolume_eq_integral_mixedDiscriminant (hP : ∀ i, Convex ℝ (P i))
    (hne : ∀ i, (P i).Nonempty) (hb : ∀ i, IsBounded (P i))
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (∇ (φ i)))
    (hconv : ∀ i, ConvexOn ℝ univ (φ i))
    (hd : ∀ i, ∃ C, ∀ x, |φ i x - realSupportFunction (WithLp.toLp 2 '' P i) x| ≤ C) :
    mixedVolume P = ∫ x, Matrix.mixedDiscriminant (Fin n) ℝ fun i =>
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (hessianOperator (φ i) x).toLinearMap := by
  simpa only [hessMatrix] using mixedVolume_eq_integral fun i =>
    ⟨hP i, hne i, hb i, hφ i, hφ₂ i, hconv i, hd i⟩

end Integral

/-- **Minkowski's theorem.** For nonempty bounded convex sets `P i` and coefficients `c i ≥ 0`,
`n!` times the volume of the Minkowski combination `∑ i, c i • P i` is the sum over all ordered
`n`-tuples `w` of indices of `∏ k, c (w k)` times the mixed volume of the tuple `P ∘ w`. Tuples that
are permutations of each other give the same monomial in the `c i`, so the mixed volumes are the
weights of this sum rather than the coefficients of the collected polynomial. -/
theorem factorial_mul_volume_sum_smul {ι : Type*} [Fintype ι] {P : ι → Set (Fin n → ℝ)}
    (hP : ∀ i, Convex ℝ (P i)) (hne : ∀ i, (P i).Nonempty) (hb : ∀ i, IsBounded (P i))
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    n.factorial * volume.real (∑ i, c i • P i) =
      ∑ w : Fin n → ι, (∏ k, c (w k)) * mixedVolume (P ∘ w) := by
  choose φ hφ using fun i => exists_isPotential (hP i) (hne i) (hb i)
  have hsum : IsPotential (∑ i, c i • φ i) (∑ i, c i • P i) :=
    IsPotential.sum fun i _ => (hφ i).smul (hc i)
  -- Expand the mixed discriminant on the diagonal at the Hessian of `∑ i, c i • φ i`.
  have hexpand (x : EuclideanSpace ℝ (Fin n)) :
      n.factorial * (hessMatrix (∑ i, c i • φ i) x).det =
        ∑ w : Fin n → ι, (∏ k, c (w k)) *
          Matrix.mixedDiscriminant (Fin n) ℝ fun k => hessMatrix (φ (w k)) x := by
    have h := Matrix.mixedDiscriminant_const (hessMatrix (∑ i, c i • φ i) x)
    rw [Fintype.card_fin] at h
    rw [← h, hessMatrix_sum (fun i _ => ((hφ i).smul (hc i)).differentiable)
        fun i _ => ((hφ i).smul (hc i)).differentiable_gradient,
      MultilinearMap.map_sum _ fun (_ : Fin n) i => hessMatrix (c i • φ i) x]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hessMatrix, hessianOperator_const_smul, ContinuousLinearMap.toLinearMap_smul,
      LinearEquiv.map_smul]
    exact MultilinearMap.map_smul_univ _ (fun k => c (w k)) fun k => hessMatrix (φ (w k)) x
  rw [← hsum.integral_det, ← integral_const_mul]
  simp only [hexpand]
  rw [integral_finsetSum _ fun w _ =>
    (integrable_mixedDiscriminant fun k => hφ (w k)).const_mul _]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_const_mul, mixedVolume_eq_integral (P := P ∘ w) fun k => hφ (w k)]

open Polynomial in
/-- **The relative Steiner polynomial.** For bounded convex sets `K` and `L` in `ℝⁿ`, with `K`
nonempty, the volume of `K + ε • L` is, for `ε ≥ 0`, a polynomial in `ε` of degree at most `n`,
whose coefficient of `ε ^ n` is the volume of `L`. -/
theorem _root_.Convex.exists_polynomial_volume_add_smul {K L : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    (hKne : K.Nonempty) (hKb : IsBounded K) (hL : Convex ℝ L) (hLb : IsBounded L) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ p.coeff n = volume.real L ∧
      ∀ ε : ℝ, 0 ≤ ε → volume.real (K + ε • L) = p.eval ε := by
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · exact ⟨0, by simp, by simp, by simp⟩
  -- Minkowski's theorem for the two sets `K` and `L`, with coefficients `c 0` and `c 1`.
  have hmink {c : Fin 2 → ℝ} (hc : ∀ i, 0 ≤ c i) :
      volume.real (c 0 • K + c 1 • L) = (n.factorial : ℝ)⁻¹ *
        ∑ w : Fin n → Fin 2, (∏ k, c (w k)) * mixedVolume (![K, L] ∘ w) := by
    have h := factorial_mul_volume_sum_smul (P := ![K, L]) (Fin.forall_fin_two.2 ⟨hK, hL⟩)
      (Fin.forall_fin_two.2 ⟨hKne, hLne⟩) (Fin.forall_fin_two.2 ⟨hKb, hLb⟩) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [← h, inv_mul_cancel_left₀ (by positivity)]
  let q : Fin 2 → ℝ[X] := ![1, X]
  have hq (i : Fin 2) : (q i).natDegree ≤ 1 := by
    fin_cases i <;> simp [q]
  refine ⟨C (n.factorial : ℝ)⁻¹ *
    ∑ w : Fin n → Fin 2, (∏ k, q (w k)) * C (mixedVolume (![K, L] ∘ w)), ?_, ?_, fun ε hε => ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun w _ => ?_)
    refine (natDegree_mul_C_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simpa using Finset.sum_le_card_nsmul Finset.univ _ 1 fun k _ => hq (w k)
  · -- The coefficient of `ε ^ n` is Minkowski's sum for `0 • K + 1 • L`.
    have hcoeff (w : Fin n → Fin 2) :
        (∏ k, q (w k)).coeff n = ∏ k, (![0, 1] : Fin 2 → ℝ) (w k) := by
      have h := coeff_prod_of_natDegree_le Finset.univ (fun k => q (w k)) 1 fun k _ => hq (w k)
      rw [Finset.card_univ, Fintype.card_fin, mul_one] at h
      rw [h]
      refine Finset.prod_congr rfl fun k _ => ?_
      generalize w k = i
      fin_cases i <;> simp [q, coeff_one]
    have h := hmink (c := ![0, 1]) (Fin.forall_fin_two.2 ⟨le_rfl, zero_le_one⟩)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul_set hKne, zero_add,
      one_smul] at h
    simp only [coeff_C_mul, finsetSum_coeff, coeff_mul_C, hcoeff, h]
  · have h := hmink (c := ![1, ε]) (Fin.forall_fin_two.2 ⟨zero_le_one, hε⟩)
    have heval (i : Fin 2) : (q i).eval ε = (![1, ε] : Fin 2 → ℝ) i := by
      fin_cases i <;> simp [q]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] at h
    simp only [h, eval_mul, eval_C, eval_finsetSum, eval_prod, heval]

/-- **Multiadditivity of the mixed volume.** On nonempty bounded convex sets the mixed volume is
additive and positively homogeneous in each argument, for Minkowski combinations with nonnegative
coefficients. -/
theorem mixedVolume_update_add_smul {P : Fin n → Set (Fin n → ℝ)} (j : Fin n)
    (hP : ∀ i ≠ j, Convex ℝ (P i)) (hne : ∀ i ≠ j, (P i).Nonempty)
    (hb : ∀ i ≠ j, IsBounded (P i)) {Q R : Set (Fin n → ℝ)} (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    (hQb : IsBounded Q) (hR : Convex ℝ R) (hRne : R.Nonempty) (hRb : IsBounded R) {a b : ℝ}
    (ha : 0 ≤ a) (hb' : 0 ≤ b) :
    mixedVolume (Function.update P j (a • Q + b • R)) =
      a * mixedVolume (Function.update P j Q) + b * mixedVolume (Function.update P j R) := by
  choose! φ hφ using fun i hi => exists_isPotential (hP i hi) (hne i hi) (hb i hi)
  obtain ⟨ψ, hψ⟩ := exists_isPotential hQ hQne hQb
  obtain ⟨χ, hχ⟩ := exists_isPotential hR hRne hRb
  have hupdate {θ : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (Fin n → ℝ)} (hθ : IsPotential θ S)
      (i : Fin n) : IsPotential (Function.update φ j θ i) (Function.update P j S i) := by
    by_cases hi : i = j
    · subst hi
      simpa using hθ
    · simpa [hi] using hφ i hi
  have hmatrix (θ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
      (fun i => hessMatrix (Function.update φ j θ i) x) =
        Function.update (fun i => hessMatrix (φ i) x) j (hessMatrix θ x) :=
    funext fun i => Function.apply_update (fun _ θ => hessMatrix θ x) φ j θ i
  have hadd (x : EuclideanSpace ℝ (Fin n)) :
      hessMatrix (a • ψ + b • χ) x = a • hessMatrix ψ x + b • hessMatrix χ x := by
    simp [hessMatrix, hessianOperator_add (.of_forall (hψ.smul ha).differentiable)
      ((hψ.smul ha).differentiable_gradient x) (.of_forall (hχ.smul hb').differentiable)
      ((hχ.smul hb').differentiable_gradient x)]
  rw [mixedVolume_eq_integral (hupdate ((hψ.smul ha).add (hχ.smul hb'))),
    mixedVolume_eq_integral (hupdate hψ), mixedVolume_eq_integral (hupdate hχ),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_mixedDiscriminant (hupdate hψ)).const_mul a)
      ((integrable_mixedDiscriminant (hupdate hχ)).const_mul b)]
  simp only [hmatrix, hadd, MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
    smul_eq_mul, RingHom.id_apply]

/-- The mixed volume of nonempty bounded convex sets is nonnegative. -/
theorem mixedVolume_nonneg {P : Fin n → Set (Fin n → ℝ)} (hP : ∀ i, Convex ℝ (P i))
    (hne : ∀ i, (P i).Nonempty) (hb : ∀ i, IsBounded (P i)) : 0 ≤ mixedVolume P := by
  choose φ hφ using fun i => exists_isPotential (hP i) (hne i) (hb i)
  rw [mixedVolume_eq_integral hφ]
  exact integral_nonneg fun x =>
    Matrix.mixedDiscriminant_nonneg fun i => (hφ i).posSemidef x

end TauCeti
