/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Gauss.Manifold
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Analysis.InnerProductSpace.Trace.Square
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi

/-!
# The scalar curvature of an isometric immersion

Let `f : M → N` be an isometric immersion of Riemannian manifolds, `m = dim M`, with second
fundamental form `B`, mean curvature vector `H` and `|B|²` the squared norm of `B`. Contracting
the Gauss equation twice over an orthonormal basis `(eᵢ)` of `T_xM` gives the **scalar Gauss
equation**

`Scal^M(x) = ∑ᵢ ∑ⱼ K^N(df eᵢ, df eⱼ) + m² |H|² - |B|²`

(`TauCeti.scalarCurvature_eq_sum_inner_curvatureTensor_add`), where the double sum of ambient
sectional curvatures is written as `∑ⱼ ∑ᵢ ⟪df eᵢ, R^N(df eᵢ, df eⱼ) df eⱼ⟫`.

For a hypersurface, `dim N = m + 1`, completing `df eᵢ` by a unit normal `ν` gives an orthonormal
basis of `T_{f x}N`, in which the ambient sum is `Scal^N - 2 Ric^N(ν, ν)`. With the shape operator
`S_ν`, `m H = (tr S_ν) ν` and `|B|² = tr (S_ν²)`, so

`Scal^M(x) = Scal^N(f x) - 2 Ric^N(ν, ν) + (tr S_ν)² - tr (S_ν²)`

(`TauCeti.scalarCurvature_eq_scalarCurvature_sub_two_mul_ricciTensor_add`).

This is how principal curvature estimates for hypersurfaces become scalar curvature estimates. In
the Gromov–Lawson surgery construction, the distance tube of small radius `r` about a submanifold of
codimension `q` has `q - 1` principal curvatures `± 1 / r + O(1)` and the others `O(1)`: its shape
operator is within `C` of `± (1 / r) P` for the orthogonal projection `P` onto a subspace of
dimension `q - 1`. Then the scalar curvature of the tube is at least
`Scal^N - 2 Ric^N(ν, ν) + (q - 1) (q - 2) / r² - O(1 / r) - O(1)`
(`TauCeti.le_scalarCurvature_of_norm_immersionShapeOperatorAt_sub_smul_starProjection_le`), the
scalar curvature estimate for tubes which the bending of the metric near the tube consumes.

## Main results

* `TauCeti.scalarCurvature_eq_sum_inner_curvatureTensor_add`: the scalar Gauss equation in every
  codimension.
* `TauCeti.scalarCurvature_eq_scalarCurvature_sub_two_mul_ricciTensor_add`: the scalar Gauss
  equation for a hypersurface.
* `TauCeti.le_scalarCurvature_of_norm_immersionShapeOperatorAt_sub_smul_starProjection_le`: the
  scalar curvature lower bound for a hypersurface whose shape operator is close to a multiple of a
  projection.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8
  (the Gauss equation and its contractions).
* M. Gromov, H. B. Lawson, *The classification of simply connected manifolds of positive scalar
  curvature*, Ann. of Math. 111 (1980), 423–434, proof of Theorem A (the scalar curvature of small
  distance tubes, through the Gauss equation).
-/

public section

open Bundle Module
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [CovariantDerivative.ContMDiffCovariantDerivative covM ∞]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {f : M → N} {U : Set M} {x : M}

/-- **The scalar Gauss equation.** Let `f : M → N` be a map which is `C³` and whose differential
preserves inner products on an open set `U ∋ x`, `∇^M` the Levi-Civita connection of `M` and `∇^N`
a smooth metric-compatible torsion-free connection on `N`, with second fundamental form `B` and
mean curvature vector `H`. For every orthonormal basis `(eᵢ)` of `T_xM`, with `m = dim M`,
`Scal^M(x) = ∑ⱼ ∑ᵢ ⟪df eᵢ, R^N(df eᵢ, df eⱼ) df eⱼ⟫ + m² |H|² - |B|²`. -/
theorem scalarCurvature_eq_sum_inner_curvatureTensor_add (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J 3 f U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    covM.scalarCurvature x =
      ∑ j, ∑ i, inner ℝ (mfderiv I J f x (b i))
          (cov.curvatureTensor (f x) (mfderiv I J f x (b i)) (mfderiv I J f x (b j))
            (mfderiv I J f x (b j))) +
        (finrank ℝ E : ℝ) ^ 2 * ‖immersionMeanCurvatureVector (I := I) cov f x‖ ^ 2 -
        immersionSecondFundamentalFormNormSq (I := I) cov f x := by
  set B := immersionSecondFundamentalFormAt (I := I) cov f x
  -- The trace of `B` is `m H`; for `m = 0` both vanish, since the basis is empty.
  have hsum : ∑ i, B (b i) (b i) =
      (finrank ℝ E : ℝ) • immersionMeanCurvatureVector (I := I) cov f x := by
    rcases eq_or_ne (finrank ℝ E) 0 with hm | hm
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 <| by
        rw [← finrank_eq_card_basis b.toBasis, finrank_tangentSpace, hm]
      simp [hm]
    · rw [immersionMeanCurvatureVector_eq_sum b, smul_inv_smul₀ (by exact_mod_cast hm)]
  have hH : ∑ j, ∑ i, ⟪B (b i) (b i), B (b j) (b j)⟫_ℝ =
      (finrank ℝ E : ℝ) ^ 2 * ‖immersionMeanCurvatureVector (I := I) cov f x‖ ^ 2 := by
    simp_rw [← sum_inner, ← inner_sum, hsum, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      Real.norm_natCast]
  rw [covM.scalarCurvature_eq_sum_inner_curvatureTensor x b, ← hH,
    immersionSecondFundamentalFormNormSq_eq_sum b,
    Finset.sum_comm (f := fun i j ↦ ‖B (b i) (b j)‖ ^ 2), ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- The Gauss equation for `R^M(eᵢ, eⱼ) eⱼ` paired with `eᵢ`.
  rw [real_inner_comm, inner_curvatureTensor_eq_inner_curvatureTensor_add h hcov ht hU hxU hf hg,
    real_inner_comm (mfderiv I J f x (b i)), immersionSecondFundamentalFormAt_comm ht (b j) (b i),
    real_inner_self_eq_norm_sq]

/-- **The scalar Gauss equation for a hypersurface.** Let `f : M → N` be a map which is `C³` and
whose differential preserves inner products on an open set `U ∋ x`, with `dim N = dim M + 1`,
`∇^M` the Levi-Civita connection of `M` and `∇^N` a smooth metric-compatible torsion-free
connection on `N`. For a unit normal vector `ν` at `f x`, with shape operator `S_ν`,
`Scal^M(x) = Scal^N(f x) - 2 Ric^N(ν, ν) + (tr S_ν)² - tr (S_ν²)`. -/
theorem scalarCurvature_eq_scalarCurvature_sub_two_mul_ricciTensor_add
    [IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y)]
    (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J 3 f U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    (hdim : finrank ℝ F = finrank ℝ E + 1) {ν : TangentSpace J (f x)}
    (hν : ν ∈ orthogonalNormalSpace I J f x) (hν1 : ‖ν‖ = 1) :
    covM.scalarCurvature x =
      cov.scalarCurvature (f x) - 2 * cov.ricciTensor (f x) ν ν +
        LinearMap.trace ℝ _ (immersionShapeOperatorAt (I := I) cov f x ν) ^ 2 -
        LinearMap.trace ℝ _ (immersionShapeOperatorAt (I := I) cov f x ν *
          immersionShapeOperatorAt (I := I) cov f x ν) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hinj : Function.Injective (mfderiv I J f x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have hvv := hg x hxU v v
    rwa [hv, inner_zero_left, inner_self_eq_zero] at hvv
  have hline := finrank_orthogonalNormalSpace_eq_one hinj hdim
  -- The images `df eᵢ` and the unit normal `ν` form an orthonormal basis `c` of `T_{f x}N`.
  let e : Option (Fin (finrank ℝ (TangentSpace I x))) → TangentSpace J (f x) :=
    fun o ↦ o.elim ν fun i ↦ mfderiv I J f x (b i)
  have hνd (i) : ⟪mfderiv I J f x (b i), ν⟫_ℝ = 0 := mem_orthogonalNormalSpace_iff.1 hν (b i)
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    rintro (_ | i) (_ | j)
    · simp [e, hν1]
    · simpa [e, real_inner_comm] using hνd j
    · simp [e, hνd]
    · simp [e, ← hg x hxU, orthonormal_iff_ite.1 b.orthonormal]
  have hcard : Fintype.card (Option (Fin (finrank ℝ (TangentSpace I x)))) =
      finrank ℝ (TangentSpace J (f x)) := by
    rw [Fintype.card_option, Fintype.card_fin, finrank_tangentSpace, finrank_tangentSpace, hdim]
  let c := (basisOfOrthonormalOfCardEqFinrank he hcard).toOrthonormalBasis (by simpa using he)
  have hc : ⇑c = e := by simp [c]
  -- In the basis `c`, `Scal^N = 2 Ric^N(ν, ν) + ∑ⱼ ∑ᵢ ⟪df eᵢ, R^N(df eᵢ, df eⱼ) df eⱼ⟫`: the
  -- mixed terms with `ν` first are `Ric^N(ν, ν)` again by pair symmetry.
  have ht' : cov.torsion = 0 := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).1 ht
  have hRic := cov.ricciTensor_eq_sum_inner (f x) c ν ν
  have hScal := cov.scalarCurvature_eq_sum_inner_curvatureTensor (f x) c
  simp only [hc, Fintype.sum_option, e, Option.elim, CovariantDerivative.curvatureTensor_self,
    LinearMap.zero_apply, inner_zero_right, zero_add, Finset.sum_add_distrib] at hRic hScal
  have hswap (i : Fin (finrank ℝ (TangentSpace I x))) :
      ⟪ν, cov.curvatureTensor (f x) ν (mfderiv I J f x (b i)) (mfderiv I J f x (b i))⟫_ℝ =
        ⟪mfderiv I J f x (b i),
          cov.curvatureTensor (f x) (mfderiv I J f x (b i)) ν ν⟫_ℝ := by
    rw [real_inner_comm, hcov.inner_curvatureTensor_swap_pairs ht', real_inner_comm]
  simp only [hswap] at hScal
  -- `m H = (tr S_ν) ν`; for `m = 0` the trace vanishes.
  have hH : (finrank ℝ E : ℝ) ^ 2 * ‖immersionMeanCurvatureVector (I := I) cov f x‖ ^ 2 =
      LinearMap.trace ℝ _ (immersionShapeOperatorAt (I := I) cov f x ν) ^ 2 := by
    rw [immersionMeanCurvatureVector_eq_trace_div_smul hline hν hν1, norm_smul, hν1, mul_one,
      Real.norm_eq_abs, sq_abs]
    rcases eq_or_ne (finrank ℝ E) 0 with hm | hm
    · have : Subsingleton (TangentSpace I x) :=
        Module.finrank_zero_iff.1 ((finrank_tangentSpace (I := I) (𝕜 := ℝ) x).trans hm)
      simp [Subsingleton.elim (immersionShapeOperatorAt (I := I) cov f x ν) 0]
    · field_simp
  rw [scalarCurvature_eq_sum_inner_curvatureTensor_add h hcov ht hU hxU hf hg b, hH,
    immersionSecondFundamentalFormNormSq_eq_trace_mul_self ht hline hν hν1]
  linarith

/-- **The scalar curvature of a hypersurface whose shape operator is close to a multiple of a
projection.** Under the hypotheses of the scalar Gauss equation for a hypersurface, let `P` be the
orthogonal projection onto a subspace `K` of `T_xM` of dimension `p`, and suppose that the shape
operator satisfies `‖S_ν v - c P v‖ ≤ C ‖v‖` for every `v`. Then, with `m = dim M`,
`Scal^N(f x) - 2 Ric^N(ν, ν) + p (p - 1) c² - 2 (p + 1) m |c| C - m C² ≤ Scal^M(x)`.

For the distance tube of small radius `r` about a submanifold of codimension `q`, with
`p = q - 1` and `c = ± 1 / r`, this is the lower bound
`(q - 1) (q - 2) / r² - O(1 / r) - O(1)` for its scalar curvature. -/
theorem le_scalarCurvature_of_norm_immersionShapeOperatorAt_sub_smul_starProjection_le
    [IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y)]
    (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J 3 f U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    (hdim : finrank ℝ F = finrank ℝ E + 1) {ν : TangentSpace J (f x)}
    (hν : ν ∈ orthogonalNormalSpace I J f x) (hν1 : ‖ν‖ = 1) (K : Submodule ℝ (TangentSpace I x))
    {c C : ℝ}
    (hS : ∀ v, ‖immersionShapeOperatorAt (I := I) cov f x ν v - c • K.starProjection v‖ ≤
      C * ‖v‖) :
    cov.scalarCurvature (f x) - 2 * cov.ricciTensor (f x) ν ν +
        ((finrank ℝ K : ℝ) * (finrank ℝ K - 1) * c ^ 2 -
          2 * (finrank ℝ K + 1) * finrank ℝ E * |c| * C - finrank ℝ E * C ^ 2) ≤
      covM.scalarCurvature x := by
  have hK := LinearMap.le_sq_trace_sub_trace_mul_self _ K hS
  rw [finrank_tangentSpace] at hK
  rw [scalarCurvature_eq_scalarCurvature_sub_two_mul_ricciTensor_add h hcov ht hU hxU hf hg hdim
    hν hν1]
  linarith

end TauCeti
