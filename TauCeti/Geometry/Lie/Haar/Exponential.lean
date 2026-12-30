/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Exponential.Derivative.Formula
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Manifold.Polish
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.Haar
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.MeasureTheory.Measure.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Haar measure in exponential coordinates

Let `G` be a finite-dimensional real Lie group modelled on `E`, its Lie algebra, with tangent-space
exponential `exp = mulInvariantExp`. The **exponential density** is

`j x = |det ((1 - exp (-ad x)) / ad x)|`

(`TauCeti.exponentialDensity`), where the quotient is the entire operator series
`oneSubExpNegDivSelf ℝ (ad x)`, so no inverse of `ad x` is needed; `j 0 = 1`. It is the density of
Haar measure in exponential coordinates, `dg (exp x) = j x dx`. Precisely, when `E` is an inner
product space with its Lebesgue measure and `G` is second countable, there is a left Haar measure
`μ` on `G` such that for every measurable set `s ⊆ E` on which `exp` is injective, `exp` carries the
measure `j x dx` on `s` to `μ` restricted to `exp '' s`
(`TauCeti.exists_isHaarMeasure_map_withDensity_exponentialDensity`), and every left Haar measure is
a positive multiple of this one on such images
(`TauCeti.exists_pos_map_withDensity_exponentialDensity`). In integral form,
`∫ g in exp '' s, f g ∂μ = ∫ x in s, j x • f (exp x)` (`TauCeti.setIntegral_image_mulInvariantExp`):
the function on `G` attached to a density `φ` on the Lie algebra is `φ / j` in exponential
coordinates.

The Haar measure is the Riemannian volume of a left-invariant metric whose inner product at the
identity is that of `E` (`TauCeti.isHaarMeasure_riemannianVolume_of_inner_mfderiv_mul_left`). The
differential of `exp` at `x` is left translation by `exp x` after `(1 - exp (-ad x)) / ad x`
(`TauCeti.Lie.mfderiv_mulInvariantExp_apply`), and left translations are isometries, so the
Riemannian Jacobian of `exp` is `j` (`TauCeti.riemannianJacobian_mulInvariantExp`). The Riemannian
change of variables then gives the pushforward formula for every such metric
(`TauCeti.map_withDensity_exponentialDensity_eq_riemannianVolume`).

The reflection formula `exp a * φ a = φ (-a)` of `φ a = (1 - exp (-a)) / a`, together with
`Ad (exp x) = exp (ad x)`, gives `j (-x) = |det Ad (exp x)| * j x`
(`TauCeti.exponentialDensity_neg`). On a unimodular group a Haar measure is invariant under
inversion, which is `x ↦ -x` in exponential coordinates, so `j` is even near `0`. Hence
`|det Ad (exp x)| = 1` near `0`, and for every `x` since `exp x` is a power of `exp (x / n)`
(`TauCeti.abs_det_tangentAd_mulInvariantExp_of_isMulRightInvariant`), and `j` is even
(`TauCeti.exponentialDensity_neg_of_isMulRightInvariant`).

## Main definitions

* `TauCeti.exponentialDensity I G`: the exponential density
  `j x = |det ((1 - exp (-ad x)) / ad x)|`.

## Main results

* `TauCeti.exponentialDensity_zero`, `TauCeti.continuous_exponentialDensity`,
  `TauCeti.eventually_pos_exponentialDensity`: `j 0 = 1`, `j` is continuous, and `j > 0` near `0`.
* `TauCeti.exponentialDensity_neg`: the reflection formula `j (-x) = |det Ad (exp x)| * j x`.
* `TauCeti.riemannianJacobian_mulInvariantExp`: for a metric in which the left-invariant vector
  fields have the inner products of `E`, the Riemannian Jacobian of `exp` is `j`.
* `TauCeti.map_withDensity_exponentialDensity_eq_riemannianVolume`: for such a metric, `exp`
  carries `j x dx` on an injectivity set `s` to Riemannian volume restricted to `exp '' s`.
* `TauCeti.exists_isHaarMeasure_map_withDensity_exponentialDensity` and
  `TauCeti.exists_pos_map_withDensity_exponentialDensity`: Haar measure in exponential
  coordinates is `j x dx`, exactly for one left Haar measure and up to a positive factor for every
  other.
* `TauCeti.setIntegral_image_mulInvariantExp`: the corresponding change of variables for Bochner
  integrals.
* `TauCeti.abs_det_tangentAd_mulInvariantExp_of_isMulRightInvariant` and
  `TauCeti.exponentialDensity_neg_of_isMulRightInvariant`: on a unimodular group,
  `|det Ad (exp x)| = 1` and `j` is even.

## References

* P. D. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math.
  226 (2021), §1.14 and §4.1.
* S. Helgason, *Groups and Geometric Analysis*, Academic Press (1984), Chapter I, for Haar
  measure in exponential coordinates.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Pointwise Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I G) in
/-- The **exponential density** `j x = |det ((1 - exp (-ad x)) / ad x)|` of a Lie group `G`
modelled on `E`, with `ad` the adjoint action of the tangent Lie algebra `GroupLieAlgebra I G`
written as an operator on the model space and the quotient read as the entire series
`oneSubExpNegDivSelf`. It is the density of Haar measure in exponential coordinates
(`TauCeti.exists_isHaarMeasure_map_withDensity_exponentialDensity`). -/
def exponentialDensity (x : E) : ℝ :=
  |(oneSubExpNegDivSelf ℝ ((Module.End.toContinuousLinearMap E)
    ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj
      (LieAlgebra.ad ℝ (GroupLieAlgebra I G) x)))).det|

/-- Unfolding the exponential density. -/
theorem exponentialDensity_def (x : E) :
    exponentialDensity I G x =
      |(oneSubExpNegDivSelf ℝ ((Module.End.toContinuousLinearMap E)
        ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj
          (LieAlgebra.ad ℝ (GroupLieAlgebra I G) x)))).det| :=
  (rfl)

/-- The exponential density is `1` at the origin. -/
@[simp]
theorem exponentialDensity_zero : exponentialDensity I G (0 : E) = 1 := by
  have h : LieAlgebra.ad ℝ (GroupLieAlgebra I G) (0 : E) = 0 := map_zero _
  rw [exponentialDensity_def, h, map_zero, map_zero, oneSubExpNegDivSelf_zero,
    ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_one, map_one, abs_one]

/-- The exponential density is nonnegative. -/
theorem exponentialDensity_nonneg (x : E) : 0 ≤ exponentialDensity I G x :=
  abs_nonneg _

/-- The exponential density is continuous. -/
theorem continuous_exponentialDensity : Continuous (exponentialDensity I G) := by
  have hA : Continuous fun x : E ↦ (Module.End.toContinuousLinearMap E)
      ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj
        (LieAlgebra.ad ℝ (GroupLieAlgebra I G) x)) :=
    ((Module.End.toContinuousLinearMap E).toLinearMap ∘ₗ
      (groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj.toLinearMap ∘ₗ
      (LieAlgebra.ad ℝ (GroupLieAlgebra I G) :
        GroupLieAlgebra I G →ₗ[ℝ] _)).continuous_of_finiteDimensional
  exact (ContinuousLinearMap.continuous_det.comp (continuous_oneSubExpNegDivSelf.comp hA)).abs

/-- The exponential density is positive near the origin. -/
theorem eventually_pos_exponentialDensity :
    ∀ᶠ x in 𝓝 (0 : E), 0 < exponentialDensity I G x :=
  continuousAt_const.eventually_lt continuous_exponentialDensity.continuousAt (by simp)

/-- **Reflection formula** for the exponential density: `j (-x) = |det Ad (exp x)| * j x`. -/
theorem exponentialDensity_neg [T2Space G] [BoundarylessManifold I G] (x : E) :
    exponentialDensity I G (-x) =
      |LinearMap.det
        (Lie.tangentAd (I := I) (mulInvariantExp (I := I) (G := G) x)).toLinearEquiv.toLinearMap| *
        exponentialDensity I G x := by
  set A := (Module.End.toContinuousLinearMap E)
    ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj
      (LieAlgebra.ad ℝ (GroupLieAlgebra I G) x)) with hA
  have hneg : (Module.End.toContinuousLinearMap E)
      ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj
        (LieAlgebra.ad ℝ (GroupLieAlgebra I G) (-x))) = -A := by
    have h : LieAlgebra.ad ℝ (GroupLieAlgebra I G) (-x) =
        -LieAlgebra.ad ℝ (GroupLieAlgebra I G) x :=
      map_neg _ _
    rw [h, map_neg, map_neg]
  -- `Ad (exp x) = exp (ad x)`, read on the model space.
  have hdet : LinearMap.det
      (Lie.tangentAd (I := I) (mulInvariantExp (I := I) (G := G) x)).toLinearEquiv.toLinearMap =
      (NormedSpace.exp A).det := by
    congr 1
    exact LinearMap.ext fun y ↦ Lie.tangentAd_mulInvariantExp_apply (I := I) (G := G) x y
  rw [exponentialDensity_def, exponentialDensity_def, hneg, ← exp_mul_oneSubExpNegDivSelf, hdet,
    ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_mul, map_mul, abs_mul, ← hA]

end Density

section Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)]

/-- For a Riemannian metric on `G` in which the left-invariant vector fields have the inner
products of `E`, the Riemannian Jacobian of the exponential, in an orthonormal basis of `E`, is the
exponential density. -/
theorem riemannianJacobian_mulInvariantExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)
    (hL : ∀ (g : G) (a c : E), inner ℝ (mulInvariantVectorField (I := I) a g)
      (mulInvariantVectorField (I := I) c g) = inner ℝ a c) (x : E) :
    riemannianJacobian (I := I) b.toBasis (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) x =
      exponentialDensity I G x := by
  rw [riemannianJacobian_eq_normDet, exponentialDensity_def, ContinuousLinearMap.det,
    ← LinearMap.normDet_eq_abs_det]
  refine LinearMap.normDet_eq_of_inner_eq fun u w ↦ ?_
  exact (congrArg₂ (inner ℝ) (Lie.mfderiv_mulInvariantExp_apply x u)
    (Lie.mfderiv_mulInvariantExp_apply x w)).trans (hL _ _ _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G] [LindelofSpace G]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]

/-- For a Riemannian metric on `G` in which the left-invariant vector fields have the inner
products of `E`, the exponential carries the measure `j x dx` on a measurable set `s` on which it
is injective to the Riemannian volume restricted to `exp '' s`. -/
theorem map_withDensity_exponentialDensity_eq_riemannianVolume
    (hL : ∀ (g : G) (a c : E), inner ℝ (mulInvariantVectorField (I := I) a g)
      (mulInvariantVectorField (I := I) c g) = inner ℝ a c)
    {s : Set E} (hs : MeasurableSet s)
    (hinj : InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) s) :
    Measure.map (fun y : E ↦ mulInvariantExp (I := I) (G := G) y)
        ((volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (exponentialDensity I G x)) =
      (riemannianVolume I G).restrict
        ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' s) := by
  let b := stdOrthonormalBasis ℝ E
  rw [← b.addHaar_eq_volume]
  simp_rw [← riemannianJacobian_mulInvariantExp b hL]
  exact b.toBasis.map_withDensity_riemannianJacobian_of_injOn rfl hs hinj
    fun x _ ↦ (contMDiff_mulInvariantExp (I := I) (G := G)).mdifferentiableAt (by simp)

end Volume

section Haar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G] [MeasurableSpace G] [BorelSpace G]

/-- **Haar measure in exponential coordinates**, `dg (exp x) = j x dx`: some left Haar measure `μ`
on `G` is such that, on every measurable set `s` on which the exponential is injective, the
exponential carries the measure `j x dx` on `s` to `μ` restricted to `exp '' s`. -/
theorem exists_isHaarMeasure_map_withDensity_exponentialDensity [LindelofSpace G] :
    ∃ μ : Measure G, μ.IsHaarMeasure ∧ ∀ s : Set E, MeasurableSet s →
      InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) s →
      Measure.map (fun y : E ↦ mulInvariantExp (I := I) (G := G) y)
          ((volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (exponentialDensity I G x)) =
        μ.restrict ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' s) := by
  -- Take the Riemannian volume of the left-invariant metric extending the inner product of `E`.
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hsymm (v w : E) : B v w = B w v := real_inner_comm w v
  have hpos (v : E) (hv : v ≠ 0) : 0 < B v v := real_inner_self_pos.2 hv
  let metric := leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) (by simp) B hsymm hpos
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle metric
  let : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  refine ⟨riemannianVolume I G, isHaarMeasure_riemannianVolume_of_inner_mfderiv_mul_left
    (leftInvariantMetric_inner_mfderiv_mul_left (I := I) (G := G) (m := ∞) (n := ∞) (by simp)
      B hsymm hpos),
    fun s hs hinj ↦ map_withDensity_exponentialDensity_eq_riemannianVolume (fun g a c ↦ ?_) hs
      hinj⟩
  exact leftInvariantMetric_inner_mulInvariantVectorField (I := I) (G := G) (m := ∞) (n := ∞)
    (by simp) B hsymm hpos g a c

variable [SecondCountableTopology G]

/-- Every left Haar measure `μ` on `G` is, in exponential coordinates, a positive multiple of
`j x dx`: for some `c > 0`, on every measurable set `s` on which the exponential is injective, the
exponential carries `j x dx` on `s` to `c • μ` restricted to `exp '' s`. -/
theorem exists_pos_map_withDensity_exponentialDensity (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ c : NNReal, 0 < c ∧ ∀ s : Set E, MeasurableSet s →
      InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) s →
      Measure.map (fun y : E ↦ mulInvariantExp (I := I) (G := G) y)
          ((volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (exponentialDensity I G x)) =
        (c • μ).restrict ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' s) := by
  obtain ⟨μ₀, hμ₀, h⟩ := exists_isHaarMeasure_map_withDensity_exponentialDensity (I := I) (G := G)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  refine ⟨Measure.haarScalarFactor μ₀ μ, Measure.haarScalarFactor_pos_of_isHaarMeasure μ₀ μ,
    fun s hs hinj ↦ ?_⟩
  rw [h s hs hinj, ← Measure.isMulLeftInvariant_eq_smul μ₀ μ]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
/-- An open symmetric neighbourhood of the origin on which the exponential is injective and the
exponential density is positive. -/
private theorem exists_isOpen_neg_eq_injOn_exponentialDensity_pos :
    ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ -U = U ∧
      InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) U ∧
      ∀ y ∈ U, 0 < exponentialDensity I G y := by
  obtain ⟨V, hV, hinj⟩ := exists_injOn_mulInvariantExp_modelSpace (I := I) (G := G)
  obtain ⟨W, hWsub, hW, hW0⟩ :=
    mem_nhds_iff.1 (inter_mem hV (eventually_pos_exponentialDensity (I := I) (G := G)))
  refine ⟨W ∩ -W, hW.inter hW.neg, ⟨hW0, by simpa using hW0⟩,
    by rw [Set.inter_neg, neg_neg, Set.inter_comm], hinj.mono fun y hy ↦ (hWsub hy.1).1,
    fun y hy ↦ (hWsub hy.1).2⟩

/-- On a unimodular group, the exponential density is even on every open symmetric set on which
the exponential is injective, because a Haar measure is invariant under inversion. -/
private theorem eqOn_exponentialDensity_neg (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {U : Set E} (hU : IsOpen U) (hneg : -U = U)
    (hinj : InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) U) :
    EqOn (fun y ↦ exponentialDensity I G (-y)) (exponentialDensity I G) U := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  have : μ.IsInvInvariant := Measure.isInvInvariant_of_isMulRightInvariant μ
  obtain ⟨c, -, hc⟩ := exists_pos_map_withDensity_exponentialDensity (I := I) μ
  have hexp : Continuous (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) :=
    (contMDiff_mulInvariantExp (I := I) (G := G)).continuous
  -- The mass of `exp '' t` is the integral of `j` over `t`.
  have hmass {t : Set E} (ht : MeasurableSet t) (htU : t ⊆ U) :
      ∫⁻ y in t, ENNReal.ofReal (exponentialDensity I G y) =
        (c • μ) ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' t) := by
    simpa [Measure.map_apply hexp.measurable MeasurableSet.univ,
      withDensity_apply _ MeasurableSet.univ] using congrArg (· univ) (hc t ht (hinj.mono htU))
  -- Inversion is `x ↦ -x` in exponential coordinates, so `j ∘ neg` and `j` have equal integrals.
  have hint {t : Set E} (ht : MeasurableSet t) (htU : t ⊆ U) :
      ∫⁻ y in t, ENNReal.ofReal (exponentialDensity I G (-y)) =
        ∫⁻ y in t, ENNReal.ofReal (exponentialDensity I G y) := by
    have himage : (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' (-t) =
        ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' t)⁻¹ := by
      rw [← Set.image_neg_eq_neg, Set.image_image, ← Set.image_inv_eq_inv, Set.image_image]
      exact Set.image_congr fun y _ ↦ mulInvariantExp_neg (I := I) (G := G) y
    calc ∫⁻ y in t, ENNReal.ofReal (exponentialDensity I G (-y))
        _ = ∫⁻ y in -t, ENNReal.ofReal (exponentialDensity I G y) := by
          simpa using
            (Measure.measurePreserving_neg (volume : Measure E)).setLIntegral_comp_preimage_emb
              (Homeomorph.neg E).measurableEmbedding
              (fun y ↦ ENNReal.ofReal (exponentialDensity I G y)) (-t)
        _ = (c • μ) ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' (-t)) :=
          hmass ht.neg (hneg ▸ Set.neg_subset_neg.2 htU)
        _ = (c • μ) ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' t) := by
          rw [himage, smul_apply, smul_apply, Measure.measure_inv]
        _ = _ := (hmass ht htU).symm
  -- So the two continuous densities agree almost everywhere on `U`, hence everywhere on `U`.
  have hcont : Continuous fun y ↦ ENNReal.ofReal (exponentialDensity I G y) :=
    ENNReal.continuous_ofReal.comp continuous_exponentialDensity
  have hae : (fun y ↦ ENNReal.ofReal (exponentialDensity I G (-y))) =ᵐ[volume.restrict U]
      fun y ↦ ENNReal.ofReal (exponentialDensity I G y) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hcont.comp continuous_neg).measurable
      hcont.measurable fun s hs _ ↦ ?_
    rw [Measure.restrict_restrict hs]
    exact hint (hs.inter hU.measurableSet) inter_subset_right
  intro y hy
  exact (ENNReal.ofReal_eq_ofReal_iff (exponentialDensity_nonneg _)
    (exponentialDensity_nonneg _)).1 (Measure.eqOn_open_of_ae_eq hae hU
      (hcont.comp continuous_neg).continuousOn hcont.continuousOn hy)

/-- On a unimodular group, that is, one with a right-invariant left Haar measure, the adjoint
action of every exponential has determinant of absolute value `1`. -/
theorem abs_det_tangentAd_mulInvariantExp_of_isMulRightInvariant (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (x : E) :
    |LinearMap.det
      (Lie.tangentAd (I := I) (mulInvariantExp (I := I) (G := G) x)).toLinearEquiv.toLinearMap| =
      1 := by
  obtain ⟨U, hU, h0, hneg, hinj, hpos⟩ :=
    exists_isOpen_neg_eq_injOn_exponentialDensity_pos (I := I) (G := G)
  -- On `U`, compare the reflection formula with the evenness of `j`.
  have hU1 (y : E) (hy : y ∈ U) : |LinearMap.det
      (Lie.tangentAd (I := I) (mulInvariantExp (I := I) (G := G) y)).toLinearEquiv.toLinearMap| =
      1 := by
    have h := exponentialDensity_neg (I := I) (G := G) y
    rw [show exponentialDensity I G (-y) = exponentialDensity I G y from
      eqOn_exponentialDensity_neg μ hU hneg hinj hy] at h
    exact (mul_eq_right₀ (hpos y hy).ne').1 h.symm
  -- In general, `exp x` is a power of `exp (x / n)` with `x / n ∈ U`.
  let D : G →* ℝ := (Units.coeHom ℝ).comp (LinearEquiv.det.comp
    (LieEquiv.toLinearEquivMonoidHom.comp (Lie.tangentAd (I := I) (G := G))))
  have hD (g : G) : D g =
      LinearMap.det (Lie.tangentAd (I := I) g).toLinearEquiv.toLinearMap := by
    simp only [D, MonoidHom.comp_apply, Units.coeHom_apply, LieEquiv.toLinearEquivMonoidHom_apply,
      LinearEquiv.coe_det]
  obtain ⟨n, hnU, hn⟩ := (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x).eventually
    (hU.mem_nhds (by simpa using h0))).and (eventually_ge_atTop 1) |>.exists
  have hx : mulInvariantExp (I := I) (G := G) x =
      mulInvariantExp (I := I) (G := G) ((n : ℝ)⁻¹ • x) ^ n := by
    have hxn : x = n • ((n : ℝ)⁻¹ • x) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega)),
        one_smul]
    exact (congrArg _ hxn).trans (mulInvariantExp_nsmul (I := I) (G := G) ((n : ℝ)⁻¹ • x) n)
  rw [hx, ← hD, map_pow, abs_pow, hD, hU1 _ hnU, one_pow]

/-- On a unimodular group, that is, one with a right-invariant left Haar measure, the exponential
density is even: `j (-x) = j x`. -/
theorem exponentialDensity_neg_of_isMulRightInvariant (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (x : E) :
    exponentialDensity I G (-x) = exponentialDensity I G x := by
  rw [exponentialDensity_neg, abs_det_tangentAd_mulInvariantExp_of_isMulRightInvariant μ, one_mul]

end Haar

section Integral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G] [MeasurableSpace G] [BorelSpace G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Change of variables in exponential coordinates.** If the exponential carries `j x dx` on a
measurable set `s`, on which it is injective, to `ν` restricted to `exp '' s` (as for a suitably
normalized Haar measure, by `TauCeti.exists_pos_map_withDensity_exponentialDensity`), then
`∫ g in exp '' s, f g ∂ν = ∫ x in s, j x • f (exp x)` for every `f`. -/
theorem setIntegral_image_mulInvariantExp {ν : Measure G} {s : Set E} (hs : MeasurableSet s)
    (hinj : InjOn (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) s)
    (hν : Measure.map (fun y : E ↦ mulInvariantExp (I := I) (G := G) y)
        ((volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (exponentialDensity I G x)) =
      ν.restrict ((fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' s)) (f : G → F) :
    ∫ g in (fun y : E ↦ mulInvariantExp (I := I) (G := G) y) '' s, f g ∂ν =
      ∫ x in s, exponentialDensity I G x • f (mulInvariantExp (I := I) (G := G) x) := by
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have he := ((contMDiff_mulInvariantExp (I := I) (G := G)).continuous.continuousOn
    (s := s)).measurableEmbedding_chartedSpace E H hs hinj
  have hρ : AEMeasurable (fun x ↦ ENNReal.ofReal (exponentialDensity I G x))
      (volume.restrict s) :=
    continuous_exponentialDensity.measurable.ennreal_ofReal.aemeasurable
  simpa only [ENNReal.toReal_ofReal (exponentialDensity_nonneg _)] using
    setIntegral_image_eq_of_map_withDensity hs he hρ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      hν f

end Integral

end TauCeti
