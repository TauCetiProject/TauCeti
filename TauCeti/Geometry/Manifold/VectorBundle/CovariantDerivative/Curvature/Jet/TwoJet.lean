/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
import TauCeti.Analysis.Calculus.FDeriv.Inv
import TauCeti.Analysis.Calculus.SecondDerivative
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix

/-!
# Bundled coordinate metric jets

The bundled two-jet stores the metric matrix and its first and second derivatives.
The second slot inherits symmetry in the matrix indices from a locally symmetric field
and symmetry in the derivative directions from `C²` regularity of the entries.
For an invertible metric matrix, `invDerivOfJet` computes the first derivative of the inverse.

Erasing the second slot splits the Christoffel derivative and the Ricci trace into parts
linear in the second jet and remainders depending only on the value and first jet. The Ricci
second-jet term vanishes on rank-one derivative jets of infinitesimal diffeomorphism variations.
The Ricci trace of a chart metric jet agrees with the native Ricci tensor in the chart frame.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Filter Set TauCeti.Manifold Riemannian.Tensor
open scoped BigOperators ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {ι : Type*}

/-- A value and its first two spatial matrix-jet slots in one chart. -/
@[ext]
structure MetricTwoJet (ι : Type*) where
  /-- The metric coefficient matrix at the base point. -/
  value : Matrix (ι) (ι) ℝ
  /-- The first derivatives of the coefficient matrix in the chart directions. -/
  first : ι → Matrix (ι) (ι) ℝ
  /-- The second derivatives, with the outer derivative direction indexed first. -/
  second : ι → ι → Matrix (ι) (ι) ℝ

/-- The value and first derivative slots of a coordinate metric jet. With
`Matrix.Norms.Elementwise`, the product norm is the supremum of the absolute values of all
matrix entries in both slots. -/
abbrev MetricLowerJet (ι : Type*) := Matrix ι ι ℝ × (ι → Matrix ι ι ℝ)

/-- Keep the value and first derivative of a two-jet. -/
def MetricTwoJet.lowerJet (q : MetricTwoJet ι) : MetricLowerJet ι := (q.value, q.first)

/-- Attach a second derivative to a lower jet. -/
def MetricTwoJet.ofLowerJet (p : MetricLowerJet ι) (Q : ι → ι → Matrix ι ι ℝ) : MetricTwoJet ι :=
  ⟨p.1, p.2, Q⟩

@[simp] theorem MetricTwoJet.lowerJet_fst (q : MetricTwoJet ι) : q.lowerJet.1 = q.value := by
  simp only [lowerJet]

@[simp] theorem MetricTwoJet.lowerJet_snd (q : MetricTwoJet ι) : q.lowerJet.2 = q.first := by
  simp only [lowerJet]

@[simp] theorem MetricTwoJet.ofLowerJet_value (p : MetricLowerJet ι)
    (Q : ι → ι → Matrix ι ι ℝ) : (ofLowerJet p Q).value = p.1 := by
  simp only [ofLowerJet]

@[simp] theorem MetricTwoJet.ofLowerJet_first (p : MetricLowerJet ι)
    (Q : ι → ι → Matrix ι ι ℝ) : (ofLowerJet p Q).first = p.2 := by
  simp only [ofLowerJet]

@[simp] theorem MetricTwoJet.ofLowerJet_second (p : MetricLowerJet ι)
    (Q : ι → ι → Matrix ι ι ℝ) : (ofLowerJet p Q).second = Q := by
  simp only [ofLowerJet]

@[simp] theorem MetricTwoJet.lowerJet_ofLowerJet (p : MetricLowerJet ι)
    (Q : ι → ι → Matrix ι ι ℝ) : (ofLowerJet p Q).lowerJet = p := by
  simp only [lowerJet, ofLowerJet]

@[simp] theorem MetricTwoJet.ofLowerJet_lowerJet (q : MetricTwoJet ι) :
    ofLowerJet q.lowerJet q.second = q := by
  simp only [lowerJet, ofLowerJet]

/-- The actual coordinate two-jet of a matrix coefficient field. -/
def coordinateMetricJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → V) (G : V → Matrix (ι) (ι) ℝ) (y : V) :
    MetricTwoJet ι :=
  { value := G y
    first := fun a i j ↦ fderiv ℝ (fun z ↦ G z i j) y (e a)
    second := fun a b i j ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ G w i j) z (e b)) y (e a) }

section Projections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (e : ι → V) (G : V → Matrix ι ι ℝ) (y : V)

/-- The value of a coordinate metric jet is the original matrix at the base point. -/
@[simp] theorem coordinateMetricJet_value : (coordinateMetricJet e G y).value = G y := by
  simp only [coordinateMetricJet]

/-- The first slot is the first entrywise derivative in the given direction. -/
@[simp] theorem coordinateMetricJet_first (a i j : ι) :
    (coordinateMetricJet e G y).first a i j = fderiv ℝ (fun z ↦ G z i j) y (e a) := by
  simp only [coordinateMetricJet]

/-- The second slot is the iterated entrywise derivative, outer direction first. -/
@[simp] theorem coordinateMetricJet_second (a b i j : ι) :
    (coordinateMetricJet e G y).second a b i j =
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ G w i j) z (e b)) y (e a) := by
  simp only [coordinateMetricJet]

end Projections

/-- For a matrix field symmetric near `y`, the second jet is symmetric in the matrix indices. -/
theorem coordinateMetricJet_second_eq_swap_entries
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → V) {G : V → Matrix (ι) (ι) ℝ} {y : V}
    (hG : ∀ᶠ z in 𝓝 y, (G z).IsSymm) (a b i j : ι) :
    (coordinateMetricJet e G y).second a b i j = (coordinateMetricJet e G y).second a b j i := by
  have heq : (fun z ↦ G z i j) =ᶠ[𝓝 y] fun z ↦ G z j i :=
    hG.mono fun z h ↦ h.apply j i
  have hfirst : (fun z ↦ fderiv ℝ (fun w ↦ G w i j) z (e b)) =ᶠ[𝓝 y]
      fun z ↦ fderiv ℝ (fun w ↦ G w j i) z (e b) :=
    heq.fderiv.mono fun _ h ↦ congrArg (fun D : V →L[ℝ] ℝ ↦ D (e b)) h
  exact congrArg (fun D : V →L[ℝ] ℝ ↦ D (e a)) hfirst.fderiv_eq

/-- The second coordinate derivatives of a `C²` metric entry commute. -/
theorem coordinateMetricJet_second_eq_swap_directions
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → V) {G : V → Matrix (ι) (ι) ℝ} {y : V} {i j : ι}
    (hG : ContDiffAt ℝ 2 (fun z ↦ G z i j) y) (a b : ι) :
    (coordinateMetricJet e G y).second a b i j = (coordinateMetricJet e G y).second b a i j := by
  simpa only [coordinateMetricJet] using
    TauCeti.fderiv_fderiv_apply_comm hG (by simp [minSmoothness_of_isRCLikeNormedField])
      (e b) (e a)

/-- Remove the second spatial jet while retaining the value and first jet. -/
def eraseSecondJet (q : MetricTwoJet ι) : MetricTwoJet ι :=
  { value := q.value, first := q.first, second := 0 }

/-- Erasing the second derivatives preserves the metric value. -/
@[simp] theorem eraseSecondJet_value (q : MetricTwoJet ι) :
    (eraseSecondJet q).value = q.value := by simp only [eraseSecondJet]

/-- Erasing the second derivatives preserves the first derivatives. -/
@[simp] theorem eraseSecondJet_first (q : MetricTwoJet ι) :
    (eraseSecondJet q).first = q.first := by simp only [eraseSecondJet]

/-- The erased jet has zero second derivatives. -/
@[simp] theorem eraseSecondJet_second (q : MetricTwoJet ι) :
    (eraseSecondJet q).second = 0 := by simp only [eraseSecondJet]

/-- Erasing the second derivatives twice is the same as erasing them once. -/
@[simp] theorem eraseSecondJet_eraseSecondJet (q : MetricTwoJet ι) :
    eraseSecondJet (eraseSecondJet q) = eraseSecondJet q := (rfl)

/-- Attaching zero second derivatives to the lower jet erases the original second derivatives. -/
@[simp] theorem MetricTwoJet.ofLowerJet_lowerJet_zero (q : MetricTwoJet ι) :
    ofLowerJet q.lowerJet 0 = eraseSecondJet q := (rfl)

@[simp] theorem MetricTwoJet.eraseSecondJet_ofLowerJet (p : MetricLowerJet ι)
    (Q : ι → ι → Matrix ι ι ℝ) : eraseSecondJet (ofLowerJet p Q) = ofLowerJet p 0 := by
  simp only [eraseSecondJet, ofLowerJet]

@[simp] theorem MetricTwoJet.lowerJet_eraseSecondJet (q : MetricTwoJet ι) :
    (eraseSecondJet q).lowerJet = q.lowerJet := by
  simp only [lowerJet, eraseSecondJet]

/-- The erased jet depends only on the metric value and first derivatives. -/
theorem eraseSecondJet_eq_of_value_eq_of_first_eq {q r : MetricTwoJet ι}
    (hvalue : q.value = r.value) (hfirst : q.first = r.first) :
    eraseSecondJet q = eraseSecondJet r := by
  ext1 <;> simp [hvalue, hfirst]

variable [Fintype ι] [DecidableEq ι]

/-- First spatial derivative of the inverse metric, from `g * g⁻¹ = 1`. -/
def invDerivOfJet (q : MetricTwoJet ι) (a k l : ι) : ℝ :=
  -∑ u, ∑ v, q.value⁻¹ k u * q.first a u v * q.value⁻¹ v l

/-- The inverse derivative is the negative contraction with two inverse metric factors. -/
theorem invDerivOfJet_def (q : MetricTwoJet ι) (a k l : ι) :
    invDerivOfJet q a k l = -∑ u, ∑ v, q.value⁻¹ k u * q.first a u v * q.value⁻¹ v l := by
  simp only [invDerivOfJet]

/-- The coordinate Ricci tensor evaluated on a metric two-jet. -/
def ricciOfJet (q : MetricTwoJet ι) (i j : ι) : ℝ :=
  ∑ k, riemannOfJet q.value (fun a u v ↦ q.first a u v) (fun a b u v ↦ q.second a b u v) k i j k

/-- The Ricci jet is the trace of the curvature jet. -/
theorem ricciOfJet_def (q : MetricTwoJet ι) (i j : ι) :
    ricciOfJet q i j =
      ∑ k, riemannOfJet q.value (fun a u v ↦ q.first a u v)
        (fun a b u v ↦ q.second a b u v) k i j k := by
  simp only [ricciOfJet]

/-- A differentiated Christoffel coefficient is its linear second-jet term plus
its value with the second jet set to zero. -/
theorem christoffelDerivOfJet_split (q : MetricTwoJet ι) (a k i j : ι) :
    christoffelDerivOfJet q.value (fun m u v ↦ q.first m u v)
      (fun m l u v ↦ q.second m l u v) a i j k =
      christoffelOfJet q.value (fun m u v ↦ q.second a m u v) i j k +
        christoffelDerivOfJet q.value (fun m u v ↦ q.first m u v)
          (fun m l u v ↦ (eraseSecondJet q).second m l u v) a i j k := by
  simp only [christoffelDerivOfJet_def, christoffelOfJet_def, eraseSecondJet_second,
    Pi.zero_apply, Matrix.zero_apply, add_zero, sub_zero,
    mul_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The Ricci jet is its linear second-jet term plus its value with the second jet set to zero. -/
theorem ricciOfJet_split (q : MetricTwoJet ι) (i j : ι) :
    ricciOfJet q i j =
      (∑ k, (christoffelOfJet q.value (fun m u v ↦ q.second k m u v) i j k -
        christoffelOfJet q.value (fun m u v ↦ q.second i m u v) k j k)) +
        ricciOfJet (eraseSecondJet q) i j := by
  simp only [ricciOfJet_def, riemannOfJet_def]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [christoffelDerivOfJet_split q k k i j, christoffelDerivOfJet_split q i k k j]
  simp only [eraseSecondJet_value, eraseSecondJet_first, eraseSecondJet_second,
    Pi.zero_apply, Matrix.zero_apply]
  ring

/-- The second-jet part of Ricci vanishes on the rank-one jet of an infinitesimal
diffeomorphism variation `Hᵢⱼ = ξᵢ vⱼ + ξⱼ vᵢ`. No invertibility of the coefficient matrix
is needed for this cancellation in the coordinate formula. -/
theorem ricciOfJet_eraseSecondJet_of_second_eq (q : MetricTwoJet ι)
    (ξ v : ι → ℝ) (hq : ∀ a b i j,
      q.second a b i j = ξ a * ξ b * (ξ i * v j + ξ j * v i)) (i j : ι) :
    ricciOfJet (eraseSecondJet q) i j = ricciOfJet q i j := by
  symm
  rw [ricciOfJet_split]
  suffices (∑ k, (christoffelOfJet q.value (fun m u v ↦ q.second k m u v) i j k -
      christoffelOfJet q.value (fun m u v ↦ q.second i m u v) k j k)) = 0 by rw [this, zero_add]
  apply Finset.sum_eq_zero
  intro k _
  rw [sub_eq_zero, christoffelOfJet_def, christoffelOfJet_def]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  simp only [hq]
  ring

/-- The first inverse-metric derivative depends only on the first jet. -/
@[simp, simp↓] theorem invDerivOfJet_eraseSecondJet
    (q : MetricTwoJet ι) (a i j : ι) :
    invDerivOfJet (eraseSecondJet q) a i j = invDerivOfJet q a i j := by
  simp only [invDerivOfJet, eraseSecondJet]

/-- The inverse-metric derivative is independent of the reconstructed second slot. -/
@[simp, simp↓] theorem invDerivOfJet_ofLowerJet
    (p : MetricLowerJet ι) (Q : ι → ι → Matrix ι ι ℝ) (a i j : ι) :
    invDerivOfJet (MetricTwoJet.ofLowerJet p Q) a i j =
      invDerivOfJet (MetricTwoJet.ofLowerJet p 0) a i j := by
  simp only [invDerivOfJet_def, MetricTwoJet.ofLowerJet_value, MetricTwoJet.ofLowerJet_first]


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (e : ι → V) {G : V → Matrix ι ι ℝ} {x : V}

/-- The first derivative of the inverse metric is the negative product of the inverse, the
metric derivative, and the inverse. -/
theorem fderiv_inv_apply_eq_invDerivOfJet
    (hG : DifferentiableAt ℝ G x) (hdet : (G x).det ≠ 0) (a k l : ι) :
    fderiv ℝ (fun z ↦ (G z)⁻¹ k l) x (e a) = invDerivOfJet (coordinateMetricJet e G x) a k l := by
  have h := (Matrix.hasFDerivAt_inv hdet.isUnit).comp x hG.hasFDerivAt
  refine (congrArg (fun L : V →L[ℝ] ℝ ↦ L (e a))
    ((Matrix.entryContinuousLinearMap ℝ ℝ k l).hasFDerivAt.comp x h).fderiv).trans ?_
  have hentry (i j : ι) :
      fderiv ℝ (fun z ↦ G z i j) x (e a) = fderiv ℝ G x (e a) i j := by
    exact congrArg (fun L : V →L[ℝ] ℝ ↦ L (e a))
      ((Matrix.entryContinuousLinearMap ℝ ℝ i j).hasFDerivAt.comp x hG.hasFDerivAt).fderiv
  -- The native inverse differential uses the operator-norm topology. Its composition with
  -- the entrywise derivative is definitionally equal to the product below, but the application
  -- lemmas do not match across the two topology instances at rewrite transparency.
  change (-((G x)⁻¹ * fderiv ℝ G x (e a) * (G x)⁻¹)) k l = _
  simp only [invDerivOfJet_def, coordinateMetricJet_value, coordinateMetricJet_first,
    Matrix.neg_apply, hentry, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  {x₀ y : M}

local notation "e" => trivializationAt E (TangentSpace I) x₀
local notation "χ" => extChartAt I x₀

variable [T2Space M]

/-- The native Ricci tensor in the chart frame is the trace of the chart metric's curvature jet. -/
theorem ricciTensor_basisAt_eq_ricciOfJet {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ E) (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (i j : κ) :
    let hbase : y ∈ (e).baseSet := by simpa using hy
    let d := (e).basisAt b hbase
    g.ricciTensor y (d i) (d j) =
      ricciOfJet (coordinateMetricJet b (fun z ↦ LinearMap.toMatrix₂Aux ℝ b b
        (g.toNondegenerateMetric.chartMetric x₀ z).toBilinForm) (χ y)) i j := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let hbase : y ∈ (e).baseSet := by simpa using hy
  let d := (e).basisAt b hbase
  dsimp only
  rw [ricciTensor_def, CovariantDerivative.ricciTensor_eq_sum _ y d (d i) (d j)]
  unfold ricciOfJet
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [coordinateMetricJet_value, coordinateMetricJet_first, coordinateMetricJet_second,
    LinearMap.toMatrix₂Aux_eq, LinearMap.toMatrix₂_apply,
    ContinuousLinearMap.toBilinForm_apply] using
      g.curvatureTensor_basisAt_repr_eq_riemannOfJet b hy hint k i j k

end Bundle.ContMDiffRiemannianMetric
