/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.CovariantDeriv
public import TauCeti.Analysis.PDE.YangMills.Rough.Energy
public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Approximation
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Critical
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.OrderTwo
import TauCeti.Analysis.PDE.YangMills.StructureGroup.MatrixInclusion
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Dilation
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Measure.Haar.Submersion

/-!
# Gauge transformations of rough connections

Let `S` be a compact matrix structure group with group `G ⊆ U(n)` and Lie algebra `𝔤`, and let `Ω`
be an open subset of a real inner product space `E` of finite dimension `d`. A gauge transformation
`O : Ω → G` acts on `𝔤`-valued one-forms by

`O·A = Ad(O) A - O;x`, that is `(O·A)_v = O A_v O⁻¹ - (∂ᵥO) O⁻¹`.

For `O` of Sobolev regularity `∂O` is a weak derivative, and `O·A` is determined almost everywhere.
`S.IsGaugeTransformOn Ω O A A'` says that `A' = O·A` almost everywhere on `Ω`. For smooth `O` this
is `TauCeti.gaugeAction` (`ContDiffOn.isGaugeTransformOn_iff`). The transforms compose as a left
action: `1·A = A`, `O₁·(O₂·A) = (O₁O₂)·A`, and `A' = O·A` gives `A = O⁻¹·A'`.

The main results concern the critical class. Let `d ≥ 3`, let `A` be a rough potential, that is, of
class `W^{1,d/2}_loc`, and let `O ∈ G^{2,d/2}_loc(Ω)` (`ClosedSubgroup.MemWkpLoc`). Such an `O` need
not be continuous. Then `O·A` exists and is again a rough potential, and its curvature is

`F[O·A] = Ad(O) F[A]` almost everywhere.

As `Ad(O)` is isometric, `|F[O·A]| = |F[A]|` almost everywhere. In particular the critical norm
`‖F‖_{L^{d/2}}` and the energy `∫_Ω |F|²` are gauge invariant.

The curvature identity is proved directly for weak derivatives: the potential
`O·A = (O A - ∂O) O⁻¹` is differentiated by the critical Leibniz rule
(`ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_bilin`), and the second derivatives of `O` cancel because
second weak derivatives are symmetric (`TauCeti.HasWeakFDerivOn.ae_flip_eq`).

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn`: the relation `A' = O·A`.
* `TauCeti.CompactMatrixStructureGroup.exists_isGaugeTransformOn`: existence of `O·A`.
* `TauCeti.CompactMatrixStructureGroup.isGaugeTransformOn_iSup_iff`: the relation is local.
* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.isRoughPotential`: the critical gauge
  transformations preserve rough potentials.
* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.ae_curvature_eq`: `F[O·A] = Ad(O) F[A]`.
* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.eLpNorm_curvature_eq`: all `L^q` norms of
  the curvature are gauge invariant.
* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.energy_eq`: so is the energy.
* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.comp_contDiffOn_diffeo`: the relation is
  invariant under changes of variables.
* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.ae_exists_sub_eq_Ad`: the difference of
  two transforms by the same `O` is the image under `Ad(O)` of the difference.
* `TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.ae_exists_covariantDerivOfFDeriv_sub_eq_Ad`:
  so is its covariant derivative.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open ContinuousLinearMap MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Matrix.Norms.Frobenius Ring

namespace TauCeti.CompactMatrixStructureGroup

-- As in `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_mul`, weak derivatives of matrix-valued maps are
-- bound without a type ascription, so that their codomain carries the topology of the norm.

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [MeasurableSpace E]

section NormedSpace

variable [NormedSpace ℝ E]

/-- `S.IsGaugeTransformOn Ω O A A' μ` says that the one-form `A'` is the **gauge transform**
`O·A = Ad(O) A - O;x` of `A` on `Ω`: for a weak derivative `D` of the matrix-valued map `O` on `Ω`,
`A'_v = O A_v O⁻¹ - (D v) O⁻¹` almost everywhere on `Ω`. -/
def IsGaugeTransformOn (Ω : Opens E) (O : E → Matrix n n ℂ) (A A' : E → E →L[ℝ] S.NormedLieAlgebra)
    (μ : Measure E := by volume_tac) : Prop :=
  ∃ D, HasWeakFDerivOn μ Ω O D ∧ ∀ᵐ x ∂μ.restrict Ω, ∀ v,
    (A' x v : Matrix n n ℂ) = O x * (A x v : Matrix n n ℂ) * (O x)⁻¹ - D x v * (O x)⁻¹

variable {S} {μ : Measure E} {Ω Ω' : Opens E} {O O' O₁ O₂ : E → Matrix n n ℂ}
  {A B A' B' A'' : E → E →L[ℝ] S.NormedLieAlgebra}

/-- The constructor-and-eliminator form of
`TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn`. -/
theorem isGaugeTransformOn_iff : S.IsGaugeTransformOn Ω O A A' μ ↔
    ∃ D, HasWeakFDerivOn μ Ω O D ∧ ∀ᵐ x ∂μ.restrict Ω, ∀ v,
      (A' x v : Matrix n n ℂ) = O x * (A x v : Matrix n n ℂ) * (O x)⁻¹ - D x v * (O x)⁻¹ :=
  Iff.rfl

/-! ### The gauge transform in the matrices -/

/-- The gauge transform `(O A - D) O⁻¹` of `A` as a matrix-valued one-form. -/
private def matrixGaugeTransform (O : E → Matrix n n ℂ) (A : E → E →L[ℝ] S.NormedLieAlgebra)
    (D : E → @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ (Matrix n n ℂ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _) (x : E) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ (Matrix n n ℂ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ :=
  (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).precompL E
    ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).precompR E (O x) (S.toMatrixCLM ∘L A x) - D x)
    (O x)⁻¹

omit [MeasurableSpace E] in
private theorem matrixGaugeTransform_apply (D) (x v : E) :
    matrixGaugeTransform O A D x v =
      O x * (A x v : Matrix n n ℂ) * (O x)⁻¹ - D x v * (O x)⁻¹ := by
  simp [matrixGaugeTransform]

/-! ### Elementary properties -/

/-- The gauge transform of `A` by a constant `g ∈ G` is `Ad(g) A`. -/
theorem isGaugeTransformOn_const [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (g : S.group) :
    S.IsGaugeTransformOn Ω (fun _ => ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)) A
      (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ := by
  refine ⟨fun _ => 0, hasWeakFDerivOn_const _, .of_forall fun x v => ?_⟩
  simp [Matrix.UnitaryGroup.coe_nonsing_inv]

/-- The identity gauge transformation acts trivially: `1·A = A`. -/
@[simp]
theorem isGaugeTransformOn_one [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] :
    S.IsGaugeTransformOn Ω 1 A A μ :=
  ⟨fun _ => 0, hasWeakFDerivOn_const 1, .of_forall fun x v => by simp⟩

/-- The formula `(O·A)_v = O A_v O⁻¹ - (∂ᵥO) O⁻¹` holds with every weak derivative of `O`. -/
theorem IsGaugeTransformOn.ae_coe_apply_eq [FiniteDimensional ℝ E] [BorelSpace E]
    (h : S.IsGaugeTransformOn Ω O A A' μ) {D}
    (hD : HasWeakFDerivOn μ Ω O D) : ∀ᵐ x ∂μ.restrict Ω, ∀ v,
      (A' x v : Matrix n n ℂ) = O x * (A x v : Matrix n n ℂ) * (O x)⁻¹ - D x v * (O x)⁻¹ := by
  obtain ⟨D', hD', h⟩ := h
  filter_upwards [h, hD'.ae_eq hD] with x hx hDx v
  rw [hx, hDx]

/-- **Agreement with the smooth gauge action.** For a `C¹` gauge transformation `O`, a one-form `A'`
is the gauge transform of `A` on `Ω` exactly when, read in the matrices, it is almost everywhere
`TauCeti.gaugeAction` of the matrix-valued one-form `B` underlying `A`. -/
theorem _root_.ContDiffOn.isGaugeTransformOn_iff [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (hO : ContDiffOn ℝ 1 O Ω)
    {B : E → @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ (Matrix n n ℂ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _}
    (hB : ∀ x v, B x v = (A x v : Matrix n n ℂ)) :
    S.IsGaugeTransformOn Ω O A A' μ ↔
      ∀ᵐ x ∂μ.restrict Ω, ∀ v, (A' x v : Matrix n n ℂ) = gaugeAction ℝ O B x v := by
  have hD := hO.hasWeakFDerivOn_fderiv (μ := μ)
  simp only [gaugeAction_apply, rightMaurerCartan_apply, hB, ← Matrix.nonsing_inv_eq_ringInverse]
  exact ⟨fun h => h.ae_coe_apply_eq hD, fun h => ⟨_, hD, h⟩⟩

namespace IsGaugeTransformOn

/-- The gauge transformation and both one-forms may be changed on null sets. -/
theorem congr_ae (h : S.IsGaugeTransformOn Ω O A A' μ) (hO : O =ᵐ[μ.restrict Ω] O')
    (hA : A =ᵐ[μ.restrict Ω] B) (hA' : A' =ᵐ[μ.restrict Ω] B') :
    S.IsGaugeTransformOn Ω O' B B' μ :=
  let ⟨D, hD, h⟩ := h
  ⟨D, hD.congr_ae hO, by
    filter_upwards [h, hO, hA, hA'] with x hx hOx hAx hAx' v
    rw [← hOx, ← hAx, ← hAx', hx]⟩

/-- Gauge transforms restrict to smaller open sets. -/
theorem mono (h : S.IsGaugeTransformOn Ω O A A' μ) (hΩ : Ω' ≤ Ω) :
    S.IsGaugeTransformOn Ω' O A A' μ :=
  let ⟨D, hD, h⟩ := h
  ⟨D, hD.mono hΩ, ae_restrict_of_ae_restrict_of_subset hΩ h⟩

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- The gauge transform is unique almost everywhere. -/
theorem ae_eq (h : S.IsGaugeTransformOn Ω O A A' μ) (h' : S.IsGaugeTransformOn Ω O A B' μ) :
    A' =ᵐ[μ.restrict Ω] B' := by
  obtain ⟨D, hD, h⟩ := h
  filter_upwards [h, h'.ae_coe_apply_eq hD] with x hx hx'
  exact ContinuousLinearMap.ext fun v =>
    NormedLieAlgebra.coe_injective S ((hx v).trans (hx' v).symm)

private theorem coe_ae_eq_matrixGaugeTransform (h : S.IsGaugeTransformOn Ω O A A' μ) {D}
    (hD : HasWeakFDerivOn μ Ω O D) :
    (fun x => S.toMatrixCLM ∘L A' x) =ᵐ[μ.restrict Ω] matrixGaugeTransform O A D := by
  filter_upwards [h.ae_coe_apply_eq hD] with x hx
  ext1 v
  rw [matrixGaugeTransform_apply, ← hx, comp_apply, toMatrixCLM_apply]

/-- **Gauge transforms are local**: `A' = O·A` on the union of a family of open sets, possibly
uncountable, exactly when it holds on each of them. -/
theorem _root_.TauCeti.CompactMatrixStructureGroup.isGaugeTransformOn_iSup_iff {ι : Type*}
    (V : ι → Opens E) :
    S.IsGaugeTransformOn (⨆ i, V i) O A A' μ ↔ ∀ i, S.IsGaugeTransformOn (V i) O A A' μ := by
  refine ⟨fun h i => h.mono (le_iSup V i), fun h => ?_⟩
  choose D hD hA using h
  obtain ⟨D', hD', -⟩ := exists_hasWeakFDerivOn_iSup V D hD
  exact ⟨D', hD', ae_restrict_of_subset_iUnion_isOpen (fun i => (V i).isOpen)
    (Opens.coe_iSup V).subset fun i =>
      ae_coe_apply_eq ⟨D i, hD i, hA i⟩ (hD'.mono (le_iSup V i))⟩

variable [μ.IsAddHaarMeasure] {p : ℝ≥0∞}

/-- **Translations.** If `A' = O·A`, then the translates by `b` satisfy the same relation. -/
theorem comp_add_right {b : E} (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hΩ : MapsTo (· + b) (Ω' : Set E) Ω) :
    S.IsGaugeTransformOn Ω' (fun x => O (x + b)) (fun x => A (x + b)) (fun x => A' (x + b)) μ :=
  let ⟨_, hD, h⟩ := h
  ⟨_, hD.comp_add_right hΩ, ((quasiMeasurePreserving_add_right μ b).restrict hΩ).ae h⟩

/-- **Dilations.** If `A' = O·A` and `c ≠ 0`, then `c A'(c x)` is the gauge transform of the dilate
`c A(c x)` by `x ↦ O (c x)`. -/
theorem dilate {c : ℝ} (h : S.IsGaugeTransformOn Ω O A A' μ) (hc : c ≠ 0)
    (hΩ : MapsTo (c • ·) (Ω' : Set E) Ω) :
    S.IsGaugeTransformOn Ω' (fun x => O (c • x)) (fun x => c • A (c • x))
      (fun x => c • A' (c • x)) μ := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨_, hD.comp_smul hc hΩ, ?_⟩
  filter_upwards [((Measure.quasiMeasurePreserving_smul μ hc).restrict hΩ).ae h] with x hx v
  simp [hx, smul_sub]

/-- **Changes of variables.** If `A' = O·A` on `Ω` and `Φ` is a `C¹` map of `Ω'` into `Ω` with
invertible derivative, then `Φ^*A' = (O ∘ Φ)·(Φ^*A)` on `Ω'`, where `Φ^*A` is the pullback
`x ↦ A(Φ x) ∘ DΦ(x)`. -/
theorem comp_contDiffOn_diffeo {Φ : E → E} (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hΦ : ContDiffOn ℝ 1 Φ Ω') (hdet : ∀ x ∈ (Ω' : Set E), (fderiv ℝ Φ x).det ≠ 0)
    (hΩ : MapsTo Φ Ω' Ω) :
    S.IsGaugeTransformOn Ω' (fun x => O (Φ x)) (fun x => A (Φ x) ∘L fderiv ℝ Φ x)
      (fun x => A' (Φ x) ∘L fderiv ℝ Φ x) μ := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨_, hD.comp_contDiffOn_diffeo hΦ hdet hΩ, ?_⟩
  filter_upwards [(quasiMeasurePreserving_restrict_of_surjective_fderiv μ μ
    (fun x hx => hΦ.contDiffAt (Ω'.isOpen.mem_nhds hx))
    (fun x hx => (ContinuousLinearMap.isInvertible_iff_det_ne_zero.2 (hdet x hx)).surjective)
    hΩ).ae h] with x hx v
  simp only [comp_apply, hx]

/-- **Composition of gauge transformations**: `O₁·(O₂·A) = (O₁O₂)·A`, for `O₁, O₂ ∈ G^{1,p}_loc(Ω)`
with `p > 1`. -/
theorem mul (h₁ : S.IsGaugeTransformOn Ω O₁ A' A'' μ) (h₂ : S.IsGaugeTransformOn Ω O₂ A A' μ)
    (hO₁ : S.group.MemWkpLoc 1 p Ω O₁ μ) (hO₂ : S.group.MemWkpLoc 1 p Ω O₂ μ) (hp : 1 < p) :
    S.IsGaugeTransformOn Ω (O₁ * O₂) A A'' μ := by
  obtain ⟨D₁, hD₁, h₁⟩ := h₁
  obtain ⟨D₂, hD₂, h₂⟩ := h₂
  have hD := hO₁.hasWeakFDerivOn_mul hO₂ hp hD₁ hD₂
  refine ⟨_, hD, ?_⟩
  filter_upwards [h₁, h₂, hO₁.ae_rightMaurerCartan_mul hO₂ hp hD₁ hD₂ hD] with x hx₁ hx₂ hx v
  rw [Pi.mul_apply, hx, hx₁, hx₂, Matrix.mul_inv_rev]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

/-- **Inverse gauge transformations**: if `A' = O·A` then `A = O⁻¹·A'`, for `O ∈ G^{1,p}_loc(Ω)`
with `p > 1`. -/
theorem inv (h : S.IsGaugeTransformOn Ω O A A' μ) (hO : S.group.MemWkpLoc 1 p Ω O μ)
    (hp : 1 < p) : S.IsGaugeTransformOn Ω O⁻¹ A' A μ := by
  obtain ⟨D, hD, h⟩ := h
  have hD' := hO.hasWeakFDerivOn_inv hp hD
  refine ⟨_, hD', ?_⟩
  filter_upwards [h, hO.ae_rightMaurerCartan_inv hp hD hD', hO.ae_mem] with x hx hx' hOx v
  have hdet := ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix hOx
  rw [Pi.inv_apply, hx', hx, Matrix.nonsing_inv_nonsing_inv _ hdet]
  simp only [mul_sub, sub_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
    Matrix.nonsing_inv_mul_cancel_left _ _ hdet, sub_neg_eq_add, sub_add_cancel]

end IsGaugeTransformOn

end NormedSpace

variable {S} [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {Ω : Opens E} {O : E → Matrix n n ℂ}
  {A A' : E → E →L[ℝ] S.NormedLieAlgebra} {F F' : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

/-- **Gauge transforms exist.** In dimension `d`, for `O ∈ G^{1,p}_loc(Ω)` with `p ≥ d`, every
`𝔤`-valued one-form `A` has a `𝔤`-valued gauge transform `O·A`. By
`TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.ae_eq` it is unique almost everywhere. -/
theorem exists_isGaugeTransformOn (hO : S.group.MemWkpLoc 1 p Ω O μ)
    (hdp : (finrank ℝ E : ℝ≥0∞) ≤ p) (A : E → E →L[ℝ] S.NormedLieAlgebra) :
    ∃ A', S.IsGaugeTransformOn Ω O A A' μ := by
  obtain ⟨D, hD, -⟩ := (hO.memW1pLoc le_rfl).exists_hasWeakFDerivOn
  refine ⟨fun x => S.ofMatrixCLM ∘L matrixGaugeTransform O A D x, D, hD, ?_⟩
  filter_upwards [hO.ae_rightMaurerCartan_mem_matrixLieAlgebra hdp hD, hO.ae_mem] with x hx hOx v
  rw [comp_apply, matrixGaugeTransform_apply]
  refine S.coe_ofMatrixCLM (sub_mem ?_ (hx v))
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact S.group.mul_mul_ringInverse_mem_matrixLieAlgebra hOx (A x v).toMatrixLieAlgebra.property

/-! ### Rough potentials and their curvature -/

/-- The matrix-valued one-form `(O A - D) O⁻¹` is of class `W^{1,d/2}_loc`, with the weak derivative
given by the Leibniz rule. -/
private theorem exists_hasWeakFDerivOn_matrixGaugeTransform
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) {D D₂ DA} (hD : HasWeakFDerivOn μ Ω O D)
    (hD₂ : HasWeakFDerivOn μ Ω D D₂) (hDA : HasWeakFDerivOn μ Ω A DA) :
    MemW1pLoc (finrank ℝ E / 2) Ω (matrixGaugeTransform O A D) μ ∧
      ∃ DM, HasWeakFDerivOn μ Ω (matrixGaugeTransform O A D) DM ∧ ∀ x v w, DM x v w =
        (D x v * (A x w : Matrix n n ℂ) + O x * (DA x v w : Matrix n n ℂ) - D₂ x v w) * (O x)⁻¹ -
          (O x * (A x w : Matrix n n ℂ) - D x w) * ((O x)⁻¹ * D x v * (O x)⁻¹) := by
  have hd1 : (1 : ℝ≥0∞) < finrank ℝ E := Nat.one_lt_cast.2 (by omega)
  have hd2 := ENNReal.one_lt_natCast_div_two_iff.2 hd
  have hO₁ := ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank one_le_two (by omega) hO
  have hΦA := MemW1pLoc.clm_comp (isRoughPotential_iff.1 hA)
    (ContinuousLinearMap.compL ℝ E S.NormedLieAlgebra _ S.toMatrixCLM)
  -- First `O A - D`, then its product with `O⁻¹`.
  have hN := (hO₁.memW1pLoc_bilin hd ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).precompR E)
    hΦA).sub (hO.memW1pLoc_weakDeriv hD)
  have hDN := (hO₁.hasWeakFDerivOn_bilin hd2 (by omega)
    ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).precompR E)
    hD (hDA.clm_comp (ContinuousLinearMap.compL ℝ E S.NormedLieAlgebra _ S.toMatrixCLM)) hΦA).sub
      hD₂
  have hM := hO₁.inv.memW1pLoc_bilin hd ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).precompL E).flip
    hN
  have hDM := hO₁.inv.hasWeakFDerivOn_bilin hd2 (by omega)
    ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).precompL E).flip
    (hO₁.hasWeakFDerivOn_inv hd1 hD) hDN hN
  -- The product is `matrixGaugeTransform O A D`.
  have heq (x : E) : ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).precompL E).flip (O⁻¹ x)
      ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).precompR E (O x)
        (ContinuousLinearMap.compL ℝ E S.NormedLieAlgebra _ S.toMatrixCLM (A x)) - D x) =
      matrixGaugeTransform O A D x := by
    ext1 v
    simp [matrixGaugeTransform_apply]
  refine ⟨hM.congr_ae (.of_forall heq), _, hDM.congr_ae (.of_forall heq), fun x v w => ?_⟩
  simp only [add_apply, sub_apply, precompL_apply, precompR_apply, compL_apply, comp_apply,
    flip_apply, mul_apply', neg_apply, mulLeftRight_apply, toMatrixCLM_apply, Pi.inv_apply,
    Pi.sub_apply, mul_neg]
  rw [neg_add_eq_sub]

namespace IsGaugeTransformOn

/-- **Critical gauge transformations preserve rough potentials.** In dimension `d ≥ 3`, if `A` is of
class `W^{1,d/2}_loc(Ω)` and `O ∈ G^{2,d/2}_loc(Ω)`, then `O·A` is of class `W^{1,d/2}_loc(Ω)`. -/
theorem isRoughPotential (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) : S.IsRoughPotential Ω A' μ := by
  obtain ⟨D, hD, -⟩ := (hO.memW1pLoc one_le_two).exists_hasWeakFDerivOn
  obtain ⟨D₂, hD₂, -⟩ := (hO.memW1pLoc_weakDeriv hD).exists_hasWeakFDerivOn
  obtain ⟨DA, hDA, -⟩ := (isRoughPotential_iff.1 hA).exists_hasWeakFDerivOn
  have hM := (exists_hasWeakFDerivOn_matrixGaugeTransform hO hd hA hD hD₂ hDA).1
  -- `A'` is the image of the matrix-valued form under a projection of the matrices onto `𝔤`.
  refine isRoughPotential_iff.2 ((hM.clm_comp (ContinuousLinearMap.compL ℝ E _
    S.NormedLieAlgebra S.ofMatrixCLM)).congr_ae ?_)
  filter_upwards [h.coe_ae_eq_matrixGaugeTransform hD] with x hx
  ext1 v
  rw [← hx, compL_apply, comp_apply, comp_apply, toMatrixCLM_apply, ofMatrixCLM_coe]

omit [μ.IsAddHaarMeasure] in
/-- **The difference of two potentials is gauge covariant**: if `A' = O·A` and `B' = O·B`, then
`A' - B' = Ad(O) (A - B)`. -/
theorem ae_exists_sub_eq_Ad {B B' : E → E →L[ℝ] S.NormedLieAlgebra} {k : ℕ}
    (h : S.IsGaugeTransformOn Ω O A A' μ) (h' : S.IsGaugeTransformOn Ω O B B' μ)
    (hO : S.group.MemWkpLoc k p Ω O μ) :
    ∀ᵐ x ∂μ.restrict Ω, ∃ g : S.group, ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = O x ∧
      ∀ v, (A' - B') x v = S.Ad g ((A - B) x v) := by
  obtain ⟨D, hD, h⟩ := isGaugeTransformOn_iff.1 h
  filter_upwards [h, h'.ae_coe_apply_eq hD, hO.ae_mem] with x hx hx' ⟨g, hg, hgx⟩
  refine ⟨⟨g, hg⟩, hgx, fun v => NormedLieAlgebra.coe_injective S ?_⟩
  simp only [Pi.sub_apply, sub_apply, NormedLieAlgebra.toMatrixLieAlgebra_sub,
    AddSubgroupClass.coe_sub, hx, hx', ← hgx, Matrix.UnitaryGroup.coe_nonsing_inv,
    Ad_toMatrixLieAlgebra, ClosedSubgroup.coe_matrixAdjointRepresentation_apply, mul_sub, sub_mul]
  abel

/-- **The derivative of a difference of potentials is gauge covariant.** In dimension `d ≥ 3`, let
`A` and `B` be rough potentials, let `O ∈ G^{2,d/2}_loc(Ω)`, and let `A' = O·A` and `B' = O·B`. Then
the covariant derivative `D_B (A - B)`, with entries `∂ᵥ(A - B)_w + [B_v, (A - B)_w]`, is
transformed like the difference `A - B` itself: `D_{B'} (A' - B') = Ad(O) (D_B (A - B))`. -/
theorem ae_exists_covariantDerivOfFDeriv_sub_eq_Ad {B B' : E → E →L[ℝ] S.NormedLieAlgebra}
    {DX DX' : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (h : S.IsGaugeTransformOn Ω O A A' μ)
    (h' : S.IsGaugeTransformOn Ω O B B' μ) (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ)
    (hd : 3 ≤ finrank ℝ E) (hA : S.IsRoughPotential Ω A μ) (hB : S.IsRoughPotential Ω B μ)
    (hDX : HasWeakFDerivOn μ Ω (A - B) DX) (hDX' : HasWeakFDerivOn μ Ω (A' - B') DX') :
    ∀ᵐ x ∂μ.restrict Ω, ∃ g : S.group, ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = O x ∧
      ∀ v w, S.covariantDerivOfFDeriv (B' x) ((A' - B') x) (DX' x) v w =
        S.Ad g (S.covariantDerivOfFDeriv (B x) ((A - B) x) (DX x) v w) := by
  obtain ⟨D, hD, -⟩ := (hO.memW1pLoc one_le_two).exists_hasWeakFDerivOn
  obtain ⟨D₂, hD₂, -⟩ := (hO.memW1pLoc_weakDeriv hD).exists_hasWeakFDerivOn
  obtain ⟨DA, hDA, -⟩ := (isRoughPotential_iff.1 hA).exists_hasWeakFDerivOn
  obtain ⟨DB, hDB, -⟩ := (isRoughPotential_iff.1 hB).exists_hasWeakFDerivOn
  obtain ⟨-, DM, hDM, hDM_apply⟩ :=
    exists_hasWeakFDerivOn_matrixGaugeTransform hO hd hA hD hD₂ hDA
  obtain ⟨-, DN, hDN, hDN_apply⟩ :=
    exists_hasWeakFDerivOn_matrixGaugeTransform hO hd hB hD hD₂ hDB
  have hM : (fun x => S.toMatrixCLM ∘L (A' - B') x) =ᵐ[μ.restrict Ω]
      matrixGaugeTransform O A D - matrixGaugeTransform O B D := by
    filter_upwards [h.coe_ae_eq_matrixGaugeTransform hD, h'.coe_ae_eq_matrixGaugeTransform hD]
      with x hx hx'
    rw [Pi.sub_apply, Pi.sub_apply, ← hx, ← hx', comp_sub]
  have hDX'M := ((hDX'.clm_comp (ContinuousLinearMap.compL ℝ E S.NormedLieAlgebra _
    S.toMatrixCLM)).congr_ae hM).ae_eq (hDM.sub hDN)
  filter_upwards [h.ae_exists_sub_eq_Ad h' hO, h'.ae_coe_apply_eq hD, hDX'M,
    hDX.ae_eq (hDA.sub hDB)] with x ⟨g, hgx, hX⟩ hBx hDx hDXx
  refine ⟨g, hgx, fun v w => NormedLieAlgebra.coe_injective S ?_⟩
  have hdet := ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix
    ⟨(g : Matrix.unitaryGroup n ℂ), g.property, hgx⟩
  have hinv (M : Matrix n n ℂ) : (O x)⁻¹ * (O x * M) = M :=
    Matrix.nonsing_inv_mul_cancel_left _ _ hdet
  have hAd (Y : S.NormedLieAlgebra) : (S.Ad g Y : Matrix n n ℂ) = O x * Y * (O x)⁻¹ := by
    simp only [← hgx, Matrix.UnitaryGroup.coe_nonsing_inv, Ad_toMatrixLieAlgebra,
      ClosedSubgroup.coe_matrixAdjointRepresentation_apply]
  have hcoe : (DX' x v w : Matrix n n ℂ) = DM x v w - DN x v w := by
    simpa using congrArg (fun T => T v w) hDx
  have hlie (Y Z : S.NormedLieAlgebra) : ((⁅Y, Z⁆ : S.NormedLieAlgebra) : Matrix n n ℂ) =
      (Y : Matrix n n ℂ) * Z - Z * Y := by simp [Ring.lie_def]
  have hsub (Y Z : S.NormedLieAlgebra) :
      ((Y - Z : S.NormedLieAlgebra) : Matrix n n ℂ) = (Y : Matrix n n ℂ) - Z := by simp
  have hadd (Y Z : S.NormedLieAlgebra) :
      ((Y + Z : S.NormedLieAlgebra) : Matrix n n ℂ) = (Y : Matrix n n ℂ) + Z := by simp
  have hDXx' : (DX x v w : Matrix n n ℂ) = (DA x v w : Matrix n n ℂ) - DB x v w := by
    simp [hDXx]
  beta_reduce
  rw [covariantDerivOfFDeriv_apply, covariantDerivOfFDeriv_apply, hX, hAd, hadd, hadd, hlie, hlie,
    hAd, hBx, hcoe, hDM_apply, hDN_apply, hDXx', Pi.sub_apply, sub_apply, hsub]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hinv]
  abel

/-- **Composition of critical gauge transformations**: `O₁·(O₂·A) = (O₁O₂)·A`, for
`O₁, O₂ ∈ G^{2,d/2}_loc(Ω)` in dimension `d ≥ 3`. -/
theorem mul_of_finrank {O₁ O₂ : E → Matrix n n ℂ} {A'' : E → E →L[ℝ] S.NormedLieAlgebra}
    (h₁ : S.IsGaugeTransformOn Ω O₁ A' A'' μ) (h₂ : S.IsGaugeTransformOn Ω O₂ A A' μ)
    (hO₁ : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O₁ μ)
    (hO₂ : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O₂ μ) (hd : 3 ≤ finrank ℝ E) :
    S.IsGaugeTransformOn Ω (O₁ * O₂) A A'' μ :=
  h₁.mul h₂ (ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank one_le_two (by omega) hO₁)
    (ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank one_le_two (by omega) hO₂)
    (Nat.one_lt_cast.2 (by omega))

/-- **Inverse critical gauge transformations**: if `A' = O·A` then `A = O⁻¹·A'`, for
`O ∈ G^{2,d/2}_loc(Ω)` in dimension `d ≥ 3`. -/
theorem inv_of_finrank (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E) :
    S.IsGaugeTransformOn Ω O⁻¹ A' A μ :=
  h.inv (ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank one_le_two (by omega) hO)
    (Nat.one_lt_cast.2 (by omega))

/-- **The curvature is gauge covariant.** In dimension `d ≥ 3`, let `A` be a rough potential, let
`O ∈ G^{2,d/2}_loc(Ω)`, and let `A' = O·A`. Then the curvatures `F` of `A` and `F'` of `A'` satisfy
`F' = Ad(O) F = O F O⁻¹` almost everywhere on `Ω`. -/
theorem ae_curvature_eq (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) (hF : S.HasCurvatureOn Ω A F μ)
    (hF' : S.HasCurvatureOn Ω A' F' μ) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v w,
      (F' x v w : Matrix n n ℂ) = O x * (F x v w : Matrix n n ℂ) * (O x)⁻¹ := by
  obtain ⟨D, hD, -⟩ := (hO.memW1pLoc one_le_two).exists_hasWeakFDerivOn
  obtain ⟨D₂, hD₂, -⟩ := (hO.memW1pLoc_weakDeriv hD).exists_hasWeakFDerivOn
  obtain ⟨DA, hDA, hF⟩ := hasCurvatureOn_iff.1 hF
  obtain ⟨DA', hDA', hF'⟩ := hasCurvatureOn_iff.1 hF'
  obtain ⟨-, DM, hDM, hDM_apply⟩ :=
    exists_hasWeakFDerivOn_matrixGaugeTransform hO hd hA hD hD₂ hDA
  have hM := h.coe_ae_eq_matrixGaugeTransform hD
  have hDA'M := ((hDA'.clm_comp (ContinuousLinearMap.compL ℝ E S.NormedLieAlgebra _
    S.toMatrixCLM)).congr_ae hM).ae_eq hDM
  filter_upwards [hF, hF', h.ae_coe_apply_eq hD, hDA'M, hD.ae_flip_eq hD₂, hO.ae_mem]
    with x hFx hFx' hAx hDx hsymm hOx v w
  have hdet := ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix hOx
  have hinv (M : Matrix n n ℂ) : (O x)⁻¹ * (O x * M) = M :=
    Matrix.nonsing_inv_mul_cancel_left _ _ hdet
  have hcoe (v w : E) : (DA' x v w : Matrix n n ℂ) = DM x v w := by
    simpa using congrArg (fun T => T v w) hDx
  have hs : D₂ x w v = D₂ x v w := congrArg (fun T => T v w) hsymm
  have hcurv (a : E →L[ℝ] S.NormedLieAlgebra) (T : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) :
      (S.curvatureOfFDeriv a T v w : Matrix n n ℂ) =
        (T v w : Matrix n n ℂ) - T w v + ((a v : Matrix n n ℂ) * a w - a w * a v) := by
    simp [Ring.lie_def]
  rw [hFx, hFx', hcurv, hcurv, hcoe, hcoe, hDM_apply, hDM_apply, hAx, hAx, hs]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hinv]
  abel

/-- **The curvature is gauge covariant**, as an existence statement: a function `F'` that is almost
everywhere `Ad(O) F = O F O⁻¹`, for the curvature `F` of a rough potential `A`, is the curvature of
`O·A`. -/
theorem hasCurvatureOn (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) (hF : S.HasCurvatureOn Ω A F μ)
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w,
      (F' x v w : Matrix n n ℂ) = O x * (F x v w : Matrix n n ℂ) * (O x)⁻¹) :
    S.HasCurvatureOn Ω A' F' μ := by
  obtain ⟨F'', hF''⟩ := (h.isRoughPotential hO hd hA).exists_hasCurvatureOn
  refine hF''.congr_ae_curvature ?_
  filter_upwards [h.ae_curvature_eq hO hd hA hF hF'', hF'] with x hx hx'
  ext1 v; ext1 w
  exact NormedLieAlgebra.coe_injective S ((hx v w).trans (hx' v w).symm)

/-- **Pure gauges are flat.** In dimension `d ≥ 3`, the gauge transform `O·0 = -O;x` of the zero
potential by `O ∈ G^{2,d/2}_loc(Ω)` has zero curvature. -/
theorem hasCurvatureOn_zero (h : S.IsGaugeTransformOn Ω O 0 A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E) :
    S.HasCurvatureOn Ω A' 0 μ :=
  h.hasCurvatureOn hO hd isRoughPotential_zero CompactMatrixStructureGroup.hasCurvatureOn_zero
    (.of_forall fun x v w => by simp)

/-- The curvature of `O·A` is almost everywhere the image of that of `A` under an isometry `Ad(g)`,
where `g ∈ G` is the value of `O`. -/
theorem ae_exists_curvature_eq_Ad (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) (hF : S.HasCurvatureOn Ω A F μ)
    (hF' : S.HasCurvatureOn Ω A' F' μ) :
    ∀ᵐ x ∂μ.restrict Ω, ∃ g : S.group, ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = O x ∧
      ∀ v w, F' x v w = S.Ad g (F x v w) := by
  filter_upwards [h.ae_curvature_eq hO hd hA hF hF', hO.ae_mem] with x hx ⟨g, hg, hgx⟩
  refine ⟨⟨g, hg⟩, hgx, fun v w => NormedLieAlgebra.coe_injective S ?_⟩
  simp only [hx, ← hgx, Matrix.UnitaryGroup.coe_nonsing_inv, Ad_toMatrixLieAlgebra,
    ClosedSubgroup.coe_matrixAdjointRepresentation_apply]

/-- The pointwise size `|F|²` of the curvature is gauge invariant. -/
theorem ae_bilinearHilbertSchmidtEnergy_curvature_eq (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) (hF : S.HasCurvatureOn Ω A F μ)
    (hF' : S.HasCurvatureOn Ω A' F' μ) :
    ∀ᵐ x ∂μ.restrict Ω,
      (F' x).bilinearHilbertSchmidtEnergy = (F x).bilinearHilbertSchmidtEnergy := by
  filter_upwards [h.ae_exists_curvature_eq_Ad hO hd hA hF hF'] with x ⟨g, _, hx⟩
  exact bilinearHilbertSchmidtEnergy_eq_of_norm_eq _ _ fun v w => by
    rw [hx, LinearIsometryEquiv.norm_map]

/-- For `n = 1`, as for `U(1)`, the adjoint action is trivial and the curvature itself is gauge
invariant. -/
theorem curvature_ae_eq_of_unique [Unique n] (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) (hF : S.HasCurvatureOn Ω A F μ)
    (hF' : S.HasCurvatureOn Ω A' F' μ) : F' =ᵐ[μ.restrict Ω] F := by
  filter_upwards [h.ae_exists_curvature_eq_Ad hO hd hA hF hF'] with x ⟨g, _, hx⟩
  ext1 v; ext1 w
  rw [hx]
  apply NormedLieAlgebra.ext
  rw [Ad_toMatrixLieAlgebra, ClosedSubgroup.matrixAdjointRepresentation_eq_id_of_unique,
    LinearMap.id_apply]

/-- **The `L^q` norms of the curvature are gauge invariant**, for the pointwise size
`|F| = (½ ∑_{j,k} |F_{jk}|²)^{1/2}` whose square is the energy density. For `q = d/2` this is the
critical norm `‖F‖_{L^{d/2}(Ω)}`. -/
theorem eLpNorm_sqrt_bilinearHilbertSchmidtEnergy_curvature_eq
    (h : S.IsGaugeTransformOn Ω O A A' μ) (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ)
    (hd : 3 ≤ finrank ℝ E) (hA : S.IsRoughPotential Ω A μ) (hF : S.HasCurvatureOn Ω A F μ)
    (hF' : S.HasCurvatureOn Ω A' F' μ) (q : ℝ≥0∞) :
    eLpNorm (fun x => √(2⁻¹ * (F' x).bilinearHilbertSchmidtEnergy)) q (μ.restrict Ω) =
      eLpNorm (fun x => √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) q (μ.restrict Ω) :=
  eLpNorm_congr_ae <| (h.ae_bilinearHilbertSchmidtEnergy_curvature_eq hO hd hA hF hF').mono
    fun x hx => by simp only [hx]

/-- **The `L^q` norms of the curvature are gauge invariant**, for the operator norm of the bilinear
maps `F x`. The previous theorem is the version for the pointwise size `|F|` of the energy
density. -/
theorem eLpNorm_curvature_eq (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) (hF : S.HasCurvatureOn Ω A F μ)
    (hF' : S.HasCurvatureOn Ω A' F' μ) (q : ℝ≥0∞) :
    eLpNorm F' q (μ.restrict Ω) = eLpNorm F q (μ.restrict Ω) := by
  -- The type arguments are explicit because unifying them through the norms on spaces of
  -- continuous linear maps is slow.
  refine eLpNorm_congr_norm_ae (F := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
    (G := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) hF'.aestronglyMeasurable hF.aestronglyMeasurable ?_
  filter_upwards [h.ae_exists_curvature_eq_Ad hO hd hA hF hF'] with x ⟨g, _, hx⟩
  exact ContinuousLinearMap.opNorm_ext (F' x) (F x) fun v =>
    ContinuousLinearMap.opNorm_ext (F' x v) (F x v) fun w => by
      rw [hx, LinearIsometryEquiv.norm_map]

/-- **The energy is gauge invariant.** In dimension `d ≥ 3`, a rough potential and its transform by
`O ∈ G^{2,d/2}_loc(Ω)` have the same energy `∫_Ω |F|²`. The case `d = 4` is the energy-critical
one. -/
theorem energy_eq (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) : S.energy Ω A' μ = S.energy Ω A μ := by
  obtain ⟨F, hF⟩ := hA.exists_hasCurvatureOn
  obtain ⟨F', hF'⟩ := (h.isRoughPotential hO hd hA).exists_hasCurvatureOn
  rw [hF.energy_eq, hF'.energy_eq]
  exact lintegral_congr_ae <|
    (h.ae_bilinearHilbertSchmidtEnergy_curvature_eq hO hd hA hF hF').mono fun x hx => by
      simp only [hx]

/-- Critical gauge transformations preserve finite-energy potentials, in dimension `d ≥ 3`. -/
theorem isFiniteEnergyPotential (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsFiniteEnergyPotential Ω A μ) : S.IsFiniteEnergyPotential Ω A' μ :=
  ⟨h.isRoughPotential hO hd hA.isRoughPotential,
    (h.energy_eq hO hd hA.isRoughPotential).trans_lt hA.energy_lt_top⟩

end IsGaugeTransformOn

end TauCeti.CompactMatrixStructureGroup
