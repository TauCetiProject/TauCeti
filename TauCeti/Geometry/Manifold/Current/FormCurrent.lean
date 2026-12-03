/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Boundary
public import TauCeti.Geometry.Manifold.Density.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ByParts
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# The current of a form on an oriented manifold

Let `M` be a boundaryless manifold of dimension `j + l` with an orientation `o`. A continuous real
`j`-form `η` on `M` defines the `l`-current

`[η] s = ∫_M η ∧ s`

on test `l`-forms `s` (`TauCeti.Manifold.Orientation.formCurrent`,
`TauCeti.Manifold.Orientation.formCurrent_apply`). These are the currents represented by forms; a
typical example is the curvature current `(2π)⁻¹ ∫ i F_A ∧ s` of a unitary connection on a
Hermitian line bundle, whose weak limits are studied through its mass. The Euclidean version, on
open subsets of an oriented vector space and for locally integrable forms, is
`Orientation.formCurrent`.

**Construction.** A `k`-current on `M` is a distributional section of the bundle
`Hom(Λᵏ T*M, |Λ|)` of density-valued `k`-vectors (`TauCeti.Current`), and it needs no orientation.
The orientation enters through the density-valued `l`-vector field of `η`
(`TauCeti.Manifold.Orientation.formCurrentSection`), which at `x` sends an `l`-covector `ζ` to the
density of the top covector `η x ∧ ζ` for the orientation of the tangent space. The current of
`η` is the distributional section of this field (`TauCeti.BundleDistribution.ofSection`); it is
zero when the field is not locally integrable. Read in a preferred chart, the field pairs a model
`l`-covector `a` with the coefficient of `η ∧ a` in the chart, multiplied by the sign of the chart
relative to the orientation, so for a continuous form it is continuous on each chart and hence
locally integrable (`TauCeti.Manifold.Orientation.locallyIntegrableSection_formCurrentSection`).
Pairing a test form `s` with the field integrates the density of `η ∧ s`, which is the oriented
integral of the top form `η ∧ s` (`TauCeti.integralTopForm_eq_integralDensity`).

**Boundary.** On a boundaryless manifold the boundary of the current of a `C¹` form is the current
of its exterior derivative up to sign: `∂[η] = (-1) ^ (j + 1) [dη]`
(`TauCeti.Manifold.Orientation.boundaryCLM_formCurrent`). This is integration by parts,
`∫ η ∧ ds = (-1) ^ (j + 1) ∫ dη ∧ s` (`TauCeti.integralTopForm_wedge_mextDeriv`). In particular a
closed `C¹` form defines a closed current
(`TauCeti.Manifold.Orientation.boundaryCLM_formCurrent_of_mextDeriv_eq_zero`).

## Main declarations

* `TauCeti.Manifold.Orientation.formCurrentSection`: the density-valued `l`-vector field of a
  `j`-form on an oriented manifold of dimension `j + l`.
* `TauCeti.Manifold.Orientation.formCurrent`: the current `[η]` of a `j`-form `η`.
* `TauCeti.Manifold.Orientation.formCurrent_apply`: for a continuous form, `[η] s = ∫_M η ∧ s`.
* `TauCeti.Manifold.Orientation.formCurrent_zero`, `TauCeti.Manifold.Orientation.formCurrent_add`,
  `TauCeti.Manifold.Orientation.formCurrent_neg`, `TauCeti.Manifold.Orientation.formCurrent_smul`:
  linearity in the form.
* `TauCeti.Manifold.Orientation.boundaryCLM_formCurrent`: `∂[η] = (-1) ^ (j + 1) [dη]` for a
  `C¹` form.
* `TauCeti.Manifold.Orientation.boundaryCLM_formCurrent_of_mextDeriv_eq_zero`: closed `C¹` forms
  have closed currents.

## References

* G. de Rham, *Variétés différentiables*, Hermann, 1955, Chapter III (currents on manifolds and
  the currents of forms).
* H. Federer, *Geometric Measure Theory*, Springer, 1969, §4.1.7 (currents represented by
  integration).
-/

public section

noncomputable section

open Bundle Module Set MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {j l : ℕ}

/-- Casting the values of a rough density along an equality of degrees does not change its
integral. -/
private theorem integralDensity_cast {m n : ℕ} (h : m = n) (μ : RoughDensity I M m) :
    integralDensity (fun x ↦ LinearEquiv.cast (R := ℝ)
      (M := fun q ↦ Density (TangentSpace I x) q) h (μ x)) = integralDensity μ := by
  subst h
  rfl

/-- Casting the values of a rough density along an equality of degrees reindexes the basis on
which its chart coefficients are read. -/
private theorem RoughDensity.inChartAt_cast {m n : ℕ} (h : m = n)
    (μ : RoughDensity I M m) (b : Basis (Fin n) ℝ E) (α : M) (y : E) :
    RoughDensity.inChartAt (fun x ↦ LinearEquiv.cast (R := ℝ)
      (M := fun q ↦ Density (TangentSpace I x) q) h (μ x)) b α y =
      μ.inChartAt (b.reindex (finCongr h.symm)) α y := by
  subst h
  simp

namespace Manifold.Orientation

variable [FiniteDimensional ℝ E]

section IsManifold

variable [IsManifold I 1 M]

/-- The **density-valued `l`-vector field of a `j`-form** `η` on a manifold oriented by `o`, of
dimension `j + l`: at `x` it sends an `l`-covector `ζ` to the density of the top covector
`η x ∧ ζ` for the orientation of the tangent space. The current of `η` is the distributional
section of this field (`TauCeti.Manifold.Orientation.formCurrent`). -/
def formCurrentSection (o : Manifold.Orientation I M (Fin (j + l))) (η : RoughForm I M ℝ j)
    (x : M) : (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] DensityBundle I M x :=
  haveI := o.fact_finrank_tangentSpace x
  LinearMap.toContinuousLinearMap
    { toFun := fun ζ ↦ LinearEquiv.cast (R := ℝ) (M := fun q ↦ Density (TangentSpace I x) q)
        (o.card_eq.symm.trans (Fintype.card_fin _)).symm
        ((ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (η x) ζ).toAlternatingMap.toDensity
            (o.orientationAt x))
      map_add' := fun ζ ζ' ↦ by
        rw [ContinuousAlternatingMap.pairedWedge_add_right,
          ContinuousAlternatingMap.toAlternatingMap_add, AlternatingMap.toDensity_add, map_add]
      map_smul' := fun c ζ ↦ by
        rw [ContinuousAlternatingMap.pairedWedge_smul_right,
          ContinuousAlternatingMap.toAlternatingMap_smul, AlternatingMap.toDensity_smul, map_smul,
          RingHom.id_apply] }

/-- The value of the density-valued `l`-vector field of a `j`-form on an `l`-covector `ζ`. -/
theorem formCurrentSection_apply (o : Manifold.Orientation I M (Fin (j + l)))
    (η : RoughForm I M ℝ j) (x : M) (ζ : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) :
    o.formCurrentSection η x ζ = LinearEquiv.cast (R := ℝ)
      (M := fun q ↦ Density (TangentSpace I x) q) (o.card_eq.symm.trans (Fintype.card_fin _)).symm
      (haveI := o.fact_finrank_tangentSpace x;
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (η x) ζ).toAlternatingMap.toDensity
            (o.orientationAt x)) :=
  (rfl)

/-- Pairing the density-valued `l`-vector field of a `j`-form `η` with an `l`-form `ψ` gives the
density of the top form `η ∧ ψ`, cast to the dimension of the model space. -/
theorem formCurrentSection_apply_eq_toDensity_wedge (o : Manifold.Orientation I M (Fin (j + l)))
    (η : RoughForm I M ℝ j) (ψ : RoughForm I M ℝ l) (x : M) :
    o.formCurrentSection η x (ψ x) = LinearEquiv.cast (R := ℝ)
      (M := fun q ↦ Density (TangentSpace I x) q) (o.card_eq.symm.trans (Fintype.card_fin _)).symm
      ((η.wedge ψ).toDensity o x) := by
  rw [formCurrentSection_apply]
  congr 1
  have := o.fact_finrank_tangentSpace x
  apply (finBasisOfFinrankEq ℝ (TangentSpace I x) Fact.out).density_ext
  rw [RoughForm.toDensity_apply_basis, AlternatingMap.toDensity_apply_basis, RoughForm.wedge_def,
    RoughForm.wedgeWith_apply', ContinuousAlternatingMap.coe_toAlternatingMap]

/-- The density-valued `l`-vector field of the zero form is zero. -/
@[simp]
theorem formCurrentSection_zero (o : Manifold.Orientation I M (Fin (j + l))) :
    o.formCurrentSection (0 : RoughForm I M ℝ j) = fun _ ↦ 0 := by
  funext x
  ext1 ζ
  have := o.fact_finrank_tangentSpace x
  rw [formCurrentSection_apply, Pi.zero_apply, ContinuousAlternatingMap.pairedWedge_zero_left,
    ContinuousAlternatingMap.toAlternatingMap_zero, AlternatingMap.toDensity_zero, map_zero,
    zero_apply]

/-- The density-valued `l`-vector field is additive in the form. -/
theorem formCurrentSection_add (o : Manifold.Orientation I M (Fin (j + l)))
    (η η' : RoughForm I M ℝ j) :
    o.formCurrentSection (η + η') =
      fun x ↦ o.formCurrentSection η x + o.formCurrentSection η' x := by
  ext x ζ
  simp only [add_apply, formCurrentSection_apply, Pi.add_apply,
    ContinuousAlternatingMap.pairedWedge_add_left, ContinuousAlternatingMap.toAlternatingMap_add,
    AlternatingMap.toDensity_add, map_add]

/-- The density-valued `l`-vector field is homogeneous in the form. -/
theorem formCurrentSection_smul (o : Manifold.Orientation I M (Fin (j + l))) (c : ℝ)
    (η : RoughForm I M ℝ j) : o.formCurrentSection (c • η) = c • o.formCurrentSection η := by
  ext x ζ
  simp only [Pi.smul_apply, smul_apply, formCurrentSection_apply,
    ContinuousAlternatingMap.pairedWedge_smul_left, ContinuousAlternatingMap.toAlternatingMap_smul,
    AlternatingMap.toDensity_smul, map_smul]

end IsManifold

variable [IsManifold I ∞ M]

/-- In a preferred chart, the density-valued `l`-vector field of a `j`-form `η` pairs a model
`l`-covector `a` with the coefficient of `η ∧ a` read in the chart, up to the sign of the chart
relative to the orientation. -/
private theorem localRep_formCurrentSection_apply
    (L : Manifold.OrientationLift I M (Fin (j + l))) (η : RoughForm I M ℝ j) (α : M) {y : E}
    (hy : y ∈ (extChartAt I α).target) (a : E [⋀^Fin l]→L[ℝ] ℝ) :
    FirstJetBundle.localRep I ((E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ)
        ((Manifold.Orientation.mk L).formCurrentSection η) α y a =
      (L.modelOrientation.signBasis ((finBasis ℝ E).reindex
          (finCongr ((Manifold.Orientation.mk L).card_eq.symm.trans (Fintype.card_fin _)))) : ℝ) *
        (L.signAt α ((extChartAt I α).symm y) : ℝ) *
          ContinuousAlternatingMap.wedge (η.inChartAt α y) a ((finBasis ℝ E).reindex
            (finCongr ((Manifold.Orientation.mk L).card_eq.symm.trans (Fintype.card_fin _)))) := by
  set o := Manifold.Orientation.mk L
  have hm : finrank ℝ E = j + l := o.card_eq.symm.trans (Fintype.card_fin _)
  -- The form of degree `l` whose reading in the chart at `α` is the constant `a`.
  let ψ : RoughForm I M ℝ l := fun x ↦ (trivializationAt (E [⋀^Fin l]→L[ℝ] ℝ)
    (fun x ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) α).symm x a
  have hx : (extChartAt I α).symm y ∈ (trivializationAt (E [⋀^Fin l]→L[ℝ] ℝ)
      (fun x ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) α).baseSet := by
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet,
      TangentBundle.trivializationAt_baseSet]
    refine ⟨?_, by simp⟩
    simpa only [extChartAt_source] using (extChartAt I α).map_target hy
  have hψ : ψ.inChartAt α y = a := by
    rw [RoughForm.inChartAt_eq_trivializationAt _ α hy]
    exact congrArg Prod.snd (Trivialization.apply_mk_symm _ hx a)
  have hpair := RoughDensity.inChartAt_pairing (G := E [⋀^Fin l]→L[ℝ] ℝ)
    (o.formCurrentSection η) ψ α hy hx
  rw [Trivialization.apply_mk_symm _ hx a] at hpair
  rw [FirstJetBundle.localRep_apply, ← hpair]
  simp_rw [formCurrentSection_apply_eq_toDensity_wedge]
  rw [RoughDensity.inChartAt_cast hm.symm, RoughDensity.inChartAt_toDensity,
    RoughForm.signedInChartAt_apply, dite_eq_left hy, RoughForm.wedge_def,
    RoughForm.inChartAt_wedgeWith, hψ, ContinuousAlternatingMap.wedge_def, mul_assoc]

/-- **Continuous forms give locally integrable fields.** The density-valued `l`-vector field of a
continuous `j`-form is locally integrable: in each preferred chart its reading is continuous on
the chart target. -/
theorem locallyIntegrableSection_formCurrentSection [MeasurableSpace E] [BorelSpace E]
    (o : Manifold.Orientation I M (Fin (j + l))) {η : RoughForm I M ℝ j}
    (hη : IsSmoothForm I 0 η) :
    LocallyIntegrableSection I ((E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) (o.formCurrentSection η) := by
  obtain ⟨L, rfl⟩ := o.exists_lift
  refine locallyIntegrableSection_def.2 fun α ↦ ?_
  refine ContinuousOn.locallyIntegrableOn ?_ ((isChartMeasurable_def _).1
    ((trivializationAt ((E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) _ α).open_baseSet.isChartMeasurable
      (I := I)) α)
  refine (continuousOn_clm_apply.2 fun a ↦ ?_).mono inter_subset_left
  set b := (finBasis ℝ E).reindex
    (finCongr ((Manifold.Orientation.mk L).card_eq.symm.trans (Fintype.card_fin (j + l))))
  -- The sign of the chart is continuous on the chart target.
  have hsign : ContinuousOn (fun y ↦ (L.signAt α ((extChartAt I α).symm y) : ℝ))
      (extChartAt I α).target := by
    refine ((continuous_of_discreteTopology.comp Units.continuous_val).comp_continuousOn
      (L.continuousOn_signAt α)).comp (continuousOn_extChartAt_symm α) fun y hy ↦ ?_
    simpa only [extChartAt_source] using (extChartAt I α).map_target hy
  have hcont : ContinuousOn (fun y ↦ (L.modelOrientation.signBasis b : ℝ) *
      (L.signAt α ((extChartAt I α).symm y) : ℝ) *
        ContinuousAlternatingMap.wedge (η.inChartAt α y) a b) (extChartAt I α).target := by
    refine (continuousOn_const.mul hsign).mul ?_
    simpa only [Function.comp_def, ContinuousAlternatingMap.wedgeApplyCLM_apply] using
      (ContinuousAlternatingMap.wedgeApplyCLM (⇑b) a).continuous.comp_continuousOn
        (hη.continuousOn_inChartAt α)
  exact hcont.congr fun y hy ↦ localRep_formCurrentSection_apply L η α hy a

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]

/-- The **current of a form** `[η]` on a manifold `M` oriented by `o`: for a `j`-form `η` on `M` of
dimension `j + l`, the `l`-current `ζ ↦ ∫_M η ∧ ζ` on test `l`-forms. It is the distributional
section of the density-valued `l`-vector field `TauCeti.Manifold.Orientation.formCurrentSection`,
and is zero when that field is not locally integrable. -/
def formCurrent (o : Manifold.Orientation I M (Fin (j + l))) (η : RoughForm I M ℝ j) :
    Current I M l :=
  BundleDistribution.ofSection I ((E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) (o.formCurrentSection η)

/-- The current of a form whose density-valued `l`-vector field is locally integrable, evaluated on
a test `l`-form `s`, is the integral of the top form `η ∧ s`. -/
theorem formCurrent_apply_of_locallyIntegrableSection (o : Manifold.Orientation I M (Fin (j + l)))
    {η : RoughForm I M ℝ j}
    (hη : LocallyIntegrableSection I ((E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) (o.formCurrentSection η))
    (s : TestForm I M l) :
    o.formCurrent η s = integralTopForm o (η.wedge (TestForm.formEquiv s)) := by
  rw [formCurrent, BundleDistribution.ofSection_apply hη, integralTopForm_eq_integralDensity,
    ← integralDensity_cast (o.card_eq.symm.trans (Fintype.card_fin _)).symm]
  congr 1
  funext x
  rw [← formCurrentSection_apply_eq_toDensity_wedge]
  exact (TestForm.apply_formEquiv_apply s x _).symm

/-- **The current of a continuous form.** For a continuous `j`-form `η` on a manifold of dimension
`j + l` oriented by `o`, the current `[η]` evaluated on a test `l`-form `s` is the integral
`∫_M η ∧ s` of the compactly supported continuous top form `η ∧ s`. -/
theorem formCurrent_apply (o : Manifold.Orientation I M (Fin (j + l))) {η : RoughForm I M ℝ j}
    (hη : IsSmoothForm I 0 η) (s : TestForm I M l) :
    o.formCurrent η s = integralTopForm o (η.wedge (TestForm.formEquiv s)) :=
  o.formCurrent_apply_of_locallyIntegrableSection
    (o.locallyIntegrableSection_formCurrentSection hη) s

/-- The current of the zero form is zero. -/
@[simp]
theorem formCurrent_zero (o : Manifold.Orientation I M (Fin (j + l))) :
    o.formCurrent (0 : RoughForm I M ℝ j) = 0 := by
  rw [formCurrent, formCurrentSection_zero]
  exact BundleDistribution.ofSection_zero

/-- The current of a sum of continuous forms is the sum of their currents. -/
theorem formCurrent_add (o : Manifold.Orientation I M (Fin (j + l))) {η η' : RoughForm I M ℝ j}
    (hη : IsSmoothForm I 0 η) (hη' : IsSmoothForm I 0 η') :
    o.formCurrent (η + η') = o.formCurrent η + o.formCurrent η' := by
  rw [formCurrent, formCurrentSection_add]
  exact BundleDistribution.ofSection_add (o.locallyIntegrableSection_formCurrentSection hη)
    (o.locallyIntegrableSection_formCurrentSection hη')

/-- The current of a constant multiple of a form is the multiple of its current. -/
@[simp]
theorem formCurrent_smul (o : Manifold.Orientation I M (Fin (j + l))) (c : ℝ)
    (η : RoughForm I M ℝ j) : o.formCurrent (c • η) = c • o.formCurrent η := by
  rw [formCurrent, formCurrentSection_smul]
  exact BundleDistribution.ofSection_smul _ c

/-- The current of the negative of a form is the negative of its current. -/
@[simp]
theorem formCurrent_neg (o : Manifold.Orientation I M (Fin (j + l))) (η : RoughForm I M ℝ j) :
    o.formCurrent (-η) = -o.formCurrent η := by
  rw [← neg_one_smul ℝ η, formCurrent_smul, neg_one_smul]

/-- **Stokes' theorem for the current of a form.** On a boundaryless manifold of dimension
`j + (k + 1)` oriented by `o`, the boundary of the current of a `C¹` `j`-form `η` is, up to the sign
`(-1) ^ (j + 1)`, the current of its exterior derivative: `[η] (d s) = ∫ η ∧ ds =
(-1) ^ (j + 1) ∫ dη ∧ s` for every test form `s`. The current of the `(j + 1)`-form `dη` uses the
orientation `o` with its index reassociated. -/
theorem boundaryCLM_formCurrent {k : ℕ} (o : Manifold.Orientation I M (Fin (j + (k + 1))))
    {η : RoughForm I M ℝ j} (hη : IsSmoothForm I 1 η) :
    Current.boundaryCLM (o.formCurrent η) = (-1 : ℝ) ^ (j + 1) •
      (o.reindex (finCongr (show j + (k + 1) = j + 1 + k by omega))).formCurrent
        (mextDeriv η) := by
  ext s
  have hs : IsSmoothForm I ∞ ⇑(TestForm.formEquiv s) :=
    (isSmoothForm_def _ _).2 (TestForm.formEquiv s).contMDiff
  rw [Current.boundaryCLM_apply, smul_apply, smul_eq_mul, o.formCurrent_apply (hη.of_le (by simp)),
    formCurrent_apply _ hη.continuous_mextDeriv, TestForm.coe_formEquiv_extDerivCLM]
  exact integralTopForm_wedge_mextDeriv o hη (hs.of_le (by simp))
    (TestForm.formEquiv s).isCompact_tsupport

/-- **The current of a closed form is closed.** On a boundaryless manifold, the current of a
closed `C¹` form has zero boundary. -/
theorem boundaryCLM_formCurrent_of_mextDeriv_eq_zero {k : ℕ}
    (o : Manifold.Orientation I M (Fin (j + (k + 1)))) {η : RoughForm I M ℝ j}
    (hη : IsSmoothForm I 1 η) (hdη : mextDeriv η = 0) :
    Current.boundaryCLM (o.formCurrent η) = 0 := by
  rw [boundaryCLM_formCurrent o hη, hdη, formCurrent_zero, smul_zero]

end Manifold.Orientation

end TauCeti
