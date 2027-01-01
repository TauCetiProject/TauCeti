/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.ScalarField.Stress
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Einstein
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

/-!
# The Einstein–scalar field system

Let `g` be a metric with connection `∇`, `κ` a coupling constant and `V : ℝ → ℝ` a smooth
potential. A smooth function `φ` solves the *Einstein–scalar field system* if

* `G = κ T_V(φ)`, where `T_V(φ) = dφ ⊗ dφ - (½ g⁻¹(dφ, dφ) + V(φ)) g` is the stress–energy tensor;
* `∇^μ ∇_μ φ = V'(φ)`, the wave equation.

The usual Einstein–scalar field system is the case of a Lorentzian metric and its Levi-Civita
connection. Like `IsVacuumEinstein`, the definition makes sense for every nondegenerate metric and
every smooth connection, and no result here uses the signature.

In dimension `d ≠ 2` the metric equation is `Ric = κ (dφ ⊗ dφ + (2 V(φ) / (d - 2)) g)`. For the
Levi-Civita connection and `κ ≠ 0`, the contracted Bianchi identity shows that the metric equation
implies the wave equation on the closure of the set where `dφ ≠ 0`. The wave equation is a condition
of its own where `φ` is locally constant: a constant field `a` solves the metric equation as soon as
`G + κ V(a) g = 0`, but it solves the system only if also `V'(a) = 0`.

## Main definitions and results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsEinsteinScalarField`: the Einstein–scalar field system.
* `einsteinTensor_eq_smul_scalarFieldStress_iff`, `isEinsteinScalarField_iff_ricciTensor_eq`: the
  trace form.
* `IsEinsteinScalarField.scalarCurvature_eq`: the scalar curvature of a solution.
* `IsLeviCivitaConnection.laplacian_eq_deriv_of_mem_closure` and
  `IsLeviCivitaConnection.isEinsteinScalarField_of_dense`: for the Levi-Civita connection and
  `κ ≠ 0`, the wave equation follows from the metric equation where `dφ ≠ 0`.
* `isEinsteinScalarField_const_iff`: constant fields are vacuum solutions with cosmological
  constant `κ V(a)` at critical points `a` of `V`.
* `isEinsteinScalarField_add_const_potential_iff`: adding a constant `c` to the potential is adding
  a cosmological constant `κ c`.
* `isEinsteinScalarField_const_potential_iff`: a constant potential `c` is a cosmological constant
  `κ c` with a massless field.
* `isEinsteinScalarField_const_smul_iff`: the scaling of the field.

## References

* X. An, *Naked singularity censoring with anisotropic apparent horizon*, Ann. of Math. 201 (2025),
  775–908, [arXiv:2401.02003](https://arxiv.org/abs/2401.02003), (1.1) and §2.2, for `V = 0`.
-/

public section

open Bundle Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {κ : ℝ} {V : ℝ → ℝ} {φ : M → ℝ} {x : M}

/-- The **Einstein–scalar field system** with coupling `κ` and potential `V`, for a metric `g` with
a smooth connection and a scalar field `φ`: the field is smooth, the Einstein tensor is
`κ (dφ ⊗ dφ - (½ g⁻¹(dφ, dφ) + V(φ)) g)`, and `∇^μ ∇_μ φ = V'(φ)`. For the usual system, `g` is
Lorentzian, the connection is its Levi-Civita connection, `κ` is positive and `V` is smooth. -/
structure IsEinsteinScalarField (κ : ℝ) (V : ℝ → ℝ) (φ : M → ℝ) : Prop where
  /-- The scalar field is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ φ
  /-- The metric equation `G = κ T_V(φ)`. -/
  einsteinTensor_eq (x : M) :
    g.einsteinTensor cov x = κ • (g.scalarFieldStress V φ x).toBilinForm
  /-- The wave equation `∇^μ ∇_μ φ = V'(φ)`. -/
  laplacian_eq (x : M) : g.laplacian cov φ x = deriv V (φ x)

/-! ### The trace form -/

/-- **The trace form of the metric equation.** In dimension `d ≠ 2`, the equation `G = κ T_V(φ)` at
a point is `Ric = κ (dφ ⊗ dφ + (2 V(φ) / (d - 2)) g)`. -/
theorem einsteinTensor_eq_smul_scalarFieldStress_iff (hd : finrank ℝ E ≠ 2) (κ : ℝ) (V : ℝ → ℝ)
    (φ : M → ℝ) (x : M) :
    g.einsteinTensor cov x = κ • (g.scalarFieldStress V φ x).toBilinForm ↔
      cov.ricciTensor x = κ • ((mvfderiv I φ x).smulRight (mvfderiv I φ x) +
        (2 * V (φ x) / (finrank ℝ E - 2)) • g x).toBilinForm := by
  have hd' : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd)
  rw [g.einsteinTensor_eq_iff cov hd, map_smul, traceOf_scalarFieldStress, smul_eq_mul]
  refine Eq.congr_right ?_
  ext v w
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
    scalarFieldStress_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  field_simp
  ring

/-- In dimension `d ≠ 2`, the Einstein–scalar field system is
`Ric = κ (dφ ⊗ dφ + (2 V(φ) / (d - 2)) g)` and `∇^μ ∇_μ φ = V'(φ)`. -/
theorem isEinsteinScalarField_iff_ricciTensor_eq (hd : finrank ℝ E ≠ 2) :
    g.IsEinsteinScalarField cov κ V φ ↔ ContMDiff I 𝓘(ℝ) ∞ φ ∧
      (∀ x, cov.ricciTensor x = κ • ((mvfderiv I φ x).smulRight (mvfderiv I φ x) +
        (2 * V (φ x) / (finrank ℝ E - 2)) • g x).toBilinForm) ∧
      ∀ x, g.laplacian cov φ x = deriv V (φ x) := by
  simp only [← g.einsteinTensor_eq_smul_scalarFieldStress_iff cov hd]
  exact ⟨fun h ↦ ⟨h.contMDiff, h.einsteinTensor_eq, h.laplacian_eq⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

variable {g cov}

/-- In dimension `d ≠ 2`, the metric equation `G = κ T_V(φ)` at a point gives the scalar curvature
`S = κ (g⁻¹(dφ, dφ) + 2 d V(φ) / (d - 2))` there. -/
theorem scalarCurvature_eq_of_einsteinTensor_eq_smul_scalarFieldStress (hd : finrank ℝ E ≠ 2)
    (h : g.einsteinTensor cov x = κ • (g.scalarFieldStress V φ x).toBilinForm) :
    g.scalarCurvature cov x = κ * (g x (g.gradient φ x) (g.gradient φ x) +
      2 * finrank ℝ E * V (φ x) / (finrank ℝ E - 2)) := by
  have hd' : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hd)
  rw [g.scalarCurvature_eq_of_einsteinTensor_eq cov hd h, map_smul, traceOf_scalarFieldStress,
    smul_eq_mul]
  field_simp
  ring

/-- In dimension `d ≠ 2`, a solution of the Einstein–scalar field system has scalar curvature
`S = κ (g⁻¹(dφ, dφ) + 2 d V(φ) / (d - 2))`. -/
theorem IsEinsteinScalarField.scalarCurvature_eq (h : g.IsEinsteinScalarField cov κ V φ)
    (hd : finrank ℝ E ≠ 2) (x : M) :
    g.scalarCurvature cov x = κ * (g x (g.gradient φ x) (g.gradient φ x) +
      2 * finrank ℝ E * V (φ x) / (finrank ℝ E - 2)) :=
  scalarCurvature_eq_of_einsteinTensor_eq_smul_scalarFieldStress hd (h.einsteinTensor_eq x)

/-! ### The wave equation as a consequence of the metric equation -/

/-- For the Levi-Civita connection, if the metric equation `G = κ T_V(φ)` with `κ ≠ 0` holds near a
point where `dφ ≠ 0`, then the wave equation `∇^μ ∇_μ φ = V'(φ)` holds at that point, by the
contracted Bianchi identity. -/
theorem IsLeviCivitaConnection.laplacian_eq_deriv_of_mvfderiv_ne_zero
    (h : g.IsLeviCivitaConnection cov) (hk : 2 ≤ k) (hκ : κ ≠ 0)
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hV : DifferentiableAt ℝ V (φ x))
    (hG : ∀ᶠ y in 𝓝 x, g.einsteinTensor cov y = κ • (g.scalarFieldStress V φ y).toBilinForm)
    (hx : mvfderiv I φ x ≠ 0) : g.laplacian cov φ x = deriv V (φ x) := by
  have hdiv : g.divergenceBilinearTensor cov (κ • g.scalarFieldStress V φ) x = 0 := by
    rw [← h.isMetricCompatible.divergenceBilinearTensor_einsteinTensor hk h.torsion x]
    refine g.divergenceBilinearTensor_congr_of_eventuallyEq cov (hG.mono fun y hy ↦ ?_)
    ext v w
    simp [hy]
  rw [divergenceBilinearTensor_const_smul,
    h.divergenceBilinearTensor_scalarFieldStress (one_le_two.trans hk) hφ hV] at hdiv
  exact sub_eq_zero.1 ((smul_eq_zero.1 ((smul_eq_zero.1 hdiv).resolve_left hκ)).resolve_right hx)

/-- **The metric equation implies the wave equation.** For the Levi-Civita connection and `κ ≠ 0`,
if the metric equation `G = κ T_V(φ)` holds near a point in the closure of the set where `dφ ≠ 0`,
then the wave equation `∇^μ ∇_μ φ = V'(φ)` holds at that point. -/
theorem IsLeviCivitaConnection.laplacian_eq_deriv_of_mem_closure
    (h : g.IsLeviCivitaConnection cov) (hk : 2 ≤ k) (hκ : κ ≠ 0)
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hV : ContDiff ℝ 1 V)
    (hG : ∀ᶠ y in 𝓝 x, g.einsteinTensor cov y = κ • (g.scalarFieldStress V φ y).toBilinForm)
    (hx : x ∈ closure {y | mvfderiv I φ y ≠ 0}) : g.laplacian cov φ x = deriv V (φ x) := by
  have : CovariantDerivative.ContMDiffCovariantDerivative cov 0 :=
    .of_le_of_contMDiffVectorBundle (n := ⊤) inferInstance (by simp)
  have hs : IsOpen {y | ContMDiffAt I 𝓘(ℝ) 2 φ y} := isOpen_setOfPred_contMDiffAt (by simp)
  have hL : ContinuousAt (g.laplacian cov φ) x :=
    (g.contMDiffOn_laplacian cov (n := 0) (by simpa using one_le_two.trans hk) hs fun y hy ↦ by
      simpa using ContMDiffAt.contMDiffWithinAt hy).continuousOn.continuousAt (hs.mem_nhds hφ)
  have hR : ContinuousAt (fun y ↦ deriv V (φ y)) x :=
    (hV.continuous_deriv le_rfl).continuousAt.comp hφ.continuousAt
  refine tendsto_nhds_unique_of_frequently_eq hL hR <| ((mem_closure_iff_frequently.1 hx)
    |>.and_eventually (hG.eventually_nhds.and (hs.mem_nhds hφ))).mono ?_
  exact fun y ⟨hy, hGy, hφy⟩ ↦ h.laplacian_eq_deriv_of_mvfderiv_ne_zero hk hκ hφy
    (hV.differentiable one_ne_zero _) hGy hy

/-- For the Levi-Civita connection, if `dφ ≠ 0` on a dense set, the metric equation `G = κ T_V(φ)`
with `κ ≠ 0` implies the whole Einstein–scalar field system. -/
theorem IsLeviCivitaConnection.isEinsteinScalarField_of_dense
    (h : g.IsLeviCivitaConnection cov) (hk : 2 ≤ k) (hκ : κ ≠ 0) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hV : ContDiff ℝ 1 V)
    (hG : ∀ y, g.einsteinTensor cov y = κ • (g.scalarFieldStress V φ y).toBilinForm)
    (hd : Dense {y | mvfderiv I φ y ≠ 0}) : g.IsEinsteinScalarField cov κ V φ :=
  ⟨hφ, hG, fun x ↦
    h.laplacian_eq_deriv_of_mem_closure hk hκ ((hφ x).of_le (by simp)) hV (.of_forall hG) (hd x)⟩

/-! ### Constant fields, constant potentials and scaling -/

/-- **Constant fields.** The constant field `a` solves the Einstein–scalar field system exactly when
`V'(a) = 0` and the metric solves the vacuum Einstein equations with cosmological constant
`κ V(a)`. -/
theorem isEinsteinScalarField_const_iff [Nonempty M] {a : ℝ} :
    g.IsEinsteinScalarField cov κ V (fun _ ↦ a) ↔
      deriv V a = 0 ∧ g.IsVacuumEinstein cov (κ * V a) := by
  have hG (x : M) :
      g.einsteinTensor cov x = κ • (g.scalarFieldStress V (fun _ ↦ a) x).toBilinForm ↔
        g.einsteinTensor cov x + (κ * V a) • (g x).toBilinForm = 0 := by
    rw [scalarFieldStress_const, ← sub_eq_zero]
    refine Eq.congr_left ?_
    ext v w
    simp
    ring
  rw [isVacuumEinstein_def]
  refine ⟨fun h ↦ ⟨?_, fun x ↦ (hG x).1 (h.einsteinTensor_eq x)⟩, fun h ↦
    ⟨contMDiff_const, fun x ↦ (hG x).2 (h.2 x), fun x ↦ by rw [laplacian_const, h.1]⟩⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  rw [← h.laplacian_eq x, laplacian_const]

/-- **Shifting the potential.** Adding a constant `c` to the potential `V` is the same as adding the
cosmological constant `Λ = κ c`: the Einstein–scalar field system for `V + c` is
`G + Λ g = κ T_V(φ)` and `∇^μ ∇_μ φ = V'(φ)`. -/
theorem isEinsteinScalarField_add_const_potential_iff {c : ℝ} :
    g.IsEinsteinScalarField cov κ (fun s ↦ V s + c) φ ↔ ContMDiff I 𝓘(ℝ) ∞ φ ∧
      (∀ x, g.einsteinTensor cov x + (κ * c) • (g x).toBilinForm =
        κ • (g.scalarFieldStress V φ x).toBilinForm) ∧
      ∀ x, g.laplacian cov φ x = deriv V (φ x) := by
  have hG (x : M) :
      g.einsteinTensor cov x = κ • (g.scalarFieldStress (fun s ↦ V s + c) φ x).toBilinForm ↔
        g.einsteinTensor cov x + (κ * c) • (g x).toBilinForm =
          κ • (g.scalarFieldStress V φ x).toBilinForm := by
    rw [scalarFieldStress_add_const_potential, ← sub_eq_zero, ← sub_eq_zero (a := _ + _)]
    refine Eq.congr_left ?_
    ext v w
    simp
    ring
  have hV (s : ℝ) : deriv (fun s ↦ V s + c) s = deriv V s := deriv_add_const c
  exact ⟨fun h ↦ ⟨h.contMDiff, fun x ↦ (hG x).1 (h.einsteinTensor_eq x),
      fun x ↦ (h.laplacian_eq x).trans (hV _)⟩,
    fun h ↦ ⟨h.1, fun x ↦ (hG x).2 (h.2.1 x), fun x ↦ (h.2.2 x).trans (hV _).symm⟩⟩

/-- **Constant potentials.** With the constant potential `c`, the Einstein–scalar field system is
`G + Λ g = κ (dφ ⊗ dφ - ½ g⁻¹(dφ, dφ) g)` and `∇^μ ∇_μ φ = 0`, for the cosmological constant
`Λ = κ c`. -/
theorem isEinsteinScalarField_const_potential_iff {c : ℝ} :
    g.IsEinsteinScalarField cov κ (fun _ ↦ c) φ ↔ ContMDiff I 𝓘(ℝ) ∞ φ ∧
      (∀ x, g.einsteinTensor cov x + (κ * c) • (g x).toBilinForm =
        κ • (g.scalarFieldStress 0 φ x).toBilinForm) ∧
      ∀ x, g.laplacian cov φ x = 0 := by
  simpa only [Pi.zero_apply, zero_add, deriv_zero] using
    isEinsteinScalarField_add_const_potential_iff (g := g) (cov := cov) (κ := κ) (V := 0) (φ := φ)
      (c := c)

/-- **Scaling the field.** For `c ≠ 0`, the field `c φ` solves the system with coupling `κ / c²` and
potential `s ↦ c² V(s / c)` exactly when `φ` solves it with coupling `κ` and potential `V`. -/
theorem isEinsteinScalarField_const_smul_iff (hk : 1 ≤ k) {c : ℝ} (hc : c ≠ 0) :
    g.IsEinsteinScalarField cov (κ / c ^ 2) (fun s ↦ c ^ 2 * V (s / c)) (c • φ) ↔
      g.IsEinsteinScalarField cov κ V φ := by
  have hT (x : M) : (κ / c ^ 2) •
      (g.scalarFieldStress (fun s ↦ c ^ 2 * V (s / c)) (c • φ) x).toBilinForm =
        κ • (g.scalarFieldStress V φ x).toBilinForm := by
    rw [scalarFieldStress_const_smul]
    ext v w
    simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_apply,
      smul_eq_mul]
    field_simp
  have hV (s : ℝ) : deriv (fun s ↦ c ^ 2 * V (s / c)) (c * s) = c * deriv V s := by
    simp only [div_eq_inv_mul, deriv_const_mul_field]
    rw [deriv_comp_mul_left, inv_mul_cancel_left₀ hc, smul_eq_mul]
    field_simp
  have hsmooth : ContMDiff I 𝓘(ℝ) ∞ (c • φ) ↔ ContMDiff I 𝓘(ℝ) ∞ φ :=
    forall_congr' fun _ ↦ contMDiffAt_const_smul_iff₀ hc
  have hwave (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) :
      g.laplacian cov (c • φ) x = deriv (fun s ↦ c ^ 2 * V (s / c)) ((c • φ) x) ↔
        g.laplacian cov φ x = deriv V (φ x) := by
    rw [g.laplacian_const_smul cov hk c ((hφ x).of_le (by simp)), Pi.smul_apply, smul_eq_mul, hV]
    exact mul_right_inj' hc
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hφ := hsmooth.1 h.contMDiff
    exact ⟨hφ, fun x ↦ (h.einsteinTensor_eq x).trans (hT x),
      fun x ↦ (hwave hφ x).1 (h.laplacian_eq x)⟩
  · exact ⟨hsmooth.2 h.contMDiff, fun x ↦ (h.einsteinTensor_eq x).trans (hT x).symm,
      fun x ↦ (hwave h.contMDiff x).2 (h.laplacian_eq x)⟩

end TauCeti.Manifold.ContMDiffNondegenerateMetric
