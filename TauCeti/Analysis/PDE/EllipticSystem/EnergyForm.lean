/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The energy form of a divergence-form system

The components of a Sobolev map are scalar Sobolev functions on a common open set.
`TauCeti.PDE.gradMatrix` indexes their weak derivatives by pairs `(i, α)` of a component
and a coordinate. This lets a single matrix act on all derivatives, including couplings
between different components.

`TauCeti.PDE.systemEnergyForm_eq_sum_energyFormH1` reduces the resulting weak form to
scalar energy forms, one for each ordered pair of components. In particular, identities
for scalar coefficients apply separately to each block, even when the full coefficient
matrix has no symmetry. The same decomposition gives the continuous bilinear map
`TauCeti.PDE.systemEnergyFormL` from the scalar `TauCeti.PDE.energyFormH1L`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory TopologicalSpace Matrix
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The gradient matrix of a Sobolev map, with entries `∂_α uⁱ`. -/
def gradMatrix (u : κ → W1p μ Ω p) (x : EuclideanSpace ℝ ι) : κ × ι → ℝ :=
  fun q ↦ W1p.gradient (u q.1) x q.2

/-- An entry of the gradient matrix is a coordinate of the scalar weak gradient. -/
@[simp]
theorem gradMatrix_apply (u : κ → W1p μ Ω p) (x : EuclideanSpace ℝ ι) (q : κ × ι) :
    gradMatrix u x q = W1p.gradient (u q.1) x q.2 :=
  (rfl)

/-- The vector of values of the components of a Sobolev map. -/
def valueVec (u : κ → W1p μ Ω p) (x : EuclideanSpace ℝ ι) : κ → ℝ :=
  fun i ↦ W1p.value (u i) x

/-- A coordinate of the value vector is the value of the corresponding component. -/
@[simp]
theorem valueVec_apply (u : κ → W1p μ Ω p) (x : EuclideanSpace ℝ ι) (i : κ) :
    valueVec u x i = W1p.value (u i) x :=
  (rfl)

variable [Fintype κ]

/-- The weak gradient matrix belongs to `Lᵖ` as a field of arrays. -/
theorem memLp_gradMatrix (u : κ → W1p μ Ω p) : MemLp (gradMatrix u) p (μ.restrict Ω) :=
  MemLp.of_eval fun q ↦ by
    simp only [gradMatrix_apply]
    exact (Lp.memLp (W1p.gradient (u q.1))).eval_piLp q.2

/-- The value vector belongs to `Lᵖ`. -/
theorem memLp_valueVec (u : κ → W1p μ Ω p) : MemLp (valueVec u) p (μ.restrict Ω) :=
  MemLp.of_eval fun i ↦ by
    simp only [valueVec_apply]
    exact Lp.memLp _

variable (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
  (b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ) (c : EuclideanSpace ℝ ι → Matrix κ κ ℝ)

/-- The weak form of `-div(A ∇u) + b ∇u + c u`, tested against `v`. The trial component
indexes the columns of all three coefficient matrices, the test component their rows. -/
def systemEnergyForm (u v : κ → W1p μ Ω 2) : ℝ :=
  ∫ x in Ω, (gradMatrix v x ⬝ᵥ (A x *ᵥ gradMatrix u x) +
    valueVec v x ⬝ᵥ (b x *ᵥ gradMatrix u x) + valueVec v x ⬝ᵥ (c x *ᵥ valueVec u x)) ∂μ

/-- Integral formula for the system energy form. -/
theorem systemEnergyForm_def (u v : κ → W1p μ Ω 2) :
    systemEnergyForm A b c u v =
      ∫ x in Ω, (gradMatrix v x ⬝ᵥ (A x *ᵥ gradMatrix u x) +
        valueVec v x ⬝ᵥ (b x *ᵥ gradMatrix u x) + valueVec v x ⬝ᵥ (c x *ᵥ valueVec u x)) ∂μ :=
  (rfl)

/-- The energy density is the sum of the scalar densities indexed by the test and trial
components, in that order. -/
theorem systemEnergyForm_integrand_eq_sum {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : κ → W1p μ Ω p) (v : κ → W1p μ Ω q) (x : EuclideanSpace ℝ ι) :
    gradMatrix v x ⬝ᵥ (A x *ᵥ gradMatrix u x) + valueVec v x ⬝ᵥ (b x *ᵥ gradMatrix u x) +
        valueVec v x ⬝ᵥ (c x *ᵥ valueVec u x) =
      ∑ i, ∑ j, energyIntegrand ((A x).submatrix (Prod.mk i) (Prod.mk j))
        (WithLp.toLp 2 fun β ↦ b x i (j, β)) (c x i j) (jetField (u j) x) (jetField (v i) x) := by
  simp only [energyIntegrand_apply, matrixBilinearForm_apply, driftForm_apply, massForm_apply,
    jetField_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mulVec,
    Fintype.sum_prod_type, submatrix_apply, gradMatrix_apply, valueVec_apply,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mul_comm, mul_comm (b x _ _)]
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mul_comm]

variable {A b c}

/-- The form is independent of the choice of representatives for its coefficient fields. -/
theorem systemEnergyForm_congr_ae
    {A' : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ}
    {b' : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ} {c' : EuclideanSpace ℝ ι → Matrix κ κ ℝ}
    (hA : A =ᵐ[μ.restrict Ω] A') (hb : b =ᵐ[μ.restrict Ω] b') (hc : c =ᵐ[μ.restrict Ω] c')
    (u v : κ → W1p μ Ω 2) :
    systemEnergyForm A b c u v = systemEnergyForm A' b' c' u v := by
  rw [systemEnergyForm_def, systemEnergyForm_def]
  refine integral_congr_ae ?_
  filter_upwards [hA, hb, hc] with x hx hy hz
  rw [hx, hy, hz]

omit [μ.IsAddHaarMeasure] [Fintype κ] in
private theorem memLp_block_energyIntegrand
    (hA : ∀ r s, MemLp (fun x ↦ A x r s) ⊤ (μ.restrict Ω))
    (hb : ∀ i s, MemLp (fun x ↦ b x i s) ⊤ (μ.restrict Ω))
    (hc : ∀ i j, MemLp (fun x ↦ c x i j) ⊤ (μ.restrict Ω)) (i j : κ) :
    MemLp (fun x ↦ energyIntegrand ((A x).submatrix (Prod.mk i) (Prod.mk j))
      (WithLp.toLp 2 fun β ↦ b x i (j, β)) (c x i j)) ⊤ (μ.restrict Ω) :=
  memLp_energyIntegrand_of_forall_memLp_top
    (aemeasurable_pi_iff.2 fun α ↦ aemeasurable_pi_iff.2 fun β ↦
      (hA (i, α) (j, β)).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (fun α β ↦ hA (i, α) (j, β)) (MemLp.of_eval_piLp fun β ↦ hb i (j, β)) (hc i j)

/-- Entrywise essentially bounded coefficients give an integrable energy density. -/
theorem integrable_systemEnergyForm_integrand
    (hA : ∀ r s, MemLp (fun x ↦ A x r s) ⊤ (μ.restrict Ω))
    (hb : ∀ i s, MemLp (fun x ↦ b x i s) ⊤ (μ.restrict Ω))
    (hc : ∀ i j, MemLp (fun x ↦ c x i j) ⊤ (μ.restrict Ω)) (u v : κ → W1p μ Ω 2) :
    Integrable (fun x ↦ gradMatrix v x ⬝ᵥ (A x *ᵥ gradMatrix u x) +
      valueVec v x ⬝ᵥ (b x *ᵥ gradMatrix u x) + valueVec v x ⬝ᵥ (c x *ᵥ valueVec u x))
      (μ.restrict Ω) := by
  simp_rw [systemEnergyForm_integrand_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_energyIntegrand_jetField (memLp_block_energyIntegrand hA hb hc i j) (u j) (v i)

/-- The system form is the sum of the scalar forms of its coefficient blocks. -/
theorem systemEnergyForm_eq_sum_energyFormH1
    (hA : ∀ r s, MemLp (fun x ↦ A x r s) ⊤ (μ.restrict Ω))
    (hb : ∀ i s, MemLp (fun x ↦ b x i s) ⊤ (μ.restrict Ω))
    (hc : ∀ i j, MemLp (fun x ↦ c x i j) ⊤ (μ.restrict Ω)) (u v : κ → W1p μ Ω 2) :
    systemEnergyForm A b c u v =
      ∑ i, ∑ j, energyFormH1 (fun x ↦ (A x).submatrix (Prod.mk i) (Prod.mk j))
        (fun x ↦ WithLp.toLp 2 fun β ↦ b x i (j, β)) (fun x ↦ c x i j) (u j) (v i) := by
  have hint i j := integrable_energyIntegrand_jetField
    (memLp_block_energyIntegrand hA hb hc i j) (u j) (v i)
  simp_rw [systemEnergyForm_def, systemEnergyForm_integrand_eq_sum, energyFormH1_def]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j

/-- The system form bundled as a continuous bilinear map on families of `H¹` functions. -/
def systemEnergyFormL
    (hA : ∀ r s, MemLp (fun x ↦ A x r s) ⊤ (μ.restrict Ω))
    (hb : ∀ i s, MemLp (fun x ↦ b x i s) ⊤ (μ.restrict Ω))
    (hc : ∀ i j, MemLp (fun x ↦ c x i j) ⊤ (μ.restrict Ω)) :
    (κ → W1p μ Ω 2) →L[ℝ] (κ → W1p μ Ω 2) →L[ℝ] ℝ :=
  -- Cache the product instances for elaboration of the nested sum of bilinear maps.
  letI : NormedAddCommGroup (κ → W1p μ Ω 2) := inferInstance
  letI : NormedSpace ℝ (κ → W1p μ Ω 2) := inferInstance
  ∑ i, ∑ j, (energyFormH1L (memLp_block_energyIntegrand hA hb hc i j)).bilinearComp
    (ContinuousLinearMap.proj j) (ContinuousLinearMap.proj i)

/-- Evaluation of the bundled system form. -/
@[simp]
theorem systemEnergyFormL_apply
    (hA : ∀ r s, MemLp (fun x ↦ A x r s) ⊤ (μ.restrict Ω))
    (hb : ∀ i s, MemLp (fun x ↦ b x i s) ⊤ (μ.restrict Ω))
    (hc : ∀ i j, MemLp (fun x ↦ c x i j) ⊤ (μ.restrict Ω)) (u v : κ → W1p μ Ω 2) :
    systemEnergyFormL hA hb hc u v = systemEnergyForm A b c u v := by
  simp only [systemEnergyFormL, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.proj_apply, energyFormH1L_apply,
    systemEnergyForm_eq_sum_energyFormH1 hA hb hc]

end TauCeti.PDE
