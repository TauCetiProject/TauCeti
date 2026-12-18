/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EllipticSystem.EnergyForm
public import TauCeti.Analysis.PDE.EllipticSystem.Legendre
public import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.EnergyForm.Antisymmetric
import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Basic
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Null Lagrangians for elliptic systems

Antisymmetry in the two spatial indices kills the symbol of a coefficient tensor
(`Matrix.systemSymbol_eq_zero_of_antisymm`). This file describes the effect on the weak
operator. Only the test map needs zero boundary values.

* A constant tensor with this antisymmetry contributes zero to the form on `H¹ × H¹₀`.
  In particular, the isotropic elasticity tensor gives the same weak form as the tensor
  with energy `μ |∇u|² + (λ + μ) (div u)²` (`TauCeti.PDE.systemEnergyForm_isotropicTensor`).
* For a tensor `T` with entries in `W^{1,∞}` the contribution is the first-order term
  with coefficients `-∑_α ∂_α T^{αβ}_{ij}`.

Each pair of components gives a scalar divergence-form operator. The scalar identity
`TauCeti.PDE.energyFormH1_eq_of_transpose_eq_neg` uses the row divergence of a locally
Lipschitz representative. Antisymmetry converts that divergence to the negative column
divergence of the weak coefficient field.
-/

public section

open MeasureTheory TopologicalSpace Matrix Filter TauCeti.MeasureTheory
open scoped ENNReal

namespace TauCeti.PDE

variable {ι κ : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

section Constant

variable [Fintype κ] {T : Matrix (κ × ι) (κ × ι) ℝ}

/-- A constant tensor antisymmetric in the spatial indices is a null Lagrangian
on `H¹ × H¹₀`. -/
theorem systemEnergyForm_const_eq_zero_of_antisymm
    (hT : ∀ i j α β, T (i, α) (j, β) = -T (i, β) (j, α))
    (u : κ → W1p μ Ω 2) (v : κ → W1p0 μ Ω 2) :
    systemEnergyForm (fun _ ↦ T) 0 0 u (fun i ↦ v i) = 0 := by
  rw [systemEnergyForm_eq_sum_energyFormH1 (A := fun _ ↦ T) (b := 0) (c := 0)
    (fun r s ↦ memLp_top_const (T r s)) (fun _ _ ↦ memLp_top_const 0)
    (fun _ _ ↦ memLp_top_const 0)]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have ht : (T.submatrix (Prod.mk i) (Prod.mk j))ᵀ = -T.submatrix (Prod.mk i) (Prod.mk j) :=
    Matrix.ext fun α β ↦ hT i j β α
  have h := energyFormH1_add_const_eq_of_transpose_eq_neg
    (memLp_energyIntegrand_const_zero_zero 0) ht (u j) (v i)
  simp only [Pi.zero_apply, Matrix.zero_apply, ← Pi.zero_def, WithLp.toLp_zero]
  simpa [energyFormH1_zero_zero_eq_setIntegral] using h

/-- Adding a constant tensor antisymmetric in the spatial indices leaves the system
form unchanged against zero-boundary test maps, including in the presence of lower-order
terms. No bounds on the original coefficients are needed since the added density is
integrable with zero integral. -/
theorem systemEnergyForm_add_const_eq_of_antisymm
    (A : EuclideanSpace ℝ ι → Matrix (κ × ι) (κ × ι) ℝ)
    (b : EuclideanSpace ℝ ι → Matrix κ (κ × ι) ℝ) (c : EuclideanSpace ℝ ι → Matrix κ κ ℝ)
    (hT : ∀ i j α β, T (i, α) (j, β) = -T (i, β) (j, α))
    (u : κ → W1p μ Ω 2) (v : κ → W1p0 μ Ω 2) :
    systemEnergyForm (fun x ↦ A x + T) b c u (fun i ↦ v i) =
      systemEnergyForm A b c u (fun i ↦ v i) := by
  let w : κ → W1p μ Ω 2 := fun i ↦ v i
  let f := fun x ↦ gradMatrix w x ⬝ᵥ (A x *ᵥ gradMatrix u x) +
    valueVec w x ⬝ᵥ (b x *ᵥ gradMatrix u x) + valueVec w x ⬝ᵥ (c x *ᵥ valueVec u x)
  let g := fun x ↦ gradMatrix w x ⬝ᵥ (T *ᵥ gradMatrix u x)
  have hg : Integrable g (μ.restrict Ω) := by
    simpa [g] using integrable_systemEnergyForm_integrand (A := fun _ ↦ T) (b := 0) (c := 0)
      (fun r s ↦ memLp_top_const (T r s)) (fun _ _ ↦ memLp_top_const 0)
      (fun _ _ ↦ memLp_top_const 0) u w
  have hz : ∫ x in Ω, g x ∂μ = 0 := by
    simpa [systemEnergyForm_def, g, w] using systemEnergyForm_const_eq_zero_of_antisymm hT u v
  rw [systemEnergyForm_def, systemEnergyForm_def]
  calc
    _ = ∫ x in Ω, (f x + g x) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [f, g, w, add_mulVec, dotProduct_add]
      abel
    _ = ∫ x in Ω, f x ∂μ := by
      by_cases hf : Integrable f (μ.restrict Ω)
      · rw [integral_add hf hg, hz, add_zero]
      · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf),
          integral_undef hf]

end Constant

section Variable

variable {T : Matrix (κ × ι) (κ × ι) (W1p μ Ω ∞)}

-- The precise representative restores pointwise antisymmetry on the open set,
-- even though the chosen representatives of the L∞ classes need only agree a.e.
private theorem transpose_block_preciseRepresentative
    (hT : ∀ i j α β, T (i, α) (j, β) = -T (i, β) (j, α))
    (i j : κ) (x : EuclideanSpace ℝ ι) (hx : x ∈ Ω) :
    (Matrix.of fun α β ↦ preciseRepresentative μ (W1p.value (T (i, α) (j, β))) x)ᵀ =
      -(Matrix.of fun α β ↦ preciseRepresentative μ (W1p.value (T (i, α) (j, β))) x) := by
  ext α β
  simp only [transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ Ω.isOpen
    (W1p.locallyLipschitzOn_preciseRepresentative (T (i, β) (j, α))).continuousOn
    (W1p.locallyLipschitzOn_preciseRepresentative (T (i, α) (j, β))).continuousOn.neg hx
  exact (W1p.ae_eq_preciseRepresentative _).symm.trans (by
    rw [hT i j β α]
    exact (W1p.value_neg_ae _).trans (W1p.ae_eq_preciseRepresentative _).neg)

/-- The symbol of a spatially antisymmetric `W^{1,∞}` tensor vanishes at every point of
the domain when the entries are evaluated using their precise representatives. -/
theorem systemSymbol_preciseRepresentative_eq_zero_of_antisymm
    (hT : ∀ i j α β, T (i, α) (j, β) = -T (i, β) (j, α))
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) (η : ι → ℝ) :
    (T.map fun t ↦ preciseRepresentative μ (W1p.value t) x).systemSymbol η = 0 := by
  refine systemSymbol_eq_zero_of_antisymm (fun i j α β ↦ ?_) η
  exact congrArg (fun M ↦ M β α) (transpose_block_preciseRepresentative hT i j x hx)

/-- The negative column divergence of each `W^{1,p}` coefficient block belongs to `Lᵖ`
entrywise. -/
theorem _root_.Matrix.memLp_neg_sum_gradient_block {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : Matrix (κ × ι) (κ × ι) (W1p μ Ω p))
    (i : κ) (s : κ × ι) :
    MemLp (fun x ↦ -∑ α, W1p.gradient (T (i, α) s) x α) p (μ.restrict Ω) :=
  (memLp_finsetSum _ fun α _ ↦ (Lp.memLp (W1p.gradient (T (i, α) s))).eval_piLp α).neg

-- Identify the drift with the row divergence in the scalar integration by parts formula.
private theorem neg_sum_gradient_eq_rowDivergence [DecidableEq ι]
    (hT : ∀ i j α β, T (i, α) (j, β) = -T (i, β) (j, α)) (i j : κ) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ β, -(∑ α, W1p.gradient (T (i, α) (j, β)) x α) =
      ∑ α, fderiv ℝ (preciseRepresentative μ (W1p.value (T (i, β) (j, α)))) x
        (EuclideanSpace.single α 1) := by
  refine eventually_all.2 fun β ↦ ?_
  have h (α : ι) := W1p.gradient_ae_eq_of_locallyLipschitzOn (T (i, β) (j, α))
    (W1p.ae_eq_preciseRepresentative _) (W1p.locallyLipschitzOn_preciseRepresentative _)
  filter_upwards [eventually_all.2 h, eventually_all.2 fun α ↦
    W1p.gradient_neg_ae (T (i, α) (j, β))] with x hx hn
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← gradient_apply_eq_fderiv_apply_single, ← hx α, hT i j β α, hn α]
  simp

private theorem energyFormH1_block_eq_drift
    (hT : ∀ i j α β, T (i, α) (j, β) = -T (i, β) (j, α)) (i j : κ)
    (u : W1p μ Ω 2) (v : W1p0 μ Ω 2) :
    energyFormH1 (fun x ↦ Matrix.of fun α β ↦ W1p.value (T (i, α) (j, β)) x) 0 0 u v =
      energyFormH1 0 (fun x ↦ WithLp.toLp 2 fun β ↦
        -∑ α, W1p.gradient (T (i, α) (j, β)) x α) 0 u v := by
  classical
  let K := fun x ↦ Matrix.of fun α β ↦ preciseRepresentative μ (W1p.value (T (i, α) (j, β))) x
  have heq : (fun x ↦ Matrix.of fun α β ↦ W1p.value (T (i, α) (j, β)) x) =ᵐ[μ.restrict Ω] K := by
    filter_upwards [eventually_all.2 fun α ↦ eventually_all.2 fun β ↦
      W1p.ae_eq_preciseRepresentative (T (i, α) (j, β))] with x hx
    exact Matrix.ext hx
  have hK (α β : ι) : LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ ι)) (fun x ↦ K x α β) :=
    W1p.locallyLipschitzOn_preciseRepresentative _
  have hb : ∀ x ∈ Ω, ‖matrixBilinearForm (K x)‖ ≤
      ∑ α, ∑ β, lpNorm (W1p.value (T (i, α) (j, β))) ∞ (μ.restrict Ω) := by
    intro x hx
    refine (norm_matrixBilinearForm_le_sum_abs _).trans (Finset.sum_le_sum fun α _ ↦
      Finset.sum_le_sum fun β _ ↦ ?_)
    refine (hK α β).continuousOn.abs.le_of_ae_le (μ := μ) Ω.isOpen continuousOn_const ?_ x hx
    filter_upwards [heq, ae_le_lpNorm_exponent_top (Lp.memLp (W1p.value (T (i, α) (j, β))))]
      with y hy hyb
    simpa only [← hy, Matrix.of_apply, Real.norm_eq_abs] using hyb
  have hg : MemLp (fun x ↦ (WithLp.toLp 2 fun β ↦
      -∑ α, W1p.gradient (T (i, α) (j, β)) x α : EuclideanSpace ℝ ι)) ∞ (μ.restrict Ω) :=
    MemLp.of_eval_piLp fun β ↦ T.memLp_neg_sum_gradient_block i (j, β)
  exact (energyFormH1_congr_ae heq .rfl .rfl u v).trans
    (energyFormH1_eq_of_transpose_eq_neg hK (transpose_block_preciseRepresentative hT i j)
      (neg_sum_gradient_eq_rowDivergence hT i j) hb (ae_le_lpNorm_exponent_top hg) u v)

/-- A spatially antisymmetric `W^{1,∞}` tensor acts on `H¹ × H¹₀` as a pure drift.
Its coefficient at `∂_β uʲ vⁱ` is `-∑_α ∂_α T^{αβ}_{ij}`. -/
theorem systemEnergyForm_eq_drift_of_antisymm [Fintype κ]
    (hT : ∀ i j α β, T (i, α) (j, β) = -T (i, β) (j, α))
    (u : κ → W1p μ Ω 2) (v : κ → W1p0 μ Ω 2) :
    systemEnergyForm (fun x ↦ T.map fun t ↦ W1p.value t x) 0 0 u (fun i ↦ v i) =
      systemEnergyForm 0 (fun x ↦ Matrix.of fun i s ↦ -∑ α, W1p.gradient (T (i, α) s) x α)
        0 u (fun i ↦ v i) := by
  rw [systemEnergyForm_eq_sum_energyFormH1 (A := fun x ↦ T.map fun t ↦ W1p.value t x)
    (b := 0) (c := 0) (fun r s ↦ Lp.memLp (W1p.value (T r s)))
    (fun _ _ ↦ memLp_top_const 0) (fun _ _ ↦ memLp_top_const 0),
    systemEnergyForm_eq_sum_energyFormH1 (A := 0)
      (b := fun x ↦ Matrix.of fun i s ↦ -∑ α, W1p.gradient (T (i, α) s) x α) (c := 0)
      (fun _ _ ↦ memLp_top_const 0) T.memLp_neg_sum_gradient_block (fun _ _ ↦ memLp_top_const 0)]
  -- Restricting the entrywise value matrix to rows i and columns j gives the scalar
  -- coefficient block, and the two zero coefficient fields restrict to zero.
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    energyFormH1_block_eq_drift hT i j (u j) (v i)

end Variable

/-! ## The isotropic tensor

The isotropic tensor and the coefficient of the Dirichlet energy
`μ |∇u|² + (λ + μ) (div u)²` differ by a null Lagrangian. The second coefficient
is written using the pure trace term `isotropicTensor (lam + mu) 0`.
-/

section Isotropic

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The difference of the two tensors for the Lamé operator is antisymmetric in the
spatial indices. -/
theorem isotropicTensor_sub_antisymm {R : Type*} [CommRing R] (lam mu : R) (i j α β : ι) :
    (isotropicTensor lam mu - (mu • 1 + isotropicTensor (lam + mu) 0) :
      Matrix (ι × ι) (ι × ι) R) (i, α) (j, β) =
      -(isotropicTensor lam mu - (mu • 1 + isotropicTensor (lam + mu) 0) :
        Matrix (ι × ι) (ι × ι) R) (i, β) (j, α) := by
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, isotropicTensor_apply, smul_eq_mul, eq_comm (a := j)]
  ring

/-- The quadratic form of the second tensor is `μ |ξ|² + (λ + μ) (tr ξ)²`. -/
theorem dotProduct_smul_one_add_isotropicTensor_mulVec {R : Type*} [CommSemiring R] (lam mu : R)
    (ξ : ι × ι → R) :
    ξ ⬝ᵥ ((mu • 1 + isotropicTensor (lam + mu) 0) *ᵥ ξ) =
      mu * (ξ ⬝ᵥ ξ) + (lam + mu) * (∑ i, ξ (i, i)) ^ 2 := by
  simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_isotropicTensor_mulVec]

/-- If `λ + μ ≥ 0`, the second tensor satisfies the Legendre bound with constant `μ`.
For `μ > 0` and dimension at least two this distinguishes it from the isotropic tensor
by `isotropicTensor_legendre_nonpos`. -/
theorem smul_one_add_isotropicTensor_legendre {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {lam mu : R} (h : 0 ≤ lam + mu) (ξ : ι × ι → R) :
    mu * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ ((mu • 1 + isotropicTensor (lam + mu) 0) *ᵥ ξ) := by
  rw [dotProduct_smul_one_add_isotropicTensor_mulVec]
  exact le_add_of_nonneg_right (mul_nonneg h (sq_nonneg _))

/-- The weak form of the isotropic tensor against a zero-boundary test map agrees with
that of `ξ ↦ μ ξ + (λ + μ) tr(ξ) I` on gradient matrices. -/
theorem systemEnergyForm_isotropicTensor (lam mu : ℝ) (u : ι → W1p μ Ω 2)
    (v : ι → W1p0 μ Ω 2) :
    systemEnergyForm (fun _ ↦ isotropicTensor lam mu) 0 0 u (fun i ↦ v i) =
      systemEnergyForm (fun _ ↦ mu • 1 + isotropicTensor (lam + mu) 0) 0 0 u (fun i ↦ v i) := by
  let B : Matrix (ι × ι) (ι × ι) ℝ := mu • 1 + isotropicTensor (lam + mu) 0
  have h : B + (isotropicTensor lam mu - B) = isotropicTensor lam mu := by
    rw [add_comm, sub_add_cancel]
  simpa only [h] using systemEnergyForm_add_const_eq_of_antisymm
    (T := isotropicTensor lam mu - B) (fun _ ↦ B) 0 0 (isotropicTensor_sub_antisymm lam mu) u v

end Isotropic

end TauCeti.PDE
