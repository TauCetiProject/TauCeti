/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Fourier.HaagerupZsido.Basic
public import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
public import TauCeti.Analysis.Semigroups.Group.Stone.Basic
public import TauCeti.Analysis.Semigroups.Group.Unitary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.Fourier.HaagerupZsido.Fourier
import TauCeti.Analysis.Fourier.HaagerupZsido.Mass
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.FiniteResolution
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# The Haagerup–Zsidó integral solution of the bounded Sylvester equation

Let `A` and `B` be bounded self-adjoint operators on complex Hilbert spaces `E` and `F` whose
spectra are pairwise separated by at least `δ > 0`. This file shows that the Bochner integral

`X = ∫_ℝ k(δ t) • (exp(i t A) ∘L C ∘L exp(-i t B)) dt`,

where `k` is the Haagerup–Zsidó kernel (`TauCeti.HaagerupZsido.reciprocalKernel`), converges for
every bounded `C : F →L[ℂ] E` and every `δ : ℝ`
(`ContinuousLinearMap.integrable_reciprocalKernel_smul_exp_comp_comp_exp`), and solves the Sylvester equation
`A X - X B = C` when the spectra are `δ`-separated
(`ContinuousLinearMap.sylvester_integral_reciprocalKernel`).

## References

* U. Haagerup, L. Zsidó, the extremal kernel attaining the constant `π / 2`.
* S. Albeverio, K. A. Makarov, A. K. Motovilov, *Graph subspaces and the spectral shift function*,
  Canad. J. Math. **55** (2003), 449–503, Theorem 2.7.
-/

public section

noncomputable section

open Filter MeasureTheory TauCeti TauCeti.HaagerupZsido
open scoped InnerProductSpace Topology

section UnitaryIntegrability

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary

/-- Integrability of the weak Haagerup–Zsidó Sylvester integrand for strongly continuous unitary
groups `U` and `V`. -/
theorem integrable_reciprocalKernel_mul_inner
    {U : Semigroups.StronglyContinuousGroup E} (hU : U.IsUnitary)
    {V : Semigroups.StronglyContinuousGroup F} (hV : V.IsUnitary)
    (C : F →L[ℂ] E) (δ : ℝ) (x : E) (y : F) :
    Integrable fun t : ℝ ↦ reciprocalKernel (δ * t) * ⟪U (-t) x, C (V (-t) y)⟫_ℂ := by
  have hcont : Continuous fun t : ℝ ↦ ⟪U (-t) x, C (V (-t) y)⟫_ℂ :=
    ((U.continuous_orbit x).comp continuous_neg).inner
      (C.continuous.comp ((V.continuous_orbit y).comp continuous_neg))
  simpa only [smul_eq_mul] using
    integrable_reciprocalKernel_mul_smul δ hcont.aestronglyMeasurable
      (.of_forall fun t ↦ hU.norm_inner_apply_apply_le hV C x y (-t) (-t))

end TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary

end UnitaryIntegrability

namespace ContinuousLinearMap

section SelfAdjoint

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Pointwise bound on the Haagerup–Zsidó Sylvester integrand for self-adjoint operators. -/
private theorem norm_reciprocalKernel_smul_exp_comp_comp_exp_le {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (C : F →L[ℂ] E) (δ t : ℝ) :
    ‖reciprocalKernel (δ * t) •
        (NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
          NormedSpace.exp (-(t : ℂ) • (Complex.I • B)))‖ ≤
      ‖reciprocalKernel (δ * t)‖ * ‖C‖ := by
  rw [norm_smul]
  have hbd := norm_exp_comp_comp_exp_le hA hB C t (-t)
  rw [Complex.ofReal_neg] at hbd
  exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)

/-- Expansion of the Haagerup–Zsidó integrand for finite orthogonal decompositions. -/
private theorem reciprocalKernel_smul_exp_sum_smul_comp {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} {P : ι → E →L[ℂ] E} {Q : κ → F →L[ℂ] F}
    (hPP : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0)
    (hQQ : (t : Set κ).Pairwise fun i j ↦ Q i * Q j = 0)
    (hP1 : ∑ i ∈ s, P i = 1) (hQ1 : ∑ j ∈ t, Q j = 1)
    (α : ι → ℝ) (β : κ → ℝ) (δ : ℝ) (C : F →L[ℂ] E) (v : ℝ) :
    reciprocalKernel v •
      (NormedSpace.exp (((v / δ : ℝ) : ℂ) • (Complex.I • ∑ i ∈ s, (α i : ℂ) • P i)) ∘L C ∘L
        NormedSpace.exp (-((v / δ : ℝ) : ℂ) • (Complex.I • ∑ j ∈ t, (β j : ℂ) • Q j))) =
      ∑ i ∈ s, ∑ j ∈ t,
        (Complex.exp ((((α i - β j) / δ : ℝ) : ℂ) * v * Complex.I) * reciprocalKernel v) •
          (P i ∘L C ∘L Q j) := by
  have hAexp : NormedSpace.exp (((v / δ : ℝ) : ℂ) • (Complex.I • ∑ i ∈ s, (α i : ℂ) • P i)) =
      ∑ i ∈ s, Complex.exp (((v / δ : ℝ) : ℂ) * (Complex.I * (α i : ℂ))) • P i := by
    rw [show ((v / δ : ℝ) : ℂ) • (Complex.I • ∑ i ∈ s, (α i : ℂ) • P i) =
      ∑ i ∈ s, (((v / δ : ℝ) : ℂ) * (Complex.I * (α i : ℂ))) • P i by
        simp only [Finset.smul_sum, smul_smul],
      NormedSpace.exp_sum_smul_of_pairwise_mul_eq_zero_of_sum_eq_one hPP hP1]
    simp_rw [Complex.exp_eq_exp_ℂ]
  have hBexp : NormedSpace.exp (-((v / δ : ℝ) : ℂ) • (Complex.I • ∑ j ∈ t, (β j : ℂ) • Q j)) =
      ∑ j ∈ t, Complex.exp (-(((v / δ : ℝ) : ℂ) * (Complex.I * (β j : ℂ)))) • Q j := by
    rw [show -((v / δ : ℝ) : ℂ) • (Complex.I • ∑ j ∈ t, (β j : ℂ) • Q j) =
      ∑ j ∈ t, (-(((v / δ : ℝ) : ℂ) * (Complex.I * (β j : ℂ)))) • Q j by
        simp only [Finset.smul_sum, smul_smul, neg_smul, neg_mul],
      NormedSpace.exp_sum_smul_of_pairwise_mul_eq_zero_of_sum_eq_one hQQ hQ1]
    simp_rw [Complex.exp_eq_exp_ℂ]
  rw [hAexp, hBexp, ContinuousLinearMap.finsetSum_comp]
  simp_rw [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [mul_assoc, ← Complex.exp_add, mul_comm (reciprocalKernel v)]
  congr 2
  push_cast
  ring

omit [CompleteSpace E] [CompleteSpace F] in
/-- Evaluating the Sylvester operator on the integrated finite-decomposition expansion recovers
`δ • C`. -/
private theorem sylvester_sum_integral_exp_mul_reciprocalKernel {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} {P : ι → E →L[ℂ] E} {Q : κ → F →L[ℂ] F}
    (hPP : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0)
    (hQQ : (t : Set κ).Pairwise fun i j ↦ Q i * Q j = 0)
    (hP1 : ∑ i ∈ s, P i = 1) (hQ1 : ∑ j ∈ t, Q j = 1)
    {α : ι → ℝ} {β : κ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ t, δ ≤ |α i - β j|) (C : F →L[ℂ] E) :
    ∑ i ∈ s, (∑ k ∈ s, (α k : ℂ) • P k).sylvester (∑ l ∈ t, (β l : ℂ) • Q l) (∑ j ∈ t,
      (∫ v : ℝ, Complex.exp ((((α i - β j) / δ : ℝ) : ℂ) * v * Complex.I) * reciprocalKernel v) •
        (P i ∘L C ∘L Q j)) = (δ : ℂ) • C := by
  set A := ∑ k ∈ s, (α k : ℂ) • P k
  set B := ∑ l ∈ t, (β l : ℂ) • Q l
  have hC : ∑ i ∈ s, ∑ j ∈ t, P i ∘L C ∘L Q j = C := by
    simp_rw [← ContinuousLinearMap.comp_finsetSum, hQ1, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id, ← ContinuousLinearMap.finsetSum_comp, hP1,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  conv_rhs => rw [← hC, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hgap : 1 ≤ |(α i - β j) / δ| := by
    rw [abs_div, abs_of_pos hδ, one_le_div hδ]; exact hsep i hi j hj
  have hsyl : A.sylvester B (P i ∘L C ∘L Q j) = ((α i - β j : ℝ) : ℂ) • (P i ∘L C ∘L Q j) := by
    have hAi : A ∘L P i = (α i : ℂ) • P i := by
      rw [← mul_def]
      exact sum_smul_mul_eq_smul_of_pairwise_mul_eq_zero_of_sum_eq_one hPP hP1
        (fun k ↦ (α k : ℂ)) hi
    have hBj : Q j ∘L B = (β j : ℂ) • Q j := by
      rw [← mul_def]
      exact mul_sum_smul_eq_smul_of_pairwise_mul_eq_zero_of_sum_eq_one hQQ hQ1
        (fun k ↦ (β k : ℂ)) hj
    rw [sylvester_apply, ← comp_assoc, hAi, comp_assoc (P i), comp_assoc C, hBj,
      smul_comp, comp_smul, comp_smul, ← sub_smul]
    push_cast; rfl
  have hne : ((α i : ℂ) - (β j : ℂ)) ≠ 0 := by
    exact_mod_cast abs_pos.mp (hδ.trans_le (hsep i hi j hj))
  rw [map_smul, integral_exp_mul_I_mul_reciprocalKernel hgap, hsyl, smul_smul]
  congr 1; push_cast; field_simp [hδ.ne', hne]

/-- For finite spectral decompositions with `δ`-separated real labels, the rescaled
Haagerup–Zsidó integral solves the Sylvester equation. -/
private theorem sylvester_integral_reciprocalKernel_sum_smul {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} {P : ι → E →L[ℂ] E} {Q : κ → F →L[ℂ] F}
    (hPP : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0)
    (hQQ : (t : Set κ).Pairwise fun i j ↦ Q i * Q j = 0)
    (hP1 : ∑ i ∈ s, P i = 1) (hQ1 : ∑ j ∈ t, Q j = 1)
    {α : ι → ℝ} {β : κ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ t, δ ≤ |α i - β j|) (C : F →L[ℂ] E) :
    (∑ i ∈ s, (α i : ℂ) • P i).sylvester (∑ j ∈ t, (β j : ℂ) • Q j)
      (∫ u : ℝ, reciprocalKernel (δ * u) •
        (NormedSpace.exp ((u : ℂ) • (Complex.I • ∑ i ∈ s, (α i : ℂ) • P i)) ∘L C ∘L
          NormedSpace.exp (-(u : ℂ) • (Complex.I • ∑ j ∈ t, (β j : ℂ) • Q j)))) = C := by
  set A := ∑ i ∈ s, (α i : ℂ) • P i
  set B := ∑ j ∈ t, (β j : ℂ) • Q j
  have hsub := integral_reciprocalKernel_mul_smul hδ fun u : ℝ ↦
    NormedSpace.exp ((u : ℂ) • (Complex.I • A)) ∘L C ∘L
      NormedSpace.exp (-(u : ℂ) • (Complex.I • B))
  have hint (i : ι) (j : κ) : Integrable fun v : ℝ ↦
      (Complex.exp ((((α i - β j) / δ : ℝ) : ℂ) * v * Complex.I) * reciprocalKernel v) •
        (P i ∘L C ∘L Q j) :=
    (integrable_reciprocalKernel.bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun v ↦ by simp [Complex.norm_exp])).smul_const _
  rw [hsub, integral_congr_ae (.of_forall fun v ↦
    reciprocalKernel_smul_exp_sum_smul_comp hPP hQQ hP1 hQ1 α β δ C v)]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, integral_smul_const]
  rw [← Complex.coe_smul, map_smul, map_sum,
    sylvester_sum_integral_exp_mul_reciprocalKernel hPP hQQ hP1 hQ1 hδ hsep C,
    smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ.ne', Complex.ofReal_one, one_smul]

/-- Bochner integrability of the Haagerup–Zsidó Sylvester integrand for self-adjoint operators. -/
theorem integrable_reciprocalKernel_smul_exp_comp_comp_exp {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (C : F →L[ℂ] E) (δ : ℝ) :
    Integrable fun t : ℝ ↦ reciprocalKernel (δ * t) •
      (NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
        NormedSpace.exp (-(t : ℂ) • (Complex.I • B))) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (F →L[ℂ] F) := .restrictScalars ℚ ℂ _
  have hcont : Continuous fun t : ℝ ↦
      NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
        NormedSpace.exp (-(t : ℂ) • (Complex.I • B)) := by
    fun_prop
  exact integrable_reciprocalKernel_mul_smul δ hcont.aestronglyMeasurable
    (.of_forall fun t ↦ by
      simpa only [Complex.ofReal_neg] using norm_exp_comp_comp_exp_le hA hB C t (-t))

/-- Weak matrix-element form of the bounded Haagerup–Zsidó integral:
`⟪u, (∫ k(δ t) • e^{i t A} ∘L C ∘L e^{-i t B}) v⟫ = ∫ k(δ t) ⟪U(-t) u, C (V(-t) v)⟫`. -/
theorem inner_integral_reciprocalKernel_smul_exp_comp_comp_exp_apply
    {A : E →L[ℂ] E} {B : F →L[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (C : F →L[ℂ] E) (δ : ℝ) (u : E) (v : F) :
    ⟪u, (∫ t : ℝ, reciprocalKernel (δ * t) •
      (NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
        NormedSpace.exp (-(t : ℂ) • (Complex.I • B)))) v⟫_ℂ =
      ∫ t : ℝ, reciprocalKernel (δ * t) *
        ⟪Semigroups.StronglyContinuousGroup.ofBoundedExp A (-t) u,
          C (Semigroups.StronglyContinuousGroup.ofBoundedExp B (-t) v)⟫_ℂ := by
  have hint := integrable_reciprocalKernel_smul_exp_comp_comp_exp hA hB C δ
  have hcomm := (((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E v)).integral_comp_comm
    hint).symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    at hcomm
  rw [hcomm]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, _root_.smul_apply, inner_smul_right]
  congr 1
  have hBexp (w : F) : NormedSpace.exp (-(t : ℂ) • (Complex.I • B)) w =
      Semigroups.StronglyContinuousGroup.ofBoundedExp B (-t) w := by
    rw [Semigroups.StronglyContinuousGroup.ofBoundedExp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.ofReal_neg]
  have hAexp (w : E) : NormedSpace.exp ((t : ℂ) • (Complex.I • A)) w =
      Semigroups.StronglyContinuousGroup.ofBoundedExp A t w := by
    rw [Semigroups.StronglyContinuousGroup.ofBoundedExp_apply,
      ContinuousLinearMap.coe_restrictScalars']
  rw [hAexp, hBexp]
  have hunit := (Semigroups.StronglyContinuousGroup.isUnitary_ofBoundedExp A hA).inner_map_map
    (-t) u (Semigroups.StronglyContinuousGroup.ofBoundedExp A t
      (C (Semigroups.StronglyContinuousGroup.ofBoundedExp B (-t) v)))
  rw [(Semigroups.StronglyContinuousGroup.ofBoundedExp A).map_neg_apply_map_apply t] at hunit
  exact hunit.symm

/-- Dominated convergence for the Haagerup–Zsidó Sylvester integral along norm-convergent
sequences of self-adjoint operators. -/
private theorem tendsto_integral_reciprocalKernel_smul_exp_comp_comp_exp
    {An : ℕ → E →L[ℂ] E} {Bn : ℕ → F →L[ℂ] F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hAn : ∀ n, IsSelfAdjoint (An n)) (hBn : ∀ n, IsSelfAdjoint (Bn n))
    (hA' : Tendsto An atTop (𝓝 A)) (hB' : Tendsto Bn atTop (𝓝 B))
    (C : F →L[ℂ] E) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ ∫ t : ℝ, reciprocalKernel (δ * t) •
        (NormedSpace.exp ((t : ℂ) • (Complex.I • An n)) ∘L C ∘L
          NormedSpace.exp (-(t : ℂ) • (Complex.I • Bn n)))) atTop
      (𝓝 (∫ t : ℝ, reciprocalKernel (δ * t) •
        (NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
          NormedSpace.exp (-(t : ℂ) • (Complex.I • B))))) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (F →L[ℂ] F) := .restrictScalars ℚ ℂ _
  refine tendsto_integral_of_dominated_convergence
    (fun t : ℝ ↦ ‖reciprocalKernel (δ * t)‖ * ‖C‖)
    (fun n ↦ (integrable_reciprocalKernel_smul_exp_comp_comp_exp (hAn n) (hBn n) C δ).aestronglyMeasurable)
    ((integrable_reciprocalKernel.comp_mul_left' hδ.ne').norm.mul_const ‖C‖)
    (fun n ↦ .of_forall fun t ↦ norm_reciprocalKernel_smul_exp_comp_comp_exp_le (hAn n) (hBn n) C δ t)
    (.of_forall fun t ↦ ?_)
  have h1 : Tendsto (fun n ↦ NormedSpace.exp ((t : ℂ) • (Complex.I • An n))) atTop
      (𝓝 (NormedSpace.exp ((t : ℂ) • (Complex.I • A)))) :=
    (NormedSpace.exp_continuous.tendsto _).comp ((hA'.const_smul Complex.I).const_smul (t : ℂ))
  have h2 : Tendsto (fun n ↦ NormedSpace.exp (-(t : ℂ) • (Complex.I • Bn n))) atTop
      (𝓝 (NormedSpace.exp (-(t : ℂ) • (Complex.I • B)))) :=
    (NormedSpace.exp_continuous.tendsto _).comp ((hB'.const_smul Complex.I).const_smul (-(t : ℂ)))
  have hR : Tendsto (fun n ↦ C ∘L NormedSpace.exp (-(t : ℂ) • (Complex.I • Bn n)))
      atTop (𝓝 (C ∘L NormedSpace.exp (-(t : ℂ) • (Complex.I • B)))) :=
    ((continuous_const.clm_comp continuous_id).tendsto _).comp h2
  exact (((continuous_fst.clm_comp continuous_snd).tendsto _).comp (h1.prodMk_nhds hR)).const_smul _

/-- **The Haagerup–Zsidó integral solution of the Sylvester equation.** Let `A` and `B` be
bounded self-adjoint operators on complex Hilbert spaces whose spectra are pairwise separated by
at least `δ > 0`. Then `∫ k(δ t) • (e^{i t A} ∘L C ∘L e^{-i t B}) dt` solves `A X - X B = C`.
Integrability of the integrand holds without spectral separation; see
`integrable_reciprocalKernel_smul_exp_comp_comp_exp`. -/
theorem sylvester_integral_reciprocalKernel {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (C : F →L[ℂ] E) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ z ∈ spectrum ℂ A, ∀ w ∈ spectrum ℂ B, δ ≤ ‖z - w‖) :
    A.sylvester B (∫ t : ℝ, reciprocalKernel (δ * t) •
      (NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
        NormedSpace.exp (-(t : ℂ) • (Complex.I • B)))) = C := by
  obtain ⟨σ, P, hσ, hP, hPP, hP1, -, hPA⟩ := hA.exists_seq_tendsto_sum_smul_cfc
  obtain ⟨τ, Q, hτ, hQ, hQQ, hQ1, -, hQB⟩ := hB.exists_seq_tendsto_sum_smul_cfc
  let An (n : ℕ) : E →L[ℂ] E := ∑ t ∈ σ n, (t : ℂ) • P n t
  let Bn (n : ℕ) : F →L[ℂ] F := ∑ u ∈ τ n, (u : ℂ) • Q n u
  have hAn_sa (n : ℕ) : IsSelfAdjoint (An n) :=
    isSelfAdjoint_sum (σ n) fun t _ ↦
      IsSelfAdjoint.smul (Complex.conj_ofReal t) (hP n t).isSelfAdjoint
  have hBn_sa (n : ℕ) : IsSelfAdjoint (Bn n) :=
    isSelfAdjoint_sum (τ n) fun u _ ↦
      IsSelfAdjoint.smul (Complex.conj_ofReal u) (hQ n u).isSelfAdjoint
  have hA' : Tendsto An atTop (𝓝 A) := by
    simpa only [cfc_id' ℝ A, id, ← Complex.coe_smul] using hPA id continuousOn_id
  have hB' : Tendsto Bn atTop (𝓝 B) := by
    simpa only [cfc_id' ℝ B, id, ← Complex.coe_smul] using hQB id continuousOn_id
  have hlim_X := tendsto_integral_reciprocalKernel_smul_exp_comp_comp_exp hAn_sa hBn_sa hA' hB' C hδ
  have hlim_syl : Tendsto (fun n ↦ (An n).sylvester (Bn n)
      (∫ t : ℝ, reciprocalKernel (δ * t) •
        (NormedSpace.exp ((t : ℂ) • (Complex.I • An n)) ∘L C ∘L
          NormedSpace.exp (-(t : ℂ) • (Complex.I • Bn n))))) atTop
      (𝓝 (A.sylvester B (∫ t : ℝ, reciprocalKernel (δ * t) •
        (NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
          NormedSpace.exp (-(t : ℂ) • (Complex.I • B)))))) := by
    simp only [sylvester_apply]
    exact (((continuous_fst.clm_comp continuous_snd).tendsto _).comp (hA'.prodMk_nhds hlim_X)).sub
      (((continuous_fst.clm_comp continuous_snd).tendsto _).comp (hlim_X.prodMk_nhds hB'))
  refine tendsto_nhds_unique hlim_syl (tendsto_const_nhds.congr fun n ↦ ?_)
  exact (sylvester_integral_reciprocalKernel_sum_smul
    (fun t _ t' _ htt' ↦ hPP n htt') (fun u _ u' _ huu' ↦ hQQ n huu') (hP1 n) (hQ1 n) hδ
    (fun t ht u hu ↦ by
      have hδ' := h _ ((spectrum.algebraMap_mem_iff ℂ).2 (hσ n t ht)) _
        ((spectrum.algebraMap_mem_iff ℂ).2 (hτ n u hu))
      simpa [← Complex.ofReal_sub, Complex.norm_real] using hδ') C).symm

end SelfAdjoint

end ContinuousLinearMap
