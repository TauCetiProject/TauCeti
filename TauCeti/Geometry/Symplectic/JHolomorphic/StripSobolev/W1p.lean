/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.W1p
public import TauCeti.Geometry.Symplectic.JHolomorphic.StripSobolev
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.Sobolev.Strip.CylinderFold
import TauCeti.Analysis.Sobolev.Strip.Frame
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.Geometry.Symplectic.Complex.UnitaryLog
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.Geometry.Symplectic.Lagrangian.CompatibleMetric
import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# The Cauchy--Riemann operator on `W^{1,p}` of the strip

Let `(V, ω)` be a finite-dimensional symplectic vector space with an almost complex structure `J`
whose metric `ω(·, J ·)` is the inner product of `V`, and let `L₀` and `L₁` be transverse Lagrangian
subspaces. This file shows that the Cauchy--Riemann operator

`∂s + J ∂t : W^{1,p}_L(ℝ × [0, 1], V) → Lᵖ(ℝ × [0, 1], V)`

on the sections of the strip with boundary values in `L₀` and `L₁` (`TauCeti.StripSobolev.W1p`) is
an isomorphism for `2 ≤ p < ∞`. It is the operator `TauCeti.jetOperator` of the constant coefficient
field `TauCeti.StripSobolev.cauchyRiemannJetCoeff J`. For `p = 2` this is
`TauCeti.StripSobolev.isInvertible_cauchyRiemann`, which is proved by separation of variables in
`L²`. The nonlinear theory of holomorphic strips needs `p > 2`, where the elements of `W^{1,p}` are
continuous: there the operator is the linearization at the constant strip at a transverse
intersection point of two Lagrangian submanifolds, and the model of the linearized operators at the
ends of every strip.

## The proof

**Surjectivity, by folding.** The strip is the quotient of the cylinder by a reflection, and the
`Lᵖ` theory of the cylinder is transferred along this fold
(`TauCeti.Analysis.Sobolev.Strip.CylinderFold`). The orthogonal reflections `R₀` and `R₁` in `L₀`
and `L₁` are `J`-antilinear, so `R₁ R₀` is unitary. In a unitary frame `e : ℂⁿ → V` it is `exp B`
for a skew-Hermitian `B`. To a section `η` of the cylinder corresponds the section

`ξ(s, t) = e exp(t B / 2) η(s / 2, t / 2) + R₀ e exp(-t B / 2) η(s / 2, 1 - t / 2)`

of the strip. For `t = 0` it is the sum of a vector and its reflection in `L₀`, and for `t = 1` the
sum of a vector and its reflection in `L₁`, so `ξ` satisfies the boundary conditions. The operator
`∂s + J ∂t` on `ξ` is half the fold of `∂s η + i (∂t η + B η)`, and the fold is onto `Lᵖ`. The
stationary cylinder operator `∂s + i (∂t + B)` is nondegenerate: a fixed vector of `exp B` is a
vector on which `R₀` and `R₁` agree, and transverse subspaces have none but `0`. So this operator is
invertible for `2 ≤ p < ∞`
(`TauCeti.Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL`), and has dense range for
`1 < p < ∞` (`TauCeti.Floer.denseRange_jetOperator_stationaryJetCoeff_comp_subtypeL`).

**Injectivity, by duality.** By Green's formula the formal adjoint of `∂s + J ∂t` is
`-(∂s - J ∂t)`, with the same boundary conditions. This is again a Cauchy--Riemann operator, for the
almost complex structure `-J`, so it has dense range in the conjugate exponent. An element of the
kernel of `∂s + J ∂t` is orthogonal to this range, hence vanishes.

## Main results

* `TauCeti.StripSobolev.integral_inner_jetOperator_cauchyRiemannJetCoeff_add_eq_zero`: Green's
  formula for `∂s + J ∂t` on `W^{1,p} × W^{1,q}`, for conjugate exponents `p` and `q`.
* `TauCeti.StripSobolev.denseRange_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL` and
  `TauCeti.StripSobolev.injective_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL`: at transverse
  Lagrangian boundary conditions, `∂s + J ∂t` has dense range and is injective for `1 < p < ∞`.
* `TauCeti.StripSobolev.isInvertible_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL`: it is an
  isomorphism `W^{1,p} ≃ Lᵖ` for `2 ≤ p < ∞`.
* `TauCeti.StripSobolev.isInvertible_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL_of_compatible`:
  the same for every almost complex structure compatible with `ω`, without the assumption that its
  metric is the inner product of `V`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B
  (`Lᵖ` theory of the Cauchy--Riemann operator with totally real boundary conditions).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (invertibility of the translation invariant operator in `Lᵖ`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

namespace TauCeti.StripSobolev

/-! ### Folding the cylinder onto the strip with Lagrangian boundary conditions -/

section Fold

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- The reflection in a subspace of half the dimension which `J` maps to its orthogonal complement
is `J`-antilinear. -/
private theorem reflection_apply_eq {L : Submodule ℝ V} (hL : ∀ u ∈ L, ∀ v ∈ L, ⟪J u, v⟫ = 0)
    (hd : Module.finrank ℝ V = 2 * Module.finrank ℝ L) (v : V) :
    L.reflection (J v) = -J (L.reflection v) :=
  L.reflection_apply_eq_neg_apply_reflection (A := J.toLinearMap) J.apply_apply
    (fun u hu ↦ (Submodule.mem_orthogonal' _ _).2 fun v hv ↦ hL u hu v hv) hd v

/-- **The unitary frame of a transverse pair.** There is a unitary frame `e` of `(V, J)` in which
the composition `R₁ R₀` of the reflections in `L₀` and `L₁` is the exponential of a complex-linear
infinitesimally symplectic map. -/
private theorem exists_frame (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫)
    (hR₀ : ∀ v, L₀.reflection (J v) = -J (L₀.reflection v))
    (hR₁ : ∀ v, L₁.reflection (J v) = -J (L₁.reflection v)) :
    ∃ (n : ℕ) (e : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] V)
      (B : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)),
      (∀ x, e (Complex.I • x) = J (e x)) ∧ (∀ x, B (Complex.I • x) = Complex.I • B x) ∧
      (∀ v w, (inner ℂ (B v) w).im + (inner ℂ v (B w)).im = 0) ∧
      ∀ x, e (NormedSpace.exp B x) = L₁.reflection (L₀.reflection (e x)) := by
  obtain ⟨n, e, he⟩ := J.exists_linearIsometryEquiv_euclideanSpace fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, hJ,
      J.apply_apply, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
  have hesymm (v : V) : e.symm (J v) = Complex.I • e.symm v := by
    rw [LinearIsometryEquiv.symm_apply_eq, he, LinearIsometryEquiv.apply_symm_apply]
  set U := e.trans (L₀.reflection.trans (L₁.reflection.trans e.symm)) with hU
  obtain ⟨B, hBI, hBs, hB⟩ :=
    (AlmostComplexStructure.ofComplexModule (EuclideanSpace ℂ (Fin n))).exists_exp_eq_of_commute
      (fun v ↦ by simp [norm_smul]) (C := (U : EuclideanSpace ℂ (Fin n) →L[ℝ] _))
      (fun v ↦ by simp) fun v ↦ by simp [hU, he, hR₀, hR₁, hesymm]
  simp only [AlmostComplexStructure.ofComplexModule_apply] at hBI
  refine ⟨n, e, B, he, hBI, fun v w ↦ ?_, fun x ↦ by simp [hB, hU]⟩
  -- `Im ⟪x, y⟫ = -Re ⟪x, i y⟫`, and `B` is skew-adjoint for the real part.
  have hre (x y : EuclideanSpace ℂ (Fin n)) : ⟪x, y⟫ = (inner ℂ x y).re := by
    simp only [PiLp.inner_apply, Complex.re_sum, real_inner_eq_re_inner ℂ, RCLike.re_to_complex]
  have h := hBs v (Complex.I • w)
  rw [hBI, hre, hre, inner_smul_right, inner_smul_right, Complex.I_mul_re, Complex.I_mul_re] at h
  linarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℝ V] in
/-- The sheet `t ↦ A ∘ exp (t K)` of a fold: its derivative. -/
private theorem hasDerivAt_comp_exp_smul (A : F →L[ℝ] V) (K : F →L[ℝ] F) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A.comp (NormedSpace.exp (t • K)))
      (A.comp ((NormedSpace.exp (t • K)).comp K)) t :=
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  (ContinuousLinearMap.compL ℝ F F V A).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const K t)

omit [FiniteDimensional ℝ V] in
/-- The sheet `t ↦ A ∘ exp (t K)` of a fold is `C²`. -/
private theorem contDiff_comp_exp_smul (A : F →L[ℝ] V) (K : F →L[ℝ] F) :
    ContDiff ℝ 2 fun t : ℝ ↦ A.comp (NormedSpace.exp (t • K)) :=
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  contDiff_const.clm_comp ((contDiff_exp_smul K).of_le le_top)

/-- **One sheet of the fold intertwines the operators.** If `A` maps multiplication by `i` to
`σ J` with `σ = ±1`, and `K` commutes with `i`, then the sheet `Θ t = A ∘ exp (σ t K)`, run through
at speed `σ / 2`, carries `∂s + i (∂t + 2 K)` to `2 (∂s + J ∂t)`. -/
private theorem cauchyRiemann_cylinderFoldJetCoeff {A : F →L[ℝ] V} {K : F →L[ℝ] F} {σ : ℝ}
    (hσ : σ * σ = 1) (hA : ∀ x, J (A x) = σ • A (Complex.I • x))
    (hK : ∀ x, K (Complex.I • x) = Complex.I • K x) (w z : ℝ × ℝ) (v : F × F × F) :
    cauchyRiemannJetCoeff J (cylinderFoldJetCoeff
        (fun t : ℝ ↦ A.comp (NormedSpace.exp (t • σ • K))) (σ * (1 / 2)) z v) =
      (1 / 2 : ℝ) • A.comp (NormedSpace.exp (z.2 • σ • K)) (Floer.stationaryJetCoeff
        (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ -((2 : ℝ) • K)) w v) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  -- `exp (t σ K)` commutes with `i`, so the sheet maps multiplication by `i` to `σ J` as well.
  have hJE (x : F) : J (A (NormedSpace.exp (z.2 • σ • K) x)) =
      σ • A (NormedSpace.exp (z.2 • σ • K) (Complex.I • x)) := by
    have h := ContinuousLinearMap.apply_exp_smul_apply_of_comp_eq
      (T := (Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ) (A := σ • K) (B := σ • K)
      (by ext1 y; simp [hK, smul_comm σ Complex.I]) z.2 x
    simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply,
      ContinuousLinearMap.id_apply] at h
    rw [hA, h]
  rw [cauchyRiemannJetCoeff_apply, cylinderFoldJetCoeff_apply, Floer.stationaryJetCoeff_apply,
    (hasDerivAt_comp_exp_smul A (σ • K) z.2).deriv]
  simp only [ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, hJE, neg_apply,
    smul_apply, AlmostComplexStructure.ofComplexModule_apply, map_neg]
  linear_combination (norm := module)
    (hσ / 2) • A (NormedSpace.exp (z.2 • σ • K) (Complex.I • v.2.2)) +
      hσ • A (NormedSpace.exp (z.2 • σ • K) (Complex.I • K v.1))

omit [FiniteDimensional ℝ V] in
/-- A sheet `t ↦ A ∘ exp (t K)` of a fold is onto, with a bounded right inverse. -/
private theorem exists_rightInverse_sheet {A : F →L[ℝ] V} {A' : V →L[ℝ] F}
    (hA : ∀ v, A (A' v) = v) (K : F →L[ℝ] F) :
    ∃ B : ℝ × ℝ → V →L[ℝ] F, MemLp B ∞ stripMeasure ∧
      ∀ z v, A.comp (NormedSpace.exp (z.2 • K)) (B z v) = v := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hc : Continuous fun t : ℝ ↦ (NormedSpace.exp (-t • K)).comp A' :=
    (((contDiff_exp_smul K).continuous.comp continuous_neg).clm_comp continuous_const)
  refine ⟨fun z ↦ (NormedSpace.exp (-z.2 • K)).comp A', CylinderSobolev.memLp_top_comp_snd hc,
    fun z v ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self, hA]

/-- The two sheets of the fold meet over the edge `t = 1` with sum in `L₁`: if `exp (2 K)` is the
composition `R₁ R₀` of the reflections in the frame `e`, then `e exp(K) x + R₀ e exp(-K) x` is the
sum of `e exp(K) x` and its reflection in `L₁`. -/
private theorem apply_exp_add_reflection_mem (e : F ≃ₗᵢ[ℝ] V) {K : F →L[ℝ] F}
    (hK : ∀ x, e (NormedSpace.exp ((2 : ℝ) • K) x) = L₁.reflection (L₀.reflection (e x))) (x : F) :
    e (NormedSpace.exp K x) + L₀.reflection (e (NormedSpace.exp (-K) x)) ∈ L₁ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have h : NormedSpace.exp K x = NormedSpace.exp ((2 : ℝ) • K) (NormedSpace.exp (-K) x) := by
    have h2 : (2 : ℝ) + -1 = 1 := by norm_num
    rw [← neg_one_smul ℝ K, ← ContinuousLinearMap.exp_add_smul_apply, h2, one_smul]
  have h' : L₀.reflection (e (NormedSpace.exp (-K) x)) =
      L₁.reflection (e (NormedSpace.exp K x)) := by
    rw [h, hK, L₁.reflection_reflection]
  exact h' ▸ L₁.add_reflection_mem _

/-- **The Cauchy--Riemann operator of the strip as a fold of a cylinder operator.** In a unitary
frame `e` of `(V, J)` in which the composition `R₁ R₀` of the reflections in `L₀` and `L₁` is
`exp B`, the sections
`e exp (t B / 2) η (s / 2, t / 2) + R₀ e exp (-t B / 2) η (s / 2, 1 - t / 2)` satisfy the boundary
conditions `L₀` and `L₁`. The resulting bounded operator `W` satisfies
`(∂s + J ∂t) ∘ W = P ∘ (∂s + i (∂t + B))` for a bounded operator `P` from `Lᵖ` onto `Lᵖ`. -/
private theorem exists_comp_eq_comp (hR₀ : ∀ v, L₀.reflection (J v) = -J (L₀.reflection v))
    (e : F ≃ₗᵢ[ℝ] V) (he : ∀ x, e (Complex.I • x) = J (e x)) {B : F →L[ℝ] F}
    (hBI : ∀ x, B (Complex.I • x) = Complex.I • B x)
    (hB : ∀ x, e (NormedSpace.exp B x) = L₁.reflection (L₀.reflection (e x)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (W : CylinderSobolev.W1p F p →L[ℝ] W1p L₀ L₁ p)
      (P : Lp F p stripMeasure →L[ℝ] Lp V p stripMeasure),
      Function.Surjective P ∧ ∀ x,
        jetOperator p stripMeasure (fun _ ↦ cauchyRiemannJetCoeff J) (W x) =
          P (jetOperator p stripMeasure (Floer.stationaryJetCoeff
            (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun _ ↦ -B) x) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  set K : F →L[ℝ] F := (1 / 2 : ℝ) • B with hKB
  have hK2 : (2 : ℝ) • K = B := by simp [hKB, smul_smul]
  have hK (x : F) : K (Complex.I • x) = Complex.I • K x := by
    simp [hKB, hBI, smul_comm _ Complex.I]
  set A₀ : F →L[ℝ] V := (e : F →L[ℝ] V)
  set A₁ : F →L[ℝ] V := (L₀.reflection : V →L[ℝ] V).comp A₀
  set Θ₀ : ℝ → F →L[ℝ] V := fun t ↦ A₀.comp (NormedSpace.exp (t • (1 : ℝ) • K))
  set Θ₁ : ℝ → F →L[ℝ] V := fun t ↦ A₁.comp (NormedSpace.exp (t • (-1 : ℝ) • K))
  have hΘ₀ : ContDiff ℝ 2 Θ₀ := contDiff_comp_exp_smul _ _
  have hΘ₁ : ContDiff ℝ 2 Θ₁ := contDiff_comp_exp_smul _ _
  -- The two sheets agree with their reflections over the edges.
  have h₀ (x : F) : Θ₀ 0 x + Θ₁ 0 x ∈ L₀ := by
    simpa [Θ₀, Θ₁, A₀, A₁] using L₀.add_reflection_mem (e x)
  have h₁ (x : F) : Θ₀ 1 x + Θ₁ 1 x ∈ L₁ := by
    simpa [Θ₀, Θ₁, A₀, A₁] using apply_exp_add_reflection_mem e (by rwa [hK2]) x
  have hm₀ : MemLp (fun z : ℝ × ℝ ↦ Θ₀ z.2) ∞ stripMeasure :=
    CylinderSobolev.memLp_top_comp_snd hΘ₀.continuous
  have hm₁ : MemLp (fun z : ℝ × ℝ ↦ Θ₁ z.2) ∞ stripMeasure :=
    CylinderSobolev.memLp_top_comp_snd hΘ₁.continuous
  obtain ⟨B₀, hB₀, hAB₀⟩ := exists_rightInverse_sheet (A := A₀)
    (A' := (e.symm : V →L[ℝ] F)) (by simp [A₀]) ((1 : ℝ) • K)
  set M : ℝ × ℝ → V × V × V →L[ℝ] V := fun _ ↦ cauchyRiemannJetCoeff J
  set N := Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun _ ↦ -B
  have hN : MemLp N ∞ stripMeasure := Floer.memLp_stationaryJetCoeff
    (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S := fun _ ↦ -B)
    continuous_const continuous_const
  have hM : MemLp M ∞ stripMeasure := memLp_top_const (cauchyRiemannJetCoeff J)
  have hN₀ (z : ℝ × ℝ) (v : F × F × F) : M z (cylinderFoldJetCoeff Θ₀ (1 / 2) z v) =
      (1 / 2 : ℝ) • Θ₀ z.2 (N (z.1 / 2, z.2 / 2) v) := by
    have h := cauchyRiemann_cylinderFoldJetCoeff (A := A₀) (K := K) (σ := 1) (J := J)
      (by norm_num) (fun x ↦ by simp [A₀, he]) hK (z.1 / 2, z.2 / 2) z v
    rwa [hK2, one_mul] at h
  have hN₁ (z : ℝ × ℝ) (v : F × F × F) : M z (cylinderFoldJetCoeff Θ₁ (-(1 / 2)) z v) =
      (1 / 2 : ℝ) • Θ₁ z.2 (N (z.1 / 2, 1 - z.2 / 2) v) := by
    have h := cauchyRiemann_cylinderFoldJetCoeff (A := A₁) (K := K) (σ := -1) (J := J)
      (by norm_num) (fun x ↦ by simp [A₀, A₁, he, hR₀]) hK (z.1 / 2, 1 - z.2 / 2) z v
    rwa [hK2, neg_one_mul] at h
  refine ⟨cylinderFoldW1p hΘ₀ hΘ₁ h₀ h₁, (1 / 2 : ℝ) • cylinderFoldL hm₀ hm₁, fun y ↦ ?_,
    fun x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := surjective_cylinderFoldL hm₀ hm₁ hB₀ hAB₀ ((2 : ℝ) • y)
    exact ⟨x, by rw [smul_apply, hx, smul_smul]; norm_num⟩
  · rw [coe_cylinderFoldW1p, smul_apply]
    exact jetOperator_cylinderFoldL (p := p) hM hN (hΘ₀.of_le one_le_two)
      (hΘ₁.of_le one_le_two) hN₀ hN₁ x

end Fold

/-! ### Green's formula in `W^{1,p}` -/

section Green

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- Green's formula for `∂s + J ∂t` on test sections with boundary values in subspaces which `J`
maps to their orthogonal complements. -/
private theorem integral_inner_cauchyRiemann_testSection (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫)
    (hL₀ : ∀ u ∈ L₀, ∀ v ∈ L₀, ⟪J u, v⟫ = 0) (hL₁ : ∀ u ∈ L₁, ∀ v ∈ L₁, ⟪J u, v⟫ = 0)
    {ξ η : ℝ × ℝ → V} (hξ : ξ ∈ testSection L₀ L₁) (hη : η ∈ testSection L₀ L₁) :
    ∫ z, (⟪cauchyRiemannJetCoeff J (jet ξ z), η z⟫ +
      ⟪ξ z, cauchyRiemannJetCoeff (-J) (jet η z)⟫) ∂stripMeasure = 0 := by
  obtain ⟨-, hξ₀, hξ₁, R, hR⟩ := mem_testSection_iff.1 hξ
  obtain ⟨-, hη₀, hη₁, -⟩ := mem_testSection_iff.1 hη
  have hξ' := contDiff_one_of_mem_testSection hξ
  have hη' := contDiff_one_of_mem_testSection hη
  set Jc : V →L[ℝ] V := J.toLinearMap.toContinuousLinearMap
  have hJη : ContDiff ℝ 1 fun z ↦ J (η z) := Jc.contDiff.comp hη'
  have hdJη (z e : ℝ × ℝ) : fderiv ℝ (fun z ↦ J (η z)) z e = J (fderiv ℝ η z e) := by
    have h := (Jc.hasFDerivAt.comp z (hη'.differentiable one_ne_zero z).hasFDerivAt).fderiv
    exact congr($h e)
  -- The integrand is the difference of the `s`-derivative of `⟪ξ, η⟫` and the `t`-derivative of
  -- `⟪ξ, J η⟫`.
  set f : ℝ × ℝ → ℝ := fun z ↦ ⟪fderiv ℝ ξ z (1, 0), η z⟫ + ⟪ξ z, fderiv ℝ η z (1, 0)⟫
  set g : ℝ × ℝ → ℝ := fun z ↦ ⟪fderiv ℝ ξ z (0, 1), J (η z)⟫ +
    ⟪ξ z, fderiv ℝ (fun z ↦ J (η z)) z (0, 1)⟫
  have hfg (z : ℝ × ℝ) : ⟪cauchyRiemannJetCoeff J (jet ξ z), η z⟫ +
      ⟪ξ z, cauchyRiemannJetCoeff (-J) (jet η z)⟫ = f z - g z := by
    simp only [cauchyRiemannJetCoeff_apply, jet_apply, f, g, hdJη, inner_add_left, inner_add_right,
      hJ, AlmostComplexStructure.neg_apply, inner_neg_right]
    ring
  have := hξ'.continuous_fderiv one_ne_zero
  have := hη'.continuous_fderiv one_ne_zero
  have := hJη.continuous_fderiv one_ne_zero
  have := hξ'.continuous
  have := hη'.continuous
  have := hJη.continuous
  have hf : Integrable f stripMeasure := integrable_of_jet_eq_zero hR (by fun_prop) fun z hz ↦ by
    simp only [jet_apply, Prod.mk_eq_zero] at hz
    simp [f, hz]
  have hg : Integrable g stripMeasure := integrable_of_jet_eq_zero hR (by fun_prop) fun z hz ↦ by
    simp only [jet_apply, Prod.mk_eq_zero] at hz
    simp [g, hz]
  simp_rw [hfg]
  rw [integral_sub hf hg]
  rw [stripMeasure_eq_prod] at hf hg ⊢
  rw [integral_prod_symm _ hf, integral_prod _ hg,
    integral_congr_ae (Eventually.of_forall fun t ↦
      integral_inner_fderiv_add_inner_fderiv_eq_zero hξ' hη' hR t),
    integral_congr_ae (Eventually.of_forall fun s ↦
      integral_inner_fderiv_add_inner_fderiv hξ' hJη s)]
  -- The boundary terms vanish.
  have hb₀ (s : ℝ) : ⟪ξ (s, 0), J (η (s, 0))⟫ = 0 := by
    rw [← neg_eq_zero, ← hJ, hL₀ _ (hξ₀ s) _ (hη₀ s)]
  have hb₁ (s : ℝ) : ⟪ξ (s, 1), J (η (s, 1))⟫ = 0 := by
    rw [← neg_eq_zero, ← hJ, hL₁ _ (hξ₁ s) _ (hη₁ s)]
  simp [hb₀, hb₁]

/-- **Green's formula for the Cauchy--Riemann operator in `W^{1,p}`.** Let `J` be skew-adjoint and
let `L₀` and `L₁` be subspaces which `J` maps to their orthogonal complements, for instance
isotropic subspaces for the symplectic form `⟪J ·, ·⟫`. For conjugate exponents `p` and `q` and
sections `x ∈ W^{1,p}` and `y ∈ W^{1,q}` of the strip with boundary values in `L₀` and `L₁`,
`∫ ⟪∂s x + J ∂t x, y⟫ + ∫ ⟪x, ∂s y - J ∂t y⟫ = 0`: the formal adjoint of `∂s + J ∂t` is
`-(∂s - J ∂t)` with the same boundary conditions. -/
theorem integral_inner_jetOperator_cauchyRiemannJetCoeff_add_eq_zero
    (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫) (hL₀ : ∀ u ∈ L₀, ∀ v ∈ L₀, ⟪J u, v⟫ = 0)
    (hL₁ : ∀ u ∈ L₁, ∀ v ∈ L₁, ⟪J u, v⟫ = 0) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (x : W1p L₀ L₁ p) (y : W1p L₀ L₁ q) :
    ∫ z, ⟪jetOperator p stripMeasure (fun _ ↦ cauchyRiemannJetCoeff J) x z,
        valueL L₀ L₁ q y z⟫ ∂stripMeasure +
      ∫ z, ⟪valueL L₀ L₁ p x z,
        jetOperator q stripMeasure (fun _ ↦ cauchyRiemannJetCoeff (-J)) y z⟫ ∂stripMeasure = 0 := by
  set B := (innerSL ℝ (E := V)).lpPairing stripMeasure p q
  have hB (f : Lp V p stripMeasure) (g : Lp V q stripMeasure) :
      ∫ z, ⟪f z, g z⟫ ∂stripMeasure = B f g :=
    ((innerSL ℝ (E := V)).lpPairing_eq_integral f g).symm
  have hM (J : AlmostComplexStructure V) :
      MemLp (fun _ : ℝ × ℝ ↦ cauchyRiemannJetCoeff J) ∞ stripMeasure :=
    memLp_top_const (cauchyRiemannJetCoeff J)
  -- Both sides are continuous in `x` and in `y`, so it is enough to consider test sections.
  induction x using jetClosure_induction with
  | hP => simp only [hB]; exact isClosed_eq (by fun_prop) (by fun_prop)
  | h ξ =>
  induction y using jetClosure_induction with
  | hP => simp only [hB]; exact isClosed_eq (by fun_prop) (by fun_prop)
  | h η =>
    rw [← integral_add (MemLp.integrable_inner_of_holderConjugate (Lp.memLp _) (Lp.memLp _))
        (MemLp.integrable_inner_of_holderConjugate (Lp.memLp _) (Lp.memLp _)),
      ← integral_inner_cauchyRiemann_testSection hJ hL₀ hL₁ ξ.property η.property]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_jetOperator (hM J) (toW1p L₀ L₁ p ξ : Lp (V × V × V) p stripMeasure),
      coeFn_jetOperator (hM (-J)) (toW1p L₀ L₁ q η : Lp (V × V × V) q stripMeasure),
      coeFn_jetLp p ξ, coeFn_jetLp q η, valueL_toJetClosure (p := p) ξ,
      valueL_toJetClosure (p := q) η] with z h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, h₂, h₅, h₆, coe_toJetClosure, coe_toJetClosure, h₃, h₄]

end Green

/-! ### The Cauchy--Riemann operator on `W^{1,p}` -/

section Isomorphism

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Transversality gives nondegeneracy.** If `e ∘ exp B = R₁ ∘ R₀ ∘ e` for the reflections `R₀`
and `R₁` in disjoint subspaces anticommuting with `J`, then `exp (-B)` fixes no nonzero vector: on
the image under `e` of a fixed vector the two reflections agree. So the stationary operator of `-B`
on the cylinder is nondegenerate. -/
private theorem det_one_sub_dysonSeriesLeft_neg_ne_zero_of_disjoint {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hR₀ : ∀ v, L₀.reflection (J v) = -J (L₀.reflection v))
    (hR₁ : ∀ v, L₁.reflection (J v) = -J (L₁.reflection v)) (hL : Disjoint L₀ L₁)
    (e : Y ≃ₗᵢ[ℝ] V) {B : Y →L[ℝ] Y}
    (hB : ∀ x, e (NormedSpace.exp B x) = L₁.reflection (L₀.reflection (e x))) :
    LinearMap.det ((1 - dysonSeriesLeft (fun _ ↦ -B) 1 : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y) ≠ 0 := by
  have : FiniteDimensional ℝ Y := e.toLinearEquiv.symm.finiteDimensional
  have : CompleteSpace Y := FiniteDimensional.completeSpace ℝ Y
  refine det_one_sub_dysonSeriesLeft_const_ne_zero_iff.2 fun x hx ↦ ?_
  rw [← B.expEquiv_symm_apply, ContinuousLinearEquiv.symm_apply_eq, B.expEquiv_apply] at hx
  have h := hB x
  rw [← hx] at h
  have h' : L₀.reflection (e x) = L₁.reflection (e x) := by
    conv_rhs => rw [h, L₁.reflection_reflection]
  have hJ : Function.Injective J.toLinearMap := fun v w hvw ↦ by
    simpa [J.apply_apply] using congrArg J hvw
  simpa using Submodule.eq_zero_of_reflection_eq_of_disjoint hJ hR₀ hR₁ hL h'

/-- The Cauchy--Riemann operator of the strip in terms of an operator on the cylinder: there are a
stationary operator `D` on the cylinder with dense range, invertible for `2 ≤ p`, and bounded
operators `W` and `P`, with `P` onto, such that `(∂s + J ∂t) ∘ W = P ∘ D`. -/
private theorem exists_comp_eq_comp_denseRange (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫)
    (hL₀ : ∀ u ∈ L₀, ∀ v ∈ L₀, ⟪J u, v⟫ = 0) (hL₁ : ∀ u ∈ L₁, ∀ v ∈ L₁, ⟪J u, v⟫ = 0)
    (hd₀ : Module.finrank ℝ V = 2 * Module.finrank ℝ L₀)
    (hd₁ : Module.finrank ℝ V = 2 * Module.finrank ℝ L₁) (hL : Disjoint L₀ L₁)
    (hp : 1 < p) (hpt : p ≠ ∞) :
    ∃ (n : ℕ) (D : CylinderSobolev.W1p (EuclideanSpace ℂ (Fin n)) p →L[ℝ]
        Lp (EuclideanSpace ℂ (Fin n)) p stripMeasure)
      (W : CylinderSobolev.W1p (EuclideanSpace ℂ (Fin n)) p →L[ℝ] W1p L₀ L₁ p)
      (P : Lp (EuclideanSpace ℂ (Fin n)) p stripMeasure →L[ℝ] Lp V p stripMeasure),
      DenseRange D ∧ (2 ≤ p → D.IsInvertible) ∧ Function.Surjective P ∧ ∀ x,
        jetOperator p stripMeasure (fun _ ↦ cauchyRiemannJetCoeff J) (W x) = P (D x) := by
  have hR₀ := reflection_apply_eq hL₀ hd₀
  have hR₁ := reflection_apply_eq hL₁ hd₁
  obtain ⟨n, e, B, he, hBI, hBω, hB⟩ := exists_frame hJ hR₀ hR₁
  obtain ⟨W, P, hP, hWP⟩ := exists_comp_eq_comp hR₀ e he hBI hB p
  have hdet := det_one_sub_dysonSeriesLeft_neg_ne_zero_of_disjoint hR₀ hR₁ hL e hB
  have hBω' (v w : EuclideanSpace ℂ (Fin n)) :
      (inner ℂ ((-B) v) w).im + (inner ℂ v ((-B) w)).im = 0 := by
    rw [neg_apply, neg_apply, inner_neg_left, inner_neg_right, Complex.neg_im, Complex.neg_im,
      ← neg_add, hBω, neg_zero]
  refine ⟨n, _, W, P, Floer.denseRange_jetOperator_stationaryJetCoeff_comp_subtypeL
    (S := ContinuousMap.const _ (-B)) contDiff_const (fun _ ↦ hBω') hdet hp hpt, fun hp2 ↦
    Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL
      (S := ContinuousMap.const _ (-B)) contDiff_const (fun _ ↦ hBω') hdet hp2 hpt, hP, hWP⟩

/-- The Cauchy--Riemann operator with transverse half-dimensional boundary subspaces has dense range
in `Lᵖ` for `1 < p < ∞`; the version for a skew-adjoint `J`. -/
private theorem denseRange_of_skew (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫)
    (hL₀ : ∀ u ∈ L₀, ∀ v ∈ L₀, ⟪J u, v⟫ = 0) (hL₁ : ∀ u ∈ L₁, ∀ v ∈ L₁, ⟪J u, v⟫ = 0)
    (hd₀ : Module.finrank ℝ V = 2 * Module.finrank ℝ L₀)
    (hd₁ : Module.finrank ℝ V = 2 * Module.finrank ℝ L₁) (hL : Disjoint L₀ L₁)
    (hp : 1 < p) (hpt : p ≠ ∞) :
    DenseRange ((jetOperator p stripMeasure fun _ ↦ cauchyRiemannJetCoeff J).comp
      (W1p L₀ L₁ p).subtypeL) := by
  obtain ⟨n, D, W, P, hD, -, hP, hWP⟩ :=
    exists_comp_eq_comp_denseRange hJ hL₀ hL₁ hd₀ hd₁ hL hp hpt
  refine (hP.denseRange.comp hD P.continuous).mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨W x, by rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]; exact hWP x⟩

variable {ω : SymplecticForm V}

/-- **The Cauchy--Riemann operator of the strip has dense range in `Lᵖ`.** For transverse
Lagrangian subspaces `L₀` and `L₁` and `1 < p < ∞`, the operator
`∂s + J ∂t : W^{1,p}_L(ℝ × [0, 1], V) → Lᵖ(ℝ × [0, 1], V)` has dense range. -/
theorem denseRange_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁)
    (hL : Disjoint L₀ L₁) (hp : 1 < p) (hpt : p ≠ ∞) :
    DenseRange ((jetOperator p stripMeasure fun _ ↦ cauchyRiemannJetCoeff J).comp
      (W1p L₀ L₁ p).subtypeL) :=
  denseRange_of_skew (ω.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    hL₀.two_mul_finrank.symm hL₁.two_mul_finrank.symm hL hp hpt

/-- **The Cauchy--Riemann operator of the strip is injective on `W^{1,p}`.** For transverse
Lagrangian subspaces `L₀` and `L₁` and `1 < p < ∞`, a section `ξ ∈ W^{1,p}` of the strip with
boundary values in `L₀` and `L₁` and `∂s ξ + J ∂t ξ = 0` vanishes: by Green's formula it is
orthogonal to the range of `∂s - J ∂t` in the conjugate exponent, which is dense. -/
theorem injective_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁)
    (hL : Disjoint L₀ L₁) (hp : 1 < p) (hpt : p ≠ ∞) :
    Function.Injective ((jetOperator p stripMeasure fun _ ↦ cauchyRiemannJetCoeff J).comp
      (W1p L₀ L₁ p).subtypeL) := by
  set q := p.conjExponent
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hpt.lt_top
  have hqt : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  have hJ := ω.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg
  have h₀ := hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg
  have h₁ := hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg
  have hdense := denseRange_of_skew (J := -J) (L₀ := L₀) (L₁ := L₁) (p := q)
    (fun v w ↦ by simp [hJ]) (fun u hu v hv ↦ by simp [h₀ u hu v hv])
    (fun u hu v hv ↦ by simp [h₁ u hu v hv]) hL₀.two_mul_finrank.symm hL₁.two_mul_finrank.symm hL
    hq hqt
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  -- The value of `x` pairs to `0` with a dense subset of `L^q`, hence with all of it.
  refine (map_eq_zero_iff _ valueL_injective).1
    (Lp.eq_zero_of_forall_integral_inner_eq_zero (𝕜 := ℝ) hpt hdense fun y ↦ ?_)
  have h := integral_inner_jetOperator_cauchyRiemannJetCoeff_add_eq_zero hJ h₀ h₁ x y
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hx
  rwa [hx, integral_eq_zero_of_ae ((Lp.coeFn_zero V p stripMeasure).mono fun z hz ↦ by
    simp only [hz, Pi.zero_apply, inner_zero_left]), zero_add] at h

/-- **The Cauchy--Riemann operator of the strip is an isomorphism `W^{1,p} ≃ Lᵖ`.** For transverse
Lagrangian subspaces `L₀` and `L₁` and `2 ≤ p < ∞`, the operator
`∂s + J ∂t : W^{1,p}_L(ℝ × [0, 1], V) → Lᵖ(ℝ × [0, 1], V)` is invertible. For `p = 2` this is
`TauCeti.StripSobolev.isInvertible_cauchyRiemann`. -/
theorem isInvertible_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁)
    (hL : Disjoint L₀ L₁) (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ((jetOperator p stripMeasure fun _ ↦ cauchyRiemannJetCoeff J).comp
      (W1p L₀ L₁ p).subtypeL).IsInvertible := by
  have hp1 : 1 < p := ENNReal.one_lt_two.trans_le hp
  have : CompleteSpace (W1p L₀ L₁ p) := (isClosed_jetClosure p _).completeSpace_coe
  refine ContinuousLinearMap.isInvertible_iff_bijective.2
    ⟨injective_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL hg hL₀ hL₁ hL hp1 hpt, fun f ↦ ?_⟩
  obtain ⟨n, D, W, P, -, hD, hP, hWP⟩ := exists_comp_eq_comp_denseRange
    (ω.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg)
    (hL₀.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    (hL₁.isIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner hg)
    hL₀.two_mul_finrank.symm hL₁.two_mul_finrank.symm hL hp1 hpt
  obtain ⟨y, rfl⟩ := hP f
  obtain ⟨x, rfl⟩ := (hD hp).bijective.surjective y
  exact ⟨W x, by rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]; exact hWP x⟩

end Isomorphism

section Compatible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ω : SymplecticForm V}

/-- **The Cauchy--Riemann operator of a compatible structure is an isomorphism `W^{1,p} ≃ Lᵖ`.**
This is `TauCeti.StripSobolev.isInvertible_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL` for an
almost complex structure `J` compatible with `ω`, whose metric `ω(·, J ·)` need not be related to
the norm of `V`. So it applies to two compatible structures on the same space. -/
theorem isInvertible_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL_of_compatible
    (hJ : ω.Compatible J) (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁)
    (hL : Disjoint L₀ L₁) (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ((jetOperator p stripMeasure fun _ ↦ cauchyRiemannJetCoeff J).comp
      (W1p L₀ L₁ p).subtypeL).IsInvertible := by
  -- The metric of `J` is the pullback of the Euclidean inner product by a linear equivalence.
  obtain ⟨e, he⟩ := exists_linearEquiv_inner_eq_of_posDef
    (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) (by simp)
    ((ω.tames_iff_associated_pos J).1 hJ.tames) hJ.associatedBilinForm_isSymm
  have hinv := isInvertible_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL (ω := ω.transport e)
    (J := J.transport e) (L₀ := L₀.map e.toLinearMap) (L₁ := L₁.map e.toLinearMap)
    (fun v w ↦ by
      rw [SymplecticForm.transport_apply, AlmostComplexStructure.transport_apply,
        e.symm_apply_apply, ← SymplecticForm.associatedBilinForm_apply, ← he, e.apply_symm_apply,
        e.apply_symm_apply])
    hL₀.map_transport hL₁.map_transport
    (Submodule.disjoint_map e.injective hL) hp hpt
  let Φ : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := e.toContinuousLinearEquiv
  let Ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V := e.toContinuousLinearEquiv.symm
  have hΨΦ : Ψ.comp Φ = .id ℝ V := e.toContinuousLinearEquiv.coe_symm_comp_coe
  have hΦΨ : Φ.comp Ψ = .id ℝ _ := e.toContinuousLinearEquiv.coe_comp_coe_symm
  obtain ⟨f, f', h⟩ := exists_jetOperator_firstOrderJetCoeff_frame_eq_comp (p := p)
    (Φ := fun _ ↦ Φ) (Ψ := fun _ ↦ Ψ) (B := ‖Φ‖) (B' := 0) (D := ‖Ψ‖)
    (A := fun _ ↦ LinearMap.toContinuousLinearMap (J.transport e).toLinearMap) (C := fun _ ↦ 0)
    contDiff_const
    (fun ξ hξ ↦ frame_mem_testSection_of_mapsTo (G₀ := L₀.map e.toLinearMap)
      (G₁ := L₁.map e.toLinearMap) contDiff_const (fun _ v hv ↦ by simpa [Φ] using hv)
      (fun _ v hv ↦ by simpa [Φ] using hv) hξ)
    (fun _ ↦ le_rfl) (fun _ ↦ by
      rw [fderiv_const_apply]
      exact ContinuousLinearMap.opNorm_zero.le) contDiff_const
    (fun η hη ↦ frame_mem_testSection_of_mapsTo contDiff_const
      (by rintro _ _ ⟨v, hv, rfl⟩; simpa [Φ, Ψ] using hv)
      (by rintro _ _ ⟨v, hv, rfl⟩; simpa [Φ, Ψ] using hv) hη)
    (fun _ ↦ le_rfl) (fun _ ↦ hΨΦ) (fun _ ↦ hΦΨ)
    (memLp_top_const (firstOrderJetCoeff _ _))
  have hcoeff : (fun _ : ℝ × ℝ ↦ cauchyRiemannJetCoeff J) = fun z ↦ firstOrderJetCoeff
      (Ψ.comp ((LinearMap.toContinuousLinearMap (J.transport e).toLinearMap).comp Φ))
      (Ψ.comp ((0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] _).comp Φ +
        fderiv ℝ (fun _ : ℝ × ℝ ↦ Φ) z (1, 0) +
          (LinearMap.toContinuousLinearMap (J.transport e).toLinearMap).comp
            (fderiv ℝ (fun _ : ℝ × ℝ ↦ Φ) z (0, 1)))) := by
    refine funext fun z ↦ ContinuousLinearMap.ext fun v ↦ ?_
    simp [Φ, Ψ]
  rw [cauchyRiemannJetCoeff_def] at hinv
  rw [hcoeff, h, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv]
  exact hinv

end Compatible

end TauCeti.StripSobolev
