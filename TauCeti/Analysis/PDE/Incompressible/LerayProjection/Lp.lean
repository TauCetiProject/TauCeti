/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
public import TauCeti.Analysis.PDE.Incompressible.PressureOperator
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests

/-!
# The Leray projection on `Lᵖ`

Let `E` be a finite-dimensional real inner product space of dimension `d`. For `1 < p < ∞`, the
Leray projection extends from `L² ∩ Lᵖ` to a bounded projection of `Lᵖ(E; E)` onto the closed
subspace of solenoidal fields, and its kernel is the closure in `Lᵖ` of the gradients of test
functions. This is the **Helmholtz decomposition** of `Lᵖ(E; E)`.

The projection is constructed from the pressure operator `Π`. In the direction of `v ∈ E`,

`⟪v, ℙu⟫ = ⟪v, u⟫ + Π (v ⊗ u)`,

which is the formula `(ℙu)ⱼ = uⱼ + ∑ₖ Rⱼ Rₖ uₖ` with the Riesz transforms.

## The argument

The function `Π (v ⊗ u)` is the only solution of `-Δq = ∂_v (div u)` in a Lebesgue space
(`TauCeti.ae_eq_pressureOperator_rankOne_iff`). If `u` is solenoidal then this solution is `0`,
and if `u` is a weak gradient then it is `-⟪v, u⟫`. So `ℙ` fixes the solenoidal fields and
annihilates the weak gradients. For `p = 2`, the Helmholtz–Weyl decomposition then shows that `ℙ`
is the orthogonal projection `TauCeti.lerayProjection`.

The operators for different `p` agree, since the pressure operators do. That `ℙu` is solenoidal,
and that the projections on `Lᵖ` and on the dual space `L^q` are adjoint, therefore follow from
the case `p = 2`, because `L² ∩ Lᵖ` is dense in `Lᵖ`. Finally, a functional on `Lᵖ` that vanishes
on the test gradients is the pairing with a solenoidal field `w ∈ L^q`. If `ℙu = 0`, its value at
`u` is `∫ ⟪w, u⟫ = ∫ ⟪ℙw, u⟫ = ∫ ⟪w, ℙu⟫ = 0`, so `u` is a limit of test gradients.

## Main declarations

* `TauCeti.lerayProjectionLp`: the Leray projection on `Lᵖ(E; E)`, `1 < p < ∞`, with
  `TauCeti.innerSL_compLp_lerayProjectionLp` its formula in terms of the pressure operator and
  `TauCeti.norm_lerayProjectionLp_le` the bound `‖ℙ‖ ≤ 1 + d ‖Π‖`.
* `TauCeti.lerayProjectionLp_ae_eq`, `TauCeti.lerayProjectionLp_two` and
  `TauCeti.lerayProjectionLp_ae_eq_lerayProjection`: the projections for different exponents
  agree, and for `p = 2` the projection is the orthogonal one.
* `TauCeti.range_lerayProjectionLp` and `TauCeti.ker_lerayProjectionLp`: the range is the space
  of solenoidal fields and the kernel is the closure of the test gradients.
* `TauCeti.lerayProjectionLp_lerayProjectionLp`: the projection is idempotent.
* `TauCeti.lerayProjectionLp_translateLp` and `TauCeti.HasWeakLineDerivOn.lerayProjectionLp`: the
  projection commutes with translations, hence with weak derivatives.
* `TauCeti.integral_inner_lerayProjectionLp_left_eq_right`: the projections on `Lᵖ` and `L^q`,
  `1/p + 1/q = 1`, are adjoint.

## References

* T. Tao, *254A, Notes 2: Weak solutions of the Navier–Stokes equations*, 2018, Proposition 13.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, §1.3.
-/

public section

noncomputable section

open InnerProductSpace Laplacian LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The **Leray projection** `ℙ` on `Lᵖ(E; E)`, `1 < p < ∞`: the bounded projection onto the
solenoidal fields whose kernel is the closure of the test gradients. It is
`ℙu = u + ∑ᵢ Π (eᵢ ⊗ u) eᵢ`, with `Π` the pressure operator and `eᵢ` the standard orthonormal basis;
`TauCeti.innerSL_compLp_lerayProjectionLp` is the formula without a basis. -/
def lerayProjectionLp (hp₁ : 1 < p) (hp : p ≠ ∞) :
    Lp E p (volume : Measure E) →L[ℝ] Lp E p (volume : Measure E) :=
  ContinuousLinearMap.id ℝ _ + ∑ i,
    (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i)).compLpL p volume ∘L
      pressureOperator hp₁ hp ∘L
        (rankOne ℝ (stdOrthonormalBasis ℝ E i) : E →L[ℝ] E →L[ℝ] E).compLpL p volume

/-- **The Leray projection in terms of the pressure operator**: for every vector `v`,
`⟪v, ℙu⟫ = ⟪v, u⟫ + Π (v ⊗ u)`. -/
theorem innerSL_compLp_lerayProjectionLp (hp₁ : 1 < p) (hp : p ≠ ∞) (v : E)
    (u : Lp E p (volume : Measure E)) :
    (innerSL ℝ v).compLp (lerayProjectionLp hp₁ hp u) = (innerSL ℝ v).compLp u +
      pressureOperator hp₁ hp ((rankOne ℝ v : E →L[ℝ] E →L[ℝ] E).compLp u) := by
  set b := stdOrthonormalBasis ℝ E
  -- `v ↦ Π (v ⊗ u)` is linear.
  let T : E →ₗ[ℝ] Lp ℝ p (volume : Measure E) :=
    { toFun w := pressureOperator hp₁ hp ((rankOne ℝ w : E →L[ℝ] E →L[ℝ] E).compLp u)
      map_add' w z := by
        rw [← map_add, ← ContinuousLinearMap.add_compLp]
        congr 2
        ext
        simp
      map_smul' c w := by
        rw [RingHom.id_apply, ← map_smul, ← ContinuousLinearMap.smul_compLp]
        congr 2
        ext
        simp }
  have hT : T v = ∑ i, ⟪b i, v⟫ • T (b i) := by
    conv_lhs => rw [← b.sum_repr' v]
    simp
  have h : (innerSL ℝ v).compLpL p volume (lerayProjectionLp hp₁ hp u) =
      (innerSL ℝ v).compLpL p volume u + T v := by
    rw [hT, lerayProjectionLp]
    simp only [add_apply, sum_apply, map_add, map_sum, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.compLpL_toSpanSingleton,
      innerSL_apply_apply, real_inner_comm v]
    simp [T, b]
  simpa only [ContinuousLinearMap.compLpL_apply, T, LinearMap.coe_mk, AddHom.coe_mk] using h

/-- The Leray projection on `Lᵖ` is bounded, with `‖ℙ‖ ≤ 1 + d ‖Π‖`. Here `d` is the dimension of
`E`, and `‖Π‖` is the operator norm of the pressure operator on `Lᵖ`, which depends only on `E`
and `p`. -/
theorem norm_lerayProjectionLp_le (hp₁ : 1 < p) (hp : p ≠ ∞) :
    ‖lerayProjectionLp (E := E) hp₁ hp‖ ≤
      1 + Module.finrank ℝ E * ‖pressureOperator (E := E) hp₁ hp‖ := by
  set b := stdOrthonormalBasis ℝ E
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hterm (i) : ‖(ContinuousLinearMap.toSpanSingleton ℝ (b i)).compLpL p volume
      (pressureOperator hp₁ hp ((rankOne ℝ (b i) : E →L[ℝ] E →L[ℝ] E).compLpL p volume u))‖ ≤
      ‖pressureOperator (E := E) hp₁ hp‖ * ‖u‖ := by
    have h₁ : ‖(rankOne ℝ (b i) : E →L[ℝ] E →L[ℝ] E).compLpL p volume u‖ ≤ ‖u‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(rankOne ℝ (b i) : E →L[ℝ] E →L[ℝ] E).coeFn_compLpL u] with x hx
      rw [hx]
      simp
    refine le_trans (Lp.norm_le_norm_of_ae_le ?_)
      (ContinuousLinearMap.le_opNorm_of_le (f := pressureOperator (E := E) hp₁ hp) h₁)
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (b i)).coeFn_compLpL
      (pressureOperator hp₁ hp ((rankOne ℝ (b i) : E →L[ℝ] E →L[ℝ] E).compLpL p volume u))]
      with x hx
    rw [hx]
    simp [norm_smul]
  simp only [lerayProjectionLp, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  refine (norm_add_le_of_le le_rfl (norm_sum_le_of_le _ fun i _ ↦ hterm i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The Leray projection on `Lᵖ` commutes with translations**, since the pressure operator
does. -/
theorem lerayProjectionLp_translateLp (hp₁ : 1 < p) (hp : p ≠ ∞) (a : E)
    (u : Lp E p (volume : Measure E)) :
    lerayProjectionLp hp₁ hp (volume.translateLp p a u) =
      volume.translateLp p a (lerayProjectionLp hp₁ hp u) := by
  simp only [lerayProjectionLp, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.compLpL_translateLp,
    pressureOperator_translateLp, LinearIsometryEquiv.map_add, map_sum]

/-- **The Leray projection on `Lᵖ` commutes with weak derivatives**: if `u ∈ Lᵖ` has weak
derivative `u' ∈ Lᵖ` in the direction `v` on the whole space, then `ℙu` has weak derivative
`ℙu'`. -/
theorem HasWeakLineDerivOn.lerayProjectionLp (hp₁ : 1 < p) (hp : p ≠ ∞)
    {u u' : Lp E p (volume : Measure E)} {v : E} (h : HasWeakLineDerivOn volume ⊤ u u' v) :
    HasWeakLineDerivOn volume ⊤ (TauCeti.lerayProjectionLp hp₁ hp u)
      (TauCeti.lerayProjectionLp hp₁ hp u') v :=
  h.map_of_translateLp _ (lerayProjectionLp_translateLp hp₁ hp) hp hp

/-- The pointwise form of `TauCeti.innerSL_compLp_lerayProjectionLp`: almost everywhere,
`⟪v, ℙu⟫ = ⟪v, u⟫ + Π(v ⊗ u)`. -/
theorem inner_lerayProjectionLp_ae_eq (hp₁ : 1 < p) (hp : p ≠ ∞) (v : E)
    (u : Lp E p (volume : Measure E)) :
    (fun x ↦ ⟪v, lerayProjectionLp hp₁ hp u x⟫) =ᵐ[volume] fun x ↦ ⟪v, u x⟫ +
      pressureOperator hp₁ hp ((rankOne ℝ v : E →L[ℝ] E →L[ℝ] E).compLp u) x := by
  filter_upwards [(innerSL ℝ v).coeFn_compLp (lerayProjectionLp hp₁ hp u),
    (innerSL ℝ v).coeFn_compLp u, Lp.coeFn_add ((innerSL ℝ v).compLp u)
      (pressureOperator hp₁ hp ((rankOne ℝ v : E →L[ℝ] E →L[ℝ] E).compLp u))] with x h₁ h₂ h₃
  rw [innerSL_apply_apply] at h₁ h₂
  rw [← h₁, innerSL_compLp_lerayProjectionLp, h₃, Pi.add_apply, h₂]

/-- **The Leray projection does not depend on the exponent**: if `u ∈ Lᵖ ∩ L^q`, then the Leray
projections on `Lᵖ` and on `L^q` send `u` to the same field. -/
theorem lerayProjectionLp_ae_eq (hp₁ : 1 < p) (hp : p ≠ ∞) (hq₁ : 1 < q) (hq : q ≠ ∞)
    {u : Lp E p (volume : Measure E)} {v : Lp E q (volume : Measure E)} (huv : u =ᵐ[volume] v) :
    lerayProjectionLp hp₁ hp u =ᵐ[volume] lerayProjectionLp hq₁ hq v := by
  refine ae_eq_of_forall_inner (𝕜 := ℝ) fun w ↦ ?_
  let L : E →L[ℝ] E →L[ℝ] E := rankOne ℝ w
  have hL : L.compLp u =ᵐ[volume] L.compLp v := by
    filter_upwards [L.coeFn_compLp u, L.coeFn_compLp v, huv] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  filter_upwards [inner_lerayProjectionLp_ae_eq hp₁ hp w u,
    inner_lerayProjectionLp_ae_eq hq₁ hq w v, pressureOperator_ae_eq hp₁ hp hq₁ hq hL, huv]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

/-- The Leray projection fixes the solenoidal fields, which is one direction of
`TauCeti.lerayProjectionLp_eq_self_iff`. -/
private theorem lerayProjectionLp_of_mem_solenoidalLp (hp₁ : 1 < p) (hp : p ≠ ∞)
    {u : Lp E p (volume : Measure E)} (hu : u ∈ solenoidalLp E p volume) :
    lerayProjectionLp hp₁ hp u = u := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ((subsingleton_Lp_iff (zero_lt_one.trans hp₁).ne' hp).2 (.inl hE)).elim _ _
  refine Lp.ext (ae_eq_of_forall_inner (𝕜 := ℝ) fun v ↦ ?_)
  have h0 := (ae_eq_pressureOperator_rankOne_iff hp₁ hp v u one_le_two ENNReal.ofNat_ne_top
    (q := fun _ ↦ 0) MemLp.zero).2 fun φ ↦ by
      simp only [mul_zero, integral_zero,
        mem_solenoidalLp_iff_integral_inner_eq_zero.1 hu (∂_{v} φ), neg_zero]
  filter_upwards [inner_lerayProjectionLp_ae_eq hp₁ hp v u, h0] with x h₁ h₂
  rw [h₁, ← h₂, add_zero]

/-- **The Leray projection annihilates the weak gradients in `Lᵖ`.** -/
theorem HasWeakFDerivOn.lerayProjectionLp_eq_zero (hp₁ : 1 < p) (hp : p ≠ ∞) {π : E → ℝ}
    {w : Lp E p (volume : Measure E)}
    (hπ : HasWeakFDerivOn volume ⊤ π fun x ↦ innerSL ℝ (w x)) :
    lerayProjectionLp hp₁ hp w = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ((subsingleton_Lp_iff (zero_lt_one.trans hp₁).ne' hp).2 (.inl hE)).elim _ _
  refine Lp.ext (ae_eq_of_forall_inner (𝕜 := ℝ) fun v ↦ ?_)
  have h0 := (ae_eq_pressureOperator_rankOne_iff hp₁ hp v w Fact.out hp
    (q := fun x ↦ -⟪v, w x⟫) ((Lp.memLp w).const_inner v).neg).2 fun φ ↦ by
      have h₁ := (hπ.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul
        (laplacianCLM ℝ E _ φ)
      simp_rw [← TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_laplacianCLM,
        TestFunction.laplacianCLM_apply] at h₁
      rw [hπ.integral_laplacian_smul_eq_neg_integral_inner (∂_{v} φ)] at h₁
      simpa [real_inner_comm, integral_neg, -TestFunction.lineDerivOp_apply] using h₁.symm
  filter_upwards [inner_lerayProjectionLp_ae_eq hp₁ hp v w, h0, Lp.coeFn_zero E p volume]
    with x h₁ h₂ h₃
  rw [h₁, ← h₂, h₃]
  simp

/-- The Leray projection annihilates the class in `Lᵖ` of a bundled test gradient. -/
@[simp]
theorem lerayProjectionLp_ambientToLp_gradientCLM (hp₁ : 1 < p) (hp : p ≠ ∞)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    lerayProjectionLp hp₁ hp
      (TestFunction.ambientToLp ℝ p volume (TestFunction.gradientCLM φ)) = 0 := by
  refine HasWeakFDerivOn.lerayProjectionLp_eq_zero hp₁ hp (π := φ)
    ((hasWeakFDerivOn_testFunction (μ := volume) φ).congr_ae_deriv ?_)
  rw [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := p) (ν := volume)
    (TestFunction.gradientCLM φ)] with x hx
  rw [hx, TestFunction.gradientCLM_apply]

/-- On `L²`, the Leray projection is the orthogonal projection onto the solenoidal fields. -/
@[simp]
theorem lerayProjectionLp_two :
    lerayProjectionLp ENNReal.one_lt_two ENNReal.ofNat_ne_top =
      lerayProjection (volume : Measure E) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  obtain ⟨π, hπ⟩ := mem_wassersteinTangentSpace_iff_exists_hasWeakFDerivOn.1
    (sub_lerayProjection_mem_wassersteinTangentSpace u)
  have h := hπ.lerayProjectionLp_eq_zero ENNReal.one_lt_two ENNReal.ofNat_ne_top
  rwa [map_sub, lerayProjectionLp_of_mem_solenoidalLp _ _ (lerayProjection_apply_mem u),
    sub_eq_zero] at h

/-- **The Leray projection on `Lᵖ` extends the one on `L²`**: the two agree almost everywhere on
every `u ∈ L² ∩ Lᵖ`. -/
theorem lerayProjectionLp_ae_eq_lerayProjection (hp₁ : 1 < p) (hp : p ≠ ∞)
    {u : Lp E p (volume : Measure E)} {v : Lp E 2 (volume : Measure E)} (huv : u =ᵐ[volume] v) :
    lerayProjectionLp hp₁ hp u =ᵐ[volume] lerayProjection volume v := by
  rw [← lerayProjectionLp_two]
  exact lerayProjectionLp_ae_eq _ _ _ _ huv

/-- The Leray projection of a field is solenoidal. -/
theorem lerayProjectionLp_apply_mem (hp₁ : 1 < p) (hp : p ≠ ∞)
    (u : Lp E p (volume : Measure E)) :
    lerayProjectionLp hp₁ hp u ∈ solenoidalLp E p volume := by
  -- The solenoidal fields are closed, so it suffices to consider `u ∈ L² ∩ Lᵖ`.
  refine (dense_lpTwoSubmodule hp).induction (P := fun u ↦
    lerayProjectionLp hp₁ hp u ∈ solenoidalLp E p volume) (fun u hu ↦ ?_)
    ((solenoidalLp E p volume).isClosed.preimage (lerayProjectionLp hp₁ hp).continuous) u
  have hu₂ : MemLp u 2 volume := (mem_lpTwoSubmodule u).1 hu
  have h := lerayProjectionLp_ae_eq_lerayProjection hp₁ hp hu₂.coeFn_toLp.symm
  have hs := mem_solenoidalLp_iff.1 (lerayProjection_apply_mem (hu₂.toLp u))
  exact mem_solenoidalLp_iff.2 (hs.congr_ae h.symm.restrict)

/-- The Leray projection fixes exactly the solenoidal fields. -/
@[simp]
theorem lerayProjectionLp_eq_self_iff (hp₁ : 1 < p) (hp : p ≠ ∞)
    {u : Lp E p (volume : Measure E)} :
    lerayProjectionLp hp₁ hp u = u ↔ u ∈ solenoidalLp E p volume :=
  ⟨fun h ↦ h ▸ lerayProjectionLp_apply_mem hp₁ hp u, lerayProjectionLp_of_mem_solenoidalLp hp₁ hp⟩

/-- The Leray projection is idempotent. -/
@[simp]
theorem lerayProjectionLp_lerayProjectionLp (hp₁ : 1 < p) (hp : p ≠ ∞)
    (u : Lp E p (volume : Measure E)) :
    lerayProjectionLp hp₁ hp (lerayProjectionLp hp₁ hp u) = lerayProjectionLp hp₁ hp u :=
  (lerayProjectionLp_eq_self_iff hp₁ hp).2 (lerayProjectionLp_apply_mem hp₁ hp u)

/-- The range of the Leray projection is the space of solenoidal fields. -/
@[simp]
theorem range_lerayProjectionLp (hp₁ : 1 < p) (hp : p ≠ ∞) :
    (lerayProjectionLp (E := E) hp₁ hp).range = (solenoidalLp E p volume).toSubmodule := by
  ext u
  rw [LinearMap.mem_range, ClosedSubmodule.mem_toSubmodule_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ lerayProjectionLp_apply_mem hp₁ hp w,
    fun h ↦ ⟨u, lerayProjectionLp_of_mem_solenoidalLp hp₁ hp h⟩⟩

/-- On `L²`, the adjointness relation is the self-adjointness of the orthogonal projection. -/
private theorem integral_inner_lerayProjectionLp_of_memLp_two (hp₁ : 1 < p) (hp : p ≠ ∞)
    (hq₁ : 1 < q) (hq : q ≠ ∞) {u : Lp E p (volume : Measure E)}
    {v : Lp E q (volume : Measure E)} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ∫ x, ⟪lerayProjectionLp hp₁ hp u x, v x⟫ = ∫ x, ⟪u x, lerayProjectionLp hq₁ hq v x⟫ := by
  have h := inner_lerayProjection_left_eq_right (μ := volume) (hu.toLp u) (hv.toLp v)
  rw [L2.inner_def, L2.inner_def] at h
  refine (integral_congr_ae ?_).trans (h.trans (integral_congr_ae ?_))
  · filter_upwards [lerayProjectionLp_ae_eq_lerayProjection hp₁ hp hu.coeFn_toLp.symm,
      hv.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
  · filter_upwards [lerayProjectionLp_ae_eq_lerayProjection hq₁ hq hv.coeFn_toLp.symm,
      hu.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]

/-- **The Leray projections on `Lᵖ` and on its dual `L^q` are adjoint**: if `1/p + 1/q = 1`, then
`∫ ⟪ℙu, v⟫ = ∫ ⟪u, ℙv⟫` for all `u ∈ Lᵖ` and `v ∈ L^q`. -/
theorem integral_inner_lerayProjectionLp_left_eq_right [p.HolderConjugate q] (hp₁ : 1 < p)
    (hp : p ≠ ∞) (hq₁ : 1 < q) (hq : q ≠ ∞) (u : Lp E p (volume : Measure E))
    (v : Lp E q (volume : Measure E)) :
    ∫ x, ⟪lerayProjectionLp hp₁ hp u x, v x⟫ = ∫ x, ⟪u x, lerayProjectionLp hq₁ hq v x⟫ := by
  have : q.HolderConjugate p := .symm
  -- Both sides are continuous in `v` and in `u`, so it suffices that both lie in `L²`.
  suffices h : ⇑((Lp.memLp (lerayProjectionLp hp₁ hp u)).innerLpCLM ℝ (q' := q)) =
      ⇑((Lp.memLp u).innerLpCLM ℝ (q' := q) ∘L lerayProjectionLp hq₁ hq) by
    simpa using congrFun h v
  refine Continuous.ext_on (dense_lpTwoSubmodule hq) (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) fun v hv ↦ ?_
  suffices h : ⇑((Lp.memLp v).innerLpCLM ℝ (q' := p) ∘L lerayProjectionLp hp₁ hp) =
      ⇑((Lp.memLp (lerayProjectionLp hq₁ hq v)).innerLpCLM ℝ (q' := p)) by
    simpa [real_inner_comm] using congrFun h u
  refine Continuous.ext_on (dense_lpTwoSubmodule hp) (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) fun u hu ↦ ?_
  simpa [real_inner_comm] using integral_inner_lerayProjectionLp_of_memLp_two hp₁ hp hq₁ hq
    ((mem_lpTwoSubmodule u).1 hu) ((mem_lpTwoSubmodule v).1 hv)

/-- **The Helmholtz decomposition of `Lᵖ`**: the kernel of the Leray projection is the closure in
`Lᵖ` of the gradients of test functions. -/
@[simp]
theorem ker_lerayProjectionLp (hp₁ : 1 < p) (hp : p ≠ ∞) :
    (lerayProjectionLp (E := E) hp₁ hp).ker =
      (TestFunction.ambientToLp ℝ p volume ∘L
        (TestFunction.gradientCLM : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] _)).range.topologicalClosure := by
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.topologicalClosure_minimal _ ?_
    (lerayProjectionLp hp₁ hp).isClosed_ker)
  · -- A functional that vanishes on the test gradients is the pairing with a solenoidal field
    -- `w`, so its value at `u` is `∫ ⟪w, u⟫ = ∫ ⟪ℙw, u⟫ = ∫ ⟪w, ℙu⟫ = 0`.
    refine (Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero _ _).2 fun Λ hΛ ↦ ?_
    let q := p.conjExponent
    have hpq : p.HolderConjugate q := .conjExponent Fact.out
    have hqp : q.HolderConjugate p := hpq.symm
    have hq₁ : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp.lt_top
    have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp₁).ne
    have : Fact (1 ≤ q) := ⟨hq₁.le⟩
    obtain ⟨w, rfl⟩ := Lp.exists_innerLpCLM_eq (p := q) hp₁ hp Λ
    have hws : w ∈ solenoidalLp E q volume := by
      refine mem_solenoidalLp_iff_integral_inner_eq_zero.2 fun φ ↦ ?_
      rw [← hΛ _ ⟨φ, rfl⟩, MemLp.innerLpCLM_apply]
      refine integral_congr_ae ?_
      filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := p) (ν := volume)
        (TestFunction.gradientCLM φ)] with x hx
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hx,
        TestFunction.gradientCLM_apply]
    have hu0 : lerayProjectionLp hp₁ hp u = 0 := LinearMap.mem_ker.1 hu
    rw [MemLp.innerLpCLM_apply, ← lerayProjectionLp_of_mem_solenoidalLp hq₁ hq hws,
      integral_inner_lerayProjectionLp_left_eq_right hq₁ hq hp₁ hp, hu0]
    simp
  · rintro _ ⟨φ, rfl⟩
    exact LinearMap.mem_ker.2 (lerayProjectionLp_ambientToLp_gradientCLM hp₁ hp φ)

end TauCeti
