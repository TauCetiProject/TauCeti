/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.Analysis.Fredholm.Constraint
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.LowerBound
import TauCeti.Analysis.Sobolev.Conformal.Evaluation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Gluing a cylinder operator with a one-dimensional kernel into an end, with one constraint

Let `Φ` be a conformal band chart of an end of an open set `U ⊆ ℝ × ℝ`, for a conformal metric
`ρ (ds² + dt²)` of bounded geometry. Let `D` be a first-order operator on `U`, realized from
`W^{1,p}_0(U, V)` to `Lᵖ(U, W)` of the metric, and `D_N` a first-order operator on the cylinder
`ℝ × S¹`, whose coefficient fields match along the end. Gluing the cylinder into the end along a
neck of length `2R` gives operators `D'` on `U`, with right inverses bounded independently of `R`
when `D` and `D_N` have right inverses
(`TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`).

Suppose now that `D` is invertible and that the kernel of `D_N` is a line, as for a rigid regular
solution of a nonlinear equation on `U` and a regular solution of index one on the cylinder. Then
`D'` is onto but not injective, and this file completes it by one scalar condition. For a point `z₀`
of the cylinder and a functional `l` on `V`, the **end constraint** of a section `ξ` is the number
`l (ξ (Φ.chart (z₀ + (2R, 0))))` (`TauCeti.ConformalBandChart.endConstraint`): the point is where
the glued cylinder has its point `z₀`. It depends continuously on `R` in the operator norm
(`TauCeti.ConformalBandChart.continuousOn_endConstraint`). If `l` does not vanish at `z₀` on the
kernel of `D_N`, then for `2 < p < ∞` the operator `(D', end constraint)` onto `Lᵖ(U, W) × ℝ` has an
inverse bounded independently of `R`
(`TauCeti.ConformalBandChart.exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint`).

* **A right inverse.** The kernel element `y` of `D_N`, translated by `2R` and transferred to the
  end, is nearly in the kernel of `D'`
  (`TauCeti.ConformalBandChart.exists_forall_ge_norm_jetOperator_areaTransfer_translateLp_le`), and
  its end constraint is `l (y z₀) ≠ 0`. With it a right inverse of `D'` is corrected to one of the
  pair (`ContinuousLinearMap.exists_inverse_prod_of_norm_comp_le`).
* **It is two-sided**, since the pair is injective: `‖ξ‖` is at most a constant times
  `‖D' ξ‖ + |l (ξ (Φ.chart (z₀ + (2R, 0))))|`
  (`TauCeti.ConformalBandChart.exists_forall_ge_norm_add_norm_le_coprod_jetOperator_endGluing`). No
  knowledge of the dimension of the kernel of `D'` on `W^{1,p}_0(U, V)` is needed.

**Stabilization.** In a family of equations an isolated solution on `U` need not be regular for its
own parameter: only the operator `(ξ, σ) ↦ D ξ + ι σ` is invertible, where `ι : S → Lᵖ(U, W)` is the
derivative in the parameters. If the values of `ι` vanish far out on the end, the stabilized
operators `(ξ, σ) ↦ (D' ξ + ι σ, end constraint of ξ)` have inverses bounded independently of `R`
(`ConformalBandChart.exists_forall_ge_exists_inverse_coprod_jetOperator_prod_endConstraint`). The
proof is the one above, and the statement without `ι` is the case of the zero space.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on uniform right inverses along long necks.
-/

public section

open Set Function Filter MeasureTheory
open TauCeti.StripSobolev (stripMeasure translate translateLp coe_translate)
open TauCeti.ConformalSobolev (HasBoundedGeometry areaMeasure)
open scoped ENNReal

namespace TauCeti.ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {ρ β : ℝ × ℝ → ℝ}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The end constraint -/

/-- **The end constraint.** For a point `z₀` of the cylinder (in band coordinates), a functional
`l` on `V` and a gluing parameter `R`, the linear condition
`ξ ↦ l (ξ (Φ.chart (z₀ + (2R, 0))))` on `W^{1,p}_0(U, V)`, read through the continuous
representative: at this point of the end a map pre-glued from a map `v` of the cylinder has the
value `v z₀`. -/
noncomputable def endConstraint (hρ : HasBoundedGeometry U ρ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) (R : ℝ) : ConformalSobolev.W1p V U ρ p →L[ℝ] ℝ :=
  (l.comp (BoundedContinuousFunction.evalCLM ℝ (Φ.chart (z₀ + (2 * R, 0))))).comp
    (ConformalSobolev.continuousValue p hρ)

/-- The end constraint reads the continuous representative at `Φ.chart (z₀ + (2R, 0))`. -/
@[simp]
theorem endConstraint_apply (hρ : HasBoundedGeometry U ρ) (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) (R : ℝ)
    (ξ : ConformalSobolev.W1p V U ρ p) :
    Φ.endConstraint hρ p z₀ l R ξ =
      l (ConformalSobolev.continuousValue p hρ ξ (Φ.chart (z₀ + (2 * R, 0)))) :=
  (rfl)

/-- The end constraint is bounded independently of the gluing parameter. -/
theorem norm_endConstraint_le (hρ : HasBoundedGeometry U ρ) (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) (R : ℝ) :
    ‖Φ.endConstraint hρ p z₀ l R‖ ≤
      ‖l‖ * ‖ConformalSobolev.continuousValue (V := V) p hρ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  rw [endConstraint_apply, mul_assoc]
  exact l.le_opNorm_of_le ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans
    (ContinuousLinearMap.le_opNorm _ ξ))

/-- **The end constraint is continuous in the gluing parameter.** For `2 < p < ∞` the end
constraints depend continuously on `R` in the operator norm, as long as the point
`Φ.chart (z₀ + (2R, 0))` at which they read the section lies in `U`. -/
theorem continuousOn_endConstraint (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) :
    ContinuousOn (Φ.endConstraint hρ p z₀ l) {R | Φ.chart (z₀ + (2 * R, 0)) ∈ U} := by
  have hc : Continuous fun R : ℝ ↦ Φ.chart (z₀ + (2 * R, 0)) :=
    Φ.continuous_chart.comp (by fun_prop)
  exact ((ContinuousLinearMap.compL ℝ _ V ℝ l).continuous.comp_continuousOn
    ((ConformalSobolev.continuousOn_evalCLM_comp_continuousValue hρ hp hpt).comp hc.continuousOn
      fun _ hR ↦ hR)).congr fun R _ ↦ ContinuousLinearMap.ext fun ξ ↦
        Φ.endConstraint_apply hρ z₀ l R ξ

/-! ### The glued operators with the end constraint -/

section Glued

variable {M N M' : ℝ × ℝ → V × V × V →L[ℝ] W} {G : ℝ → V × V × V →L[ℝ] W}
  {B δ R b : ℝ} {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ}

/-- The coefficient field `M'` on `U` is glued from `M` and `N` at the end along a neck of length
`2R` with error `δ`, and bounded by `B`. -/
private structure IsEndGlued (ρ : ℝ × ℝ → ℝ) (p : ℝ≥0∞) (M N : ℝ × ℝ → V × V × V →L[ℝ] W)
    (B δ R : ℝ) (M' : ℝ × ℝ → V × V × V →L[ℝ] W) : Prop where
  memLp : MemLp M' ∞ (areaMeasure U ρ)
  bound : ∀ᵐ z ∂areaMeasure U ρ, ‖M' z‖ ≤ B
  core : ∀ᵐ z ∂areaMeasure U ρ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ
  neck : ∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
    ‖(M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ

omit [CompleteSpace V] [Fact (1 ≤ p)] in
private theorem IsEndGlued.mono (h : Φ.IsEndGlued ρ p M N B δ R M') {δ' : ℝ} (hδ : δ ≤ δ') :
    Φ.IsEndGlued ρ p M N B δ' R M' :=
  ⟨h.memLp, h.bound, h.core.mono fun _ hz hR ↦ (hz hR).trans hδ,
    h.neck.mono fun _ hz hR ↦ (hz hR).trans hδ⟩

/-- **The translated kernel element of the cylinder piece** gives, for the glued operators, an
approximate kernel element with end constraint `1`, bounded independently of the length of the
neck. -/
private theorem exists_forall_ge_exists_endConstraint_eq_one (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞)
    {Tr : CylinderSobolev.W1p V p →L[ℝ] ConformalSobolev.W1p V U ρ p}
    (hTr : ∀ y, (Tr y : Lp (V × V × V) p (areaMeasure U ρ)) =
      Φ.areaTransfer hρ.isWeight hpt β (y : Lp (V × V × V) p stripMeasure))
    (hTrv : ∀ y, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ConformalSobolev.continuousValue p hρ (Tr y) (Φ.chart ζ) =
      CylinderSobolev.continuousValue p y ζ)
    (hΛ : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ stripMeasure)
    (hΛ₁ : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → Φ.areaTransferCoeff (V := V) p ρ β ζ =
      Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ)
    (hN : MemLp N ∞ stripMeasure)
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.areaTransferCoeff p ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {y : CylinderSobolev.W1p V p}
    (hy : jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure) = 0)
    (hl : l (CylinderSobolev.continuousValue p y z₀) = 1) (B : ℝ) :
    ∃ m : ℝ, ∀ ε > 0, ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M', Φ.IsEndGlued ρ p M N B δ R M' →
      ∃ e : ConformalSobolev.W1p V U ρ p, ‖e‖ ≤ m ∧
        ‖jetOperator p (areaMeasure U ρ) M' (e : Lp (V × V × V) p _)‖ ≤ ε ∧
          Φ.endConstraint hρ p z₀ l R e = 1 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ,
      ∀ᵐ ζ ∂stripMeasure, ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤ τ :=
    ⟨_, ae_le_lpNorm_exponent_top hΛ⟩
  refine ⟨τ * ‖y‖, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, R₀, h⟩ := Φ.exists_forall_ge_norm_jetOperator_areaTransfer_translateLp_le
    hρ.isWeight hpt hΛ hΛ₁ hN hMG hNG hy B hε
  refine ⟨δ, hδ, max R₀ ((b - z₀.1) / 2), fun R hR M' hM' ↦
    ⟨Tr (translate p (CylinderSobolev.testSection V) (-(2 * R)) y), ?_, ?_, ?_⟩⟩
  · rw [← LinearIsometryEquiv.norm_map (translate p (CylinderSobolev.testSection V) (-(2 * R))) y,
      ← Submodule.norm_coe, hTr, ← Submodule.norm_coe]
    exact Φ.norm_areaTransfer_apply_le hρ.isWeight hpt hτ _
  · rw [hTr, coe_translate]
    exact h R ((le_max_left _ _).trans hR) M' hM'.memLp hM'.bound hM'.core hM'.neck
  · have hR' := (le_max_right _ _).trans hR
    have hz : z₀ + (2 * R, 0) + (-(2 * R), 0) = z₀ := by ext <;> simp
    rw [endConstraint_apply, hTrv _ _ (by simp only [Prod.fst_add]; linarith),
      CylinderSobolev.continuousValue_translate hp hpt, hz, hl]

omit [CompleteSpace V] in
/-- **The uniform right inverses of the stabilized glued operators**, without a stabilizer on the
cylinder. -/
private theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator [CompleteSpace W]
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] (hρ : HasBoundedGeometry U ρ)
    (hpt : p ≠ ∞) {Tr : CylinderSobolev.W1p V p →L[ℝ] ConformalSobolev.W1p V U ρ p}
    (hTr : ∀ y, (Tr y : Lp (V × V × V) p (areaMeasure U ρ)) =
      Φ.areaTransfer hρ.isWeight hpt β (y : Lp (V × V × V) p stripMeasure))
    (hΛ : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ stripMeasure)
    (hΛ₁ : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → Φ.areaTransferCoeff (V := V) p ρ β ζ =
      Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ)
    (hM : MemLp M ∞ (areaMeasure U ρ)) (hN : MemLp N ∞ stripMeasure)
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.areaTransferCoeff p ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι : S →L[ℝ] Lp W p (areaMeasure U ρ)}
    {Q₁ : Lp W p (areaMeasure U ρ) →L[ℝ] ConformalSobolev.W1p V U ρ p × S}
    (hQ₁ : (((jetOperator p (areaMeasure U ρ) M).comp
      (ConformalSobolev.W1p V U ρ p).subtypeL).coprod ι).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _) (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M', Φ.IsEndGlued ρ p M N B δ R M' →
      ∃ Q : Lp W p (areaMeasure U ρ) →L[ℝ] ConformalSobolev.W1p V U ρ p × S,
        (((jetOperator p (areaMeasure U ρ) M').comp
          (ConformalSobolev.W1p V U ρ p).subtypeL).coprod ι).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ C := by
  have hs := Φ.isLpScale_areaScale hρ.isWeight (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hpt
  obtain ⟨δ, hδ, R₀, C, h⟩ :=
    hs.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing
      (fun x ↦ by rw [hTr, areaTransfer_apply, areaLpEquiv_def]) hΛ hΛ₁ hM hN hMG hNG
      (ι₂ := (0 : Unit →L[ℝ] _)) (T := 0)
      (fun _ ↦ (Lp.coeFn_zero W p stripMeasure).mono fun _ hz _ ↦ hz) hQ₁ (Q₂ := Q₂.prod 0)
      (by rw [ContinuousLinearMap.coprod_zero_comp_prod_zero, hQ₂]) B
  refine ⟨δ, hδ, R₀, C, fun R hR M' hM' ↦ ?_⟩
  obtain ⟨Q, hQ, hQC⟩ := h R hR M' hM'.memLp hM'.bound hM'.core hM'.neck
  -- Forget the trivial stabilizer on the cylinder.
  refine ⟨((ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ S Unit).comp (ContinuousLinearMap.snd ℝ _ _))).comp Q,
    ContinuousLinearMap.ext fun η ↦ ?_, ContinuousLinearMap.opNorm_le_bound _
      (Q.opNorm_nonneg.trans hQC) fun η ↦ ?_⟩
  · simpa using DFunLike.congr_fun hQ η
  · have hη := Q.le_of_opNorm_le hQC η
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', norm_prod_le_iff]
    exact ⟨(norm_fst_le (Q η)).trans hη, (norm_fst_le (Q η).2).trans ((norm_snd_le (Q η)).trans hη)⟩

/-- The operator of the cylinder piece, whose kernel is a line on which the value `l (y z₀)` does
not vanish, is bounded below together with this value. -/
private theorem exists_forall_norm_le_of_finrank_ker_eq_one
    {Q : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q =
      ContinuousLinearMap.id ℝ _)
    (hker : Module.finrank ℝ
      ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).ker = 1)
    {y : CylinderSobolev.W1p V p}
    (hy : jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure) = 0)
    (hl : l (CylinderSobolev.continuousValue p y z₀) ≠ 0) :
    ∃ C, ∀ x : CylinderSobolev.W1p V p,
      ‖x‖ ≤ C * (‖jetOperator p stripMeasure N (x : Lp (V × V × V) p stripMeasure)‖ +
        ‖l (CylinderSobolev.continuousValue p x z₀)‖) := by
  have : FiniteDimensional ℝ
    ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).ker :=
      .of_finrank_eq_succ hker
  have : IsSimpleModule ℝ
    ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).ker :=
      isSimpleModule_iff_finrank_eq_one.2 hker
  exact ContinuousLinearMap.exists_forall_norm_le_of_injective_domRestrict_ker hQ
    (ℓ := (l.comp (BoundedContinuousFunction.evalCLM ℝ z₀)).comp
      (CylinderSobolev.continuousValue p))
    (LinearMap.injective_of_ne_zero fun h ↦ hl (DFunLike.congr_fun h ⟨y, hy⟩))

/-- A stabilized operator on `U` that is bounded below together with the end constraint is injective
together with it. -/
private theorem injective_coprod_prod_endConstraint_of_norm_le {S : Type*} [NormedAddCommGroup S]
    [NormedSpace ℝ S] (hρ : HasBoundedGeometry U ρ) {ι : S →L[ℝ] Lp W p (areaMeasure U ρ)} {C : ℝ}
    (h : ∀ (x : ConformalSobolev.W1p V U ρ p) (σ : S), ‖x‖ + ‖σ‖ ≤
      C * (‖jetOperator p (areaMeasure U ρ) M' (x : Lp (V × V × V) p _) + ι σ‖ +
        ‖Φ.endConstraint hρ p z₀ l R x‖)) :
    Function.Injective ((((jetOperator p (areaMeasure U ρ) M').comp
      (ConformalSobolev.W1p V U ρ p).subtypeL).coprod ι).prod
        ((Φ.endConstraint hρ p z₀ l R).comp (ContinuousLinearMap.fst ℝ _ S))) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have hx₁ : jetOperator p (areaMeasure U ρ) M' (x.1 : Lp (V × V × V) p _) + ι x.2 = 0 :=
    congrArg Prod.fst hx
  have hx₂ : Φ.endConstraint hρ p z₀ l R x.1 = 0 := congrArg Prod.snd hx
  have h0 := h x.1 x.2
  rw [hx₁, hx₂, norm_zero, norm_zero, add_zero, mul_zero] at h0
  exact Prod.ext (norm_le_zero_iff.1 (by linarith [norm_nonneg x.2]))
    (norm_le_zero_iff.1 (by linarith [norm_nonneg x.1]))

end Glued

/-- **Gluing a cylinder operator with a one-dimensional kernel into an end of a stabilized operator,
with one constraint.** Let `2 < p < ∞`, let `Φ` be a `C²` conformal band chart of an end of `U`,
whose height goes out of every compact subset of `U`, and let `Tr` be a far-end transfer: on `Lᵖ`
jets it is the transfer along `Φ` with a cutoff `β`, and beyond some height `b` it is the change of
coordinates, on jet coefficients and on values. Suppose that the `W^{1,p}` jet coefficient of this
transfer is essentially bounded, and that beyond the height `b` the conformal factor `r √ρ` read in
the chart is at least `1`. Let the operators `D` on `U`, with coefficient field `M`, and `D_N` on
the cylinder, with coefficient field `N`, match along the end, that is, `M` read in the chart as
`s → ∞` and `N` as `s → -∞` converge to the same limit `G`. Let `ι : S → Lᵖ(U, W)` be a stabilizer
whose values vanish beyond some height `T`, such that the stabilized operator `(ξ, σ) ↦ D ξ + ι σ`
is injective with a right inverse `Q₁`. Let `D_N` have a right inverse `Q₂` and a one-dimensional
kernel, and suppose that `l (y z₀) ≠ 0` for some `y` in it.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀` and every
operator `D'` on `U` whose coefficient field is glued from `M` and `N` along a neck of length `2R`
with error `δ`, and bounded by `B`, the operator
`(ξ, σ) ↦ (D' ξ + ι σ, ℓ_R ξ) : W^{1,p}_0(U, V) × S → Lᵖ(U, W) × ℝ`, where `ℓ_R` is the end
constraint `TauCeti.ConformalBandChart.endConstraint` of `l` at `z₀`, has a two-sided inverse of
norm at most `C`. For a family of equations, with `ι` the derivative in the parameters, this is the
linear gluing theorem for an isolated pair of a parameter and a solution on `U`. -/
theorem exists_forall_ge_exists_inverse_coprod_jetOperator_prod_endConstraint [CompleteSpace W]
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K)
    {Tr : CylinderSobolev.W1p V p →L[ℝ] ConformalSobolev.W1p V U ρ p} {b : ℝ}
    (hTr : ∀ y, (Tr y : Lp (V × V × V) p (areaMeasure U ρ)) =
      Φ.areaTransfer hρ.isWeight hpt β (y : Lp (V × V × V) p stripMeasure))
    (hTrv : ∀ y, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ConformalSobolev.continuousValue p hρ (Tr y) (Φ.chart ζ) =
      CylinderSobolev.continuousValue p y ζ)
    (hc : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hΛ : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ stripMeasure)
    (hΛ₁ : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → Φ.areaTransferCoeff (V := V) p ρ β ζ =
      Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ)
    {M N : ℝ × ℝ → V × V × V →L[ℝ] W} {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.areaTransferCoeff p ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hM : MemLp M ∞ (areaMeasure U ρ)) {ι : S →L[ℝ] Lp W p (areaMeasure U ρ)} {T : ℝ}
    (hι : ∀ σ, ∀ᵐ z ∂areaMeasure U ρ, T ≤ (Φ.bandCoord z).1 → ι σ z = 0)
    {Q₁ : Lp W p (areaMeasure U ρ) →L[ℝ] ConformalSobolev.W1p V U ρ p × S}
    (hQ₁ : (((jetOperator p (areaMeasure U ρ) M).comp
      (ConformalSobolev.W1p V U ρ p).subtypeL).coprod ι).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hinj : (((jetOperator p (areaMeasure U ρ) M).comp
      (ConformalSobolev.W1p V U ρ p).subtypeL).coprod ι).ker = ⊥)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (hker : Module.finrank ℝ
      ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).ker = 1)
    {y : CylinderSobolev.W1p V p}
    (hy : jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure) = 0)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (CylinderSobolev.continuousValue p y z₀) ≠ 0) (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (areaMeasure U ρ) →
      (∀ᵐ z ∂areaMeasure U ρ, ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂areaMeasure U ρ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ I : Lp W p (areaMeasure U ρ) × ℝ →L[ℝ] ConformalSobolev.W1p V U ρ p × S,
        ((((jetOperator p (areaMeasure U ρ) M').comp
          (ConformalSobolev.W1p V U ρ p).subtypeL).coprod ι).prod
            ((Φ.endConstraint hρ p z₀ l R).comp (ContinuousLinearMap.fst ℝ _ S))).comp I =
              ContinuousLinearMap.id ℝ _ ∧
        I.comp ((((jetOperator p (areaMeasure U ρ) M').comp
          (ConformalSobolev.W1p V U ρ p).subtypeL).coprod ι).prod
            ((Φ.endConstraint hρ p z₀ l R).comp (ContinuousLinearMap.fst ℝ _ S))) =
              ContinuousLinearMap.id ℝ _ ∧
        ‖I‖ ≤ C := by
  have hN := memLp_of_jetOperator_comp_comp_eq_id_of_sigmaFinite hQ₂
  -- The estimates of the two pieces: the stabilized `D` is invertible, and `D_N` is with the
  -- constraint at `z₀`.
  have h₁ (x : ConformalSobolev.W1p V U ρ p) (σ : S) : ‖x‖ + ‖σ‖ ≤
      2 * ‖Q₁‖ * ‖jetOperator p (areaMeasure U ρ) M (x : Lp (V × V × V) p _) + ι σ‖ := by
    have hx : Q₁ (jetOperator p (areaMeasure U ρ) M (x : Lp (V × V × V) p _) + ι σ) = (x, σ) :=
      LinearMap.ker_eq_bot.1 hinj (DFunLike.congr_fun hQ₁ _)
    have h := Q₁.le_opNorm (jetOperator p (areaMeasure U ρ) M (x : Lp (V × V × V) p _) + ι σ)
    rw [hx] at h
    linarith [norm_fst_le (x, σ), norm_snd_le (x, σ)]
  obtain ⟨A₂, h₂⟩ := exists_forall_norm_le_of_finrank_ker_eq_one hQ₂ hker hy hl
  obtain ⟨δ₁, hδ₁, R₁, C₁, hlow⟩ :=
    Φ.exists_forall_ge_norm_add_norm_le_coprod_jetOperator_endGluing hρ hp hpt hφ
      hφK hTr hc hΛ hΛ₁ hM hN hMG hNG hι h₁ h₂ B
  obtain ⟨δ₂, hδ₂, R₂, C₂, hright⟩ :=
    Φ.exists_forall_ge_exists_rightInverse_coprod_jetOperator hρ hpt hTr hΛ hΛ₁ hM hN hMG hNG
      hQ₁ hQ₂ B
  obtain ⟨m, hm⟩ := Φ.exists_forall_ge_exists_endConstraint_eq_one (z₀ := z₀) (l := l) hρ hp hpt
    hTr hTrv hΛ hΛ₁ hN hMG hNG (y := (l (CylinderSobolev.continuousValue p y z₀))⁻¹ • y)
    (by simp [hy]) (by simp [hl]) B
  obtain ⟨K, hK⟩ : ∃ K, K = ‖l‖ * ‖ConformalSobolev.continuousValue (V := V) p hρ‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ by positivity
  obtain ⟨δ₃, hδ₃, R₃, happrox⟩ := hm (1 / (2 * (1 + K * max C₂ 0))) (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), max R₁ (max R₂ R₃),
    2 * (max C₂ 0 + m * (1 + K * max C₂ 0)), fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  have hg : Φ.IsEndGlued ρ p M N B (min δ₁ (min δ₂ δ₃)) R M' := ⟨hM', hMB, hcore, hend⟩
  have hg₁ := hg.mono Φ (min_le_left _ _)
  obtain ⟨e, hem, heD, hel⟩ := happrox R hR.2.2 M'
    (hg.mono Φ ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Q, hQ, hQC⟩ := hright R hR.2.1 M'
    (hg.mono Φ ((min_le_right _ _).trans (min_le_left _ _)))
  -- The approximate kernel element `(e, 0)` corrects the right inverse of the stabilized operator.
  have hnorm : ‖(e, (0 : S))‖ = ‖e‖ := by simp
  exact ContinuousLinearMap.exists_inverse_prod_of_norm_comp_le hQ
    (P := .toSpanSingleton ℝ (e, (0 : S))) (δ := 1 / (2 * (1 + K * max C₂ 0)))
    (hQC.trans (le_max_left _ _)) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans
        (hK ▸ Φ.norm_endConstraint_le hρ z₀ l R)))
    (by rwa [ContinuousLinearMap.norm_toSpanSingleton, hnorm])
    (by simpa [ContinuousLinearMap.comp_toSpanSingleton] using heD)
    (by
      rw [show ((Φ.endConstraint hρ p z₀ l R).comp (ContinuousLinearMap.fst ℝ _ S)).comp
        (.toSpanSingleton ℝ (e, (0 : S))) = ContinuousLinearMap.id ℝ ℝ from
          ContinuousLinearMap.ext_ring (by simpa using hel), sub_self, norm_zero]
      positivity) (le_of_eq (by field_simp))
    (Φ.injective_coprod_prod_endConstraint_of_norm_le hρ
      (hlow R hR.1 M' hM' hMB hg₁.core hg₁.neck))

/-- **Gluing a cylinder operator with a one-dimensional kernel into an end, with one constraint.**
Let `2 < p < ∞`, let `Φ` be a `C²` conformal band chart of an end of `U`, whose height goes out of
every compact subset of `U`, and let `Tr` be a far-end transfer: on `Lᵖ` jets it is the transfer
along `Φ` with a cutoff `β`, and beyond some height `b` it is the change of coordinates, on jet
coefficients and on values. Suppose that the `W^{1,p}` jet coefficient of this transfer is
essentially bounded, and that beyond the height `b` the conformal factor `r √ρ` read in the chart is
at least `1`. Let the operators `D` on `U`, with coefficient field `M`, and `D_N` on the cylinder,
with coefficient field `N`, match along the end, that is, `M` read in the chart as
`s → ∞` and `N` as `s → -∞` converge to the same limit `G`, and let them have right inverses `Q₁`
and `Q₂`. Suppose that `D` is injective, that the kernel of `D_N` is one-dimensional, and that
`l (y z₀) ≠ 0` for some `y` in it.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀` and every
operator `D'` on `U` whose coefficient field is glued from `M` and `N` along a neck of length `2R`
with error `δ`, and bounded by `B`, the operator `(D', ℓ_R) : W^{1,p}_0(U, V) → Lᵖ(U, W) × ℝ`, where
`ℓ_R` is the end constraint `TauCeti.ConformalBandChart.endConstraint` of `l` at `z₀`, has a
two-sided inverse of norm at most `C`. -/
theorem exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint [CompleteSpace W]
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K)
    {Tr : CylinderSobolev.W1p V p →L[ℝ] ConformalSobolev.W1p V U ρ p} {b : ℝ}
    (hTr : ∀ y, (Tr y : Lp (V × V × V) p (areaMeasure U ρ)) =
      Φ.areaTransfer hρ.isWeight hpt β (y : Lp (V × V × V) p stripMeasure))
    (hTrv : ∀ y, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ConformalSobolev.continuousValue p hρ (Tr y) (Φ.chart ζ) =
      CylinderSobolev.continuousValue p y ζ)
    (hc : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hΛ : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ stripMeasure)
    (hΛ₁ : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → Φ.areaTransferCoeff (V := V) p ρ β ζ =
      Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ)
    {M N : ℝ × ℝ → V × V × V →L[ℝ] W} {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.areaTransferCoeff p ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W p (areaMeasure U ρ) →L[ℝ] ConformalSobolev.W1p V U ρ p}
    (hQ₁ : ((jetOperator p (areaMeasure U ρ) M).comp
      (ConformalSobolev.W1p V U ρ p).subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hinj : ((jetOperator p (areaMeasure U ρ) M).comp
      (ConformalSobolev.W1p V U ρ p).subtypeL).ker = ⊥)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (hker : Module.finrank ℝ
      ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).ker = 1)
    {y : CylinderSobolev.W1p V p}
    (hy : jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure) = 0)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (CylinderSobolev.continuousValue p y z₀) ≠ 0) (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (areaMeasure U ρ) →
      (∀ᵐ z ∂areaMeasure U ρ, ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂areaMeasure U ρ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ S : Lp W p (areaMeasure U ρ) × ℝ →L[ℝ] ConformalSobolev.W1p V U ρ p,
        (((jetOperator p (areaMeasure U ρ) M').comp
          (ConformalSobolev.W1p V U ρ p).subtypeL).prod (Φ.endConstraint hρ p z₀ l R)).comp S =
            ContinuousLinearMap.id ℝ _ ∧
        S.comp (((jetOperator p (areaMeasure U ρ) M').comp
          (ConformalSobolev.W1p V U ρ p).subtypeL).prod (Φ.endConstraint hρ p z₀ l R)) =
            ContinuousLinearMap.id ℝ _ ∧
        ‖S‖ ≤ C := by
  -- The zero stabilizer on the zero space.
  have hM := memLp_of_jetOperator_comp_comp_eq_id_of_sigmaFinite hQ₁
  obtain ⟨δ, hδ, R₀, C, h⟩ :=
    Φ.exists_forall_ge_exists_inverse_coprod_jetOperator_prod_endConstraint hρ hp hpt hφ hφK hTr
      hTrv hc hΛ hΛ₁ hMG hNG hM (ι := (0 : Unit →L[ℝ] _)) (T := 0)
      (fun _ ↦ (Lp.coeFn_zero W p (areaMeasure U ρ)).mono fun _ hz _ ↦ hz) (Q₁ := Q₁.prod 0)
      (by rw [ContinuousLinearMap.coprod_zero_comp_prod_zero, hQ₁])
      (ContinuousLinearMap.ker_coprod_zero_eq_bot hinj) hQ₂ hker hy hl B
  refine ⟨δ, hδ, R₀, C, fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  obtain ⟨I, hI₁, hI₂, hIC⟩ := h R hR M' hM' hMB hcore hend
  exact ⟨(ContinuousLinearMap.fst ℝ _ _).comp I,
    ContinuousLinearMap.prod_comp_fst_comp_eq_id_of_coprod_zero hI₁,
    ContinuousLinearMap.fst_comp_comp_prod_eq_id_of_coprod_zero hI₂,
    I.opNorm_fst_comp_le.trans hIC⟩

end TauCeti.ConformalBandChart
