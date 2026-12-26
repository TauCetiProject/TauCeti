/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
import TauCeti.Analysis.Fredholm.Constraint
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.LowerBound
import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p.ContinuousValue
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# Gluing a cylinder operator with a one-dimensional kernel into an end, with one constraint

Let `D` be a first-order operator on the pair of pants `S = ℂ ∖ {0, 1}`, realized from
`W^{1,p}_0(S, V)` to `Lᵖ(S, W)` of the cylindrical metric, and `D_N` a first-order operator on the
cylinder `ℝ × S¹`, whose coefficient fields match at the end `q` of `S`. Gluing the cylinder into
the end along a neck of length `2R` gives operators `D'` on `S`, with right inverses bounded
independently of `R` when `D` and `D_N` have right inverses
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`).

Suppose now that `D` is invertible and that the kernel of `D_N` is a line, as for a rigid regular
pair of pants and a regular Floer cylinder of index one. Then `D'` is onto but not injective, and
this file completes it by one scalar condition. For a point `z₀` of the cylinder and a functional
`l` on `V`, the **end constraint** of a section `ξ` is the number `l (ξ (φ'_q(z₀ + (2R, 0))))`
(`TauCeti.Floer.endConstraint`), where `φ'_q` is the positive end chart: the point is where the
glued cylinder has its point `z₀`. If `l` does not vanish at `z₀` on the kernel of `D_N`, then for
`2 < p < ∞` the operator `(D', end constraint)` onto `Lᵖ(S, W) × ℝ` has an inverse bounded
independently of `R`
(`TauCeti.Floer.exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint`).

* **A right inverse.** The kernel element `y` of `D_N`, translated by `2R` and transferred to the
  end, is nearly in the kernel of `D'`
  (`TauCeti.ConformalBandChart.exists_forall_ge_norm_jetOperator_areaTransfer_translateLp_le`), and
  its end constraint is `l (y z₀) ≠ 0`. With it a right inverse of `D'` is corrected to one of the
  pair (`ContinuousLinearMap.exists_rightInverse_prod_of_norm_comp_le`).
* **It is two-sided**, since the pair is injective: `‖ξ‖` is at most a constant times
  `‖D' ξ‖ + |l (ξ (φ'_q(z₀ + (2R, 0))))|`
  (`TauCeti.ConformalBandChart.exists_forall_ge_norm_le_jetOperator_endGluing`). No knowledge of
  the dimension of the kernel of `D'` on `W^{1,p}_0(S, V)` is needed.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on uniform right inverses along long necks.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.StripSobolev (stripMeasure translate translateLp coe_translate)
open scoped ENNReal

namespace TauCeti.Floer

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The end constraint.** For a point `z₀` of the plane, a functional `l` on `V` and a gluing
parameter `R`, the linear condition `ξ ↦ l (ξ (φ'_q(z₀ + (2R, 0))))` on `W^{1,p}_0(S, V)`, read
through the continuous representative, where `φ'_q` is the positive end chart of the end `q`: at
this point of the end a map pre-glued from a cylinder `v` has the value `v z₀`. -/
noncomputable def endConstraint (q : Puncture) (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : ℝ × ℝ)
    (l : V →L[ℝ] ℝ) (R : ℝ) :
    ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p →L[ℝ] ℝ :=
  (l.comp (BoundedContinuousFunction.evalCLM ℝ (positiveEndChart q (z₀ + (2 * R, 0))))).comp
    (ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight)

/-- The end constraint reads the continuous representative at `φ'_q(z₀ + (2R, 0))`. -/
@[simp]
theorem endConstraint_apply (q : Puncture) (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) (R : ℝ)
    (ξ : ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p) :
    endConstraint q p z₀ l R ξ =
      l (ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight ξ
        (positiveEndChart q (z₀ + (2 * R, 0)))) :=
  (rfl)

/-- The end constraint is bounded independently of the gluing parameter. -/
theorem norm_endConstraint_le (q : Puncture) (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) (R : ℝ) :
    ‖endConstraint q p z₀ l R‖ ≤
      ‖l‖ * ‖ConformalSobolev.continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  rw [endConstraint_apply, mul_assoc]
  exact l.le_opNorm_of_le ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans
    (ContinuousLinearMap.le_opNorm _ ξ))

/-- **The value of a far-end transfer.** For `2 < p < ∞`, beyond the height `2` of the end `q` the
continuous representative of the far-end transfer of `x ∈ W^{1,p}(ℝ × S¹, V)`, read in the positive
end chart, is that of `x`. -/
theorem continuousValue_farEndTransferW1p_positiveEndChart (q : Puncture) (hp : 2 < p)
    (hpt : p ≠ ∞) (x : CylinderSobolev.W1p V p) {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) :
    ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight
        (farEndTransferW1p q hp.le hpt x) (positiveEndChart q ζ) =
      CylinderSobolev.continuousValue p x ζ := by
  have hψ (ξ : ℝ × ℝ → V) (hξ : ContDiff ℝ 2 ξ) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t))
      (z : ℝ × ℝ) (hz : z ≠ (positiveEndBandChart q).center) :
      ContDiffAt ℝ 2 (ξ ∘ (positiveEndBandChart q).bandCoord) z :=
    positiveEndBandChart_bandCoord q ▸
      contDiffAt_comp_endBandCoord q hξ hξp (ne_positiveEndBandChart_center_iff.1 hz)
  have hβU (z : ℝ × ℝ) (hz : z ∈ tsupport (endCutoff q 1))
      (hc : z ≠ (positiveEndBandChart q).center) : z ∈ thricePuncturedSphereReal :=
    mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff q le_rfl hz
      (ne_positiveEndBandChart_center_iff.1 hc)
  have hx : farEndTransferW1p q hp.le hpt x = (positiveEndBandChart q).transferW1p
      isWeight_cylindricalWeight hpt hψ (contDiff_endCutoff q 1) hβU
        (memLp_areaTransferCoeff_endCutoff q hp.le le_rfl) x :=
    Subtype.ext (by rw [coe_farEndTransferW1p, ConformalBandChart.coe_transferW1p])
  have h := (positiveEndBandChart q).continuousValue_transferW1p_chart
    hasBoundedGeometry_cylindricalWeight hp hpt hψ (contDiff_endCutoff q 1) hβU
      (memLp_areaTransferCoeff_endCutoff q hp.le le_rfl) x ζ
  rw [hx, ← positiveEndBandChart_chart, h, positiveEndBandChart_chart,
    endCutoff_positiveEndChart_eq_one q (by linarith), one_smul]

/-- An operator with a bounded right inverse whose kernel is a line, on which the functional `ℓ`
does not vanish, is bounded below together with `ℓ`. -/
private theorem exists_forall_norm_le_of_finrank_ker_eq_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →L[ℝ] F} {Q : F →L[ℝ] E} (hQ : A.comp Q = ContinuousLinearMap.id ℝ F)
    (hA : Module.finrank ℝ A.ker = 1) {ℓ : E →L[ℝ] ℝ} {y : E} (hy : A y = 0) (hℓ : ℓ y ≠ 0) :
    ∃ C, ∀ x, ‖x‖ ≤ C * (‖A x‖ + ‖ℓ x‖) := by
  have : FiniteDimensional ℝ A.ker := .of_finrank_eq_succ hA
  obtain ⟨S, hS, -⟩ := ContinuousLinearMap.exists_rightInverse_prod_of_norm_comp_le hQ
    (P := ContinuousLinearMap.toSpanSingleton ℝ ((ℓ y)⁻¹ • y)) (ℓ := ℓ) (δ := 0) le_rfl le_rfl
    le_rfl (by rw [ContinuousLinearMap.comp_toSpanSingleton]; simp [hy])
    (by
      refine (norm_eq_zero.2 (sub_eq_zero.2 (ContinuousLinearMap.ext_ring ?_))).le
      simp [hℓ]) (by simp)
  have hS' := ContinuousLinearMap.comp_prod_eq_id_of_finrank_ker_eq (hA.trans (by simp)) hS
  refine ⟨‖S‖, fun x ↦ ?_⟩
  calc ‖x‖ = ‖S (A x, ℓ x)‖ := congrArg norm (DFunLike.congr_fun hS' x).symm
    _ ≤ ‖S‖ * ‖(A x, ℓ x)‖ := S.le_opNorm _
    _ ≤ ‖S‖ * (‖A x‖ + ‖ℓ x‖) := by
        gcongr
        exact norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
          le_add_of_nonneg_left (norm_nonneg _)⟩

/-- A right inverse `Q` of `A`, corrected along an approximate kernel element `e` of `A` with
`ℓ e = 1`, gives a right inverse of `(A, ℓ)`; it is two-sided if `A` and `ℓ` together are bounded
below. -/
private theorem exists_inverse_prod_of_norm_apply_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →L[ℝ] F} {Q : F →L[ℝ] E} (hQ : A.comp Q = ContinuousLinearMap.id ℝ F) {ℓ : E →L[ℝ] ℝ}
    {C C₁ K m : ℝ} (hQC : ‖Q‖ ≤ C) (hℓ : ‖ℓ‖ ≤ K) {e : E} (he : ‖e‖ ≤ m)
    (hAe : ‖A e‖ ≤ 1 / (2 * (1 + K * max C 0))) (hℓe : ℓ e = 1)
    (hlow : ∀ x, ‖x‖ ≤ C₁ * (‖A x‖ + ‖ℓ x‖)) :
    ∃ S : F × ℝ →L[ℝ] E, (A.prod ℓ).comp S = ContinuousLinearMap.id ℝ _ ∧
      S.comp (A.prod ℓ) = ContinuousLinearMap.id ℝ _ ∧
        ‖S‖ ≤ 2 * (max C 0 + m * (1 + K * max C 0)) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hℓ
  obtain ⟨S, hS, hSn⟩ := ContinuousLinearMap.exists_rightInverse_prod_of_norm_comp_le hQ
    (P := ContinuousLinearMap.toSpanSingleton ℝ e) (m := m) (δ := 1 / (2 * (1 + K * max C 0)))
    (hQC.trans (le_max_left C 0)) hℓ (by rwa [ContinuousLinearMap.norm_toSpanSingleton])
    (by rwa [ContinuousLinearMap.comp_toSpanSingleton, ContinuousLinearMap.norm_toSpanSingleton])
    (by
      have h : ℓ.comp (ContinuousLinearMap.toSpanSingleton ℝ e) =
          ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext_ring (by simp [hℓe])
      rw [h, sub_self, norm_zero]
      positivity)
    (by field_simp; rfl)
  refine ⟨S, hS, ContinuousLinearMap.ext fun x ↦ ?_, hSn⟩
  -- `S (A x, ℓ x)` and `x` have the same image under `(A, ℓ)`, which is injective.
  have h := DFunLike.congr_fun hS (A.prod ℓ x)
  have hA : A (S (A.prod ℓ x)) = A x := congrArg Prod.fst h
  have hℓ' : ℓ (S (A.prod ℓ x)) = ℓ x := congrArg Prod.snd h
  have h0 := hlow (S (A.prod ℓ x) - x)
  rw [map_sub, map_sub, hA, hℓ', sub_self, sub_self, norm_zero, norm_zero, add_zero, mul_zero]
    at h0
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

section Glued

variable {q : Puncture} {M N M' : ℝ × ℝ → V × V × V →L[ℝ] W} {G : ℝ → V × V × V →L[ℝ] W}
  {B δ R : ℝ} {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ}

/-- The coefficient field `M'` on `S` is glued from `M` and `N` at the end `q` along a neck of
length `2R` with error `δ`, and bounded by `B`. -/
private structure IsEndGlued (q : Puncture) (p : ℝ≥0∞) (M N : ℝ × ℝ → V × V × V →L[ℝ] W)
    (B δ R : ℝ) (M' : ℝ × ℝ → V × V × V →L[ℝ] W) : Prop where
  memLp : MemLp M' ∞ (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)
  bound : ∀ᵐ z ∂(ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight),
    ‖M' z‖ ≤ B
  core : ∀ᵐ z ∂(ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight),
    ((positiveEndBandChart q).bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ
  neck : ∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
    ‖(M' ((positiveEndBandChart q).chart ζ)).comp
        ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ) -
      N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ

omit [CompleteSpace V] [Fact (1 ≤ p)] in
private theorem IsEndGlued.mono (h : IsEndGlued q p M N B δ R M') {δ' : ℝ} (hδ : δ ≤ δ') :
    IsEndGlued q p M N B δ' R M' :=
  ⟨h.memLp, h.bound, h.core.mono fun _ hz hR ↦ (hz hR).trans hδ,
    h.neck.mono fun _ hz hR ↦ (hz hR).trans hδ⟩

/-- **The glued operators are bounded below together with the end constraint**, uniformly in the
length of the neck. -/
private theorem exists_forall_ge_norm_le_of_isEndGlued (hp : 2 < p) (hpt : p ≠ ∞)
    (hM : MemLp M ∞ (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hN : MemLp N ∞ stripMeasure)
    (hMG : TendstoUniformlyOn (fun s t ↦ (M ((positiveEndBandChart q).chart (s, t))).comp
      ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {A₁ A₂ : ℝ}
    (h₁ : ∀ x : ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖x‖ ≤ A₁ * ‖jetOperator p (ConformalSobolev.areaMeasure thricePuncturedSphereReal
        cylindricalWeight) M (x : Lp (V × V × V) p _)‖)
    (h₂ : ∀ y : CylinderSobolev.W1p V p,
      ‖y‖ ≤ A₂ * (‖jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure)‖ +
        ‖l (CylinderSobolev.continuousValue p y z₀)‖)) (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M', IsEndGlued q p M N B δ R M' →
      ∀ x : ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
        ‖x‖ ≤ C * (‖jetOperator p (ConformalSobolev.areaMeasure thricePuncturedSphereReal
          cylindricalWeight) M' (x : Lp (V × V × V) p _)‖ + ‖endConstraint q p z₀ l R x‖) := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  obtain ⟨δ, hδ, R₀, C, h⟩ :=
    (positiveEndBandChart q).exists_forall_ge_norm_le_jetOperator_endGluing
      hasBoundedGeometry_cylindricalWeight hp hpt (contDiff_positiveEndBandChart_chart q)
      (fun K hK hKc ↦ exists_forall_le_fst_positiveEndBandChart_chart_notMem q hK hKc)
      (coe_farEndTransferW1p q hp.le hpt)
      (fun ζ _ ↦ one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)
      (memLp_areaTransferCoeff_endCutoff q hp.le le_rfl)
      (fun ζ ↦ (norm_areaTransferCoeff_positiveEndBandChart_le q hp.le _ ζ).trans (hτ 1 le_rfl ζ))
      (fun _ hζ ↦ areaTransferCoeff_endCutoff_of_add_one_le hζ) hM hN hMG hNG h₁ h₂ B
  exact ⟨δ, hδ, R₀, C, fun R hR M' hM' x ↦ by
    simpa only [endConstraint_apply, positiveEndBandChart_chart] using
      h R hR M' hM'.memLp hM'.bound hM'.core hM'.neck x⟩

/-- **The translated kernel element of the cylinder piece** gives, for the glued operators, an
approximate kernel element with end constraint `1`, bounded independently of the length of the
neck. -/
private theorem exists_forall_ge_exists_endConstraint_eq_one (hp : 2 < p) (hpt : p ≠ ∞)
    (hN : MemLp N ∞ stripMeasure)
    (hMG : TendstoUniformlyOn (fun s t ↦ (M ((positiveEndBandChart q).chart (s, t))).comp
      ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {y : CylinderSobolev.W1p V p}
    (hy : jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure) = 0)
    (hl : l (CylinderSobolev.continuousValue p y z₀) = 1) (B : ℝ) :
    ∃ m : ℝ, ∀ ε > 0, ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M', IsEndGlued q p M N B δ R M' →
      ∃ e : ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p, ‖e‖ ≤ m ∧
        ‖jetOperator p (ConformalSobolev.areaMeasure thricePuncturedSphereReal
          cylindricalWeight) M' (e : Lp (V × V × V) p _)‖ ≤ ε ∧ endConstraint q p z₀ l R e = 1 := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  refine ⟨τ * ‖y‖, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, R₀, h⟩ :=
    (positiveEndBandChart q).exists_forall_ge_norm_jetOperator_areaTransfer_translateLp_le
      isWeight_cylindricalWeight hpt (memLp_areaTransferCoeff_endCutoff q hp.le le_rfl)
      (fun ζ ↦ (norm_areaTransferCoeff_positiveEndBandChart_le q hp.le _ ζ).trans (hτ 1 le_rfl ζ))
      (fun _ hζ ↦ areaTransferCoeff_endCutoff_of_add_one_le hζ) hN hMG hNG hy B hε
  refine ⟨δ, hδ, max R₀ (1 - z₀.1 / 2), fun R hR M' hM' ↦ ⟨farEndTransferW1p q hp.le hpt
    (translate p (CylinderSobolev.testSection V) (-(2 * R)) y), ?_, ?_, ?_⟩⟩
  · exact (norm_farEndTransferW1p_apply_le hp.le hpt (hτ 1 le_rfl) _).trans_eq
      (by rw [LinearIsometryEquiv.norm_map])
  · rw [coe_farEndTransferW1p, coe_translate]
    exact h R ((le_max_left _ _).trans hR) M' hM'.memLp hM'.bound hM'.core hM'.neck
  · have hR' := (le_max_right _ _).trans hR
    have hz : z₀ + (2 * R, 0) + (-(2 * R), 0) = z₀ := by ext <;> simp
    rw [endConstraint_apply, continuousValue_farEndTransferW1p_positiveEndChart q hp hpt _
      (by simp only [Prod.fst_add]; linarith), CylinderSobolev.continuousValue_translate hp hpt,
      hz, hl]

end Glued

/-- **Gluing a cylinder operator with a one-dimensional kernel into an end, with one constraint.**
Let `2 < p < ∞`, and let the operators `D` on `S`, with coefficient field `M`, and `D_N` on the
cylinder match at the end `q` and have right inverses `Q₁` and `Q₂`, as in
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`. Suppose that `D` is
injective, that the kernel of `D_N` is one-dimensional, and that `l (y z₀) ≠ 0` for some `y` in it.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀` and every
operator `D'` on `S` whose coefficient field is glued from `M` and `N` along a neck of length `2R`
with error `δ`, and bounded by `B`, the operator `(D', ℓ_R) : W^{1,p}_0(S, V) → Lᵖ(S, W) × ℝ`, where
`ℓ_R` is the end constraint `TauCeti.Floer.endConstraint` of `l` at `z₀`, has a two-sided inverse of
norm at most `C`. -/
theorem exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint [CompleteSpace W]
    (q : Puncture) (hp : 2 < p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQ₁ : ((jetOperator p
      (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).comp Q₁ =
          ContinuousLinearMap.id ℝ _)
    (hinj : ((jetOperator p
      (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).ker = ⊥)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (hker : Module.finrank ℝ
      ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).ker = 1)
    {y : CylinderSobolev.W1p V p}
    (hy : jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure) = 0)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (CylinderSobolev.continuousValue p y z₀) ≠ 0) (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ S : Lp W p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) ×
          ℝ →L[ℝ] ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
        (((jetOperator p
          (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M').comp
            (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).prod
              (endConstraint q p z₀ l R)).comp S = ContinuousLinearMap.id ℝ _ ∧
        S.comp (((jetOperator p
          (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M').comp
            (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).prod
              (endConstraint q p z₀ l R)) = ContinuousLinearMap.id ℝ _ ∧
        ‖S‖ ≤ C := by
  -- The estimates of the two pieces: `D` is invertible, and `D_N` is with the constraint at `z₀`.
  have h₁ (x : ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p) :
      ‖x‖ ≤ ‖Q₁‖ * ‖jetOperator p (ConformalSobolev.areaMeasure thricePuncturedSphereReal
        cylindricalWeight) M (x : Lp (V × V × V) p _)‖ := by
    have hx := LinearMap.ker_eq_bot.1 hinj (DFunLike.congr_fun hQ₁ (jetOperator p _ M
      (x : Lp (V × V × V) p _)))
    exact (congrArg norm hx).symm.trans_le (Q₁.le_opNorm _)
  obtain ⟨A₂, h₂⟩ := exists_forall_norm_le_of_finrank_ker_eq_one hQ₂ hker (y := y)
    (ℓ := (l.comp (BoundedContinuousFunction.evalCLM ℝ z₀)).comp
      (CylinderSobolev.continuousValue p)) hy hl
  rw [← positiveEndBandChart_chart q] at hMG
  obtain ⟨δ₁, hδ₁, R₁, C₁, hlow⟩ := exists_forall_ge_norm_le_of_isEndGlued hp hpt hM hN hMG hNG h₁
    h₂ B
  obtain ⟨δ₂, hδ₂, R₂, C₂, hright⟩ := exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p
    q hp.le hpt hM hN (by rwa [← positiveEndBandChart_chart q]) hNG hQ₁ hQ₂ B
  obtain ⟨m, hm⟩ := exists_forall_ge_exists_endConstraint_eq_one (z₀ := z₀) (l := l) hp hpt hN hMG
    hNG (y := (l (CylinderSobolev.continuousValue p y z₀))⁻¹ • y) (by simp [hy]) (by simp [hl]) B
  obtain ⟨K, hK⟩ : ∃ K, K = ‖l‖ * ‖ConformalSobolev.continuousValue (V := V) p
    hasBoundedGeometry_cylindricalWeight‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ by positivity
  obtain ⟨δ₃, hδ₃, R₃, happrox⟩ := hm (1 / (2 * (1 + K * max C₂ 0))) (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), max R₁ (max R₂ R₃),
    2 * (max C₂ 0 + m * (1 + K * max C₂ 0)), fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  have hg : IsEndGlued q p M N B (min δ₁ (min δ₂ δ₃)) R M' := by
    refine ⟨hM', hMB, ?_, by rwa [positiveEndBandChart_chart]⟩
    simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using hcore
  obtain ⟨e, hem, heD, hel⟩ := happrox R hR.2.2 M'
    (hg.mono ((min_le_right _ _).trans (min_le_right _ _)))
  have h2 := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left _ _)
  obtain ⟨Q, hQ, hQC⟩ := hright R hR.2.1 M' hM' hMB (hcore.mono fun _ h hz ↦ (h hz).trans h2)
    (hend.mono fun _ h hz ↦ (h hz).trans h2)
  exact exists_inverse_prod_of_norm_apply_le hQ hQC (hK ▸ norm_endConstraint_le q z₀ l R) hem heD
    hel (hlow R hR.1 M' (hg.mono (min_le_left _ _)))

end TauCeti.Floer
