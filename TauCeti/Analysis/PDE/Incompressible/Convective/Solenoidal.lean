/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Form
public import TauCeti.Analysis.PDE.Incompressible.LinearStokes

/-!
# The convective term in the dual of `H¹_σ`

Let `E` be a real inner product space of dimension `d ∈ {2, 3, 4}`, and write `H¹_σ(E)` for the
solenoidal Sobolev space `TauCeti.SolenoidalW1p E 2 volume`. Restricting the convective form
`b(u, v, w) = ∫ ⟪(u · ∇) v, w⟫` of `TauCeti.convectiveForm` to divergence-free fields gives the
continuous bilinear map

`B : H¹_σ(E) × H¹_σ(E) → (H¹_σ(E))*`, `B(u, v) w = ∫ ⟪(u · ∇) v, w⟫`,

`TauCeti.SolenoidalW1p.convectiveForm`. This is the nonlinear term of the weak formulation of the
Navier–Stokes equations: a weak solution `u` satisfies `∂ₜu = νΔu - B(u, u) + ℙf` in `(H¹_σ)*`.
When `(u · ∇) v` is square integrable, `B(u, v)` is the functional of its Leray projection
`ℙ((u · ∇) v)` in the Gelfand triple `H¹_σ ↪ L²_σ ↪ (H¹_σ)*`
(`TauCeti.SolenoidalW1p.convectiveForm_apply_eq_gelfandDual`). In general `(u · ∇) v` only lies in
`L^{4/3}`, and `B(u, v)` is the weak form of `ℙ((u · ∇) v)`.

Since `u` is divergence-free, `B(u, v) w = -B(u, w) v` and `B(u, v) v = 0`. Moving the derivative
onto `w` bounds `‖B(u, v)‖` by `‖u‖₄ ‖v‖₄`, so by Ladyzhenskaya's inequality

`‖B(u, u)‖ ≤ C² ‖u‖₂ ^ (2 - d / 2) ‖∇u‖₂ ^ (d / 2)`,

with `C = TauCeti.ladyzhenskayaConst d`. This is `‖u‖₂ ‖∇u‖₂` in dimension two and
`C² ‖u‖₂ ^ (1 / 2) ‖∇u‖₂ ^ (3 / 2)` in dimension three. For a time-dependent field in the energy
class `L^∞(L²_σ) ∩ L²(H¹_σ)`, the functional `B(u, u)` therefore lies in `L^{4/d}` in time with
values in `(H¹_σ)*`: in `L²` for `d = 2` and in `L^{4/3}` for `d = 3`.

## Main declarations

* `TauCeti.SolenoidalW1p.convectiveForm`: the map `B`, with its integral formula
  `TauCeti.SolenoidalW1p.convectiveForm_apply_apply_apply`.
* `TauCeti.SolenoidalW1p.convectiveForm_apply_eq_gelfandDual`: `B(u, v)` is the functional of
  `ℙ((u · ∇) v)` when `(u · ∇) v ∈ L²`.
* `TauCeti.SolenoidalW1p.convectiveForm_apply_eq_neg`,
  `TauCeti.SolenoidalW1p.convectiveForm_apply_self_eq_zero`: antisymmetry and `B(u, v) v = 0`.
* `TauCeti.SolenoidalW1p.norm_convectiveForm_le`,
  `TauCeti.SolenoidalW1p.norm_convectiveForm_self_le`: the bounds in `(H¹_σ)*`.
* `TauCeti.SolenoidalW1p.memLp_convectiveForm_comp`: integrability in time.

## References

* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter II, §1 and Chapter III, §3.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace SolenoidalW1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- **The convective term** `B(u, v) = ℙ((u · ∇) v)` as a continuous bilinear map from `H¹_σ(E)` to
its dual, in dimension `d ∈ {2, 3, 4}`: `B(u, v) w = ∫ ⟪(u · ∇) v, w⟫`. It is the restriction of
the convective form `TauCeti.convectiveForm` on `H¹(E, E)` to divergence-free fields. -/
def convectiveForm (hd : finrank ℝ E ∈ Icc 2 4) :
    SolenoidalW1p E 2 volume →L[ℝ] SolenoidalW1p E 2 volume →L[ℝ]
      StrongDual ℝ (SolenoidalW1p E 2 volume) :=
  (compL ℝ (SolenoidalW1p E 2 volume) _ _
      ((compL ℝ (SolenoidalW1p E 2 volume) _ ℝ).flip
        (subtypeₗᵢ E 2 volume).toContinuousLinearMap)).comp
    ((TauCeti.convectiveForm E hd).bilinearComp (subtypeₗᵢ E 2 volume).toContinuousLinearMap
      (subtypeₗᵢ E 2 volume).toContinuousLinearMap)

variable (hd : finrank ℝ E ∈ Icc 2 4) (u v w : SolenoidalW1p E 2 volume)

/-- `B(u, v) w` is the convective form `b(u, v, w)` of the fields in `H¹(E, E)`. -/
theorem convectiveForm_apply_apply_apply_eq_convectiveForm :
    convectiveForm E hd u v w =
      TauCeti.convectiveForm E hd (subtypeₗᵢ E 2 volume u) (subtypeₗᵢ E 2 volume v)
        (subtypeₗᵢ E 2 volume w) :=
  (rfl)

/-- **The defining formula** `B(u, v) w = ∫ ⟪(u · ∇) v, w⟫` of the convective term. -/
theorem convectiveForm_apply_apply_apply :
    convectiveForm E hd u v w =
      ∫ x, ⟪weakFDerivL E 2 volume v x ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x),
        (toLpL E 2 volume w : Lp E 2 (volume : Measure E)) x⟫_ℝ := by
  simp only [convectiveForm_apply_apply_apply_eq_convectiveForm, TauCeti.convectiveForm_apply,
    coe_toLpL_apply, weakFDerivL_apply, WeakDerivStep.coeFn_topBaseL,
    WeakDerivStep.coeFn_topWeakFDerivL, ContinuousLinearMap.id_apply]

/-- **The convective term is the weak form of `ℙ((u · ∇) v)`.** If the convective derivative
`(u · ∇) v` is almost everywhere equal to a field `g ∈ L²`, then `B(u, v)` is the functional of the
Leray projection `ℙg` in the Gelfand triple `H¹_σ ↪ L²_σ ↪ (H¹_σ)*`. -/
theorem convectiveForm_apply_eq_gelfandDual {g : Lp E 2 (volume : Measure E)}
    (hg : ⇑g =ᵐ[volume] fun x ↦
      weakFDerivL E 2 volume v x ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x)) :
    convectiveForm E hd u v =
      (toLpL E 2 volume).gelfandDual (solenoidalProjection volume g) := by
  ext w
  rw [gelfandDual_toLpL_solenoidalProjection_apply, convectiveForm_apply_apply_apply,
    L2.inner_def]
  exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [hx])

/-- **Antisymmetry of the convective term**: `B(u, v) w = -B(u, w) v`. -/
theorem convectiveForm_apply_eq_neg :
    convectiveForm E hd u v w = -convectiveForm E hd u w v :=
  TauCeti.convectiveForm_apply_eq_neg_of_isSolenoidalOn hd _ _ (u.isSolenoidalOn)

/-- **The convective term vanishes against its own field**: `B(u, v) v = 0`. -/
@[simp]
theorem convectiveForm_apply_self_eq_zero : convectiveForm E hd u v v = 0 :=
  TauCeti.convectiveForm_apply_self_eq_zero_of_isSolenoidalOn hd _ (u.isSolenoidalOn)

/-- `B(u, v)` has norm at most that of the functional `b(u, v, ·)` on `H¹(E, E)`. -/
private theorem norm_convectiveForm_le_norm :
    ‖convectiveForm E hd u v‖ ≤
      ‖TauCeti.convectiveForm E hd (subtypeₗᵢ E 2 volume u) (subtypeₗᵢ E 2 volume v)‖ :=
  opNorm_le_bound _ (opNorm_nonneg _) fun w ↦ by
    rw [convectiveForm_apply_apply_apply_eq_convectiveForm,
      ← (subtypeₗᵢ E 2 volume).norm_map w]
    exact le_opNorm _ _

/-- **The convective term in the dual of `H¹_σ`**: `‖B(u, v)‖ ≤ ‖u‖₄ ‖v‖₄`. -/
theorem norm_convectiveForm_le :
    ‖convectiveForm E hd u v‖ ≤
      ‖WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume u)‖ *
        ‖WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume v)‖ :=
  (norm_convectiveForm_le_norm hd u v).trans
    (norm_convectiveForm_le_of_isSolenoidalOn hd _ (u.isSolenoidalOn))

/-- **The quadratic convective term in the dual of `H¹_σ`**, in dimension `d ∈ {2, 3, 4}`:
`‖B(u, u)‖ ≤ C² ‖u‖₂ ^ (2 - d / 2) ‖∇u‖₂ ^ (d / 2)` with `C = TauCeti.ladyzhenskayaConst d`. -/
theorem norm_convectiveForm_self_le :
    ‖convectiveForm E hd u u‖ ≤ ladyzhenskayaConst (finrank ℝ E) ^ 2 *
      ‖toLpL E 2 volume u‖ ^ (2 - finrank ℝ E / 2 : ℝ) *
      ‖weakFDerivL E 2 volume u‖ ^ (finrank ℝ E / 2 : ℝ) := by
  rw [← norm_prev_subtypeₗᵢ, ← norm_weakFDeriv_subtypeₗᵢ]
  exact (norm_convectiveForm_le_norm hd u u).trans
    (norm_convectiveForm_self_le_of_isSolenoidalOn hd (u.isSolenoidalOn))

/-- **The quadratic convective term in dimension two**: `‖B(u, u)‖ ≤ ‖u‖₂ ‖∇u‖₂`. -/
theorem norm_convectiveForm_self_le_of_finrank_eq_two (hE : finrank ℝ E = 2) :
    ‖convectiveForm E (by rw [hE]; norm_num) u u‖ ≤
      ‖toLpL E 2 volume u‖ * ‖weakFDerivL E 2 volume u‖ := by
  have h := norm_convectiveForm_self_le (by rw [hE]; norm_num) u
  simp only [hE, ladyzhenskayaConst_two] at h
  norm_num [-norm_prev_subtypeₗᵢ, -norm_weakFDeriv_subtypeₗᵢ] at h ⊢
  exact h

/-- **The quadratic convective term in dimension three**:
`‖B(u, u)‖ ≤ C² ‖u‖₂ ^ (1 / 2) ‖∇u‖₂ ^ (3 / 2)` with the absolute constant
`C = TauCeti.ladyzhenskayaConst 3`. -/
theorem norm_convectiveForm_self_le_of_finrank_eq_three (hE : finrank ℝ E = 3) :
    ‖convectiveForm E (by rw [hE]; norm_num) u u‖ ≤
      ladyzhenskayaConst 3 ^ 2 * ‖toLpL E 2 volume u‖ ^ (1 / 2 : ℝ) *
        ‖weakFDerivL E 2 volume u‖ ^ (3 / 2 : ℝ) := by
  have h := norm_convectiveForm_self_le (by rw [hE]; norm_num) u
  simp only [hE] at h
  norm_num [-norm_prev_subtypeₗᵢ, -norm_weakFDeriv_subtypeₗᵢ] at h ⊢
  exact h

/-! ### Time-dependent fields -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u v : α → SolenoidalW1p E 2 volume}

/-- **The convective term in time**: for families `u(t)` and `v(t)` in `H¹_σ(E)`,
`‖B(u, v)‖_{L^{4/d}((H¹_σ)*)} ≤ ‖u‖_{L^{8/d}(L⁴)} ‖v‖_{L^{8/d}(L⁴)}`. The theorem
`TauCeti.WeakDerivStep.eLpNorm_toLpFourL_comp_le` bounds the two factors by the energy norms. -/
theorem eLpNorm_convectiveForm_comp_le (hu : AEStronglyMeasurable u ν)
    (hv : AEStronglyMeasurable v ν) :
    eLpNorm (fun t ↦ convectiveForm E hd (u t) (v t)) (4 / finrank ℝ E) ν ≤
      eLpNorm (fun t ↦ WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume (u t)))
          (8 / finrank ℝ E) ν *
        eLpNorm (fun t ↦ WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume (v t)))
          (8 / finrank ℝ E) ν := by
  -- Instance search for the normed structure of these dual spaces times out, so it is given here.
  let _ : NormedAddCommGroup (StrongDual ℝ (SolenoidalW1p E 2 volume)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (StrongDual ℝ (WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))))) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (StrongDual ℝ (SolenoidalW1p E 2 volume)) :=
    ContinuousLinearMap.toNormedSpace
  have hm : AEStronglyMeasurable (fun t ↦ convectiveForm E hd (u t) (v t)) ν :=
    ContinuousLinearMap.aestronglyMeasurable_comp₂ (𝕜 := ℝ) (convectiveForm E hd) hu hv
  have hι := (subtypeₗᵢ E 2 volume).continuous
  exact (eLpNorm_mono hm fun t ↦ norm_convectiveForm_le_norm hd (u t) (v t)).trans
    (TauCeti.eLpNorm_convectiveForm_comp_le hd (hι.comp_aestronglyMeasurable hu)
      (hι.comp_aestronglyMeasurable hv) (.of_forall fun t ↦ (u t).isSolenoidalOn))

/-- **The convective term of a field in the energy class** in dimension `d ∈ {2, 3, 4}`: if `u(t)`
and `v(t)` are families in `H¹_σ(E)` that lie in `L^∞(L²)`, with gradients in `L²(L²)`, then
`B(u, v)` lies in `L^{4/d}((H¹_σ)*)`. The exponent is `2` for `d = 2` and `4 / 3` for `d = 3`. -/
theorem memLp_convectiveForm_comp (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν)
    (hu2 : MemLp (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞ ν)
    (hU : MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) 2 ν)
    (hv2 : MemLp (fun t ↦ (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E))) ∞ ν)
    (hV : MemLp (fun t ↦ weakFDerivL E 2 volume (v t)) 2 ν) :
    MemLp (fun t ↦ convectiveForm E hd (u t) (v t)) (4 / finrank ℝ E) ν := by
  have hι := (subtypeₗᵢ E 2 volume).continuous
  have hp : (4 / finrank ℝ E : ℝ≥0∞) ≠ 0 :=
    (ENNReal.div_pos (by norm_num) (ENNReal.natCast_ne_top _)).ne'
  exact (memLp_iff_eLpNorm_of_ne_zero hp).2 ((eLpNorm_convectiveForm_comp_le hd hu hv).trans_lt
    (ENNReal.mul_lt_top
    (WeakDerivStep.memLp_toLpFourL_comp hd (hι.comp_aestronglyMeasurable hu)
      (memLp_prev_subtypeₗᵢ_comp hu hu2) (memLp_weakFDeriv_subtypeₗᵢ_comp hu hU)).eLpNorm_lt_top
    (WeakDerivStep.memLp_toLpFourL_comp hd (hι.comp_aestronglyMeasurable hv)
      (memLp_prev_subtypeₗᵢ_comp hv hv2) (memLp_weakFDeriv_subtypeₗᵢ_comp hv hV)).eLpNorm_lt_top))

end SolenoidalW1p

end TauCeti
