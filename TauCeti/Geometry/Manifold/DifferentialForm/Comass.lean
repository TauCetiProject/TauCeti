/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Normed.Module.Seminorm.Comass
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Along
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.MFDeriv.Norm
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

/-!
# The pointwise norm of a differential form

Let `M` carry a family of norms `ν x` on the tangent spaces. The *comass* of a rough form `ω` on
`M`, with values in a normed space, is the function `TauCeti.RoughForm.comass ν ω`, written `|ω|`
below, whose value at `x` is the operator norm of the alternating map `ω x` for the norm `ν x`
(`Seminorm.comass`). For a Riemannian metric it is `x ↦ ‖ω x‖`
(`TauCeti.RoughForm.comass_normSeminorm`). The norms need not come from an inner product, and `M`
may be modelled on a Banach space. For compatible continuous tangent norms
(`TauCeti.IsContinuousTangentNorm`):

* `TauCeti.RoughForm.norm_apply_le_comass_mul`: `|ω|` bounds `ω`;
* `TauCeti.RoughForm.comass_pullbackAlong_le`: `|f^*ω| ≤ (|ω| ∘ f) ‖Df‖^k` for the pullback along a
  family `Df` of linear maps along `f`, for instance a differential or a weak differential;
* `TauCeti.RoughForm.comass_mapCoeff_le`, `TauCeti.RoughForm.comass_wedgeWith_le`: the comass after
  a linear map of the coefficients, and of a wedge product for a bilinear coefficient pairing;
* `TauCeti.IsSmoothForm.continuous_comass`: the comass of a continuous form is continuous;
* `TauCeti.RoughForm.exists_bounds_comass`: `|ω|` is locally comparable with the operator norm of
  the coordinate expression of `ω`.

For a Riemannian metric, the `k`-vectors at a point, which are the continuous linear functionals on
the alternating `k`-forms there, carry the norm dual to the comass
(`TauCeti.instNormedAddCommGroupDualForm`).
-/

public section

open Bundle Filter Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M E' H' N F F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {k l : ℕ}
  {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)} {ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)}

namespace RoughForm

/-- The comass of a rough form for a family of norms `ν` on the tangent spaces: at `x`, the operator
norm of the alternating map `ω x` for the norm `ν x`. -/
noncomputable def comass (ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)) (ω : RoughForm I M F k)
    (x : M) : ℝ :=
  (ν x).comass (ω x).toAlternatingMap

/-- Unfolding `TauCeti.RoughForm.comass` at a point. -/
theorem comass_apply (ω : RoughForm I M F k) (x : M) :
    comass ν ω x = (ν x).comass (ω x).toAlternatingMap := by rfl

/-- The comass is nonnegative. -/
theorem comass_nonneg (ω : RoughForm I M F k) (x : M) : 0 ≤ comass ν ω x :=
  Seminorm.comass_nonneg

/-- The comass of the zero form is zero. -/
@[simp]
theorem comass_zero : comass ν (0 : RoughForm I M F k) = 0 := by
  ext x
  rw [comass_apply, Pi.zero_apply, ContinuousAlternatingMap.toAlternatingMap_zero,
    Seminorm.comass_zero, Pi.zero_apply]

/-- A form and its negative have the same comass. -/
@[simp]
theorem comass_neg (ω : RoughForm I M F k) : comass ν (-ω) = comass ν ω := by
  ext x
  have h : ((-ω) x).toAlternatingMap = -(ω x).toAlternatingMap := by
    ext v
    simp
  rw [comass_apply, comass_apply, h, Seminorm.comass_neg]

/-- Multiplying a form by a real number `r` multiplies its comass by `|r|`. -/
@[simp]
theorem comass_smul (r : ℝ) (ω : RoughForm I M F k) (x : M) :
    comass ν (r • ω) x = |r| * comass ν ω x := by
  rw [comass_apply, comass_apply, Pi.smul_apply, ContinuousAlternatingMap.toAlternatingMap_smul,
    Seminorm.comass_smul, Real.norm_eq_abs]

/-- The comass of the form of degree zero of a function is the norm of the function. -/
@[simp]
theorem comass_ofFunction (a : M → F) (x : M) : comass ν (ofFunction I a) x = ‖a x‖ :=
  (Seminorm.comass_of_isEmpty 0).trans (congrArg norm (ofFunction_apply a x 0))

/-- For the norms of a Riemannian metric, the comass is the pointwise operator norm `‖ω x‖`. -/
@[simp]
theorem comass_normSeminorm [RiemannianBundle fun x : M ↦ TangentSpace I x]
    (ω : RoughForm I M F k) (x : M) :
    comass (fun x ↦ normSeminorm ℝ (TangentSpace I x)) ω x = ‖ω x‖ :=
  Seminorm.comass_normSeminorm (ω x)

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- The comass of a form, read in the preferred chart at `x₀`, is the comass of its coordinate
expression for the norm read in the tangent trivialization at `x₀`. -/
theorem comass_extChartAt_symm (ω : RoughForm I M F k) {x₀ : M} {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    comass ν ω ((extChartAt I x₀).symm y) =
      (chartNorm ν x₀ ((extChartAt I x₀).symm y)).comass (ω.inChartAt x₀ y).toAlternatingMap := by
  set x := (extChartAt I x₀).symm y
  have hx : x ∈ (chartAt H x₀).source := extChartAt_symm_mem_chart_source hy
  have hx' : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hω : (ω.inChartAt x₀ y).toAlternatingMap = (ω x).toAlternatingMap.compLinearMap
      ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x).toLinearMap := by
    ext v
    rw [TangentBundle.symmL_trivializationAt hx, (extChartAt I x₀).right_inv hy]
    exact inChartAt_apply ω x₀ y v
  have hN : chartNorm ν x₀ x =
      (ν x).comp ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x).toLinearMap := by
    ext v
    rw [chartNorm_apply, Seminorm.comp_apply, ContinuousLinearMap.coe_coe]
  rw [hω, hN, comass_apply]
  exact (Seminorm.comass_comp fun v ↦
    ⟨_, Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ hx' v⟩).symm

/-- For compatible continuous tangent norms, every form is bounded at each point. -/
private theorem exists_norm_apply_le (hν : IsContinuousTangentNorm I M ν) (ω : RoughForm I M F k)
    (x : M) : ∃ C, ∀ v, ‖(ω x).toAlternatingMap v‖ ≤ C * ∏ i, ν x (v i) := by
  have hx := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x
  set T := trivializationAt E (TangentSpace I) x
  obtain ⟨c, hc, C, h⟩ := hν.exists_bounds x
  -- Read the form in the trivialization at `x`.
  let A : E [⋀^Fin k]→L[ℝ] F := (ω x).compContinuousLinearMap (T.symmL ℝ x)
  refine ⟨c⁻¹ ^ Fintype.card (Fin k) * ‖A‖, fun v ↦ ?_⟩
  have hv (i : Fin k) : T.symmL ℝ x (T.continuousLinearMapAt ℝ x (v i)) = v i :=
    Trivialization.symmL_continuousLinearMapAt _ hx (v i)
  have key := Seminorm.norm_apply_le_mul_norm_mul (ν := chartNorm ν x x) (ω := A) hc
    (fun w ↦ by simpa only [chartNorm_apply] using (h w).1)
    fun i ↦ T.continuousLinearMapAt ℝ x (v i)
  simpa only [chartNorm_apply, T, A, ContinuousAlternatingMap.coe_toAlternatingMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hv] using key

/-- **The bound.** For compatible continuous tangent norms, `ω x` is bounded with constant
`|ω| x`. -/
theorem norm_apply_le_comass_mul (hν : IsContinuousTangentNorm I M ν) (ω : RoughForm I M F k)
    (x : M) (v : Fin k → TangentSpace I x) : ‖ω x v‖ ≤ comass ν ω x * ∏ i, ν x (v i) :=
  let ⟨_, h⟩ := exists_norm_apply_le hν ω x
  Seminorm.norm_apply_le_comass_mul h v

/-- **Subadditivity** of the comass, for compatible continuous tangent norms. -/
theorem comass_add_le (hν : IsContinuousTangentNorm I M ν) (ω η : RoughForm I M F k) (x : M) :
    comass ν (ω + η) x ≤ comass ν ω x + comass ν η x := by
  obtain ⟨_, hω⟩ := exists_norm_apply_le hν ω x
  rw [comass_apply, comass_apply, comass_apply, Pi.add_apply,
    ContinuousAlternatingMap.toAlternatingMap_add]
  exact Seminorm.comass_add_le hω

/-- **Pullback.** For compatible continuous tangent norms and a family `Df` of linear maps along
`f`, the comass of the pullback of a `k`-form satisfies `|f^*ω| ≤ (|ω| ∘ f) ‖Df‖^k`. -/
theorem comass_pullbackAlong_le {f : M → N}
    {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν')
    (ω : RoughForm J N F k) (x : M) :
    comass ν (pullbackAlong f Df ω) x ≤ comass ν' ω (f x) * mfderivNorm ν ν' f Df x ^ k := by
  obtain ⟨_, h⟩ := exists_norm_apply_le hν' ω (f x)
  have key := Seminorm.comass_compLinearMap_le (A := (Df x).toLinearMap) h
    (apply_le_mfderivNorm_mul hν hν' (Df := Df) x)
  have hf : (pullbackAlong f Df ω x).toAlternatingMap =
      (ω (f x)).toAlternatingMap.compLinearMap (Df x).toLinearMap := by
    ext v
    simp
  rwa [Fintype.card_fin, ← mfderivNorm_apply, ← comass_apply, ← hf, ← comass_apply] at key

/-- A continuous linear map `L` of the coefficients multiplies the comass by at most `‖L‖`. -/
theorem comass_mapCoeff_le (hν : IsContinuousTangentNorm I M ν) (L : F₁ →L[ℝ] F₂)
    (ω : RoughForm I M F₁ k) (x : M) : comass ν (mapCoeff L ω) x ≤ ‖L‖ * comass ν ω x := by
  obtain ⟨_, h⟩ := exists_norm_apply_le hν ω x
  have hL : (mapCoeff L ω x).toAlternatingMap =
      L.toLinearMap.compAlternatingMap (ω x).toAlternatingMap := by
    ext v
    simp
  rw [comass_apply, hL]
  exact Seminorm.comass_compAlternatingMap_le L.le_opNorm h

/-- The comass of the wedge product of a `k`-form and an `l`-form for a bounded bilinear pairing `μ`
of the coefficients is at most the number of `(k, l)`-shuffles times `‖μ‖` and the two comasses. -/
theorem comass_wedgeWith_le (hν : IsContinuousTangentNorm I M ν) (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) (x : M) :
    comass ν (φ.wedgeWith μ ψ) x ≤
      (k + l).choose k * ‖μ‖ * comass ν φ x * comass ν ψ x := by
  obtain ⟨_, hφ⟩ := exists_norm_apply_le hν φ x
  obtain ⟨_, hψ⟩ := exists_norm_apply_le hν ψ x
  rw [comass_apply, wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_toAlternatingMap_eq_pairedWedge]
  exact Seminorm.comass_pairedWedge_le μ hφ hψ

/-- **Local comparison.** Near each point of the target of the preferred chart at `x₀`, the comass
of a form is comparable with the operator norm of its coordinate expression, with constants
independent of the form. -/
theorem exists_bounds_comass (hν : IsContinuousTangentNorm I M ν) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) {x₀ : M} {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    ∃ C, ∀ᶠ z in 𝓝[(extChartAt I x₀).target] y, ∀ ω : RoughForm I M F k,
      ‖ω.inChartAt x₀ z‖ ≤ C * comass ν ω ((extChartAt I x₀).symm z) ∧
        comass ν ω ((extChartAt I x₀).symm z) ≤ C * ‖ω.inChartAt x₀ z‖ := by
  obtain ⟨c, hc, C, h⟩ := hν.eventually_bounds (trivializationAt E (TangentSpace I) x₀)
    (b₀ := (extChartAt I x₀).symm y) (by simpa using extChartAt_symm_mem_chart_source hy)
  refine ⟨max (C ^ k) (c⁻¹ ^ k), ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    ((continuousAt_extChartAt_symm'' hy).eventually h).filter_mono nhdsWithin_le_nhds]
    with z hz hN ω
  simp only [← chartNorm_apply] at hN
  have hlow := Seminorm.norm_le_mul_comass (ω := ω.inChartAt x₀ z)
    (ν := chartNorm ν x₀ ((extChartAt I x₀).symm z)) hc hN
  have hupp := Seminorm.comass_le_mul_norm (ω := ω.inChartAt x₀ z)
    (ν := chartNorm ν x₀ ((extChartAt I x₀).symm z)) hc fun v ↦ (hN v).1
  rw [Fintype.card_fin, ← comass_extChartAt_symm ω hz] at hlow hupp
  exact ⟨hlow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (comass_nonneg ω _)),
    hupp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

/-- Joint continuity: if the points `g a` converge to `x₁` and the alternating maps `Ω a` to `Ω₀`,
then the comasses for the norms read in the trivialization at `x₀` converge. -/
theorem tendsto_comass_chartNorm (hν : IsContinuousTangentNorm I M ν) {α : Type*} {t : Filter α}
    {x₀ x₁ : M} (hx : x₁ ∈ (chartAt H x₀).source) {g : α → M} (hg : Tendsto g t (𝓝 x₁))
    {Ω : α → E [⋀^Fin k]→L[ℝ] F} {Ω₀ : E [⋀^Fin k]→L[ℝ] F} (hΩ : Tendsto Ω t (𝓝 Ω₀)) :
    Tendsto (fun a ↦ (chartNorm ν x₀ (g a)).comass (Ω a).toAlternatingMap) t
      (𝓝 ((chartNorm ν x₀ x₁).comass Ω₀.toAlternatingMap)) := by
  have hx' : x₁ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  obtain ⟨c, hc, C, h⟩ := hν.exists_bounds_of_mem _ hx'
  refine Seminorm.tendsto_comass hc (fun v ↦ ?_) (fun ε hε ↦ ?_) hΩ
  · simpa only [chartNorm_apply] using (h v).1
  · simpa only [chartNorm_apply] using hg.eventually (hν.eventually_abs_sub_le_of_mem _ hx' hε)

end RoughForm

/-- **Continuity.** For compatible continuous tangent norms, the comass of a continuous form is a
continuous function. -/
theorem IsSmoothForm.continuous_comass [IsManifold I 1 M] {n : WithTop ℕ∞} {ω : RoughForm I M F k}
    (hω : IsSmoothForm I n ω) (hν : IsContinuousTangentNorm I M ν) :
    Continuous (RoughForm.comass ν ω) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have hsrc := extChartAt_source_mem_nhds (I := I) x₀
  have hΩ : Tendsto (fun x ↦ ω.inChartAt x₀ (extChartAt I x₀ x)) (𝓝 x₀)
      (𝓝 (ω.inChartAt x₀ (extChartAt I x₀ x₀))) :=
    ((hω.continuousOn_inChartAt x₀).comp (continuousOn_extChartAt x₀)
      (extChartAt I x₀).mapsTo).continuousAt hsrc
  have hev : ∀ x ∈ (extChartAt I x₀).source, RoughForm.comass ν ω x =
      (chartNorm ν x₀ x).comass (ω.inChartAt x₀ (extChartAt I x₀ x)).toAlternatingMap := by
    intro x hx
    have h := RoughForm.comass_extChartAt_symm (ν := ν) ω ((extChartAt I x₀).map_source hx)
    rwa [(extChartAt I x₀).left_inv hx] at h
  rw [ContinuousAt, hev x₀ (mem_extChartAt_source x₀)]
  exact (RoughForm.tendsto_comass_chartNorm hν (mem_chart_source H x₀) tendsto_id hΩ).congr'
    (eventually_of_mem hsrc fun x hx ↦ (hev x hx).symm)

/-! ### The dual norm on `k`-vectors -/

section DualForm

variable [RiemannianBundle fun x : M ↦ TangentSpace I x]

/-- The norm of a `k`-vector at `x`, a continuous linear functional on the alternating `k`-forms of
`T_x M`: it is dual to the comass. -/
noncomputable instance instNormedAddCommGroupDualForm (x : M) :
    NormedAddCommGroup (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
  -- Instance search does not unify the topologies here, so the domain is given explicitly.
  ContinuousLinearMap.toNormedAddCommGroup (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)

/-- The `k`-vectors at a point form a normed space. -/
noncomputable instance instNormedSpaceDualForm (x : M) :
    NormedSpace ℝ (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)

/-- The norm of a real multiple of a `k`-vector is the product of the norms. -/
noncomputable instance instNormSMulClassDualForm (x : M) :
    NormSMulClass ℝ (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
  NormedSpace.toNormSMulClass

end DualForm

end TauCeti
