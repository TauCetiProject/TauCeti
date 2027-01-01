/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import TauCeti.Topology.Instances.Real.Periodic
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The space of maps of the plane asymptotic to a loop

Let `φ(s, t) = exp (2π (s + i t))` be the end lift of the positive PSS plane, and let `y` be a loop
in a normed space `V`. This file studies the `C¹` maps `u : ℂ → V` for which `u ∘ φ(s, ·)` converges
to `y` as `s → ∞`, together with its first derivatives, uniformly in `t`
(`TauCeti.Floer.PlaneAsymptoticMap`). Such maps exist exactly when `y` is `C¹` and of period one
(`TauCeti.Floer.PlaneAsymptoticMap.nonempty_iff`). These are the maps along which the linearized
Floer operator of the plane is Fredholm when `y` is a nondegenerate orbit; they need not solve the
Floer equation, and the Floer planes asymptotic to `y` are among them.

The space of these maps carries the topology of uniform convergence on `ℂ` of `u` and of its
derivative measured in the cylindrical metric `ρ (ds² + dt²)`, for the cylindrical weight `ρ` of
the plane (`TauCeti.Floer.PSSPlane.cylindricalWeight`), which controls the coefficients of the
linearized operator. If it is not empty it is contractible, since the segment between two such maps
consists of such maps (`TauCeti.Floer.PlaneAsymptoticMap.contractibleSpace`).

Limits at infinity are computed in the end lift: a function on the plane converges at infinity as
soon as its reading in `φ` converges along `s → ∞`, `t → t₀`, for every angle `t₀`
(`TauCeti.Floer.PSSPlane.tendsto_cocompact_of_forall_tendsto_comp_realChart`), and its derivative in
the cylindrical metric tends to zero if its derivative in `φ` does. In particular, two maps with the
same asymptotic loop approach each other at infinity in `C¹`, for the cylindrical metric
(`TauCeti.Floer.PlaneAsymptoticMap.tendsto_sub_cocompact`).

## Main definitions

* `TauCeti.Floer.PlaneAsymptoticMap y`: the maps, with their topology.
* `TauCeti.Floer.PlaneAsymptoticMap.lineMap`: the points of the line through two maps.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on the spaces of maps with fixed asymptotics.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes asymptotic to an orbit.

## Provenance

The structure of asymptotic maps, its topology, the lines `lineMap` with their continuity and the
contraction are adapted from the formalization for the pair of pants in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.AsymptoticMap.Basic`.
-/

public section

noncomputable section

open Filter Function Set Topology TauCeti.Floer.PSSPlane
open TauCeti.Complex (realChart contDiff_realChart)
open scoped unitInterval

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Limits at infinity, read in the end lift -/

/-- **Limits at infinity are read in the end lift.** A function on the plane converges at infinity
if its reading in the end lift of the positive plane converges as `s → ∞` and `t → t₀`, for every
`t₀ ∈ [0, 1]`. -/
theorem PSSPlane.tendsto_cocompact_of_forall_tendsto_comp_realChart {X : Type*} {f : ℝ × ℝ → X}
    {l : Filter X} (h : ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (f ∘ realChart positive.cylindricalEndLift) (atTop ×ˢ 𝓝 t) l) :
    Tendsto f (cocompact (ℝ × ℝ)) l := by
  refine fun S hS ↦ mem_map.2 ?_
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1
    (isCompact_Icc.mem_prod_nhdsSet_of_forall fun t ht ↦ h t ht hS)
  obtain ⟨T, hT⟩ := mem_atTop_sets.1 hA
  filter_upwards [(isCompact_setOf_norm_equivRealProdCLM_symm_le
    (Real.exp (2 * Real.pi * T))).compl_mem_cocompact] with z hz
  obtain ⟨ζ, hζ, hζ₂, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq (not_le.1 hz)
  exact hAB ⟨hT ζ.1 (by simpa using hζ.le), subset_of_mem_nhdsSet hB (Ico_subset_Icc_self hζ₂)⟩

/-- **Derivatives at infinity are read in the end lift.** If the derivative of a differentiable
function on the plane, read in the end lift of the positive plane, converges to zero as `s → ∞` and
`t → t₀`, for every `t₀ ∈ [0, 1]`, then its derivative in the cylindrical metric converges to zero
at infinity. -/
theorem PSSPlane.tendsto_inv_sqrt_mul_norm_fderiv_cocompact {f : ℝ × ℝ → V}
    (hf : Differentiable ℝ f) (h : ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fderiv ℝ (f ∘ realChart positive.cylindricalEndLift)) (atTop ×ˢ 𝓝 t) (𝓝 0)) :
    Tendsto (fun z ↦ (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ f z‖) (cocompact (ℝ × ℝ)) (𝓝 0) := by
  refine tendsto_cocompact_of_forall_tendsto_comp_realChart fun t ht ↦ ?_
  refine squeeze_zero' (.of_forall fun ζ ↦ by rw [comp_apply]; positivity) ?_
    (by simpa using (h t ht).norm.const_mul 2)
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop 0)] with ζ hζ
  have h := norm_inv_sqrt_smul_fderiv_le_two_mul_norm_fderiv_comp_realChart_cylindricalEndLift hζ
    (hf (realChart positive.cylindricalEndLift ζ))
  rwa [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h

/-- The **maps of the plane asymptotic to the loop `y`**: the `C¹` maps `u` whose readings `u ∘ φ`
in the end lift `φ(s, t) = exp (2π (s + i t))` of the positive plane converge to `y(t)` in `C¹` as
`s → ∞`, uniformly in `t`. -/
structure PlaneAsymptoticMap (y : ℝ → V) where
  /-- The underlying map of the plane. -/
  toFun : ℝ × ℝ → V
  /-- The map is `C¹`. -/
  contDiff' : ContDiff ℝ 1 toFun
  /-- The loops of the map converge uniformly to `y` along the end. -/
  tendstoUniformly' : TendstoUniformly
    (fun s t ↦ toFun (realChart positive.cylindricalEndLift (s, t))) y atTop
  /-- The derivative of the map in the end lift converges uniformly to that of `(s, t) ↦ y(t)`. -/
  tendstoUniformly_fderiv' : TendstoUniformly
    (fun s t ↦ fderiv ℝ (toFun ∘ realChart positive.cylindricalEndLift) (s, t))
    (fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv y t)) atTop

namespace PlaneAsymptoticMap

variable {y : ℝ → V}

instance : FunLike (PlaneAsymptoticMap y) (ℝ × ℝ) V where
  coe := toFun
  coe_injective u v h := by cases u; cases v; congr

/-- The function underlying an asymptotic map given by its fields. -/
@[simp]
theorem coe_mk (u : ℝ × ℝ → V) (h₁ h₂ h₃) : ⇑(⟨u, h₁, h₂, h₃⟩ : PlaneAsymptoticMap y) = u :=
  (rfl)

@[ext]
theorem ext {u v : PlaneAsymptoticMap y} (h : ∀ z, u z = v z) : u = v :=
  DFunLike.ext _ _ h

variable (u : PlaneAsymptoticMap y)

/-- An asymptotic map is `C¹`. -/
theorem contDiff : ContDiff ℝ 1 u := u.contDiff'

/-- An asymptotic map is differentiable. -/
theorem differentiable : Differentiable ℝ u := u.contDiff.differentiable one_ne_zero

/-- The loops of an asymptotic map converge uniformly to `y` along the end. -/
theorem tendstoUniformly :
    TendstoUniformly (fun s t ↦ u (realChart positive.cylindricalEndLift (s, t))) y atTop :=
  u.tendstoUniformly'

/-- The derivative of an asymptotic map in the end lift converges uniformly to that of
`(s, t) ↦ y(t)`. -/
theorem tendstoUniformly_fderiv : TendstoUniformly
    (fun s t ↦ fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t))
    (fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv y t)) atTop :=
  u.tendstoUniformly_fderiv'

/-- An asymptotic map, read in the end lift, is `C¹`. -/
theorem contDiff_comp_realChart : ContDiff ℝ 1 (u ∘ realChart positive.cylindricalEndLift) :=
  u.contDiff.comp (contDiff_realChart positive.contDiff_cylindricalEndLift)

/-! ### The asymptotic loop -/

include u in
/-- The asymptotic loop is differentiable. -/
theorem hasDerivAt_end (t : ℝ) : HasDerivAt y (deriv y t) t := by
  have h : TendstoUniformly
      (fun s t ↦ fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) (0, 1))
      (deriv y) atTop := by
    simpa [comp_def] using
      (ContinuousLinearMap.apply ℝ V ((0 : ℝ), (1 : ℝ))).uniformContinuous.comp_tendstoUniformly
        u.tendstoUniformly_fderiv
  refine hasDerivAt_of_tendstoUniformly h (.of_forall fun s t ↦ ?_)
    (fun t ↦ u.tendstoUniformly.tendsto_at t) t
  exact (u.contDiff_comp_realChart.differentiable one_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

include u in
/-- The asymptotic loop has period one. -/
theorem periodic_end : Periodic y 1 :=
  periodic_of_tendsto_comp_realChart_cylindricalEndLift positive u.tendstoUniformly.tendsto_at

include u in
/-- The derivative of `(s, t) ↦ y(t)` depends continuously on `t`, for the asymptotic loop `y`. -/
private theorem continuous_smulRight_deriv_end :
    Continuous fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv y t) :=
  u.tendstoUniformly_fderiv.continuous (.of_forall fun s ↦
    (u.contDiff_comp_realChart.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right s))

include u in
/-- The asymptotic loop is `C¹`. -/
theorem contDiff_end : ContDiff ℝ 1 y := by
  refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (u.hasDerivAt_end t).differentiableAt, ?_⟩
  simpa using u.continuous_smulRight_deriv_end.clm_apply
    (continuous_const (y := ((0 : ℝ), (1 : ℝ))))

/-- An asymptotic map, read in the end lift, converges to `y(t₀)` as `s → ∞` and `t → t₀`. -/
theorem tendsto_comp_realChart (t₀ : ℝ) :
    Tendsto (u ∘ realChart positive.cylindricalEndLift) (atTop ×ˢ 𝓝 t₀) (𝓝 (y t₀)) :=
  TendstoUniformly.tendsto_comp (F := fun (q : ℝ × ℝ) t ↦
      u (realChart positive.cylindricalEndLift (q.1, t)))
    (fun U hU ↦ tendsto_fst.eventually (u.tendstoUniformly U hU))
    u.contDiff_end.continuous.continuousAt tendsto_snd

/-- The derivative of an asymptotic map, read in the end lift, converges to that of `(s, t) ↦ y(t)`
as `s → ∞` and `t → t₀`. -/
theorem tendsto_fderiv_comp_realChart (t₀ : ℝ) :
    Tendsto (fderiv ℝ (u ∘ realChart positive.cylindricalEndLift)) (atTop ×ˢ 𝓝 t₀)
      (𝓝 ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv y t₀))) :=
  TendstoUniformly.tendsto_comp (F := fun (q : ℝ × ℝ) t ↦
      fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (q.1, t))
    (fun U hU ↦ tendsto_fst.eventually (u.tendstoUniformly_fderiv U hU))
    u.continuous_smulRight_deriv_end.continuousAt tendsto_snd

/-- **Two maps with the same asymptotic loop approach each other at infinity**, with their
derivatives in the cylindrical metric. -/
theorem tendsto_sub_cocompact (v : PlaneAsymptoticMap y) :
    Tendsto (fun z ↦ (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) -
      (v z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z)) (cocompact (ℝ × ℝ)) (𝓝 0) := by
  have h₀ : Tendsto (fun z ↦ u z - v z) (cocompact (ℝ × ℝ)) (𝓝 0) :=
    tendsto_cocompact_of_forall_tendsto_comp_realChart fun t _ ↦ by
      simpa [comp_def] using (u.tendsto_comp_realChart t).sub (v.tendsto_comp_realChart t)
  have h₁ := tendsto_inv_sqrt_mul_norm_fderiv_cocompact (f := ⇑u - ⇑v)
    (u.differentiable.sub v.differentiable) fun t _ ↦ by
      refine Tendsto.congr (fun ζ ↦ ?_) (by simpa only [sub_self] using
        (u.tendsto_fderiv_comp_realChart t).sub (v.tendsto_fderiv_comp_realChart t))
      rw [Pi.sub_comp, fderiv_sub (u.contDiff_comp_realChart.differentiable one_ne_zero ζ)
        (v.contDiff_comp_realChart.differentiable one_ne_zero ζ)]
  refine h₀.prodMk_nhds (squeeze_zero_norm (fun z ↦ le_of_eq ?_) h₁)
  rw [fderiv_sub (u.differentiable z) (v.differentiable z),
    ← smul_sub (√(cylindricalWeight z))⁻¹ (fderiv ℝ u z), norm_smul, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-! ### Maps equal to the loop far out -/

/-- **Asymptotic maps which are equal to their loop far out.** For a `Cⁿ` loop `y` of period one,
`n ≥ 1`, there is a `Cⁿ` map of the plane which is equal to `y(t)` beyond the height `2` of the
end. -/
theorem exists_contDiff_forall_realChart_eq {n : ℕ∞} (hn : 1 ≤ n) (hy : ContDiff ℝ n y)
    (hper : Periodic y 1) : ∃ w : PlaneAsymptoticMap y, ContDiff ℝ n w ∧
      ∀ ζ : ℝ × ℝ, 2 ≤ ζ.1 → w (realChart positive.cylindricalEndLift ζ) = y ζ.2 := by
  have hn' : (1 : WithTop ℕ∞) ≤ n := mod_cast hn
  set w := preglueEnd y (fun _ ↦ 0) (fun ζ ↦ y ζ.2) 1
  have hw : ContDiff ℝ n w := contDiff_preglueEnd hy hper contDiff_const (hy.comp contDiff_snd)
    (fun _ ↦ hper) le_rfl
  have hwy (ζ : ℝ × ℝ) (hζ : 2 ≤ ζ.1) : w (realChart positive.cylindricalEndLift ζ) = y ζ.2 :=
    preglueEnd_realChart_of_add_one_le hper (fun _ ↦ hper) zero_le_one (by linarith) ζ.2
  refine ⟨⟨w, hw.of_le hn', ?_, ?_⟩, hw, hwy⟩
  · refine tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_const y _ _).congr ?_)
    filter_upwards [eventually_ge_atTop 2] with s hs t _ using (hwy (s, t) hs).symm
  · refine tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_const _ _ _).congr ?_)
    filter_upwards [eventually_gt_atTop 2] with s hs t _
    have h : w ∘ realChart positive.cylindricalEndLift =ᶠ[𝓝 (s, t)] fun ζ ↦ y ζ.2 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs] with ζ hζ
      exact hwy ζ (le_of_lt hζ)
    beta_reduce
    rw [h.fderiv_eq]
    exact ((hy.differentiable (zero_lt_one.trans_le hn').ne' t).hasDerivAt.hasFDerivAt_comp_snd
      (z := (s, t))).fderiv.symm

/-- **There are maps of the plane asymptotic to `y` exactly when `y` is a `C¹` loop of period
one.** -/
theorem nonempty_iff : Nonempty (PlaneAsymptoticMap y) ↔ ContDiff ℝ 1 y ∧ Periodic y 1 :=
  ⟨fun ⟨u⟩ ↦ ⟨u.contDiff_end, u.periodic_end⟩, fun h ↦
    (exists_contDiff_forall_realChart_eq (n := 1) le_rfl h.1 h.2).nonempty⟩

/-! ### Bounds -/

/-- An asymptotic map is bounded, and so is its derivative in the cylindrical metric. -/
theorem exists_forall_norm_le :
    ∃ C, ∀ z, ‖(u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z)‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := u.periodic_end.exists_forall_norm_le one_ne_zero u.contDiff_end.continuous
  obtain ⟨C₁, hC₁⟩ := u.periodic_end.deriv.exists_forall_norm_le one_ne_zero
    (u.contDiff_end.continuous_deriv le_rfl)
  have h₀ : ∀ᶠ s in atTop, ∀ t ∈ univ,
      ‖u (realChart positive.cylindricalEndLift (s, t))‖ ≤ C₀ + 1 :=
    (u.tendstoUniformly.tendstoUniformlyOn (s := univ)).eventually_forall_norm_le_add_one
      fun t _ ↦ hC₀ t
  have h₁ : ∀ᶠ s in atTop, ∀ t ∈ univ,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t)‖ ≤ C₁ + 1 :=
    (u.tendstoUniformly_fderiv.tendstoUniformlyOn (s := univ)).eventually_forall_norm_le_add_one
      fun t _ ↦ by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans (hC₁ t)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (h₀.and h₁)
  obtain ⟨D₁, hD₁⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le u.contDiff
    fun ζ hζ _ ↦ (hb ζ.1 hζ).2 ζ.2 (mem_univ _)
  -- On a disc `u` is bounded by compactness, and beyond it by its values in the end lift.
  obtain ⟨D₀, hD₀⟩ := (isCompact_setOf_norm_equivRealProdCLM_symm_le
    (Real.exp (2 * Real.pi * b))).exists_bound_of_continuousOn u.contDiff.continuous.continuousOn
  refine ⟨max (max D₀ (C₀ + 1)) D₁, fun z ↦ norm_prod_le_iff.2
    ⟨?_, (hD₁ z).trans (le_max_right _ _)⟩⟩
  refine le_trans ?_ (le_max_left _ _)
  rcases le_or_gt ‖Complex.equivRealProdCLM.symm z‖ (Real.exp (2 * Real.pi * b)) with hz | hz
  · exact (hD₀ z hz).trans (le_max_left _ _)
  · obtain ⟨ζ, hζ, -, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
    exact ((hb ζ.1 (by simpa using hζ.le)).1 ζ.2 (mem_univ _)).trans (le_max_right _ _)

/-! ### The topology -/

/-- The topology of uniform convergence of the maps and of their derivatives in the cylindrical
metric. -/
instance : TopologicalSpace (PlaneAsymptoticMap y) :=
  .induced (fun u ↦ UniformFun.ofFun
    fun z ↦ (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z)) inferInstance

/-- Convergence of asymptotic maps is uniform convergence of the maps and of their derivatives in
the cylindrical metric. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {v : ι → PlaneAsymptoticMap y}
    {u : PlaneAsymptoticMap y} :
    Tendsto v l (𝓝 u) ↔
      TendstoUniformly (fun i z ↦ (v i z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ (v i) z))
        (fun z ↦ (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z)) l := by
  rw [nhds_induced, tendsto_comap_iff, UniformFun.tendsto_iff_tendstoUniformly]
  rfl

/-! ### Contractibility -/

/-- The point `u + r (v - u)` of the line through two asymptotic maps with the same loop. -/
def lineMap (u v : PlaneAsymptoticMap y) (r : ℝ) : PlaneAsymptoticMap y where
  toFun := u + r • (v - u : ℝ × ℝ → V)
  contDiff' := u.contDiff.add ((v.contDiff.sub u.contDiff).const_smul r)
  tendstoUniformly' := by
    have hu := u.tendstoUniformly.tendstoUniformlyOn (s := univ)
    have hv := v.tendstoUniformly.tendstoUniformlyOn (s := univ)
    exact tendstoUniformlyOn_univ.1 ((hu.fun_add ((hv.fun_sub hu).const_smul r)).congr_right
      fun t _ ↦ by simp)
  tendstoUniformly_fderiv' := by
    have hu := u.tendstoUniformly_fderiv.tendstoUniformlyOn (s := univ)
    have hv := v.tendstoUniformly_fderiv.tendstoUniformlyOn (s := univ)
    refine tendstoUniformlyOn_univ.1 (((hu.fun_add ((hv.fun_sub hu).const_smul r)).congr_right
      fun t _ ↦ by simp).congr (.of_forall fun s t _ ↦ ?_))
    rw [Pi.add_comp, Pi.smul_comp, Pi.sub_comp]
    exact ContinuousLinearMap.ext fun w ↦ (fderiv_add_smul_sub_apply
      (u.contDiff_comp_realChart.differentiable one_ne_zero (s, t))
      (v.contDiff_comp_realChart.differentiable one_ne_zero (s, t)) r w).symm

/-- The function underlying a point of the line through two asymptotic maps. -/
theorem coe_lineMap (u v : PlaneAsymptoticMap y) (r : ℝ) :
    ⇑(lineMap u v r) = ⇑u + r • (⇑v - ⇑u) :=
  (rfl)

/-- The values of a point of the line through two asymptotic maps. -/
@[simp]
theorem lineMap_apply (u v : PlaneAsymptoticMap y) (r : ℝ) (z : ℝ × ℝ) :
    lineMap u v r z = u z + r • (v z - u z) :=
  (rfl)

/-- The line through `u` and `v` is at `u` for the parameter `0`. -/
@[simp]
theorem lineMap_zero (u v : PlaneAsymptoticMap y) : lineMap u v 0 = u :=
  ext fun z ↦ by simp

/-- The line through `u` and `v` is at `v` for the parameter `1`. -/
@[simp]
theorem lineMap_one (u v : PlaneAsymptoticMap y) : lineMap u v 1 = v :=
  ext fun z ↦ by simp

/-- The derivative of a point of the line through two asymptotic maps. -/
theorem fderiv_lineMap (u v : PlaneAsymptoticMap y) (r : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (lineMap u v r) z = fderiv ℝ u z + r • (fderiv ℝ v z - fderiv ℝ u z) := by
  rw [coe_lineMap]
  exact ContinuousLinearMap.ext fun w ↦
    fderiv_add_smul_sub_apply (u.differentiable z) (v.differentiable z) r w

/-- The points of the line from a fixed asymptotic map to `v` depend continuously on `v` and on the
parameter in `[0, 1]`. -/
theorem continuous_lineMap (u : PlaneAsymptoticMap y) :
    Continuous fun p : I × PlaneAsymptoticMap y ↦ lineMap u p.2 p.1 := by
  refine continuous_iff_continuousAt.2 fun ⟨r₀, v₀⟩ ↦ tendsto_nhds_iff.2 ?_
  obtain ⟨C, hC⟩ := u.exists_forall_norm_le
  obtain ⟨C₀, hC₀⟩ := v₀.exists_forall_norm_le
  have hr : Tendsto (fun p : I × PlaneAsymptoticMap y ↦ (p.1 : ℝ)) (𝓝 (r₀, v₀)) (𝓝 r₀) :=
    (continuous_subtypeVal.comp continuous_fst).tendsto (r₀, v₀)
  have h := ((tendsto_nhds_iff.1 (continuous_snd.tendsto (r₀, v₀))).tendstoUniformlyOn
    (s := univ)).add_smul_sub_of_isBounded hr
      (isBounded_iff_forall_norm_le.2 ⟨C₀, forall_mem_image.2 fun z _ ↦ hC₀ z⟩)
      (isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_image.2 fun z _ ↦ hC z⟩)
  -- The weighted jet of `u + r (v - u)` is `c + r • (b - c)`, for those `b` of `v` and `c` of `u`.
  have hseg (v : PlaneAsymptoticMap y) (r : ℝ) (z : ℝ × ℝ) :
      (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) +
          r • ((v z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z) -
            (u z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z)) =
        (lineMap u v r z, (√(cylindricalWeight z))⁻¹ • fderiv ℝ (lineMap u v r) z) := by
    rw [fderiv_lineMap u v r z]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
    module
  exact tendstoUniformlyOn_univ.1 ((h.congr (.of_forall fun p z _ ↦ hseg p.2 p.1 z)).congr_right
    fun z _ ↦ hseg v₀ r₀ z)

/-- **The space of maps of the plane with a fixed asymptotic loop is contractible**, unless it is
empty. The lines through a fixed map give a contraction. -/
theorem contractibleSpace [Nonempty (PlaneAsymptoticMap y)] :
    ContractibleSpace (PlaneAsymptoticMap y) := by
  obtain ⟨u⟩ := ‹Nonempty (PlaneAsymptoticMap y)›
  refine (contractible_iff_id_nullhomotopic _).2 ⟨u, ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p ↦ lineMap u p.2 p.1
      continuous_toFun := continuous_lineMap u
      map_zero_left := fun v ↦ lineMap_zero u v
      map_one_left := fun v ↦ lineMap_one u v }⟩⟩

end PlaneAsymptoticMap

end TauCeti.Floer
