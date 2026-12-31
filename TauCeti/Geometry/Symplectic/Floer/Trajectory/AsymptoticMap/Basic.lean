/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
public import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift
import TauCeti.Topology.UniformSpace.UniformConvergence.Translate

/-!
# The space of maps of the cylinder asymptotic to two loops

Let `H₀` and `H₁` be time-dependent Hamiltonians on a finite-dimensional symplectic vector space
`(V, ω)` and let `x₀`, `x₁` be loops in `V`. This file studies the `C²` maps `u(s, t)` of the
cylinder, of period one in `t`, whose loops `u(s, ·)` converge uniformly to `x₀` as `s → -∞` and to
`x₁` as `s → +∞`, and whose slice defects `∂t u - X_{H₀_t}(u)` and `∂t u - X_{H₁_t}(u)` tend
uniformly to zero at the negative and at the positive end respectively
(`TauCeti.SymplecticForm.AsymptoticMap`). These are the maps along which the linearized Floer
operator of data interpolating between `H₀` and `H₁` is Fredholm when `x₀` and `x₁` are
nondegenerate orbits. They need not solve the Floer equation. The continuation cylinders from `x₀`
to `x₁` are among them, and so are, for `H₀ = H₁`, the connecting trajectories.

The space of these maps carries the topology of uniform convergence of `u` and `∂t u`, which
controls the coefficients of the linearized operator. If it is not empty it is contractible, since
the segment `u + r (v - u)` between two such maps consists of such maps
(`TauCeti.SymplecticForm.AsymptoticMap.contractibleSpace`). It carries the translations
`u ↦ u(· + c, ·)`, and the translates of a map depend continuously on `c`
(`TauCeti.SymplecticForm.AsymptoticMap.continuous_translate`).

## Main definitions

* `TauCeti.SymplecticForm.AsymptoticMap ω H₀ H₁ x₀ x₁`: the maps, with their topology.
* `TauCeti.SymplecticForm.AsymptoticMap.lineMap`: the points of the line through two maps.
* `TauCeti.SymplecticForm.AsymptoticMap.ofOrbit`: the stationary map over a one-periodic orbit.
* `TauCeti.SymplecticForm.AsymptoticMap.translate`: the translates of a map.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on the spaces of maps with fixed asymptotics.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped unitInterval

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **maps of the cylinder asymptotic to `x₀` and `x₁`**: the `C²` maps `u(s, t)` of the plane,
of period one in `t`, whose loops converge uniformly to `x₀` as `s → -∞` and to `x₁` as `s → +∞`,
with `∂t u - X_{H₀_t}(u)` tending to zero as `s → -∞` and `∂t u - X_{H₁_t}(u)` as `s → +∞`,
uniformly in `t ∈ [0, 1]`. -/
structure AsymptoticMap (ω : SymplecticForm V) (H₀ H₁ : ℝ → V → ℝ) (x₀ x₁ : ℝ → V) where
  /-- The underlying map of the plane. -/
  toFun : ℝ × ℝ → V
  /-- The map is `C²`. -/
  contDiff' : ContDiff ℝ 2 toFun
  /-- The map has period one in `t`. -/
  periodic' : ∀ s, Periodic (fun t ↦ toFun (s, t)) 1
  /-- The loops converge uniformly to `x₀` at the negative end. -/
  tendstoUniformly_atBot' : TendstoUniformly (fun s t ↦ toFun (s, t)) x₀ atBot
  /-- The loops converge uniformly to `x₁` at the positive end. -/
  tendstoUniformly_atTop' : TendstoUniformly (fun s t ↦ toFun (s, t)) x₁ atTop
  /-- The slice defect for `H₀` tends uniformly to zero at the negative end. -/
  sliceDefect_atBot' : TendstoUniformlyOn
    (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H₀ t)) toFun (s, t)) 0 atBot (Icc 0 1)
  /-- The slice defect for `H₁` tends uniformly to zero at the positive end. -/
  sliceDefect_atTop' : TendstoUniformlyOn
    (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H₁ t)) toFun (s, t)) 0 atTop (Icc 0 1)

namespace AsymptoticMap

variable {ω : SymplecticForm V} {H₀ H₁ : ℝ → V → ℝ} {x₀ x₁ : ℝ → V}

instance : FunLike (AsymptoticMap ω H₀ H₁ x₀ x₁) (ℝ × ℝ) V where
  coe := toFun
  coe_injective u v h := by cases u; cases v; congr

@[ext]
theorem ext {u v : AsymptoticMap ω H₀ H₁ x₀ x₁} (h : ∀ z, u z = v z) : u = v :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (u : ℝ × ℝ → V) (h₁ h₂ h₃ h₄ h₅ h₆) :
    ⇑(⟨u, h₁, h₂, h₃, h₄, h₅, h₆⟩ : AsymptoticMap ω H₀ H₁ x₀ x₁) = u :=
  (rfl)

variable (u : AsymptoticMap ω H₀ H₁ x₀ x₁)

/-- An asymptotic map is `C²`. -/
theorem contDiff : ContDiff ℝ 2 u := u.contDiff'

/-- An asymptotic map has period one in `t`. -/
theorem periodic (s : ℝ) : Periodic (fun t ↦ u (s, t)) 1 := u.periodic' s

/-- The loops of an asymptotic map converge uniformly to `x₀` at the negative end. -/
theorem tendstoUniformly_atBot : TendstoUniformly (fun s t ↦ u (s, t)) x₀ atBot :=
  u.tendstoUniformly_atBot'

/-- The loops of an asymptotic map converge uniformly to `x₁` at the positive end. -/
theorem tendstoUniformly_atTop : TendstoUniformly (fun s t ↦ u (s, t)) x₁ atTop :=
  u.tendstoUniformly_atTop'

/-- The slice defect of an asymptotic map for `H₀` tends uniformly to zero at the negative end. -/
theorem tendstoUniformlyOn_sliceDefect_atBot : TendstoUniformlyOn
    (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H₀ t)) u (s, t)) 0 atBot (Icc 0 1) :=
  u.sliceDefect_atBot'

/-- The slice defect of an asymptotic map for `H₁` tends uniformly to zero at the positive end. -/
theorem tendstoUniformlyOn_sliceDefect_atTop : TendstoUniformlyOn
    (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H₁ t)) u (s, t)) 0 atTop (Icc 0 1) :=
  u.sliceDefect_atTop'

/-- An asymptotic map is differentiable. -/
theorem differentiable : Differentiable ℝ u := u.contDiff.differentiable two_ne_zero

/-- The directional derivatives of an asymptotic map are continuous. -/
theorem continuous_fderiv_apply (v : ℝ × ℝ) : Continuous fun z ↦ fderiv ℝ u z v :=
  (u.contDiff.continuous_fderiv two_ne_zero).clm_apply continuous_const

include u in
/-- The negative end of an asymptotic map is continuous. -/
theorem continuous_left : Continuous x₀ :=
  u.tendstoUniformly_atBot.continuous
    (.of_forall fun s ↦ u.contDiff.continuous.comp (Continuous.prodMk_right s))

include u in
/-- The positive end of an asymptotic map is continuous. -/
theorem continuous_right : Continuous x₁ :=
  u.tendstoUniformly_atTop.continuous
    (.of_forall fun s ↦ u.contDiff.continuous.comp (Continuous.prodMk_right s))

include u in
/-- The negative end of an asymptotic map has period one. -/
theorem left_periodic : Periodic x₀ 1 :=
  .of_tendsto (.of_forall u.periodic) u.tendstoUniformly_atBot.tendsto_at

include u in
/-- The positive end of an asymptotic map has period one. -/
theorem right_periodic : Periodic x₁ 1 :=
  .of_tendsto (.of_forall u.periodic) u.tendstoUniformly_atTop.tendsto_at

/-! ### The topology -/

/-- The topology of uniform convergence of `u` and `∂t u`. -/
instance : TopologicalSpace (AsymptoticMap ω H₀ H₁ x₀ x₁) :=
  .induced (fun u ↦ UniformOnFun.ofFun {univ ×ˢ Icc (0 : ℝ) 1}
    fun z : ℝ × ℝ ↦ (u z, fderiv ℝ u z (0, 1))) inferInstance

/-- Convergence of asymptotic maps is uniform convergence of the maps and of their `t`-derivatives
on the strip `ℝ × [0, 1]`. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {v : ι → AsymptoticMap ω H₀ H₁ x₀ x₁}
    {u : AsymptoticMap ω H₀ H₁ x₀ x₁} :
    Tendsto v l (𝓝 u) ↔ TendstoUniformlyOn (fun i z ↦ (v i z, fderiv ℝ (v i) z (0, 1)))
      (fun z ↦ (u z, fderiv ℝ u z (0, 1))) l (univ ×ˢ Icc 0 1) := by
  rw [nhds_induced, tendsto_comap_iff, UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  exact forall_mem_singleton

/-- An asymptotic map and its `t`-derivative are bounded on the strip `ℝ × [0, 1]`. -/
theorem exists_forall_norm_le (hH₀ : ContDiff ℝ 2 (uncurry H₀)) (hH₁ : ContDiff ℝ 2 (uncurry H₁)) :
    ∃ C, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ‖(u z, fderiv ℝ u z (0, 1))‖ ≤ C := by
  have hX₀ := (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH₀).continuous
  have hX₁ := (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH₁).continuous
  obtain ⟨C, hC⟩ := exists_forall_norm_le_and_norm_fderiv_apply_le_of_sliceDefect hX₀ hX₁
    (u.contDiff.of_le one_le_two) u.continuous_left u.continuous_right
    u.tendstoUniformly_atBot.tendstoUniformlyOn u.tendstoUniformlyOn_sliceDefect_atBot
    u.tendstoUniformly_atTop.tendstoUniformlyOn u.tendstoUniformlyOn_sliceDefect_atTop
  exact ⟨C, fun z hz ↦ norm_prod_le_iff.2 (hC z.1 z.2 hz.2)⟩

/-! ### Contractibility -/

/-- The point `u + r (v - u)` of the line through two asymptotic maps with the same ends. -/
def lineMap (hH₀ : ContDiff ℝ 2 (uncurry H₀)) (hH₁ : ContDiff ℝ 2 (uncurry H₁))
    (u v : AsymptoticMap ω H₀ H₁ x₀ x₁) (r : ℝ) : AsymptoticMap ω H₀ H₁ x₀ x₁ where
  toFun := u + r • (v - u)
  contDiff' := u.contDiff.add (contDiff_const.smul (v.contDiff.sub u.contDiff))
  periodic' s t := by
    have hu := u.periodic s t
    have hv := v.periodic s t
    simp only at hu hv
    simp [hu, hv]
  tendstoUniformly_atBot' := by
    have hu := u.tendstoUniformly_atBot.tendstoUniformlyOn (s := univ)
    have hv := v.tendstoUniformly_atBot.tendstoUniformlyOn (s := univ)
    exact tendstoUniformlyOn_univ.1 ((hu.fun_add ((hv.fun_sub hu).const_smul r)).congr_right
      fun t _ ↦ by simp)
  tendstoUniformly_atTop' := by
    have hu := u.tendstoUniformly_atTop.tendstoUniformlyOn (s := univ)
    have hv := v.tendstoUniformly_atTop.tendstoUniformlyOn (s := univ)
    exact tendstoUniformlyOn_univ.1 ((hu.fun_add ((hv.fun_sub hu).const_smul r)).congr_right
      fun t _ ↦ by simp)
  sliceDefect_atBot' := (tendstoUniformlyOn_add_smul_sub_and_sliceDefect
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH₀).continuous u.differentiable
    v.differentiable u.continuous_left u.tendstoUniformly_atBot.tendstoUniformlyOn
    u.tendstoUniformlyOn_sliceDefect_atBot v.tendstoUniformly_atBot.tendstoUniformlyOn
    v.tendstoUniformlyOn_sliceDefect_atBot r).2
  sliceDefect_atTop' := (tendstoUniformlyOn_add_smul_sub_and_sliceDefect
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH₁).continuous u.differentiable
    v.differentiable u.continuous_right u.tendstoUniformly_atTop.tendstoUniformlyOn
    u.tendstoUniformlyOn_sliceDefect_atTop v.tendstoUniformly_atTop.tendstoUniformlyOn
    v.tendstoUniformlyOn_sliceDefect_atTop r).2

@[simp]
theorem lineMap_apply (hH₀ : ContDiff ℝ 2 (uncurry H₀)) (hH₁ : ContDiff ℝ 2 (uncurry H₁))
    (u v : AsymptoticMap ω H₀ H₁ x₀ x₁) (r : ℝ) (z : ℝ × ℝ) :
    lineMap hH₀ hH₁ u v r z = u z + r • (v z - u z) :=
  (rfl)

/-- The line through `u` and `v` is at `u` for the parameter `0`. -/
@[simp]
theorem lineMap_zero (hH₀ : ContDiff ℝ 2 (uncurry H₀)) (hH₁ : ContDiff ℝ 2 (uncurry H₁))
    (u v : AsymptoticMap ω H₀ H₁ x₀ x₁) : lineMap hH₀ hH₁ u v 0 = u :=
  ext fun z ↦ by simp

/-- The line through `u` and `v` is at `v` for the parameter `1`. -/
@[simp]
theorem lineMap_one (hH₀ : ContDiff ℝ 2 (uncurry H₀)) (hH₁ : ContDiff ℝ 2 (uncurry H₁))
    (u v : AsymptoticMap ω H₀ H₁ x₀ x₁) : lineMap hH₀ hH₁ u v 1 = v :=
  ext fun z ↦ by simp

/-- The derivative of a point of the line through two asymptotic maps. -/
theorem fderiv_lineMap_apply (hH₀ : ContDiff ℝ 2 (uncurry H₀)) (hH₁ : ContDiff ℝ 2 (uncurry H₁))
    (u v : AsymptoticMap ω H₀ H₁ x₀ x₁) (r : ℝ) (z w : ℝ × ℝ) :
    fderiv ℝ (lineMap hH₀ hH₁ u v r) z w =
      fderiv ℝ u z w + r • (fderiv ℝ v z w - fderiv ℝ u z w) :=
  fderiv_add_smul_sub_apply (u.differentiable z) (v.differentiable z) r w

/-- The points of the line from a fixed asymptotic map to `v` depend continuously on `v` and on the
parameter in `[0, 1]`. -/
theorem continuous_lineMap (hH₀ : ContDiff ℝ 2 (uncurry H₀)) (hH₁ : ContDiff ℝ 2 (uncurry H₁))
    (u : AsymptoticMap ω H₀ H₁ x₀ x₁) :
    Continuous fun p : I × AsymptoticMap ω H₀ H₁ x₀ x₁ ↦ lineMap hH₀ hH₁ u p.2 p.1 := by
  refine continuous_iff_continuousAt.2 fun ⟨r₀, v₀⟩ ↦ tendsto_nhds_iff.2 ?_
  obtain ⟨C, hC⟩ := u.exists_forall_norm_le hH₀ hH₁
  obtain ⟨C₀, hC₀⟩ := v₀.exists_forall_norm_le hH₀ hH₁
  have hv := Metric.tendstoUniformlyOn_iff.1 (tendsto_nhds_iff.1
    (continuous_snd.tendsto ((r₀, v₀) : I × AsymptoticMap ω H₀ H₁ x₀ x₁)))
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  have hr : Tendsto (fun p : I × AsymptoticMap ω H₀ H₁ x₀ x₁ ↦ |(p.1 : ℝ) - r₀| * (C₀ + C))
      (𝓝 (r₀, v₀)) (𝓝 0) := by
    have : Continuous fun p : I × AsymptoticMap ω H₀ H₁ x₀ x₁ ↦ |(p.1 : ℝ) - r₀| * (C₀ + C) := by
      fun_prop
    simpa using this.tendsto (r₀, v₀)
  filter_upwards [hv (ε / 2) (half_pos hε), hr.eventually (gt_mem_nhds (half_pos hε))]
    with p hp hpr z hz
  -- With `a`, `b` and `c` the values and `t`-derivatives of `v₀`, `p.2` and `u` at `z`, the
  -- difference is `(r₀ - r) • (a - c) + r • (a - b)`, for `r = p.1`.
  have h₁ := hp z hz
  have hseg (v : AsymptoticMap ω H₀ H₁ x₀ x₁) (r : ℝ) :
      (lineMap hH₀ hH₁ u v r z, fderiv ℝ (lineMap hH₀ hH₁ u v r) z (0, 1)) =
        (u z, fderiv ℝ u z (0, 1)) +
          r • ((v z, fderiv ℝ v z (0, 1)) - (u z, fderiv ℝ u z (0, 1))) := by
    ext <;> simp [fderiv_lineMap_apply]
  rw [hseg, hseg]
  have ha := hC₀ z hz
  have hc := hC z hz
  generalize (v₀ z, fderiv ℝ v₀ z (0, 1)) = a at *
  generalize (p.2 z, fderiv ℝ p.2 z (0, 1)) = b at *
  generalize (u z, fderiv ℝ u z (0, 1)) = c at *
  have hr₁ : |(p.1 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [p.1.property.1], p.1.property.2⟩
  calc dist (c + (r₀ : ℝ) • (a - c)) (c + (p.1 : ℝ) • (b - c))
      = ‖((r₀ : ℝ) - p.1) • (a - c) + (p.1 : ℝ) • (a - b)‖ := by
        rw [dist_eq_norm]
        congr 1
        module
    _ ≤ |(p.1 : ℝ) - r₀| * (C₀ + C) + 1 * dist a b := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add ha hc)
        · rw [norm_smul, Real.norm_eq_abs, dist_eq_norm]
          gcongr
    _ < ε := by linarith

/-- **The space of maps with fixed asymptotics is contractible**, unless it is empty. The
lines through a fixed map give a contraction. -/
theorem contractibleSpace (hH₀ : ContDiff ℝ 2 (uncurry H₀)) (hH₁ : ContDiff ℝ 2 (uncurry H₁))
    [Nonempty (AsymptoticMap ω H₀ H₁ x₀ x₁)] :
    ContractibleSpace (AsymptoticMap ω H₀ H₁ x₀ x₁) := by
  obtain ⟨u⟩ := ‹Nonempty (AsymptoticMap ω H₀ H₁ x₀ x₁)›
  refine (contractible_iff_id_nullhomotopic _).2 ⟨u, ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p ↦ lineMap hH₀ hH₁ u p.2 p.1
      continuous_toFun := continuous_lineMap hH₀ hH₁ u
      map_zero_left := fun v ↦ lineMap_zero hH₀ hH₁ u v
      map_one_left := fun v ↦ lineMap_one hH₀ hH₁ u v }⟩⟩

/-! ### Stationary maps -/

/-- The stationary map `(s, t) ↦ x(t)` over a one-periodic orbit `x` of `H`, as a map asymptotic to
`x` at both ends. -/
def ofOrbit {H : ℝ → V → ℝ} {x : ℝ → V} (hH : ContDiff ℝ 2 (uncurry H)) (hper : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) :
    AsymptoticMap ω H H x x :=
  have hδ (z : ℝ × ℝ) :
      sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) (fun z ↦ x z.2) z = 0 := by
    have hd : HasFDerivAt (fun z : ℝ × ℝ ↦ x z.2) _ z := (hx z.2).hasFDerivAt.comp z hasFDerivAt_snd
    rw [sliceDefect_def, hd.fderiv]
    simp
  { toFun z := x z.2
    contDiff' :=
      have hx₂ : ContDiff ℝ 2 x := by
        simpa [one_add_one_eq_two] using ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
          (by simpa [one_add_one_eq_two] using hH) hx
      hx₂.comp contDiff_snd
    periodic' _ := hper
    tendstoUniformly_atBot' _ hU := .of_forall fun _ _ ↦ refl_mem_uniformity hU
    tendstoUniformly_atTop' _ hU := .of_forall fun _ _ ↦ refl_mem_uniformity hU
    sliceDefect_atBot' _ hU := .of_forall fun s t _ ↦ by
      simpa only [hδ, Pi.zero_apply] using refl_mem_uniformity hU
    sliceDefect_atTop' _ hU := .of_forall fun s t _ ↦ by
      simpa only [hδ, Pi.zero_apply] using refl_mem_uniformity hU }

/-- The function underlying the stationary map over an orbit. -/
@[simp]
theorem coe_ofOrbit {H : ℝ → V → ℝ} {x : ℝ → V} (hH : ContDiff ℝ 2 (uncurry H))
    (hper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) :
    ⇑(ofOrbit hH hper hx) = fun z ↦ x z.2 :=
  (rfl)

/-! ### Translations -/

/-- The translate `u(· + c, ·)` of an asymptotic map. It has the same ends. -/
def translate (u : AsymptoticMap ω H₀ H₁ x₀ x₁) (c : ℝ) : AsymptoticMap ω H₀ H₁ x₀ x₁ where
  toFun z := u (z + (c, 0))
  contDiff' := u.contDiff.comp (contDiff_id.add contDiff_const)
  periodic' s t := by simpa using u.periodic (s + c) t
  tendstoUniformly_atBot' := by
    simpa [tendstoUniformlyOn_univ] using (tendstoUniformlyOn_atBot_comp_add_const_iff c).2
      (tendstoUniformlyOn_univ.2 u.tendstoUniformly_atBot)
  tendstoUniformly_atTop' := by
    simpa [tendstoUniformlyOn_univ] using (tendstoUniformlyOn_atTop_comp_add_const_iff c).2
      (tendstoUniformlyOn_univ.2 u.tendstoUniformly_atTop)
  sliceDefect_atBot' := by
    simpa [sliceDefect_def, fderiv_comp_add_right] using
      (tendstoUniformlyOn_atBot_comp_add_const_iff c).2 u.tendstoUniformlyOn_sliceDefect_atBot
  sliceDefect_atTop' := by
    simpa [sliceDefect_def, fderiv_comp_add_right] using
      (tendstoUniformlyOn_atTop_comp_add_const_iff c).2 u.tendstoUniformlyOn_sliceDefect_atTop

@[simp]
theorem translate_apply (c : ℝ) (z : ℝ × ℝ) : u.translate c z = u (z + (c, 0)) :=
  (rfl)

/-- The function underlying a translate. -/
theorem coe_translate (c : ℝ) : ⇑(u.translate c) = fun z ↦ u (z + (c, 0)) :=
  (rfl)

/-- Translation by zero is the identity. -/
@[simp]
theorem translate_zero : u.translate 0 = u :=
  ext fun z ↦ by rw [translate_apply, Prod.mk_zero_zero, add_zero]

/-- Translations compose by adding the translation lengths. -/
@[simp]
theorem translate_translate (a b : ℝ) : (u.translate a).translate b = u.translate (a + b) :=
  ext fun z ↦ by simp [add_assoc, add_comm b a]

/-- The derivative of a translate is the translate of the derivative. -/
theorem fderiv_translate (c : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (u.translate c) z = fderiv ℝ u (z + (c, 0)) :=
  fderiv_comp_add_right (f := u) (c, 0)

/-- The translates `u(· + c, ·)` of an asymptotic map depend continuously on `c`. -/
theorem continuous_translate (hH₀ : ContDiff ℝ 2 (uncurry H₀)) (hH₁ : ContDiff ℝ 2 (uncurry H₁)) :
    Continuous u.translate := by
  have hX₀ : Continuous (uncurry fun t ↦ ω.hamiltonianVectorField (H₀ t)) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH₀).continuous
  have hX₁ : Continuous (uncurry fun t ↦ ω.hamiltonianVectorField (H₁ t)) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH₁).continuous
  refine continuous_iff_continuousAt.2 fun c₀ ↦ tendsto_nhds_iff.2 ?_
  have h := tendstoUniformlyOn_comp_fst_add_nhds (T := Icc (0 : ℝ) 1) isCompact_Icc
    (f := fun z ↦ (u z, fderiv ℝ u z (0, 1)))
    (u.contDiff.continuous.prodMk (u.continuous_fderiv_apply _)).continuousOn
    (u.tendstoUniformly_atBot.tendstoUniformlyOn.prodMk_same
      (tendstoUniformlyOn_fderiv_apply_of_sliceDefect hX₀ u.continuous_left
        u.tendstoUniformly_atBot.tendstoUniformlyOn u.tendstoUniformlyOn_sliceDefect_atBot))
    (u.tendstoUniformly_atTop.tendstoUniformlyOn.prodMk_same
      (tendstoUniformlyOn_fderiv_apply_of_sliceDefect hX₁ u.continuous_right
        u.tendstoUniformly_atTop.tendstoUniformlyOn u.tendstoUniformlyOn_sliceDefect_atTop)) c₀
  have htr (c : ℝ) (z : ℝ × ℝ) : (u.translate c z, fderiv ℝ (u.translate c) z (0, 1)) =
      (u (z.1 + c, z.2), fderiv ℝ u (z.1 + c, z.2) (0, 1)) := by
    rw [fderiv_translate, translate_apply, show z + (c, 0) = (z.1 + c, z.2) by ext <;> simp]
  simpa only [htr] using h

end AsymptoticMap

end TauCeti.SymplecticForm
