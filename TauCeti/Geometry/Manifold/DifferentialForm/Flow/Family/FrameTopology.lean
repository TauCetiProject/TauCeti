/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic

/-!
# Smooth families of forms are differentiable curves of sections

A smooth form `α` on `ℝ × M` represents the time-dependent family of its slices
`α_t = ι_t^* α`, and its time derivative `∂_t α` (`TauCeti.SmoothForm.timeDeriv`) represents their
velocities: at every point `x`, `d/dt (α_t)ₓ = ((∂_t α)_t)ₓ`
(`TauCeti.SmoothForm.hasDerivAt_mpullback_prodMk_timeDeriv`). This file upgrades this pointwise
statement to the `C^∞` topology `ContMDiffSection.frameTopology` of the smooth sections of the
form bundle: the difference quotients `(α_u - α_t) / (u - t)` converge to `(∂_t α)_t` uniformly
on compact sets of chart coordinates together with all their chart derivatives, in any family of
frames (`TauCeti.SmoothForm.tendsto_slope_toContMDiffSection_mpullback_prodMk`). In particular the
slices form a continuous curve of sections
(`TauCeti.SmoothForm.continuous_toContMDiffSection_mpullback_prodMk`).

Consequently every continuous linear operator `T` on smooth sections, such as a pseudodifferential
operator on a compact manifold, maps the curve of slices to a curve whose difference quotients
converge to `T ((∂_t α)_t)`
(`TauCeti.SmoothForm.tendsto_slope_comp_toContMDiffSection_mpullback_prodMk`). This is the step of
Moser's argument that differentiates the primitives `S (∂_t ω_t)` chosen by a continuous linear
right inverse `S` of the exterior derivative with respect to the time.

The proof writes the difference quotient as an average of velocities,

`(α_u - α_t) / (u - t) = ∫₀¹ (∂_t α)_{t + s (u - t)} ds`,

by the fundamental theorem of calculus at each point. The right-hand side is defined for every `u`
and equals `(∂_t α)_t` at `u = t`. It is a jointly smooth family of sections of `(u, x)`: in a
trivialization of the form bundle the fibre coordinate is continuous linear on each fibre, so it
commutes with the integral, and integrals over a compact interval of smooth families are smooth
(`IsCompact.contMDiffAt_parametric_setIntegral`). So it is a continuous curve in the `C^∞` topology
(`ContMDiffSection.continuous_frameTopology_of_contMDiff`).

## Main results

* `TauCeti.SmoothForm.continuous_toContMDiffSection_mpullback_prodMk`: the slices of a smooth form
  on `ℝ × M` form a continuous curve in the `C^∞` topology.
* `TauCeti.SmoothForm.tendsto_slope_toContMDiffSection_mpullback_prodMk`: the difference quotients
  of the slices converge to the slice of the time derivative in the `C^∞` topology.
* `TauCeti.SmoothForm.tendsto_slope_comp_toContMDiffSection_mpullback_prodMk`: the same for the
  image of the slices under a continuous linear operator.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017, Section 3.2
  (Moser's argument for a smooth family of cohomologous symplectic forms, which needs primitives
  depending smoothly on the time).
-/

public section

noncomputable section

open Bundle Filter Set MeasureTheory ContMDiffSection
open scoped Manifold Topology ContDiff

namespace TauCeti

namespace SmoothForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ}

/-- The value at `x` of the slice `β_w = ι_w^* β`, read in the model fibre. -/
private def sliceValue (β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k) (w : ℝ) (x : M) :
    E [⋀^Fin k]→L[ℝ] F :=
  (SmoothForm.mpullback (Prod.mk w) (contMDiff_const.prodMk contMDiff_id) β).val x

omit [CompleteSpace F] in
/-- The values of the slices at a point depend continuously on the time. -/
private theorem continuous_sliceValue (β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k) (x : M) :
    Continuous fun w ↦ sliceValue β w x :=
  continuous_iff_continuousAt.2 fun w ↦ (β.hasDerivAt_mpullback_prodMk_timeDeriv w x).continuousAt

/-- The average `∫₀¹ (β_{t + s (u - t)})ₓ ds` of the slices of `β` along the segment from `t` to
`u`. -/
private def averageSlice (β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k) (t u : ℝ) (x : M) :
    E [⋀^Fin k]→L[ℝ] F :=
  ∫ s in (0 : ℝ)..1, sliceValue β (t + s * (u - t)) x

/-- The averages of the slices form a jointly smooth family of sections. -/
private theorem contMDiff_averageSlice (β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k) (t : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      fun p : ℝ × M ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) p.2
        (averageSlice β t p.1 p.2 : E [⋀^Fin k]→L[ℝ] F) := by
  intro p₀
  set e := trivializationAt (E [⋀^Fin k]→L[ℝ] F)
    (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) p₀.2
  have hp₀ : p₀.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀.2
  rw [e.contMDiffAt_iff (e.mem_source.2 hp₀)]
  refine ⟨contMDiffAt_snd, ?_⟩
  -- The slices along the segments, jointly smooth in `(s, u, x)`.
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod I) ∞
      fun q : ℝ × (ℝ × M) ↦ (t + q.1 * (q.2.1 - t), q.2.2) :=
    (contMDiff_const.add (contMDiff_fst.mul ((contMDiff_fst.comp contMDiff_snd).sub
      contMDiff_const))).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hf := (SmoothForm.contMDiff_mpullback_prodMk β).comp hτ
  -- Their fibre coordinates `g p s` in `e`, smooth in `(p, s)` near `{p₀} × ℝ`.
  set g : ℝ × M → ℝ → E [⋀^Fin k]→L[ℝ] F := fun p s ↦
    (e (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) p.2
      (sliceValue β (t + s * (p.1 - t)) p.2 : E [⋀^Fin k]→L[ℝ] F))).2
  have hg (s : ℝ) : ContMDiffAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) ∞
      (Function.uncurry g) (p₀, s) := by
    have h := (hf (s, p₀)).comp (p₀, s) (contMDiffAt_snd.prodMk contMDiffAt_fst)
    exact ((e.contMDiffAt_iff (e.mem_source.2 hp₀)).1 h).2
  -- The integral over `[0, 1]` of the coordinates is smooth.
  have key : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) ∞
      (fun p ↦ ∫ s in (0 : ℝ)..1, g p s) p₀ := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).contMDiffAt_parametric_setIntegral
      (μ := (volume : Measure ℝ)) (by simp) fun s _ ↦ hg s).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ ?_)
    simp [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  -- Over the base set of `e` the fibre coordinate is continuous linear, so it commutes with the
  -- integral.
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [(e.open_baseSet.preimage continuous_snd).mem_nhds hp₀] with p hp
  set L : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin k]→L[ℝ] F := e.continuousLinearMapAt ℝ p.2
  have hint : IntervalIntegrable (fun s ↦ sliceValue β (t + s * (p.1 - t)) p.2) volume 0 1 :=
    ((continuous_sliceValue β p.2).comp (by fun_prop)).intervalIntegrable 0 1
  have hL (v : E [⋀^Fin k]→L[ℝ] F) : L v = (e (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) p.2 v)).2 :=
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hp v
  rw [← hL, averageSlice, ← L.intervalIntegral_comp_comm hint]
  exact intervalIntegral.integral_congr fun s _ ↦ hL _

omit [I.Boundaryless] in
/-- The average of the slices along the constant segment is the slice. -/
private theorem averageSlice_self (β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k) (t : ℝ)
    (x : M) : averageSlice β t t x = sliceValue β t x := by
  simp [averageSlice]

/-- **Difference quotients are averages of velocities**:
`(u - t) • ∫₀¹ ((∂_t α)_{t + s (u - t)})ₓ ds = (α_u)ₓ - (α_t)ₓ`. -/
private theorem smul_averageSlice_timeDeriv (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k)
    (t u : ℝ) (x : M) :
    (u - t) • averageSlice α.timeDeriv t u x = sliceValue α u x - sliceValue α t x := by
  have hd (s : ℝ) : HasDerivAt (fun s ↦ sliceValue α (t + s * (u - t)) x)
      ((u - t) • sliceValue α.timeDeriv (t + s * (u - t)) x) s := by
    have h := ((hasDerivAt_id s).mul_const (u - t)).const_add t
    simp only [id, one_mul] at h
    exact (α.hasDerivAt_mpullback_prodMk_timeDeriv _ x).scomp s h
  have hc : Continuous fun s ↦ (u - t) • sliceValue α.timeDeriv (t + s * (u - t)) x :=
    ((continuous_sliceValue α.timeDeriv x).comp (by fun_prop)).const_smul (u - t)
  rw [averageSlice, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (hc.intervalIntegrable 0 1)]
  simp

/-- The averages of the velocities, as smooth sections. -/
private def averageSliceSection (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k) (t u : ℝ) :
    Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x⟯ :=
  ⟨fun x ↦ (averageSlice α.timeDeriv t u x : E [⋀^Fin k]→L[ℝ] F),
    (contMDiff_averageSlice α.timeDeriv t).comp (contMDiff_const.prodMk contMDiff_id)⟩

variable {ι : Type*}
  (e : ι → Trivialization (E [⋀^Fin k]→L[ℝ] F)
    (π (E [⋀^Fin k]→L[ℝ] F) fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x))
  [∀ i, MemTrivializationAtlas (e i)] (U : ι → TopologicalSpace.Opens M)
  (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

omit [I.Boundaryless] [CompleteSpace F] in
/-- **The slices of a smooth form on `ℝ × M` form a continuous curve in the `C^∞` topology** of
any family of frames of the form bundle. -/
theorem continuous_toContMDiffSection_mpullback_prodMk
    (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k) :
    letI := frameTopology (I := I) (n := ∞) e U hU
    Continuous fun u : ℝ ↦ SmoothBundleForm.toContMDiffSection
      (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α) :=
  continuous_frameTopology_of_contMDiff e U hU (I' := 𝓘(ℝ, ℝ)) <| by
    simpa only [SmoothBundleForm.toContMDiffSection_apply] using
      SmoothForm.contMDiff_mpullback_prodMk α

/-- **The slices of a smooth form on `ℝ × M` are differentiable in the `C^∞` topology.** The
difference quotients `(α_u - α_t) / (u - t)` of the slices converge, as `u → t`, to the slice
`(∂_t α)_t` of the time derivative, in the `C^∞` topology of any family of frames of the form
bundle. -/
theorem tendsto_slope_toContMDiffSection_mpullback_prodMk
    (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k) (t : ℝ) :
    letI := frameTopology (I := I) (n := ∞) e U hU
    Tendsto (slope (fun u : ℝ ↦ SmoothBundleForm.toContMDiffSection
        (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α)) t) (𝓝[≠] t)
      (𝓝 (SmoothBundleForm.toContMDiffSection
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α.timeDeriv))) := by
  let _ := frameTopology (I := I) (n := ∞) e U hU
  -- The averages of the velocities form a continuous curve of sections, equal to the slice of
  -- the time derivative at `t` and to the difference quotient elsewhere.
  have hQ : Continuous (averageSliceSection α t) :=
    continuous_frameTopology_of_contMDiff e U hU (I' := 𝓘(ℝ, ℝ))
      (contMDiff_averageSlice α.timeDeriv t)
  have h₀ : averageSliceSection α t t = SmoothBundleForm.toContMDiffSection
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α.timeDeriv) := by
    refine ContMDiffSection.ext fun x ↦ ?_
    rw [SmoothBundleForm.toContMDiffSection_apply]
    exact averageSlice_self α.timeDeriv t x
  rw [← h₀]
  refine ((hQ.tendsto t).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  refine ContMDiffSection.ext fun x ↦ ?_
  have hut : u - t ≠ 0 := sub_ne_zero.2 hu
  rw [slope_def_module, ContMDiffSection.coe_smul, ContMDiffSection.coe_sub, Pi.smul_apply,
    Pi.sub_apply, SmoothBundleForm.toContMDiffSection_apply,
    SmoothBundleForm.toContMDiffSection_apply]
  exact ((inv_smul_eq_iff₀ hut).2 (smul_averageSlice_timeDeriv α t u x).symm).symm

/-- **Continuous linear operators preserve the differentiability of the slices.** If `T` is a
linear map from the smooth sections of the form bundle to a topological vector space, continuous
for the `C^∞` topology of some family of frames, then the difference quotients of `u ↦ T α_u`
converge to `T (∂_t α)_t`. -/
theorem tendsto_slope_comp_toContMDiffSection_mpullback_prodMk {W : Type*} [AddCommGroup W]
    [Module ℝ W] [TopologicalSpace W]
    (T : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] F,
      fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x⟯ →ₗ[ℝ] W)
    (hT : letI := frameTopology (I := I) (n := ∞) e U hU; Continuous T)
    (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k) (t : ℝ) :
    Tendsto (slope (fun u : ℝ ↦ T (SmoothBundleForm.toContMDiffSection
        (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α))) t) (𝓝[≠] t)
      (𝓝 (T (SmoothBundleForm.toContMDiffSection (SmoothForm.mpullback (Prod.mk t)
        (contMDiff_const.prodMk contMDiff_id) α.timeDeriv)))) := by
  let _ := frameTopology (I := I) (n := ∞) e U hU
  refine ((hT.tendsto _).comp (tendsto_slope_toContMDiffSection_mpullback_prodMk e U hU α t)).congr
    fun u ↦ ?_
  exact (T.slope_comp _ t u).symm

end SmoothForm

end TauCeti
