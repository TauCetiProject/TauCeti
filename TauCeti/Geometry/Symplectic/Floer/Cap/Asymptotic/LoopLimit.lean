/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Floer.Cap.EndArea
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Reflection
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# Ends whose loops converge in `C¹`

Let `v : ℝ × ℝ → M` be the end of a map of a punctured surface into a manifold `M`, read as a map
of a cylinder with the height `s` growing towards the puncture. This file introduces the condition
`TauCeti.Floer.HasLoopLimit I v g` that the loops `t ↦ v (s, t)` converge in `C¹`, as `s → ∞`, to a
smooth loop `g` of period one: the points of the loops together with their velocities converge in
the tangent bundle of `M`, locally uniformly in the angular coordinate `t`. Only the limit is
assumed to be smooth and of period one. The curves `t ↦ v (s, t)` are called loops for short, but
the condition does not ask them to be differentiable or periodic; where such a curve is not
differentiable, its velocity is zero by convention.

The condition refers to no chart. It holds for an end which is `C¹` at large heights and converges
with its derivative to a smooth loop of period one in the source of a chart
(`TauCeti.Floer.HasLoopLimit.of_partialDiffeomorph`), as a Floer solution does at a nondegenerate
orbit lying in a chart. It also holds for an end which equals one smooth loop of period one at all
large heights (`TauCeti.Floer.HasLoopLimit.of_forall_lt`); this loop need not lie in a chart. Ends
of the second kind arise by cutting a map of a surface along a circle.

It suffices for the area law of caps
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`):
for a closed `C¹` two-form `φ` on a compact manifold and a smooth map `v` of period one in `t`, the
integrals of `v^* φ` over `[0, T] × [0, 1]` converge, as `T → ∞`, to the change of area of a cap of
the loop at height `0` lifted along the end to a cap of the limit loop. This is the law
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy` for
ends at `-∞`, applied to the end with its height reversed.

## Main definitions

* `TauCeti.Floer.HasLoopLimit`: convergence of the points and the velocities of the curves
  `t ↦ v (s, t)` of an end to those of a smooth loop of period one.

## Main results

* `TauCeti.Floer.HasLoopLimit.of_partialDiffeomorph`: for an end which is `C¹` at large heights,
  convergence with the derivative through a chart implies `C¹` convergence of the loops.
* `TauCeti.Floer.HasLoopLimit.of_forall_lt`: the loops of an end equal to one smooth loop of period
  one at all large heights converge.
* `TauCeti.Floer.HasLoopLimit.of_mem_periodicSolutions`: if an end is `C¹` at large heights and its
  points and angular derivatives converge to those of a one-periodic orbit of a smooth vector field,
  its loops converge to the orbit, which may leave every chart.
* `TauCeti.Floer.HasLoopLimit.comp_mul_of_mem_periodicSolutions`: the same for an end read with
  its time rescaled by a factor `ε`, such as an end whose angular coordinate runs backwards.
* `TauCeti.Floer.HasLoopLimit.comp_neg_fst_of_mem_periodicSolutions`: the same for an end at `-∞`,
  read with its height reversed.
* `TauCeti.Floer.HasLoopLimit.eqOn_extend` and
  `TauCeti.Floer.HasLoopLimit.intervalIntegral_eq_extend`: in a Hausdorff manifold, if the loops
  converge to a path, then the limit loop is this path on `[0, 1]`, and integrals along the two
  agree.
* `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`:
  the area law of caps along an end whose loops converge in `C¹`, for a closed `C¹` two-form on a
  compact manifold and a smooth map of period one in the angular coordinate.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), §1.4, on the action of the asymptotic orbits of a Floer cylinder.
-/

public section

open Filter Function Set Real
open scoped Manifold Topology Topology.Homotopy ContDiff

namespace TauCeti.Floer

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (I) in
/-- **`C¹` convergence of the loops of an end.** The loops `t ↦ v (s, t)` of `v : ℝ × ℝ → M`
converge in `C¹`, as `s → ∞`, to the smooth loop `g` of period one: the points `v (s, t')` together
with the velocities of the loops there converge to `g t` and its velocity, in the tangent bundle,
as `s → ∞` and `t' → t`. The curves `t ↦ v (s, t)` themselves are not required to be differentiable
or of period one; where such a curve is not differentiable, its velocity is zero by convention. -/
structure HasLoopLimit (v : ℝ × ℝ → M) (g : ℝ → M) : Prop where
  /-- The limit loop is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ) I ∞ g
  /-- The limit loop has period one. -/
  periodic : Periodic g 1
  /-- The loops converge to it with their velocities. -/
  tendsto_curveVelocity : ∀ t : ℝ, Tendsto (fun p : ℝ × ℝ ↦
    (⟨v p, Manifold.curveVelocity I (fun t ↦ v (p.1, t)) p.2⟩ : TangentBundle I M))
    (atTop ×ˢ 𝓝 t) (𝓝 ⟨g t, Manifold.curveVelocity I g t⟩)

namespace HasLoopLimit

variable {v w : ℝ × ℝ → M} {g : ℝ → M}

/-- The loops of an end which converge in `C¹` converge. -/
theorem tendsto (h : HasLoopLimit I v g) (t : ℝ) : Tendsto v (atTop ×ˢ 𝓝 t) (𝓝 (g t)) :=
  ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp
    (h.tendsto_curveVelocity t)

/-- In a Hausdorff manifold, if the loops of an end converge to a path `γ`, their `C¹` limit is `γ`
on `[0, 1]`. -/
theorem eqOn_extend [T2Space M] (h : HasLoopLimit I v g) {x y : M} {γ : Path x y}
    (hγ : ∀ t : unitInterval, Tendsto v (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    EqOn g γ.extend (Icc 0 1) := fun t ht ↦ by
  rw [γ.extend_apply ht, tendsto_nhds_unique (h.tendsto t) (hγ ⟨t, ht⟩)]

/-- In a Hausdorff manifold, if the loops of an end converge to a path `γ`, the integral over
`[0, 1]` of a time-dependent function, such as a Hamiltonian, along their `C¹` limit is its integral
along `γ`. -/
theorem intervalIntegral_eq_extend [T2Space M] (h : HasLoopLimit I v g) {x y : M} {γ : Path x y}
    (hγ : ∀ t : unitInterval, Tendsto v (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) (K : ℝ → M → V) :
    ∫ t in (0 : ℝ)..1, K t (g t) = ∫ t in (0 : ℝ)..1, K t (γ.extend t) :=
  intervalIntegral.integral_congr fun t ht ↦
    congrArg (K t) (h.eqOn_extend hγ (by rwa [uIcc_of_le zero_le_one] at ht))

/-- `C¹` convergence of the loops of an end only depends on the end at large heights. -/
theorem congr {a : ℝ} (h : HasLoopLimit I v g) (hw : ∀ s t, a < s → w (s, t) = v (s, t)) :
    HasLoopLimit I w g where
  contMDiff := h.contMDiff
  periodic := h.periodic
  tendsto_curveVelocity t := by
    refine (h.tendsto_curveVelocity t).congr' ?_
    filter_upwards [(eventually_gt_atTop a).prod_inl (𝓝 t)] with p hp
    have e : (fun t ↦ w (p.1, t)) = fun t ↦ v (p.1, t) := funext fun t ↦ hw _ t hp
    rw [e, ← hw p.1 p.2 hp]

/-- `C¹` convergence of the loops of an end does not change when the height is translated. -/
theorem comp_add_right (h : HasLoopLimit I v g) (b : ℝ) :
    HasLoopLimit I (fun z ↦ v (z.1 + b, z.2)) g where
  contMDiff := h.contMDiff
  periodic := h.periodic
  tendsto_curveVelocity t := (h.tendsto_curveVelocity t).comp
    ((tendsto_atTop_add_const_right _ b tendsto_id).prodMap tendsto_id)

/-- **An end which is constant in the height beyond some height**, equal to a smooth loop of period
one there, has this loop as limit in `C¹`. The loop need not lie in a chart. -/
theorem of_forall_lt {a : ℝ} (hg : ContMDiff 𝓘(ℝ) I ∞ g) (hgp : Periodic g 1)
    (hv : ∀ s t, a < s → v (s, t) = g t) : HasLoopLimit I v g where
  contMDiff := hg
  periodic := hgp
  tendsto_curveVelocity t := by
    have hc : Continuous fun t ↦ (⟨g t, Manifold.curveVelocity I g t⟩ : TangentBundle I M) :=
      (hg.of_le (by simp)).continuous_curveVelocityLift.congr
        (Manifold.curveVelocityLift_apply g)
    refine ((hc.tendsto t).comp tendsto_snd).congr' ?_
    filter_upwards [(eventually_gt_atTop a).prod_inl (𝓝 t)] with p hp
    have e : (fun t ↦ v (p.1, t)) = g := funext fun t ↦ hv _ t hp
    simp only [Function.comp_apply]
    rw [e, ← hv p.1 p.2 hp]

/-- Uniform convergence with derivatives of a map `w` of the plane to a stationary cylinder over a
`C¹` curve `ξ` gives convergence of its values and of its derivatives in the angular direction. -/
private theorem tendsto_and_tendsto_fderiv_of_conv {w : ℝ × ℝ → V} {ξ : ℝ → V}
    (hξ : ContDiff ℝ 1 ξ)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖w (s, t) - ξ t‖ +
      ‖fderiv ℝ w (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) (t : ℝ) :
    Tendsto w (atTop ×ˢ 𝓝 t) (𝓝 (ξ t)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ fderiv ℝ w p (0, 1)) (atTop ×ˢ 𝓝 t) (𝓝 (deriv ξ t)) := by
  have h₁ : Tendsto (fun p : ℝ × ℝ ↦ w p - ξ p.2) (atTop ×ˢ 𝓝 t) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [(hconv (ε / 2) (by positivity)).prod_inl (𝓝 t)] with p hp
    rw [dist_zero_right]
    linarith [hp p.2, norm_nonneg (fderiv ℝ w (p.1, p.2) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ p.2))]
  have h₂ : Tendsto (fun p : ℝ × ℝ ↦ fderiv ℝ w p (0, 1) - deriv ξ p.2) (atTop ×ˢ 𝓝 t)
      (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [(hconv (ε / 2) (by positivity)).prod_inl (𝓝 t)] with p hp
    rw [dist_zero_right]
    have h := (fderiv ℝ w p -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ p.2)).le_opNorm (0, 1)
    rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one,
      show (fderiv ℝ w p - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ p.2)) (0, 1) =
        fderiv ℝ w p (0, 1) - deriv ξ p.2 by simp] at h
    linarith [hp p.2, norm_nonneg (w (p.1, p.2) - ξ p.2)]
  exact ⟨by simpa using h₁.add ((hξ.continuous.tendsto t).comp tendsto_snd),
    by simpa using h₂.add (((hξ.continuous_deriv le_rfl).tendsto t).comp tendsto_snd)⟩

/-- **`C¹` convergence through a chart.** If beyond some height the end `v` is `C¹` and lies in the
source of a partial diffeomorphism `Φ` into a normed space, and `Φ ∘ v` converges with its
derivative to the stationary cylinder `(s, t) ↦ ξ t` over a smooth loop `ξ` in the target of `Φ`,
uniformly in `t`, then the loops of `v` converge in `C¹` to `Φ⁻¹ ∘ ξ`. -/
theorem of_partialDiffeomorph {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {ξ : ℝ → V} {a : ℝ}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {z | a < z.1}) (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1)
    (hξΦ : ∀ t, ξ t ∈ Φ.target) (hsrc : ∀ᶠ s in atTop, ∀ t, v (s, t) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (v (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ v) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) :
    HasLoopLimit I v (Φ.symm ∘ ξ) where
  contMDiff := Φ.symm.contMDiffOn.comp_contMDiff hξ.contMDiff hξΦ
  periodic t := congrArg Φ.symm (hξp t)
  tendsto_curveVelocity t := by
    -- The points and velocities read through `Φ` converge.
    obtain ⟨h₁', h₂'⟩ := tendsto_and_tendsto_fderiv_of_conv (w := Φ ∘ v)
      (hξ.of_le (by simp)) hconv t
    -- The tangent map of `Φ⁻¹` is continuous over the target.
    have hT : ContinuousAt (tangentMap 𝓘(ℝ, V) I Φ.symm)
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm (ξ t, deriv ξ t)) :=
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (hξΦ t))).continuousAt_tangentMap
        (by simp)
    have hlim := hT.tendsto.comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.tendsto _).comp
        (h₁'.prodMk_nhds h₂'))
    have hΦd (x : V) (h : x ∈ Φ.target) : MDifferentiableAt 𝓘(ℝ, V) I Φ.symm x :=
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds h)).mdifferentiableAt (by simp)
    -- The tangent map of `Φ⁻¹` at a point of the model tangent bundle `V × V`.
    have hT' (x e : V) : tangentMap 𝓘(ℝ, V) I Φ.symm
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm (x, e)) =
          ⟨Φ.symm x, mfderiv 𝓘(ℝ, V) I Φ.symm x e⟩ := by
      simp only [tangentMap, tangentBundleModelSpaceHomeomorph_coe_symm,
        Bundle.TotalSpace.toProd_symm_apply_snd]
      -- The base point of `(TotalSpace.toProd V V).symm (x, e)` is `x` by definition.
      rfl
    simp only [Function.comp_def, hT'] at hlim
    convert hlim.congr' ?_ using 2
    · exact congrArg (Bundle.TotalSpace.mk _) ((hΦd _ (hξΦ t)).curveVelocity_comp_mfderiv
        (hξ.differentiable (by simp) t).hasDerivAt)
    · obtain ⟨b, hb⟩ := eventually_atTop.1 hsrc
      filter_upwards [(eventually_gt_atTop (max a b)).prod_inl (𝓝 t)] with p hp
      have hO : {z : ℝ × ℝ | a < z.1} ∈ 𝓝 p :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds ((le_max_left _ _).trans_lt hp)
      have hs (t : ℝ) : v (p.1, t) ∈ Φ.source := hb _ ((le_max_right _ _).trans hp.le) t
      have hd : DifferentiableAt ℝ (Φ ∘ v) p :=
        ((((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hs p.2))).of_le
          (by simp)).comp p (hv.contMDiffAt hO)).mdifferentiableAt one_ne_zero).differentiableAt
      have hd' : HasDerivAt (fun t ↦ (Φ ∘ v) (p.1, t)) (fderiv ℝ (Φ ∘ v) p (0, 1)) p.2 :=
        HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (p.1, t)) p.2 hd.hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
      have e : (fun t ↦ v (p.1, t)) = Φ.symm ∘ fun t ↦ (Φ ∘ v) (p.1, t) :=
        funext fun t ↦ (Φ.left_inv (hs t)).symm
      have e' := congrArg (fun f : ℝ → M ↦
        (⟨f p.2, Manifold.curveVelocity I f p.2⟩ : TangentBundle I M)) e
      rw [e']
      exact congrArg (Bundle.TotalSpace.mk _)
        ((hΦd _ (Φ.mapsTo (hs p.2))).curveVelocity_comp_mfderiv hd').symm

/-- **`C¹` convergence to a periodic orbit.** Let `x` be a one-periodic orbit of a smooth
time-dependent vector field `X`. If an end `v` is `C¹` beyond some height, and its points and its
derivatives in the angular direction converge to `x` and to `X_t (x t)` in the tangent bundle, as
for the ends of a Floer solution, then the loops of `v` converge to `x` in `C¹`. -/
theorem of_mem_periodicSolutions [IsManifold I ∞ M] [BoundarylessManifold I M]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {x : ℝ → M} (hx : x ∈ periodicSolutions X 1) {a : ℝ}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {z | a < z.1})
    (h : ∀ t : ℝ, Tendsto (fun z ↦ (⟨v z, mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t) (𝓝 ⟨x t, X t (x t)⟩)) : HasLoopLimit I v x where
  contMDiff := contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX
    (mem_periodicSolutions.1 hx).1
  periodic := periodic_of_mem_periodicSolutions hx
  tendsto_curveVelocity t := by
    rw [curveVelocity_eq_of_mem_periodicSolutions hx]
    refine (h t).congr' ?_
    filter_upwards [(eventually_gt_atTop a).prod_inl (𝓝 t)] with z hz
    rw [Manifold.curveVelocity_eq_mfderiv_snd (f := fun a b ↦ v (a, b))]
    exact (hv.contMDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
      hz)).mdifferentiableAt one_ne_zero

/-- **`C¹` convergence to a periodic orbit, with the time rescaled.** Let `x` be a one-periodic
orbit of a smooth time-dependent vector field `X`, and `w` a map which is `C¹` beyond some height
and whose points and derivatives in the direction `(0, ε)` at `(s, ε t)` converge to `x t` and to
`X_t (x t)` in the tangent bundle. Then the loops `t ↦ w (s, ε t)` converge to `x` in `C¹`. For
`ε = ±1` this reads an end whose angular coordinate runs either way. -/
theorem comp_mul_of_mem_periodicSolutions [IsManifold I ∞ M] [BoundarylessManifold I M]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {x : ℝ → M} (hx : x ∈ periodicSolutions X 1) {a ε : ℝ}
    (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w {z | a < z.1})
    (h : ∀ t : ℝ, Tendsto (fun z ↦ (⟨w z, mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, ε)⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 (ε * t)) (𝓝 ⟨x t, X t (x t)⟩)) :
    HasLoopLimit I (fun z ↦ w (z.1, ε * z.2)) x := by
  set R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hR (z : ℝ × ℝ) : R z = (z.1, ε * z.2) := rfl
  have hwR : (fun z ↦ w (z.1, ε * z.2)) = w ∘ R := funext fun z ↦ congrArg w (hR z).symm
  rw [hwR]
  refine of_mem_periodicSolutions hX hx (a := a)
    (hw.comp R.contDiff.contMDiff.contMDiffOn fun z hz ↦ by rwa [mem_preimage, hR]) fun t ↦ ?_
  refine ((h t).comp (tendsto_id.prodMap ((continuous_const_mul ε).tendsto t))).congr' ?_
  filter_upwards [(eventually_gt_atTop a).prod_inl (𝓝 t)] with z hz
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I w (R z) :=
    (hw.contMDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
      (by rw [hR]; exact hz))).mdifferentiableAt one_ne_zero
  have hR₁ : R (0, 1) = (0, ε) := by simp [hR]
  rw [comp_apply, mfderiv_comp z hd R.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    R.fderiv]
  exact congrArg (fun v ↦ (⟨w (R z), mfderiv 𝓘(ℝ, ℝ × ℝ) I w (R z) v⟩ : TangentBundle I M))
    hR₁.symm

/-- **`C¹` convergence to a periodic orbit at an end at `-∞`.** Let `x` be a one-periodic orbit of a
smooth time-dependent vector field `X`, and `w` a map which is `C¹` below some height. If the points
of `w` and its derivatives in the angular direction converge, as `s → -∞`, to `x` and to `X_t (x t)`
in the tangent bundle, then the loops of `w`, read with the height reversed, converge to `x` in
`C¹`. -/
theorem comp_neg_fst_of_mem_periodicSolutions [IsManifold I ∞ M] [BoundarylessManifold I M]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {x : ℝ → M} (hx : x ∈ periodicSolutions X 1) {a : ℝ}
    (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w {z | z.1 < a})
    (h : ∀ t : ℝ, Tendsto (fun z ↦ (⟨w z, mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 t) (𝓝 ⟨x t, X t (x t)⟩)) :
    HasLoopLimit I (fun z ↦ w (-z.1, z.2)) x := by
  refine of_mem_periodicSolutions hX hx (a := -a)
    (hw.comp (contDiff_neg.prodMap contDiff_id).contMDiff.contMDiffOn
      fun z (hz : -a < z.1) ↦ neg_lt.1 hz) fun t ↦ ?_
  refine ((h t).comp (tendsto_neg_atTop_atBot.prodMap tendsto_id)).congr fun z ↦
    congrArg (Bundle.TotalSpace.mk _) ?_
  exact (mfderiv_comp_prodMap_neg_id_apply_zero_mk w z 1).symm

end HasLoopLimit

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A free homotopy of loops traced by an end `u` from the height `0` on goes from the loop of `u`
at height `0` to the limit `g` of its loops. -/
private theorem loops_eq_of_homotopy {u : ℝ × ℝ → M} [T2Space M] {g : ℝ → M}
    (hg : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (g t))) {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y}
    (G : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hG : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      G (r, t) = u (max (Real.log (r / (1 - r))) 0, t)) (t : unitInterval) :
    γ₀ t = u (0, t) ∧ γ₁ t = g t := by
  have hσ (s : ℝ) : G (unitInterval.sigmoid s, t) = u (max s 0, t) := by
    rw [hG _ t ⟨Real.sigmoid_pos s, Real.sigmoid_lt_one s⟩, unitInterval.coe_sigmoid,
      Real.log_sigmoid_div_one_sub]
  constructor
  · have h := (G.continuous.tendsto (0, t)).comp
      (unitInterval.tendsto_sigmoid_atBot.prodMk_nhds (tendsto_const_nhds (x := t)))
    rw [G.apply_zero] at h
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_le_atBot 0] with s hs
    simp [hσ, max_eq_right hs]
  · have h := (G.continuous.tendsto (1, t)).comp
      (unitInterval.tendsto_sigmoid_atTop.prodMk_nhds (tendsto_const_nhds (x := t)))
    rw [G.apply_one] at h
    refine tendsto_nhds_unique h (((hg t).comp
      (tendsto_id.prodMk tendsto_const_nhds)).congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with s hs
    simp [hσ, max_eq_left hs]

/-- **The area of a cap lifted along an end whose loops converge in `C¹`.** Let `φ` be a closed `C¹`
two-form on a compact manifold and `u` a smooth map of the cylinder whose loops converge in `C¹`, as
the height grows, to a smooth loop. Let `G` be the free homotopy of loops traced by `u` from the
height `0` on, from a loop `γ₀` to the limit `γ₁`. For a raw cap `D` of `γ₀`, the integrals of `φ`
over `u` on `[0, T] × [0, 1]` converge as `T → ∞`, to the area of `D` minus that of `D` lifted
along `G`. The limit loop need not lie in a chart, and `u^* φ` need not be integrable. -/
theorem RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    {g : ℝ → M} (hg : HasLoopLimit I u g) {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y}
    (G : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hG : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      G (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (D : RawCap γ₀) :
    Tendsto (fun T ↦ rectangleIntegral φ u (0, 0) (T, 1)) atTop
      (𝓝 (RawCap.area φ h₀ D - RawCap.area φ h₁ (RawCap.transportAlong G D))) := by
  have hγ₀ (t : unitInterval) : γ₀ t = u (0, t) :=
    (loops_eq_of_homotopy hg.tendsto G hG t).1
  have hγ₁ (t : unitInterval) : γ₁ t = g t :=
    (loops_eq_of_homotopy hg.tendsto G hG t).2
  -- Read the end with its height reversed, as an end at `-∞`.
  set w : ℝ × ℝ → M := fun z ↦ u (-z.1, z.2) with hw
  have hneg : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ (-z.1, z.2) := by fun_prop
  have hwp (z : ℝ × ℝ) : w (z.1, z.2 + 1) = w z := hup (-z.1, z.2)
  have hT (t : ℝ) : Tendsto (fun z : ℝ × ℝ ↦ (-z.1, z.2)) (atBot ×ˢ 𝓝 t) (atTop ×ˢ 𝓝 t) :=
    tendsto_neg_atBot_atTop.prodMap tendsto_id
  have hv : Continuous fun z : ℝ × ℝ ↦ w (min z.1 0, z.2) := hu.continuous.comp (by fun_prop)
  have hloop (s : ℝ) : w (min s 0, 0) = w (min s 0, 1) := by simpa using (hwp (min s 0, 0)).symm
  have hbot (t : unitInterval) : Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 0, z.2))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)) := by
    rw [hγ₁]
    refine ((hg.tendsto t).comp (hT t)).congr' ?_
    filter_upwards [(eventually_le_atBot 0).prod_inl (𝓝 (t : ℝ))] with z hz
    simp [hw, min_eq_left hz]
  have htop (t : unitInterval) : Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 0, z.2))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)) := by
    rw [hγ₀]
    have hc : Continuous fun t : ℝ ↦ u (0, t) := hu.continuous.comp (by fun_prop)
    refine ((hc.tendsto (t : ℝ)).comp tendsto_snd).congr' ?_
    filter_upwards [(eventually_ge_atTop 0).prod_inl (𝓝 (t : ℝ))] with z hz
    simp [hw, min_eq_right hz]
  -- The reversed homotopy is the one traced by the reversed end.
  have hsymm : G.symm = asymptoticLoopHomotopy hv hloop hbot htop := by
    refine eq_asymptoticLoopHomotopy hv hloop hbot htop fun r t hr ↦ ?_
    have hr' : ((unitInterval.symm r : unitInterval) : ℝ) ∈ Ioo 0 1 := by
      rw [unitInterval.coe_symm_eq]
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [ContinuousMap.HomotopyWith.symm_apply, hG _ t hr', hw]
    have e : Real.log ((unitInterval.symm r : unitInterval) / (1 - (unitInterval.symm r : ℝ))) =
        -Real.log (r / (1 - r)) := by
      simp [unitInterval.coe_symm_eq, ← Real.log_inv]
    simp only [e, ← max_neg_neg, neg_zero]
  have key := RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy hφ hdφ
    (w := w) (hu.comp hneg.contMDiff) hwp hg.contMDiff hg.periodic
    (fun t _ ↦ ((hg.tendsto_curveVelocity t).comp (hT t)).mono_left
      (prod_mono_right _ nhdsWithin_le_nhds)) hγ₁ (a := 0) (fun t ↦ by simpa [hw] using hγ₀ t) hv
    hloop hbot htop h₁ h₀ (RawCap.transportAlong G D)
  rw [← hsymm, RawCap.transportAlong_symm_transportAlong] at key
  have key' := (key.comp tendsto_neg_atTop_atBot).neg
  rw [neg_sub] at key'
  refine key'.congr fun T ↦ ?_
  have h := rectangleIntegral_comp_prodMap_neg_id φ (hu.mdifferentiable (by simp)) (-T, 0) (0, 1)
  simp only [neg_zero, neg_neg] at h
  have hw' : w = u ∘ Prod.map Neg.neg id := rfl
  rw [rectangleIntegral_symm_fst φ u T, ← h, hw', Function.comp_apply]

end TauCeti.Floer
