/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Map
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Transgression

/-!
# The Chern transgression of the identity

Let `σ` be a nondegenerate two-form on a σ-compact manifold `M`, and let
`Y = (ℝ × M) / ((t + 1, x) ∼ (t, x))` be the smooth mapping torus of the identity of `M`, the
product of the circle with `M`. The projection `[t, x] ↦ x`, induced by the identity of `M`
(`TauCeti.SmoothMappingTorus.liftOfInvariant`), restricts on every vertical tangent space
`V_[t, x] = ker dp` to the inverse of the differential of the fibre inclusion `x ↦ [t, x]`, so it
identifies the vertical bundle `(V, σ_v)` with the pullback of `(TM, σ)`. Hence the first Chern
number of `(V, σ_v)` on a map `u` of the torus into `Y` is the first Chern number of `(TM, σ)` on
its projection to `M` (`TauCeti.SmoothMappingTorus.verticalTorusChernNumber_refl`), the torus
clutching number of `TM` for any almost complex structure tamed by `σ`.

The seamed paths of the identity are the free loops of `M`, and a loop `s ↦ γ_s` of them sweeps
the torus `(t, s) ↦ [t, γ_s t]` in `Y`, whose projection to `M` is `(t, s) ↦ γ_s t`. So the Chern
transgression of a loop of free loops is the first Chern number of `(TM, σ)` on the torus
`(t, s) ↦ γ_s t` it sweeps in `M`
(`TauCeti.SmoothMappingTorus.chernTransgression_refl_ofMul_mk`). In particular, the loop of free
loops `t ↦ (s ↦ p (s, t))` traced by a sphere `p` at `x` (`TauCeti.SeamedPath.sphereLoop`) has
Chern transgression the first Chern number of `σ` on the class of `p` in `π₂(M, x)`
(`TauCeti.SmoothMappingTorus.chernTransgression_refl_sphereLoop`). For `M = S²` and a sphere of
degree one this is `c₁(TS²)[S²] = 2`, the Chern half `ψ_c(A) = 2` of the index shift of the class
`A = [S²]` of `S² × S¹` in the Floer theory of the identity.

The swept torus of a loop of free loops is not homotopic, through maps of the torus, to a torus in
a single fibre of `Y`: its edge `t ↦ [t, γ_0 t]` winds once around the circle. So the fibrewise
comparison `TauCeti.SmoothMappingTorus.verticalTorusChernNumber_comp_mk` does not apply to it, and
the projection to `M` is used instead.

## Main results

* `TauCeti.SmoothMappingTorus.verticalTorusChernNumber_refl`: the vertical Chern number of the
  mapping torus of the identity is the first Chern number of `M` on the projection to `M`.
* `TauCeti.SmoothMappingTorus.chernTransgression_refl_ofMul_mk`: the Chern transgression of a loop
  of free loops is the first Chern number of `M` on the torus it sweeps out.
* `TauCeti.SmoothMappingTorus.chernTransgression_refl_sphereLoop`: on the loop of free loops traced
  by a sphere, it is the first Chern number of the sphere.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* M. Hutchings and M. Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic &
  Geometric Topology 5 (2005), 301–354, Section 2 (the vertical tangent bundle of a mapping torus).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.SmoothMappingTorus

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Every point is a fixed point of the identity of `M`, read as the seam of the mapping torus of
the identity. -/
theorem isFixedPt_refl_symm (x : M) :
    Function.IsFixedPt (Diffeomorph.refl I M ∞).toHomeomorph.symm x :=
  Function.isFixedPt_id x

variable [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]

/-- The differential of the projection `[t, x] ↦ x` inverts the differential of each fibre
inclusion `x ↦ [t, x]`. -/
private theorem mfderiv_liftOfInvariant_mfderiv_mk (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv (𝓘(ℝ).prod I) I (liftOfInvariant (Diffeomorph.refl I M ∞) id fun _ ↦ rfl)
        (mk _ t x) (mfderiv I (𝓘(ℝ).prod I) (mk (Diffeomorph.refl I M ∞) t) x v) = v := by
  have hcomp : (liftOfInvariant (Diffeomorph.refl I M ∞) id fun _ ↦ rfl) ∘
      mk (Diffeomorph.refl I M ∞) t = id := funext (liftOfInvariant_mk _ _ t)
  have h₂ := mfderiv_comp x
    ((contMDiff_liftOfInvariant _ le_rfl (fun _ ↦ rfl) contMDiff_id).mdifferentiable (by simp) _)
    ((contMDiff_mk (Diffeomorph.refl I M ∞) t).mdifferentiable (by simp) x)
  rw [hcomp, mfderiv_id (I := I)] at h₂
  exact (DFunLike.congr_fun h₂ v).symm

/-! ### The vertical Chern number -/

variable [FiniteDimensional ℝ E] [SigmaCompactSpace M] {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback (Diffeomorph.refl I M ∞) (Diffeomorph.refl I M ∞).contMDiff σ = σ)
  (h : σ.IsNondegenerate) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
  [FiniteDimensional ℂ G] [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]

/-- **The vertical Chern number of the mapping torus of the identity.** On a map `u` of the torus
into the mapping torus of the identity of `M`, the vertical Chern number is the torus clutching
number of `(TM, J)` on the projection of `u` to `M`, for every almost complex structure `J` on `M`
tamed by `σ`, with any complex model fibre `G'`. -/
theorem verticalTorusChernNumber_refl {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J)
    (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ E = 2 * finrank ℂ G')]
    (u : C(Fin 2 → unitInterval, SmoothMappingTorus (Diffeomorph.refl I M ∞)))
    (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    verticalTorusChernNumber hσ h G u =
      torusClutchingNumber G' (J.toContMDiff 0).toContinuousComplexStructure.Fiber
        ((⟨liftOfInvariant (Diffeomorph.refl I M ∞) id fun _ ↦ rfl,
          continuous_liftOfInvariant _ (fun _ ↦ rfl) continuous_id⟩ : C(_, M)).comp u) := by
  -- The projection identifies `(V, σ_v)` with the pullback of `(TM, σ)`: every vertical vector at
  -- `[t, x]` is the image of a tangent vector at `x` under the fibre inclusion at time `t`.
  rw [verticalTorusChernNumber_def]
  refine (SmoothTwoForm.torusClutchingNumber_comp_eq_restrictTorusChernNumber (k := finrank ℝ E)
    (fiberForm _ σ hσ) _ (nondegenerate_restrict_bilinFormAt_fiberForm h) (σ' := σ)
    ((contMDiff_liftOfInvariant _ le_rfl (fun _ ↦ rfl) contMDiff_id).of_le (by simp))
    (fun y w ↦ ?_) (fun y v hv w hw ↦ ?_) _ (fun x v hv ↦ ?_) G G' u hR hT).symm
  · obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective _ y
    refine ⟨mfderiv I (𝓘(ℝ).prod I) (mk _ t) x w, ?_, mfderiv_liftOfInvariant_mfderiv_mk t x w⟩
    rw [Function.uncurry_apply_pair, ← range_mfderiv_mk]
    exact LinearMap.mem_range_self _ w
  · obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective _ y
    rw [Function.uncurry_apply_pair, ← range_mfderiv_mk] at hv hw
    obtain ⟨a, rfl⟩ := hv
    obtain ⟨b, rfl⟩ := hw
    simp only [Function.uncurry_apply_pair, ContinuousLinearMap.coe_coe]
    rw [eval₂_fiberForm_mfderiv_mk (τ := σ) (hτ := hσ)]
    -- The projection sends `[t, x]` to `x`, and its differential inverts that of `x ↦ [t, x]`.
    congr 1
    · exact liftOfInvariant_mk _ _ t x
    · exact mfderiv_liftOfInvariant_mfderiv_mk t x a
    · exact mfderiv_liftOfInvariant_mfderiv_mk t x b
  · rw [ContMDiffAlmostComplexStructure.toContinuousComplexStructure_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    exact SmoothTwoForm.tames_iff.1 hJ x v hv

/-! ### The Chern transgression -/

/-- **The Chern transgression of a loop of free loops.** For the identity of `M`, whose seamed
paths are the free loops, the Chern transgression of a loop `s ↦ γ_s` is the torus clutching number
of `(TM, J)` on the torus `u (t, s) = γ_s t` it sweeps out in `M`, for every almost complex
structure `J` on `M` tamed by `σ`, with any complex model fibre `G'`. -/
theorem chernTransgression_refl_ofMul_mk {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J)
    (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ E = 2 * finrank ℂ G')]
    {γ : SeamedPath (Diffeomorph.refl I M ∞).toHomeomorph.symm}
    (p : Ω^ (Fin 1) (SeamedPath (Diffeomorph.refl I M ∞).toHomeomorph.symm) γ)
    (u : C(Fin 2 → unitInterval, M)) (hu : ∀ z, u z = (p fun _ ↦ z 1).val (z 0)) :
    chernTransgression hσ h G γ (Additive.ofMul ⟦p⟧) =
      torusClutchingNumber G' (J.toContMDiff 0).toContinuousComplexStructure.Fiber u := by
  rw [chernTransgression_ofMul_mk, verticalTorusChernNumber_refl hσ h G hJ G' _
    (freeLoopTorusCube_right_eq_left _)
    (fun s ↦ (freeLoopTorusCube_top _ s).trans (freeLoopTorusCube_bottom _ s).symm)]
  congr 1
  ext z
  rw [ContinuousMap.comp_apply, freeLoopTorusCube_apply, hu, ContinuousMap.coe_mk,
    GenLoop.coe_map, ContinuousMap.comp_apply, seamedPathLoop_unitToCircle]
  exact liftOfInvariant_mk _ (fun _ ↦ rfl) _ _

/-- **The Chern transgression of a sphere.** For the identity of `M`, the Chern transgression of
the loop of free loops `t ↦ (s ↦ p (s, t))` traced by a sphere `p` at `x` is the first Chern
number of `σ` on the class of `p` in `π₂(M, x)`. -/
theorem chernTransgression_refl_sphereLoop {x : M} (p : Ω^ (Fin 2) M x) :
    chernTransgression hσ h G (SeamedPath.const x (isFixedPt_refl_symm x))
        (Additive.ofMul ⟦SeamedPath.sphereLoop (isFixedPt_refl_symm x) p⟧) =
      h.firstChernHom x (Additive.ofMul ⟦p⟧) := by
  obtain ⟨J, hJ⟩ := h.exists_compatible
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨h.two_mul_finrank_euclideanSpace x⟩
  rw [chernTransgression_refl_ofMul_mk hσ h G hJ.tames
      (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) _ p.val fun z ↦ ?_,
    torusClutchingNumber_eq_clutchingNumber,
    SmoothTwoForm.IsNondegenerate.firstChernHom_apply_mk
      (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h hJ.tames 0]
  rw [SeamedPath.sphereLoop_apply]
  exact congrArg (fun y ↦ p y) (funext fun i ↦ by fin_cases i <;> rfl)

end TauCeti.SmoothMappingTorus
