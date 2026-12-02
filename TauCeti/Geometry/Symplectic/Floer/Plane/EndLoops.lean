/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
public import TauCeti.Topology.Homotopy.CylinderLoops

/-!
# The loops of a map of the plane along the end of a PSS plane

Let `v` be a continuous map of the plane `ℝ × ℝ ≅ ℂ`, read on the cylindrical end of a PSS plane
`p` through the end lift `TauCeti.Floer.PSSPlane.cylindricalEndLift`: its loop at height `s` is
`t ↦ v(φ(εs + it))`, `t ∈ [0, 1]`, with `ε` the sign of the end
(`TauCeti.Floer.PSSPlane.endLoops`). These are the loops of the map `(s, t) ↦ v(φ(εs + it))` of the
cylinder (`TauCeti.Floer.PSSPlane.endLoops_eq_cylinderLoops`), so they are closed and the
convergence lemmas for the loops of a cylinder apply to them. As `s → -∞` they shrink to the
constant loop at the pole `v 0` (`TauCeti.Floer.PSSPlane.tendsto_endLoops_atBot`).

The convergence of the loops is taken in the compact-open topology of `C(I, M)`. On a compact `M`,
uniform convergence along the whole end `s → ∞` after an injective continuous map `e : M → F` into
a Hausdorff uniform space, such as the Whitney embedding of a closed manifold, implies it
(`TauCeti.Floer.PSSPlane.tendsto_endLoops_atTop_of_tendstoUniformly`).

## Main definitions

* `TauCeti.Floer.PSSPlane.endLoops`: the loops of a map of the plane along the end of a PSS plane.

## Main results

* `TauCeti.Floer.PSSPlane.endLoops_eq_cylinderLoops`: they are the loops of a map of the cylinder.
* `TauCeti.Floer.PSSPlane.tendsto_endLoops_atBot`: the loops of a plane shrink to its pole.
* `TauCeti.Floer.PSSPlane.tendsto_endLoops_atTop_of_tendstoUniformly`: on a compact space, uniform
  convergence of the loops after an injective continuous map is convergence in `C(I, M)`.
-/

public section

noncomputable section

open ContinuousMap Filter Topology

namespace TauCeti.Floer.PSSPlane

variable {M : Type*} [TopologicalSpace M]

/-- The **loops of a map of the plane along the end of a PSS plane** `p`: for a continuous
`v : ℝ × ℝ → M`, its loop at height `s` is `t ↦ v(φ(εs + it))`, `t ∈ [0, 1]`, for the end lift `φ`
of `p` (`TauCeti.Floer.PSSPlane.cylindricalEndLift`) and the sign `ε` of its end, read on the plane
through `Complex.equivRealProdCLM`. It runs along the circle of radius `exp (2πs)` about the
pole. -/
def endLoops (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) : C(ℝ, C(unitInterval, M)) :=
  cylinderLoops (fun q : ℝ × ℝ => v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * q.1) + ↑q.2 * Complex.I))))
    (hv.comp (Complex.equivRealProdCLM.continuous.comp
      ((p.contDiff_cylindricalEndLift (n := 0)).continuous.comp (by fun_prop))))

/-- The loops of a map `v` of the plane along the end of a PSS plane are the loops of the map
`(s, t) ↦ v(φ(εs + it))` of the cylinder. -/
theorem endLoops_eq_cylinderLoops (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) :
    p.endLoops v hv = cylinderLoops (fun q : ℝ × ℝ => v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * q.1) + ↑q.2 * Complex.I))))
      (hv.comp (Complex.equivRealProdCLM.continuous.comp
        ((p.contDiff_cylindricalEndLift (n := 0)).continuous.comp (by fun_prop)))) :=
  (rfl)

@[simp]
theorem endLoops_apply (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) (s : ℝ)
    (t : unitInterval) :
    p.endLoops v hv s t = v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * s) + ↑(t : ℝ) * Complex.I))) :=
  cylinderLoops_apply _ _ s t

/-- Every loop of a map of the plane along the end of a PSS plane is closed. -/
theorem endLoops_apply_zero_eq_apply_one (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v)
    (s : ℝ) :
    p.endLoops v hv s 0 = p.endLoops v hv s 1 :=
  cylinderLoops_apply_zero_eq_apply_one _ (fun s => by
    simpa using congrArg (fun z => v (Complex.equivRealProdCLM z))
      (p.periodic_cylindricalEndLift (p.endSign * s) 0).symm) s

/-- **The loops of a plane shrink to its pole.** As `s → -∞`, the loops of a continuous map `v` of
the plane along the end of a PSS plane converge in `C(I, M)` to the constant loop at `v 0`. -/
theorem tendsto_endLoops_atBot (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) :
    Tendsto (p.endLoops v hv) atBot
      (𝓝 ((Path.refl (v 0) : Path (v 0) (v 0)) : C(unitInterval, M))) := by
  -- The circles of radius `exp (2πs)` converge uniformly to the pole as `s → -∞`.
  let L : ℝ → C(unitInterval, ℂ) := fun s =>
    ⟨fun t => p.cylindricalEndLift (↑(p.endSign * s) + ↑(t : ℝ) * Complex.I),
      (p.contDiff_cylindricalEndLift (n := 0)).continuous.comp (by fun_prop)⟩
  have hL : Tendsto L atBot (𝓝 (ContinuousMap.const unitInterval 0)) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
    intro ε hε
    have hexp : Tendsto (fun s : ℝ => Real.exp (2 * Real.pi * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity))
    filter_upwards [(tendsto_order.1 hexp).2 ε hε] with s hs t
    simpa [L, dist_zero_left, norm_cylindricalEndLift, ← mul_assoc] using hs
  let w : C(ℂ, M) := ⟨fun z => v (Complex.equivRealProdCLM z),
    hv.comp Complex.equivRealProdCLM.continuous⟩
  have hw : p.endLoops v hv = fun s => w.comp (L s) := by
    funext s
    ext t
    simp [w, L]
  have h0 : w.comp (ContinuousMap.const unitInterval 0) =
      ((Path.refl (v 0) : Path (v 0) (v 0)) : C(unitInterval, M)) := by
    ext t
    simp [w, Prod.mk_zero_zero]
  rw [hw, ← h0]
  exact ((ContinuousMap.continuous_postcomp w).tendsto _).comp hL

/-- **Convergence of the loops of a plane on a compact space.** On a compact space `M`, if the
loops of `v` along the end of the PSS plane `p` converge along the whole end `s → ∞` to a curve
`x`, uniformly after an injective continuous map `e` into a Hausdorff uniform space, then they
converge in `C(I, M)` to every loop `γ` that agrees with `x` on the unit interval. This is
`TauCeti.tendsto_cylinderLoops_of_tendstoUniformly` for the map `(s, t) ↦ v(φ(εs + it))` of the
cylinder. -/
theorem tendsto_endLoops_atTop_of_tendstoUniformly [CompactSpace M] {F : Type*} [UniformSpace F]
    [T2Space F] {e : M → F} (he : Continuous e) (he_inj : Function.Injective e) (p : PSSPlane)
    (v : ℝ × ℝ → M) (hv : Continuous v) {x : ℝ → M} {γ : C(unitInterval, M)}
    (hγ : ∀ t : unitInterval, γ t = x t)
    (hconv : TendstoUniformly (fun s (t : ℝ) => e (v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * s) + ↑t * Complex.I))))) (e ∘ x) atTop) :
    Tendsto (p.endLoops v hv) atTop (𝓝 γ) :=
  tendsto_cylinderLoops_of_tendstoUniformly he he_inj _ hγ hconv

end TauCeti.Floer.PSSPlane
