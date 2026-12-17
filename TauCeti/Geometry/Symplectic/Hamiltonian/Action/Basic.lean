/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Geometry.Manifold.TwoForm.Basic

/-!
# The Hamiltonian action functional on loops in a manifold

Let `σ` be a two-form on a manifold `M` and `H : ℝ → M → ℝ` a time-dependent Hamiltonian. The
action of a loop `γ`, traversed over `t ∈ [0, 1]`, is measured against a reference surface: a
smooth cylinder `Γ` from `γ` to a reference loop (`TauCeti.IsSmoothCylinder`), oriented from `γ`
at `s = 0` to the reference loop at `s = 1`. The action is

`𝒜_H(γ, Γ) = -∫ Γ^* σ - ∫₀¹ H(t, γ(t)) dt`

(`TauCeti.cylinderAction`), the area term being `TauCeti.rectangleIntegral` over the unit square.
With the convention `ι_(X_H) σ = -d H` for Hamiltonian vector fields, this is the action functional
whose differential vanishes exactly on the orbits of `X_H`, with the reference cylinder running
from the loop to the reference loop (compare Barraud–Damian–Humilière–Oancea, §3.2, who use the
opposite sign convention). Measured against a cap `u` of `γ`,
a map running from `γ` at `s = 0` to a point at `s = 1`, it is the action `A_H(γ, u)` of the
capped loop `(γ, u)`, the action on which capped Hamiltonian Floer theory on a closed symplectic
manifold is built.

The action is defined for an arbitrary two-form and an arbitrary map `u`. For a continuous form
and `C¹` maps it obeys the following laws.

* **Gluing.** Gluing a map `v` to the far end of `u` subtracts the area of `v`,
  `A_H(γ, u # v) = A_H(γ, u) - ∫ v^* σ` (`TauCeti.cylinderAction_rectangleTrans`); for a cap `u`
  and a sphere `v` at its centre this is the recapping law. Along a cylinder `w` from `γ₀` to
  `γ₁` and a cap `v` of `γ₁`,
  `A_H(γ₀, w # v) - A_H(γ₁, v) = -∫ w^* σ - ∫₀¹ H(t, γ₀(t)) dt + ∫₀¹ H(t, γ₁(t)) dt`
  (`TauCeti.cylinderAction_rectangleTrans_sub`), which identifies the energy of a Floer cylinder
  with the increase of the capped action. Gluing the stationary cylinder `(s, t) ↦ γ(t)` in front of
  a map does not change the action (`TauCeti.cylinderAction_rectangleTrans_comp_snd`).
* **Recapping.** Two caps `u`, `v` of the same loop differ by a sphere, obtained by running
  backwards through `u` and then through `v`, and `A_H(γ, u) - A_H(γ, v)` is the area of this
  sphere (`TauCeti.cylinderAction_sub_cylinderAction`).
* **Reversing time.** Reversing the second coordinate of `u`, `t ↦ 1 - t`, reverses the loop and
  negates the action for the reversed Hamiltonian `H∨(t, x) = -H(1 - t, x)`,
  `A_{H∨}(γ∨, u∨) = -A_H(γ, u)` (`TauCeti.cylinderAction_comp_prodMap_id_one_sub`): both the area
  and the Hamiltonian term change sign.

For a closed `C¹` form the action is moreover unchanged along a `C²` homotopy of caps fixing the
loop (`TauCeti.cylinderAction_eq_of_homotopy`). More generally, for a map `f` preserving the
form, the action of an `f`-seamed path `γ`, with `γ 1 = f (γ 0)`, measured against an `f`-seamed
cylinder (`TauCeti.IsSmoothSeamedCylinder`), is unchanged along a homotopy of `f`-seamed cylinders
relative to their ends (`TauCeti.cylinderAction_eq_of_seamedHomotopy`). The capped action
`TauCeti.cappedLoopAction` of capped Floer theory uses the opposite orientation and sign
(`TauCeti.cappedLoopAction_comp_prodMap_one_sub_eq_neg_cylinderAction`).

The action depends on the reference cylinder in general. It only depends on the loop:

* on contractible loops, measured against caps, when `σ` vanishes on spheres
  (`TauCeti.VanishesOnSpheres`), the area condition of symplectic asphericity. Caps may end at
  different points. This gives the action functional `TauCeti.SmoothTwoForm.contractibleAction` on
  loops admitting a smooth cap (`TauCeti.SmoothTwoForm.contractibleAction_eq`);
* on loops joined to a fixed reference loop `γ₀`, measured against cylinders to `γ₀`, when `σ`
  vanishes on tori (`TauCeti.VanishesOnTori`), the area condition of symplectic atoroidality. This
  gives the action functional `TauCeti.SmoothTwoForm.referenceAction` relative to `γ₀`
  (`TauCeti.SmoothTwoForm.referenceAction_eq`). Choosing one reference loop in each free homotopy
  class gives the action functional on all loops admitting smooth cylinders to their reference
  loops. Its first variation and critical loops are in
  `TauCeti.Geometry.Symplectic.Hamiltonian.Action.FirstVariation`;
* more generally, for a map `f : M → M`, on `f`-seamed paths, `γ 1 = f (γ 0)`, joined to a fixed
  reference `f`-seamed path `γ₀`, measured against `f`-seamed cylinders to `γ₀`, when `σ` vanishes
  on `f`-seamed tori (`TauCeti.VanishesOnSeamedTori`). This gives the action functional
  `TauCeti.SmoothTwoForm.seamedReferenceAction` of the Floer theory of `f`
  (`TauCeti.SmoothTwoForm.seamedReferenceAction_eq`), which for `f = id` is the action relative to
  a reference loop (`TauCeti.SmoothTwoForm.seamedReferenceAction_id`); the lemmas on the action
  relative to a reference loop are derived from it. Its first variation and critical points are
  in `TauCeti.Geometry.Symplectic.Hamiltonian.Action.Seamed`.

The area conditions hold for exact forms (`TauCeti.vanishesOnSpheres_mextDeriv`,
`TauCeti.vanishesOnTori_mextDeriv`), on `f`-seamed tori when `f` preserves the primitive
(`TauCeti.vanishesOnSeamedTori_mextDeriv`). Under the respective area condition, a constant loop
at `x` has action `-∫₀¹ H(t, x) dt` (`TauCeti.SmoothTwoForm.contractibleAction_const`), and a smooth
reference loop has action `-∫₀¹ H(t, γ₀(t)) dt` relative to itself
(`TauCeti.SmoothTwoForm.referenceAction_self`, and
`TauCeti.SmoothTwoForm.seamedReferenceAction_self` for seamed paths). Reversing time negates each
of the three action functionals for the reversed Hamiltonian `H∨`
(`TauCeti.SmoothTwoForm.contractibleAction_comp_one_sub`,
`TauCeti.SmoothTwoForm.referenceAction_comp_one_sub`); for seamed paths it also replaces `f` by an
inverse `g`, so that the action of `f`-seamed paths for `H` and the action of `g`-seamed paths for
`H∨` differ by a sign (`TauCeti.SmoothTwoForm.seamedReferenceAction_comp_one_sub`). This is the
reflection comparing the Floer theory of a symplectomorphism with that of its inverse.

## Main definitions

* `TauCeti.cylinderAction σ H u`: the action of the loop `t ↦ u (0, t)` measured against the map
  `u`.
* `TauCeti.cylinderFluxAction σ θ u`: the action of the path `t ↦ u (0, t)` measured against the
  map `u`, for a time-dependent family `θ` of one-forms in place of a Hamiltonian.
* `TauCeti.SmoothTwoForm.contractibleAction σ H γ`: the action of a loop measured against a smooth
  cap, when one exists.
* `TauCeti.SmoothTwoForm.referenceAction σ H γ₀ γ`: the action of a loop measured against a smooth
  cylinder to the reference loop `γ₀`, when one exists.
* `TauCeti.SmoothTwoForm.seamedReferenceAction σ f H γ₀ γ`: the action of an `f`-seamed path
  measured against a smooth `f`-seamed cylinder to the reference path `γ₀`, when one exists.

## Main results

* `TauCeti.cylinderAction_rectangleTrans_sub`: the action difference along a cylinder, for caps
  glued along it.
* `TauCeti.cylinderAction_sub_cylinderAction`: recapping changes the action by the area of the
  sphere between the two caps.
* `TauCeti.cylinderAction_eq_of_homotopy`: for a closed `C¹` form, the action is unchanged along a
  `C²` homotopy of caps fixing the loop.
* `TauCeti.cylinderAction_eq_of_seamedHomotopy`: for a closed `C¹` form preserved by `f`, the
  action is unchanged along a `C²` homotopy of `f`-seamed cylinders relative to their ends.
* `TauCeti.cylinderAction_comp_prodMap_id_one_sub`: reversing time negates the action for the
  reversed Hamiltonian.
* `TauCeti.cylinderFluxAction_mextDeriv_ofFunction_neg`: for a Hamiltonian family
  `θ_t = -d H_t`, the action with a flux term is the Hamiltonian action up to a term depending on
  the far end.
* `TauCeti.cylinderFluxAction_comp_prodMap_affine`: the action with a flux term of a cylinder
  restricted to a strip `[s₀, s₁] × [0, 1]` and rescaled.
* `TauCeti.SmoothTwoForm.seamedReferenceAction_comp_one_sub`: reversing time negates the action of
  seamed paths, replacing the seam by its inverse;
  `TauCeti.SmoothTwoForm.referenceAction_comp_one_sub` and
  `TauCeti.SmoothTwoForm.contractibleAction_comp_one_sub` are the loop cases.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  the chapter on Floer homology.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff Interval

namespace TauCeti

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]

/-! ### The action measured against a surface -/

/-- The Hamiltonian action of the loop `t ↦ u (0, t)` measured against the map `u`, for a
two-form `σ` and a time-dependent Hamiltonian `H`:
`∫ u^* σ - ∫₀¹ H(t, u(0, t)) dt`, the area term being the integral over the unit square oriented
by the coordinates `(s, t)`.

No condition is imposed on `σ` or `u`. For a cylinder `u` to a reference loop this is the action
relative to that loop. For a cap `u` of the loop `γ = u (0, ·)` it is the action `A_H(γ, u)` of
the capped loop `(γ, u)`, which depends on the cap when `σ` does not vanish on spheres
(`TauCeti.cylinderAction_sub_cylinderAction`). -/
def cylinderAction (σ : RoughForm I M ℝ 2) (H : ℝ → M → ℝ) (u : ℝ × ℝ → M) : ℝ :=
  -rectangleIntegral σ u (0, 0) (1, 1) - ∫ t in 0..1, H t (u (0, t))

/-- Unfolding `TauCeti.cylinderAction`. -/
theorem cylinderAction_def (σ : RoughForm I M ℝ 2) (H : ℝ → M → ℝ) (u : ℝ × ℝ → M) :
    cylinderAction σ H u = -rectangleIntegral σ u (0, 0) (1, 1) - ∫ t in 0..1, H t (u (0, t)) :=
  (rfl)

/-- The constant map at `x`, a cap of the constant loop at `x`, has action `-∫₀¹ H(t, x) dt`. -/
@[simp]
theorem cylinderAction_const (σ : RoughForm I M ℝ 2) (H : ℝ → M → ℝ) (x : M) :
    cylinderAction σ H (fun _ ↦ x) = -∫ t in 0..1, H t x := by
  have h : rectangleIntegral σ (fun _ : ℝ × ℝ ↦ x) (0, 0) (1, 1) = 0 :=
    rectangleIntegral_comp_fst σ (fun _ ↦ x) _ _
  rw [cylinderAction_def, h, neg_zero, zero_sub]

/-- **Normalizing a Hamiltonian shifts the action.** Adding a function `c` of time to the
Hamiltonian subtracts its time average `∫₀¹ c` from the action of the loop `t ↦ u (0, t)` measured
against `u`. -/
theorem cylinderAction_add_const (σ : RoughForm I M ℝ 2) {H : ℝ → M → ℝ} {c : ℝ → ℝ}
    (u : ℝ × ℝ → M)
    (hH : IntervalIntegrable (fun t ↦ H t (u (0, t))) MeasureTheory.volume 0 1)
    (hc : IntervalIntegrable c MeasureTheory.volume 0 1) :
    cylinderAction σ (fun t x ↦ H t x + c t) u = cylinderAction σ H u - ∫ t in 0..1, c t := by
  rw [cylinderAction_def, cylinderAction_def, intervalIntegral.integral_add hH hc]
  ring

/-- **Reversing time negates the action.** Reversing the second coordinate of a differentiable map
`u` reverses its initial path `t ↦ u (0, t)`, and for the reversed Hamiltonian
`(t, x) ↦ -H (1 - t) x` the action measured against the reversed map is minus the action measured
against `u`: the area term and the Hamiltonian term both change sign. -/
theorem cylinderAction_comp_prodMap_id_one_sub (σ : RoughForm I M ℝ 2) (H : ℝ → M → ℝ)
    {u : ℝ × ℝ → M} (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) :
    cylinderAction σ (fun t x ↦ -H (1 - t) x) (u ∘ Prod.map id fun t ↦ 1 - t) =
      -cylinderAction σ H u := by
  have h := intervalIntegral.integral_comp_sub_left (fun t ↦ H t (u (0, t))) (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero] at h
  simp only [cylinderAction_def, rectangleIntegral_comp_prodMap_id_one_sub σ hu,
    Function.comp_apply, Prod.map_apply, id_eq, intervalIntegral.integral_neg, h]
  ring

/-! ### The action with a flux term -/

/-- The action of the path `t ↦ u (0, t)` measured against the map `u`, for a two-form `σ` and a
time-dependent family `θ` of one-forms, such as the forms `θ_t = ι_(X_t) σ` of a time-dependent
symplectic vector field `X`:

`-∫ u^* σ - ∫₀¹ ∫₀¹ θ_t(∂_s u(s, t)) ds dt`,

the area term being the integral over the unit square oriented by the coordinates `(s, t)`. It is
minus the integral, along the curves `u (s, ·)` from `u (0, ·)` to `u (1, ·)`, of the action
one-form `γ ↦ -∫₀¹ σ(∂_t γ, ·) dt + ∫₀¹ θ_t(·) dt`, whose second term is the flux of `X`. For a
Hamiltonian family `θ_t = ι_(X_(H_t)) σ = -d H_t` it is the Hamiltonian action
`TauCeti.cylinderAction σ H u` plus a term that only depends on the far end `u (1, ·)`
(`TauCeti.cylinderFluxAction_mextDeriv_ofFunction_neg`). -/
def cylinderFluxAction (σ : RoughForm I M ℝ 2) (θ : ℝ → RoughForm I M ℝ 1) (u : ℝ × ℝ → M) : ℝ :=
  -rectangleIntegral σ u (0, 0) (1, 1) - ∫ t in 0..1, pathIntegral (θ t) (fun s ↦ u (s, t)) 0 1

/-- Unfolding `TauCeti.cylinderFluxAction`. -/
theorem cylinderFluxAction_def (σ : RoughForm I M ℝ 2) (θ : ℝ → RoughForm I M ℝ 1)
    (u : ℝ × ℝ → M) :
    cylinderFluxAction σ θ u = -rectangleIntegral σ u (0, 0) (1, 1) -
      ∫ t in 0..1, pathIntegral (θ t) (fun s ↦ u (s, t)) 0 1 :=
  (rfl)

/-- Without one-forms the action with a flux term is minus the area `∫ u^* σ`, the Hamiltonian
action for the zero Hamiltonian. -/
@[simp]
theorem cylinderFluxAction_zero (σ : RoughForm I M ℝ 2) (u : ℝ × ℝ → M) :
    cylinderFluxAction σ 0 u = -rectangleIntegral σ u (0, 0) (1, 1) := by
  simp [cylinderFluxAction_def]

/-- **The action with a flux term of a Hamiltonian family.** If `θ_t = d(-H_t)` for `C¹` functions
`H_t`, the forms `ι_(X_(H_t)) σ` of the Hamiltonian vector fields, then for a `C¹` map `u` the
action `cylinderFluxAction σ θ u` is the Hamiltonian action `cylinderAction σ H u` of the path
`u (0, ·)` plus `∫₀¹ H(t, u (1, t)) dt`, which only depends on the far end `u (1, ·)`. -/
theorem cylinderFluxAction_mextDeriv_ofFunction_neg (σ : RoughForm I M ℝ 2) {H : ℝ → M → ℝ}
    (hH : ∀ t, ContMDiff I 𝓘(ℝ, ℝ) 1 (H t)) {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hH₀ : IntervalIntegrable (fun t ↦ H t (u (0, t))) MeasureTheory.volume 0 1)
    (hH₁ : IntervalIntegrable (fun t ↦ H t (u (1, t))) MeasureTheory.volume 0 1) :
    cylinderFluxAction σ (fun t ↦ mextDeriv (RoughForm.ofFunction I fun x ↦ -H t x)) u =
      cylinderAction σ H u + ∫ t in 0..1, H t (u (1, t)) := by
  -- Along each curve `s ↦ u (s, t)` the line integral of `d(-H_t)` is the change of `-H_t`.
  have hftc (t : ℝ) : pathIntegral (mextDeriv (RoughForm.ofFunction I fun x ↦ -H t x))
      (fun s ↦ u (s, t)) 0 1 = H t (u (0, t)) - H t (u (1, t)) := by
    have h := pathIntegral_mextDeriv_ofFunction (hH t).neg
      (hu.comp (contDiff_id.prodMk (contDiff_const (c := t))).contMDiff) 0 1
    simpa only [Function.comp_def, id, neg_sub_neg] using h
  rw [cylinderFluxAction_def, cylinderAction_def]
  simp only [hftc, intervalIntegral.integral_sub hH₀ hH₁]
  ring

section Continuous

variable [IsManifold I 1 M] {σ : RoughForm I M ℝ 2}

/-- **Gluing at the far end.** For a continuous form and `C¹` maps `u` and `v` with
`u (1, ·) = v (0, ·)`, gluing `v` to the far end of `u` subtracts the area of `v` from the action
of `u`. If `u` is a cap whose centre is the base of a sphere `v`, then the glued map is again a cap
of the same loop, and this is the recapping law `A_H(γ, u # v) = A_H(γ, u) - σ(v)`. -/
theorem cylinderAction_rectangleTrans (hσ : IsSmoothForm I 0 σ) (H : ℝ → M → ℝ)
    {u v : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (h : ∀ t, u (1, t) = v (0, t)) :
    cylinderAction σ H (rectangleTrans u v) =
      cylinderAction σ H u - rectangleIntegral σ v (0, 0) (1, 1) := by
  simp only [cylinderAction_def, rectangleTrans_apply_zero,
    rectangleIntegral_rectangleTrans hσ hu hv h]
  ring

/-- **The action along a cylinder.** For a continuous form and `C¹` maps `w` and `v` with
`w (1, ·) = v (0, ·)`, the action of the loop `γ₀ = w (0, ·)` measured against `w # v` exceeds
the action of the loop `γ₁ = w (1, ·)` measured against `v` by minus the area of `w` minus the
change of the Hamiltonian term:
`A_H(γ₀, w # v) - A_H(γ₁, v) = -∫ w^* σ - ∫₀¹ H(t, γ₀(t)) dt + ∫₀¹ H(t, γ₁(t)) dt`. When `v` is a
cap of `γ₁` and `w` a cylinder from `γ₀` to `γ₁`, `w # v` is a cap of `γ₀` and this is the
difference of capped actions. -/
theorem cylinderAction_rectangleTrans_sub (hσ : IsSmoothForm I 0 σ) (H : ℝ → M → ℝ)
    {w v : ℝ × ℝ → M} (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (h : ∀ t, w (1, t) = v (0, t)) :
    cylinderAction σ H (rectangleTrans w v) - cylinderAction σ H v =
      -rectangleIntegral σ w (0, 0) (1, 1) - (∫ t in 0..1, H t (w (0, t))) +
        ∫ t in 0..1, H t (w (1, t)) := by
  simp only [cylinderAction_rectangleTrans hσ H hw hv h, cylinderAction_def, h]
  ring

/-- **Gluing a stationary cylinder.** For a continuous form and a `C¹` map `v` with initial
loop `x = v (0, ·)`, gluing the stationary cylinder `(s, t) ↦ x t` in front of `v` does not change
the action: the stationary cylinder has zero area, and it starts and ends at the same loop. -/
theorem cylinderAction_rectangleTrans_comp_snd (hσ : IsSmoothForm I 0 σ) (H : ℝ → M → ℝ)
    {x : ℝ → M} {v : ℝ × ℝ → M} (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (h : ∀ t, v (0, t) = x t) :
    cylinderAction σ H (rectangleTrans (fun w ↦ x w.2) v) = cylinderAction σ H v := by
  -- `x = v (0, ·)` is `C¹` because `v` is.
  have hx : ContMDiff 𝓘(ℝ) I 1 x := by
    rw [show x = fun t ↦ v (0, t) from funext fun t ↦ (h t).symm]
    exact hv.comp (contDiff_const.prodMk contDiff_id).contMDiff
  -- The stationary cylinder is `x ∘ Prod.snd`, whose area vanishes.
  have h₀ : rectangleIntegral σ (fun w : ℝ × ℝ ↦ x w.2) (0, 0) (1, 1) = 0 :=
    rectangleIntegral_comp_snd σ x _ _
  rw [cylinderAction_rectangleTrans (u := fun w ↦ x w.2) hσ H (hx.comp contDiff_snd.contMDiff) hv
    fun t ↦ (h t).symm, cylinderAction_def, cylinderAction_def, h₀]
  simp only [h]
  ring

/-- **Recapping.** For a continuous form and two `C¹` maps `u` and `v` starting at the same loop,
`u (0, ·) = v (0, ·)`, the action measured against `u` exceeds the one measured against `v` by the
area of the concatenation running backwards through `u` and then forwards through `v`. When `u`
and `v` are caps of the loop, this concatenation is the sphere by which the caps differ. -/
theorem cylinderAction_sub_cylinderAction (hσ : IsSmoothForm I 0 σ) (H : ℝ → M → ℝ)
    {u v : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (h : ∀ t, u (0, t) = v (0, t)) :
    cylinderAction σ H u - cylinderAction σ H v =
      rectangleIntegral σ (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) v) (0, 0) (1, 1) := by
  simp only [cylinderAction_def, rectangleIntegral_rectangleTrans_comp_prodMap_one_sub hσ hu hv h,
    h]
  ring

/-- **The action with a flux term of a rescaled cylinder.** For a continuous two-form `σ`,
one-forms `θ_t` continuous for `t ∈ [0, 1]` and a `C¹` map `u`, the action with a flux term of `u`
restricted to the strip `[s₀, s₁] × [0, 1]` and rescaled to `[0, 1] × [0, 1]` is minus the area of
`u` over the strip minus the time integral of the line integrals of `θ_t` along `s ↦ u (s, t)` from
`s₀` to `s₁`. -/
theorem cylinderFluxAction_comp_prodMap_affine (hσ : IsSmoothForm I 0 σ)
    {θ : ℝ → RoughForm I M ℝ 1} (hθ : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothForm I 0 (θ t))
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (s₀ s₁ : ℝ) :
    cylinderFluxAction σ θ (u ∘ Prod.map (fun s ↦ s₀ + (s₁ - s₀) * s) id) =
      -rectangleIntegral σ u (s₀, 0) (s₁, 1) -
        ∫ t in (0 : ℝ)..1, pathIntegral (θ t) (fun s ↦ u (s, t)) s₀ s₁ := by
  rw [cylinderFluxAction_def, rectangleIntegral_comp_prodMap_affine hσ hu]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  -- Along each curve `s ↦ u (s, t)` the affine reparametrization moves the endpoints `0, 1` to
  -- `s₀, s₁`.
  have h := pathIntegral_comp_of_contDiff (hθ t ht) (γ := fun s ↦ u (s, t))
    (hu.comp (contDiff_id.prodMk (contDiff_const (c := t))).contMDiff)
    (σ := fun s ↦ s₀ + (s₁ - s₀) * s) (by fun_prop) 0 1
  simpa [Function.comp_def] using h

end Continuous

/-- **Homotopy invariance of the seamed action.** Let `σ` be a closed `C¹` two-form and `f` a
differentiable map preserving it, `f^* σ = σ`. The action does not change along a `C²` homotopy
`Φ` of `f`-seamed maps, `Φ ((s, 1), c) = f (Φ ((s, 0), c))`, that fixes the start path
`Φ ((0, t), c)` and either fixes the far end `Φ ((1, t), c)` or keeps it a single point at each
time `c` (the point may move). So seamed cylinders between the same `f`-seamed paths that are
homotopic relative to their ends give the same action. For `f = id` the maps are periodic in `t`,
and this is `TauCeti.cylinderAction_eq_of_homotopy`. -/
theorem cylinderAction_eq_of_seamedHomotopy [IsManifold I 2 M] {σ : RoughForm I M ℝ 2}
    (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0) {f : M → M} (hf : MDifferentiable I I f)
    (hfσ : mpullback I I f σ = σ) (H : ℝ → M → ℝ) {Φ : (ℝ × ℝ) × ℝ → M}
    (hΦ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I 2 Φ)
    (hloop : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, Φ ((0, t), c) = Φ ((0, t), 0))
    (hend : (∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, Φ ((1, t), c) = Φ ((1, t), 0)) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, Φ ((1, t), c) = Φ ((1, 0), c))
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, Φ ((s, 1), c) = f (Φ ((s, 0), c))) :
    cylinderAction σ H (fun z ↦ Φ (z, 1)) = cylinderAction σ H (fun z ↦ Φ (z, 0)) := by
  have hI : [[(0 : ℝ), 1]] = Icc 0 1 := uIcc_of_le zero_le_one
  have hc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- The loop does not move, so the Hamiltonian terms agree.
  have hH : ∫ t in 0..1, H t (Φ ((0, t), 1)) = ∫ t in 0..1, H t (Φ ((0, t), 0)) :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [hloop t (hI ▸ ht) 1 hc1]
  simp only [cylinderAction_def]
  rw [rectangleIntegral_eq_of_seamedHomotopy (a := (0, 0)) (b := (1, 1)) hσ hdσ hf hfσ hΦ
      (.inl fun t ht c hc ↦ hloop t (hI ▸ ht) c hc)
      (hend.imp (fun h t ht c hc ↦ h t (hI ▸ ht) c hc)
        fun h t ht c hc ↦ (h t (hI ▸ ht) c hc).trans (h 1 hc1 c hc).symm)
      (fun s hs c hc ↦ hseam s (hI ▸ hs) c hc), hH]

/-- **Homotopy invariance.** For a closed `C¹` two-form, the action does not change along a `C²`
homotopy `Φ` that fixes the loop `Φ ((0, t), c)`, keeps the far end `Φ ((1, t), c)` a single
point at each time `c` (the point may move), and keeps the maps periodic in `t`. So caps related
by such a homotopy relative to the loop give the same action. -/
theorem cylinderAction_eq_of_homotopy [IsManifold I 2 M] {σ : RoughForm I M ℝ 2}
    (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0) (H : ℝ → M → ℝ)
    {Φ : (ℝ × ℝ) × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I 2 Φ)
    (hloop : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, Φ ((0, t), c) = Φ ((0, t), 0))
    (hcentre : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, Φ ((1, t), c) = Φ ((1, 0), c))
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, Φ ((s, 1), c) = Φ ((s, 0), c)) :
    cylinderAction σ H (fun z ↦ Φ (z, 1)) = cylinderAction σ H (fun z ↦ Φ (z, 0)) :=
  cylinderAction_eq_of_seamedHomotopy hσ hdσ mdifferentiable_id (mpullback_id σ) H hΦ hloop
    (.inr hcentre) hper

namespace SmoothTwoForm

variable [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ} {f : M → M} {γ γ₀ : ℝ → M}
  {u v : ℝ × ℝ → M}

/-- The action measured against an `f`-seamed cylinder from `γ` is
`-∫ u^* σ - ∫₀¹ H(t, γ(t)) dt`. -/
theorem cylinderAction_eq_of_isSmoothSeamedCylinder (hu : IsSmoothSeamedCylinder I f γ γ₀ u) :
    cylinderAction σ.val H u = -rectangleIntegral σ.val u (0, 0) (1, 1) - ∫ t in 0..1, H t (γ t)
        := by
  simp only [cylinderAction_def, hu.apply_zero]

/-- The action measured against a cylinder from `γ` is `-∫ u^* σ - ∫₀¹ H(t, γ(t)) dt`. -/
theorem cylinderAction_eq_of_isSmoothCylinder (hu : IsSmoothCylinder I γ γ₀ u) :
    cylinderAction σ.val H u = -rectangleIntegral σ.val u (0, 0) (1, 1) - ∫ t in 0..1, H t (γ t) :=
  cylinderAction_eq_of_isSmoothSeamedCylinder (isSmoothSeamedCylinder_id_iff.mpr hu)

/-- **Independence of the cap.** If `σ` vanishes on spheres, the action of a loop is the same
measured against any two smooth caps, even if they end at different points. -/
theorem cylinderAction_eq_of_vanishesOnSpheres (hσ : VanishesOnSpheres σ.val) {x y : M}
    (hu : IsSmoothCylinder I γ (fun _ ↦ x) u) (hv : IsSmoothCylinder I γ (fun _ ↦ y) v) :
    cylinderAction σ.val H u = cylinderAction σ.val H v := by
  rw [cylinderAction_eq_of_isSmoothCylinder hu, cylinderAction_eq_of_isSmoothCylinder hv,
    hσ.rectangleIntegral_eq (σ.isSmoothForm.of_le (by simp)) hu hv]

/-- **Independence of the seamed cylinder.** If `σ` vanishes on `f`-seamed tori, the action of an
`f`-seamed path is the same measured against any two smooth `f`-seamed cylinders to the same
reference path. -/
theorem cylinderAction_eq_of_vanishesOnSeamedTori (hT : VanishesOnSeamedTori f σ.val)
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u) (hv : IsSmoothSeamedCylinder I f γ γ₀ v) :
    cylinderAction σ.val H u = cylinderAction σ.val H v := by
  rw [cylinderAction_eq_of_isSmoothSeamedCylinder hu,
    cylinderAction_eq_of_isSmoothSeamedCylinder hv,
    hT.rectangleIntegral_eq (σ.isSmoothForm.of_le (by simp)) hu hv]

/-- **Independence of the cylinder.** If `σ` vanishes on tori, the action of a loop is the same
measured against any two smooth cylinders to the same reference loop. -/
theorem cylinderAction_eq_of_vanishesOnTori (hσ : VanishesOnTori σ.val)
    (hu : IsSmoothCylinder I γ γ₀ u) (hv : IsSmoothCylinder I γ γ₀ v) :
    cylinderAction σ.val H u = cylinderAction σ.val H v :=
  cylinderAction_eq_of_vanishesOnSeamedTori ((vanishesOnSeamedTori_id_iff _).mpr hσ)
    (isSmoothSeamedCylinder_id_iff.mpr hu) (isSmoothSeamedCylinder_id_iff.mpr hv)

open Classical in
/-- The Hamiltonian action of a contractible loop `γ`, measured against a smooth cap of `γ`; it is
`0` when `γ` has no smooth cap. When `σ` vanishes on spheres it does not depend on the cap
(`TauCeti.SmoothTwoForm.contractibleAction_eq`). -/
def contractibleAction (σ : SmoothTwoForm I M) (H : ℝ → M → ℝ) (γ : ℝ → M) : ℝ :=
  if h : ∃ u : ℝ × ℝ → M, ∃ x : M, IsSmoothCylinder I γ (fun _ ↦ x) u then
    cylinderAction σ.val H h.choose
  else 0

/-- If `σ` vanishes on spheres, the action of a contractible loop is its action measured against
any smooth cap. -/
theorem contractibleAction_eq (hσ : VanishesOnSpheres σ.val) {x : M}
    (hu : IsSmoothCylinder I γ (fun _ ↦ x) u) :
    σ.contractibleAction H γ = cylinderAction σ.val H u := by
  have h : ∃ u : ℝ × ℝ → M, ∃ x : M, IsSmoothCylinder I γ (fun _ ↦ x) u := ⟨u, x, hu⟩
  simp only [contractibleAction, h, ↓reduceDIte]
  exact cylinderAction_eq_of_vanishesOnSpheres hσ h.choose_spec.choose_spec hu

/-- The action of a loop with no smooth cap is `0`. -/
@[simp]
theorem contractibleAction_eq_zero_of_not_exists
    (h : ¬∃ u : ℝ × ℝ → M, ∃ x : M, IsSmoothCylinder I γ (fun _ ↦ x) u) :
    σ.contractibleAction H γ = 0 :=
  dite_eq_right h

/-- If `σ` vanishes on spheres, the action of the constant loop at `x` is `-∫₀¹ H(t, x) dt`. -/
@[simp]
theorem contractibleAction_const (hσ : VanishesOnSpheres σ.val) (x : M) :
    σ.contractibleAction H (fun _ ↦ x) = -∫ t in 0..1, H t x := by
  have hc : IsSmoothCylinder I (fun _ ↦ x) (fun _ ↦ x) ((fun _ : ℝ ↦ x) ∘ Prod.fst) :=
    isSmoothSeamedCylinder_id_iff.mp ⟨contMDiff_const, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  rw [contractibleAction_eq hσ hc, cylinderAction_eq_of_isSmoothCylinder hc,
    rectangleIntegral_comp_fst, neg_zero, zero_sub]

/-- **Reversing time negates the action of contractible loops.** If `σ` vanishes on spheres, the
reversed loop `t ↦ γ (1 - t)` has, for the reversed Hamiltonian `(t, x) ↦ -H (1 - t) x`, minus the
action of `γ`: a cap of `γ` run backwards in `t` is a cap of the reversed loop. -/
theorem contractibleAction_comp_one_sub (hσ : VanishesOnSpheres σ.val) :
    σ.contractibleAction (fun t x ↦ -H (1 - t) x) (fun t ↦ γ (1 - t)) =
      -σ.contractibleAction H γ := by
  by_cases h : ∃ u : ℝ × ℝ → M, ∃ x : M, IsSmoothCylinder I γ (fun _ ↦ x) u
  · obtain ⟨u, x, hu⟩ := h
    rw [contractibleAction_eq hσ hu, contractibleAction_eq hσ hu.comp_prodMap_id_one_sub,
      cylinderAction_comp_prodMap_id_one_sub _ _ (hu.contMDiff.mdifferentiable (by simp))]
  · -- reversing a cap of the reversed loop would give a cap of `γ`
    have h' : ¬∃ u : ℝ × ℝ → M, ∃ x : M, IsSmoothCylinder I (fun t ↦ γ (1 - t)) (fun _ ↦ x) u :=
      fun ⟨v, x, hv⟩ ↦ h ⟨_, x, by simpa only [sub_sub_cancel] using hv.comp_prodMap_id_one_sub⟩
    rw [contractibleAction_eq_zero_of_not_exists h, contractibleAction_eq_zero_of_not_exists h',
      neg_zero]

open Classical in
/-- The Hamiltonian action of an `f`-seamed path `γ` relative to the reference `f`-seamed path
`γ₀`, measured against a smooth `f`-seamed cylinder from `γ` to `γ₀`; it is `0` when there is no
such cylinder. When `σ` vanishes on `f`-seamed tori it does not depend on the cylinder
(`TauCeti.SmoothTwoForm.seamedReferenceAction_eq`). For `f = id` it is
`TauCeti.SmoothTwoForm.referenceAction` (`TauCeti.SmoothTwoForm.seamedReferenceAction_id`). -/
def seamedReferenceAction (σ : SmoothTwoForm I M) (f : M → M) (H : ℝ → M → ℝ) (γ₀ γ : ℝ → M) :
    ℝ :=
  if h : ∃ u : ℝ × ℝ → M, IsSmoothSeamedCylinder I f γ γ₀ u then
    cylinderAction σ.val H h.choose
  else 0

/-- If `σ` vanishes on `f`-seamed tori, the action of an `f`-seamed path relative to `γ₀` is its
action measured against any smooth `f`-seamed cylinder to `γ₀`. -/
theorem seamedReferenceAction_eq (hT : VanishesOnSeamedTori f σ.val)
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u) :
    σ.seamedReferenceAction f H γ₀ γ = cylinderAction σ.val H u := by
  have h : ∃ u : ℝ × ℝ → M, IsSmoothSeamedCylinder I f γ γ₀ u := ⟨u, hu⟩
  simp only [seamedReferenceAction, h, ↓reduceDIte]
  exact cylinderAction_eq_of_vanishesOnSeamedTori hT h.choose_spec hu

/-- The action of a path relative to `γ₀` is `0` when there is no smooth `f`-seamed cylinder to
`γ₀`. -/
@[simp]
theorem seamedReferenceAction_eq_zero_of_not_exists
    (h : ¬∃ u : ℝ × ℝ → M, IsSmoothSeamedCylinder I f γ γ₀ u) :
    σ.seamedReferenceAction f H γ₀ γ = 0 :=
  dite_eq_right h

/-- If `σ` vanishes on `f`-seamed tori, a smooth `f`-seamed reference path `γ₀` has action
`-∫₀¹ H(t, γ₀(t)) dt` relative to itself. -/
@[simp]
theorem seamedReferenceAction_self (hT : VanishesOnSeamedTori f σ.val)
    (hγ₀ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ₀) (hseam : γ₀ 1 = f (γ₀ 0)) :
    σ.seamedReferenceAction f H γ₀ γ₀ = -∫ t in 0..1, H t (γ₀ t) := by
  have hc : IsSmoothSeamedCylinder I f γ₀ γ₀ (γ₀ ∘ Prod.snd) :=
    ⟨hγ₀.comp contDiff_snd.contMDiff, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ hseam⟩
  rw [seamedReferenceAction_eq hT hc, cylinderAction_eq_of_isSmoothSeamedCylinder hc,
    rectangleIntegral_comp_snd, neg_zero, zero_sub]

/-- **Reversing time negates the seamed action.** Let `σ` vanish on `f`-seamed tori and let `g` be
inverse to `f`. Reversing time turns an `f`-seamed path `γ` into the `g`-seamed path
`t ↦ γ (1 - t)`, and for the reversed Hamiltonian `(t, x) ↦ -H (1 - t) x` its action relative to
the reversed reference path `t ↦ γ₀ (1 - t)` is minus the action of `γ` relative to `γ₀`. -/
theorem seamedReferenceAction_comp_one_sub {g : M → M} (hT : VanishesOnSeamedTori f σ.val)
    (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    σ.seamedReferenceAction g (fun t x ↦ -H (1 - t) x) (fun t ↦ γ₀ (1 - t))
        (fun t ↦ γ (1 - t)) = -σ.seamedReferenceAction f H γ₀ γ := by
  by_cases h : ∃ u, IsSmoothSeamedCylinder I f γ γ₀ u
  · obtain ⟨u, hu⟩ := h
    rw [seamedReferenceAction_eq hT hu,
      seamedReferenceAction_eq (hT.of_rightInverse hfg) (hu.comp_prodMap_id_one_sub hgf),
      cylinderAction_comp_prodMap_id_one_sub _ _ (hu.contMDiff.mdifferentiable (by simp))]
  · -- reversing a `g`-seamed cylinder between the reversed paths would give an `f`-seamed
    -- cylinder from `γ` to `γ₀`
    have h' : ¬∃ v, IsSmoothSeamedCylinder I g (fun t ↦ γ (1 - t)) (fun t ↦ γ₀ (1 - t)) v :=
      fun ⟨v, hv⟩ ↦ h ⟨_, by simpa only [sub_sub_cancel] using hv.comp_prodMap_id_one_sub hfg⟩
    rw [seamedReferenceAction_eq_zero_of_not_exists h,
      seamedReferenceAction_eq_zero_of_not_exists h', neg_zero]

/-- The Hamiltonian action of a loop `γ` relative to the reference loop `γ₀`, measured against a
smooth cylinder from `γ` to `γ₀`; it is `0` when there is no such cylinder. This is the seamed
action `TauCeti.SmoothTwoForm.seamedReferenceAction` for `f = id`. When `σ` vanishes on tori it
does not depend on the cylinder (`TauCeti.SmoothTwoForm.referenceAction_eq`). -/
def referenceAction (σ : SmoothTwoForm I M) (H : ℝ → M → ℝ) (γ₀ γ : ℝ → M) : ℝ :=
  σ.seamedReferenceAction id H γ₀ γ

/-- **The seamed action for the identity is the action relative to a reference loop.** -/
@[simp]
theorem seamedReferenceAction_id :
    σ.seamedReferenceAction id H γ₀ γ = σ.referenceAction H γ₀ γ :=
  (rfl)

/-- The action of a loop relative to `γ₀` is `0` when there is no smooth cylinder to `γ₀`. -/
@[simp]
theorem referenceAction_eq_zero_of_not_exists (h : ¬∃ u : ℝ × ℝ → M, IsSmoothCylinder I γ γ₀ u) :
    σ.referenceAction H γ₀ γ = 0 :=
  seamedReferenceAction_eq_zero_of_not_exists <| by
    simpa only [isSmoothSeamedCylinder_id_iff] using h

/-- If `σ` vanishes on tori, the action of a loop relative to `γ₀` is its action measured against
any smooth cylinder to `γ₀`. -/
theorem referenceAction_eq (hσ : VanishesOnTori σ.val) (hu : IsSmoothCylinder I γ γ₀ u) :
    σ.referenceAction H γ₀ γ = cylinderAction σ.val H u := by
  rw [← seamedReferenceAction_id]
  exact seamedReferenceAction_eq ((vanishesOnSeamedTori_id_iff _).mpr hσ)
    (isSmoothSeamedCylinder_id_iff.mpr hu)

/-- If `σ` vanishes on tori, a smooth reference loop `γ₀` with `γ₀ 1 = γ₀ 0` has action
`-∫₀¹ H(t, γ₀(t)) dt` relative to itself. -/
@[simp]
theorem referenceAction_self (hσ : VanishesOnTori σ.val) (hγ₀ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ₀)
    (hper : γ₀ 1 = γ₀ 0) : σ.referenceAction H γ₀ γ₀ = -∫ t in 0..1, H t (γ₀ t) := by
  rw [← seamedReferenceAction_id]
  exact seamedReferenceAction_self ((vanishesOnSeamedTori_id_iff _).mpr hσ) hγ₀ hper

/-- **Reversing time negates the action relative to a reference loop.** If `σ` vanishes on tori,
the reversed loop `t ↦ γ (1 - t)` has, for the reversed Hamiltonian `(t, x) ↦ -H (1 - t) x` and
relative to the reversed reference loop, minus the action of `γ` relative to `γ₀`. -/
theorem referenceAction_comp_one_sub (hσ : VanishesOnTori σ.val) :
    σ.referenceAction (fun t x ↦ -H (1 - t) x) (fun t ↦ γ₀ (1 - t)) (fun t ↦ γ (1 - t)) =
      -σ.referenceAction H γ₀ γ :=
  seamedReferenceAction_comp_one_sub ((vanishesOnSeamedTori_id_iff _).mpr hσ) (fun _ ↦ rfl)
    fun _ ↦ rfl

end SmoothTwoForm

end TauCeti
