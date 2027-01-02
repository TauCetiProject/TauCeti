/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Exact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder

/-!
# The action functional on contractible loops of a weakly exact manifold

Loops in a manifold `M` are `1`-periodic maps `γ : ℝ → M`. A **cylinder** from a loop `γ₀` to a
loop `γ₁` (`TauCeti.IsLoopCylinder`) is a `C²` map `w : ℝ × ℝ → M`, `1`-periodic in its second
coordinate `t`, with `w (0, ·) = γ₀` and `w (1, ·) = γ₁`. Cylinders compose
(`TauCeti.IsLoopCylinder.trans`, by `TauCeti.rectangleTrans`), are concatenated loopwise
(`TauCeti.IsLoopCylinder.loopwiseTrans`, by `TauCeti.loopwiseTrans`) and reverse
(`TauCeti.IsLoopCylinder.symm`), and their images under `C²` maps are cylinders
(`TauCeti.IsLoopCylinder.comp`). A **cap** of `γ` (`TauCeti.IsCap`) is a cylinder from `γ` to a
constant loop: a disc bounding `γ`, with the centre of the disc at `s = 1`; images of caps under
`C²` maps are caps (`TauCeti.IsCap.comp`), and reflecting a cap of `γ` in `t` gives a cap of the
reversed loop `t ↦ γ (-t)` (`TauCeti.IsCap.comp_prodMap_id_one_sub`). A `C²` map of period one in
`t` sweeps out a cylinder between any two of its loops (`TauCeti.isLoopCylinder_comp_prodMap`), so
if one of its loops has a cap, every loop does (`TauCeti.exists_isCap_of_exists_isCap`); the same
holds for the loops `s > a` of a map that is `C²` only on a half-cylinder `s > a`
(`TauCeti.exists_isCap_of_contMDiffOn`). Every `C²` map of the
plane, read in polar coordinates on the closed unit disc, caps its boundary loop
(`TauCeti.isLoopCylinder_comp_polar`). A cylinder between two constant loops is a **sphere**.

The integral `∫ w^* φ` of a two-form `φ` over a cylinder is `TauCeti.rectangleIntegral φ w (0, 0)
(1, 1)`, oriented by the coordinates `(s, t)`.

For an arbitrary two-form `ω` and a time-dependent Hamiltonian `H : ℝ → M → ℝ`, the **action of
the capped loop** `(γ, u)`, where `u` is a cap of `γ = u (0, ·)`, is

`A_H(γ, u) = ∫ u^* ω - ∫₀¹ H(t, γ(t)) dt`,

the action `TauCeti.cylinderAction ω H u` of `γ` measured against `u`. Its gluing, recapping and
homotopy laws are proved in `TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic`; in general it
depends on the cap.

The form `φ` is **weakly exact**
(`TauCeti.IsWeaklyExact`) when its integral over every sphere vanishes. Gluing two caps of the
same loop along the loop gives a sphere, so for a continuous weakly exact form all caps of a loop
have the same integral (`TauCeti.IsWeaklyExact.rectangleIntegral_eq_of_isCap`). This common value
is the **cap area** `TauCeti.capArea φ γ`, and gluing a cylinder to a cap shows that the cap areas
of two loops joined by a cylinder `w` differ by `∫ w^* φ`
(`TauCeti.IsWeaklyExact.capArea_eq_rectangleIntegral_add`). Exact forms are weakly exact
(`TauCeti.isWeaklyExact_mextDeriv`), by Green's formula, and the cap area of `γ` for `dα` is
`-∫_γ α` (`TauCeti.capArea_mextDeriv`). Weak exactness is natural: its pullback along a `C²` map
is weakly exact (`TauCeti.IsWeaklyExact.mpullback`).

For a weakly exact two-form `ω`, the **action** of a loop `γ` admitting a cap `u` is

`A_H(γ) = ∫ u^* ω - ∫₀¹ H(t, γ(t)) dt`

(`TauCeti.contractibleLoopAction`), with `u` running from `γ` to the constant loop. It is the
capped action for any cap (`TauCeti.IsWeaklyExact.contractibleLoopAction_eq`); conversely, a
continuous form is weakly exact exactly when the capped action never depends on the cap
(`TauCeti.isWeaklyExact_iff_forall_cylinderAction_eq`). Along a cylinder `w`
from `γ₀` to `γ₁` it changes by the area of `w` and the Hamiltonian terms
(`TauCeti.IsWeaklyExact.contractibleLoopAction_sub`); this is how the energy of a Floer cylinder
is identified with the action difference of its ends. A constant loop at `x` has cap area `0` and
action `-∫₀¹ H(t, x) dt` (`TauCeti.IsWeaklyExact.contractibleLoopAction_const`), which is
`-H₀(x)` for an autonomous Hamiltonian `H₀`
(`TauCeti.IsWeaklyExact.contractibleLoopAction_const_autonomous`). For an exact form `ω = dλ` it is
`A_H(γ) = -∫_γ λ - ∫₀¹ H(t, γ(t)) dt`, the action `TauCeti.exactLoopAction` of `γ`, which is
defined for every loop (`TauCeti.contractibleLoopAction_mextDeriv`). These signs
are chosen so that, with the convention `ι_{X_H} ω = dH` for Hamiltonian vector fields, the first
variation of the action is `dA_H(γ) ξ = ∫₀¹ ω(γ' - X_H(γ), ξ) dt`, whose zeros for a
nondegenerate `ω` are the `1`-periodic orbits of `X_H`; this variational formula and the
characterization of the critical loops are proved in
`TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation`.

Weak exactness is the area half of symplectic asphericity, which also asks the first Chern class
to vanish on spheres; the area condition alone is what the action functional needs. The spheres
here are `C²` maps of the square collapsing the sides `s = 0` and `s = 1` to points and identifying
`t = 0` with `t = 1`; every smooth map from the round sphere gives such a map by composing with a
smooth degree-one map of the square onto the sphere. Similarly a loop is in the domain of the
action exactly when it has a `C²` cap.

## Main definitions

* `TauCeti.IsLoopCylinder`: a `C²` cylinder between two loops.
* `TauCeti.IsCap`: a `C²` cap of a loop.
* `TauCeti.IsWeaklyExact`: a two-form whose integral over every sphere vanishes.
* `TauCeti.capArea`: the integral of a two-form over a cap of a loop.
* `TauCeti.contractibleLoopAction`: the Hamiltonian action of a loop through its cap area,
  independent of the cap for a continuous weakly exact form.

## Main results

* `TauCeti.isWeaklyExact_iff_forall_cylinderAction_eq`: weak exactness is independence of the
  capped action from the cap.
* `TauCeti.IsWeaklyExact.rectangleIntegral_eq_of_isCap`: for a weakly exact form, all caps of a
  loop have the same area.
* `TauCeti.IsWeaklyExact.rectangleIntegral_mpullback_eq_of_isCap`: doubling a disc; for a weakly
  exact `ψ`, a cap of `γ` has the same `f^* ψ`-integral as any cap of `f ∘ γ` has `ψ`-integral.
* `TauCeti.IsWeaklyExact.capArea_eq_rectangleIntegral_add`: the cap areas of the two ends of a
  cylinder differ by the area of the cylinder.
* `TauCeti.isWeaklyExact_mextDeriv`, `TauCeti.capArea_mextDeriv`: exact forms are weakly exact,
  and the cap area for `dα` is minus the line integral of `α`.
* `TauCeti.IsWeaklyExact.mpullback`: the pullback of a weakly exact form is weakly exact.
* `TauCeti.IsWeaklyExact.contractibleLoopAction_sub`: the action difference along a cylinder.

## References

* H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Chapter 3 (the action functional on loops and its critical points).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  the chapter on Floer homology (the symplectic action of contractible loops).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the symplectic action of contractible loops, with the sign
  convention used here).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2.
-/

public section

noncomputable section

open scoped Manifold Interval Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Cylinders and caps -/

variable (I) in
/-- A **cylinder** from the loop `γ₀` to the loop `γ₁`: a `C²` map `w : ℝ × ℝ → M` that is
`1`-periodic in its second coordinate, with `w (0, ·) = γ₀` and `w (1, ·) = γ₁`. -/
structure IsLoopCylinder (w : ℝ × ℝ → M) (γ₀ γ₁ : ℝ → M) : Prop where
  /-- A cylinder is `C²`. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 w
  /-- A cylinder is `1`-periodic in its second coordinate. -/
  apply_add_one : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z
  /-- A cylinder starts at `γ₀`. -/
  apply_zero : ∀ t, w (0, t) = γ₀ t
  /-- A cylinder ends at `γ₁`. -/
  apply_one : ∀ t, w (1, t) = γ₁ t

variable (I) in
/-- A **cap** of the loop `γ`: a cylinder from `γ` to a constant loop, that is a disc bounding
`γ` with its centre at `s = 1`. -/
def IsCap (u : ℝ × ℝ → M) (γ : ℝ → M) : Prop :=
  ∃ x, IsLoopCylinder I u γ fun _ ↦ x

theorem isCap_iff {u : ℝ × ℝ → M} {γ : ℝ → M} :
    IsCap I u γ ↔ ∃ x, IsLoopCylinder I u γ fun _ ↦ x :=
  Iff.rfl

/-- The constant map at `x` is a cylinder from the constant loop at `x` to itself. -/
theorem isLoopCylinder_const (x : M) :
    IsLoopCylinder I (fun _ ↦ x) (fun _ ↦ x) (fun _ ↦ x) where
  contMDiff := contMDiff_const
  apply_add_one _ := rfl
  apply_zero _ := rfl
  apply_one _ := rfl

namespace IsLoopCylinder

variable {w w₁ w₂ : ℝ × ℝ → M} {γ₀ γ₁ γ₂ : ℝ → M}

/-- A cylinder ending at a constant loop is a cap of its initial loop. -/
theorem isCap {x : M} (hw : IsLoopCylinder I w γ₀ fun _ ↦ x) : IsCap I w γ₀ :=
  ⟨x, hw⟩

/-- The initial loop of a cylinder is `1`-periodic. -/
theorem periodic_left (hw : IsLoopCylinder I w γ₀ γ₁) : Function.Periodic γ₀ 1 := fun t ↦ by
  rw [← hw.apply_zero, ← hw.apply_zero]
  exact hw.apply_add_one (0, t)

/-- The initial loop of a cylinder is `C²`. -/
theorem contMDiff_left (hw : IsLoopCylinder I w γ₀ γ₁) : ContMDiff 𝓘(ℝ) I 2 γ₀ := by
  have h : γ₀ = w ∘ fun t ↦ (0, t) := funext fun t ↦ (hw.apply_zero t).symm
  rw [h]
  exact hw.contMDiff.comp (contDiff_const.prodMk contDiff_id).contMDiff

/-- The concatenation of a cylinder from `γ₀` to `γ₁` and a cylinder from `γ₁` to `γ₂` is a
cylinder from `γ₀` to `γ₂`. -/
theorem trans (hw₁ : IsLoopCylinder I w₁ γ₀ γ₁) (hw₂ : IsLoopCylinder I w₂ γ₁ γ₂) :
    IsLoopCylinder I (rectangleTrans w₁ w₂) γ₀ γ₂ where
  contMDiff := contMDiff_rectangleTrans (n := 2) hw₁.contMDiff hw₂.contMDiff
    fun t ↦ (hw₁.apply_one t).trans (hw₂.apply_zero t).symm
  apply_add_one := rectangleTrans_apply_add_snd hw₁.apply_add_one hw₂.apply_add_one
  apply_zero t := by rw [rectangleTrans_apply_zero, hw₁.apply_zero]
  apply_one t := by rw [rectangleTrans_apply_one, hw₂.apply_one]

/-- The loopwise concatenation of a cylinder from `γ₀` to `γ₁` and a cylinder from `γ₀'` to `γ₁'`,
each ending in `t` where the other starts, is a cylinder from the loopwise concatenation of `γ₀`
and `γ₀'` to that of `γ₁` and `γ₁'`. -/
theorem loopwiseTrans {w₁ w₂ : ℝ × ℝ → M} {γ₀ γ₁ γ₀' γ₁' : ℝ → M}
    (hw₁ : IsLoopCylinder I w₁ γ₀ γ₁) (hw₂ : IsLoopCylinder I w₂ γ₀' γ₁')
    (h₁ : ∀ s, w₁ (s, 1) = w₂ (s, 0)) (h₂ : ∀ s, w₂ (s, 1) = w₁ (s, 0)) :
    IsLoopCylinder I (TauCeti.loopwiseTrans w₁ w₂)
      (fun t ↦ TauCeti.loopwiseTrans (fun z ↦ γ₀ z.2) (fun z ↦ γ₀' z.2) (0, t))
      (fun t ↦ TauCeti.loopwiseTrans (fun z ↦ γ₁ z.2) (fun z ↦ γ₁' z.2) (0, t)) where
  contMDiff := contMDiff_loopwiseTrans hw₁.contMDiff hw₂.contMDiff h₁ h₂
  apply_add_one z := loopwiseTrans_apply_add_one w₁ w₂ z.1 z.2
  apply_zero _ := loopwiseTrans_congr (fun r _ ↦ hw₁.apply_zero r) (fun r _ ↦ hw₂.apply_zero r)
  apply_one _ := loopwiseTrans_congr (fun r _ ↦ hw₁.apply_one r) (fun r _ ↦ hw₂.apply_one r)

/-- Reversing the first coordinate of a cylinder from `γ₀` to `γ₁` gives a cylinder from `γ₁` to
`γ₀`. -/
theorem symm (hw : IsLoopCylinder I w γ₀ γ₁) :
    IsLoopCylinder I (w ∘ Prod.map (fun s ↦ 1 - s) id) γ₁ γ₀ where
  contMDiff := hw.contMDiff.comp ((contDiff_const.sub contDiff_id).prodMap contDiff_id).contMDiff
  apply_add_one z := hw.apply_add_one (1 - z.1, z.2)
  apply_zero t := by simp [hw.apply_one]
  apply_one t := by simp [hw.apply_zero]

/-- Reversing the second coordinate of a cylinder from `γ₀` to `γ₁` gives a cylinder from the
reversed loop `t ↦ γ₀ (1 - t)` to the reversed loop `t ↦ γ₁ (1 - t)`. -/
theorem comp_prodMap_id_one_sub (hw : IsLoopCylinder I w γ₀ γ₁) :
    IsLoopCylinder I (w ∘ Prod.map id (fun t ↦ 1 - t)) (fun t ↦ γ₀ (1 - t))
      (fun t ↦ γ₁ (1 - t)) where
  contMDiff := hw.contMDiff.comp (contDiff_id.prodMap (contDiff_const.sub contDiff_id)).contMDiff
  apply_add_one z := by
    obtain ⟨s, t⟩ := z
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [show 1 - (t + 1) = -t by ring, ← neg_add_eq_sub, hw.apply_add_one (s, -t)]
  apply_zero t := by simp [hw.apply_zero]
  apply_one t := by simp [hw.apply_one]

/-- The image of a cylinder from `γ₀` to `γ₁` under a `C²` map `f` is a cylinder from `f ∘ γ₀` to
`f ∘ γ₁`. -/
theorem comp {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    (hw : IsLoopCylinder I w γ₀ γ₁) {f : M → M'} (hf : ContMDiff I I' 2 f) :
    IsLoopCylinder I' (f ∘ w) (f ∘ γ₀) (f ∘ γ₁) where
  contMDiff := hf.comp hw.contMDiff
  apply_add_one z := congrArg f (hw.apply_add_one z)
  apply_zero t := congrArg f (hw.apply_zero t)
  apply_one t := congrArg f (hw.apply_one t)

/-- Rotating a cylinder from `γ₀` to `γ₁` in its circle coordinate, `z ↦ w (z + (0, θ))`, gives a
cylinder from the rotated loop `t ↦ γ₀ (t + θ)` to the rotated loop `t ↦ γ₁ (t + θ)`. -/
theorem comp_add_snd (hw : IsLoopCylinder I w γ₀ γ₁) (θ : ℝ) :
    IsLoopCylinder I (fun z ↦ w (z + (0, θ))) (fun t ↦ γ₀ (t + θ)) (fun t ↦ γ₁ (t + θ)) where
  contMDiff := hw.contMDiff.comp (contDiff_id.add contDiff_const).contMDiff
  apply_add_one := fun ⟨s, t⟩ ↦ by
    simpa only [Prod.mk_add_mk, add_zero, add_right_comm t 1 θ] using hw.apply_add_one (s, t + θ)
  apply_zero t := by simpa only [Prod.mk_add_mk, add_zero] using hw.apply_zero (t + θ)
  apply_one t := by simpa only [Prod.mk_add_mk, add_zero] using hw.apply_one (t + θ)

end IsLoopCylinder

namespace IsCap

variable {u : ℝ × ℝ → M} {γ : ℝ → M}

/-- A cap is `C²`. -/
theorem contMDiff (hu : IsCap I u γ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u := by
  obtain ⟨_, hu⟩ := hu
  exact hu.contMDiff

/-- The image of a cap of `γ` under a `C²` map `f` is a cap of `f ∘ γ`. -/
theorem comp {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    (hu : IsCap I u γ) {f : M → M'} (hf : ContMDiff I I' 2 f) : IsCap I' (f ∘ u) (f ∘ γ) := by
  obtain ⟨_, hu⟩ := hu
  exact (hu.comp hf).isCap

/-- The reflection `(s, t) ↦ u (s, 1 - t)` of a cap of `γ` is a cap of the reversed loop
`t ↦ γ (-t)`. -/
theorem comp_prodMap_id_one_sub (hu : IsCap I u γ) :
    IsCap I (u ∘ Prod.map id fun t ↦ 1 - t) fun t ↦ γ (-t) := by
  obtain ⟨x, hx⟩ := isCap_iff.1 hu
  have hγ : (fun t ↦ γ (1 - t)) = fun t ↦ γ (-t) := funext fun t ↦ by
    rw [← hx.periodic_left (-t), neg_add_eq_sub]
  exact hγ ▸ hx.comp_prodMap_id_one_sub.isCap

end IsCap

/-- A `C²` map `w`, `1`-periodic in its second coordinate, sweeps out a cylinder from its loop
`w (s, ·)` to its loop `w (s₀, ·)`: its restriction to `[s, s₀] × ℝ`, reparametrized affinely
over `[0, 1] × ℝ`. -/
theorem isLoopCylinder_comp_prodMap {w : ℝ × ℝ → M} (hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 w)
    (hper : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) (s s₀ : ℝ) :
    IsLoopCylinder I (w ∘ Prod.map (fun σ ↦ s + (s₀ - s) * σ) id) (fun t ↦ w (s, t))
      (fun t ↦ w (s₀, t)) where
  contMDiff := hwc.comp (contMDiff_prodMap_affine s s₀)
  apply_add_one z := hper (s + (s₀ - s) * z.1, z.2)
  apply_zero t := by simp
  apply_one t := by simp

/-- If one loop of a `C²` variation `w` through loops has a cap, then every loop does: the
variation sweeps out a cylinder from any of its loops to the capped one. -/
theorem exists_isCap_of_exists_isCap {w : ℝ × ℝ → M} (hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 w)
    (hper : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) (hcap : ∃ s₀ u, IsCap I u fun t ↦ w (s₀, t))
    (s : ℝ) : ∃ u, IsCap I u fun t ↦ w (s, t) := by
  obtain ⟨s₀, u, hu⟩ := hcap
  obtain ⟨x, hu⟩ := isCap_iff.1 hu
  exact ⟨_, ((isLoopCylinder_comp_prodMap hwc hper s s₀).trans hu).isCap⟩

/-- If one loop `u(s₀, ·)`, `s₀ > a`, of a `C²` map on the half-cylinder `s > a` of period one in
`t` has a cap, then so does every loop `u(s, ·)` with `s > a`: the map agrees beyond a level below
`s` and `s₀` with a `C²` map on the whole cylinder
(`TauCeti.exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod`). -/
theorem exists_isCap_of_contMDiffOn {u : ℝ × ℝ → M} {a : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Set.Ioi a ×ˢ Set.univ))
    (hper : ∀ s t, u (s, t + 1) = u (s, t)) (hcap : ∃ s₀ > a, ∃ w, IsCap I w fun t ↦ u (s₀, t))
    {s : ℝ} (hs : a < s) : ∃ w, IsCap I w fun t ↦ u (s, t) := by
  obtain ⟨s₀, hs₀, w, hw⟩ := hcap
  obtain ⟨m, ham, hm⟩ := exists_between (lt_min hs hs₀)
  obtain ⟨u', hu', hper', h⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod ham hu hper
  have hloop {r : ℝ} (hr : min s s₀ ≤ r) : (fun t ↦ u' (r, t)) = fun t ↦ u (r, t) :=
    funext fun t ↦ h (r, t) (hm.trans_le hr)
  rw [← hloop (min_le_left _ _)]
  exact exists_isCap_of_exists_isCap hu' (fun z ↦ hper' z.1 z.2)
    ⟨s₀, w, by rwa [hloop (min_le_right _ _)]⟩ s

open Real in
/-- **Every disc is a cap of its boundary loop.** For a `C²` map `u` of the plane, the map
`(s, t) ↦ u ((1 - s) cos 2πt, (1 - s) sin 2πt)`, which runs over the closed unit disc in polar
coordinates, is a cylinder from the boundary loop `t ↦ u (cos 2πt, sin 2πt)` to the constant loop
at the centre `u 0`; in particular it is a cap of the boundary loop. -/
theorem isLoopCylinder_comp_polar {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) :
    IsLoopCylinder I (fun z ↦ u ((1 - z.1) * cos (2 * π * z.2), (1 - z.1) * sin (2 * π * z.2)))
      (fun t ↦ u (cos (2 * π * t), sin (2 * π * t))) fun _ ↦ u 0 where
  contMDiff := hu.comp (by fun_prop : ContDiff ℝ 2 fun z : ℝ × ℝ ↦
    ((1 - z.1) * cos (2 * π * z.2), (1 - z.1) * sin (2 * π * z.2))).contMDiff
  apply_add_one z := by simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  apply_zero t := by simp
  apply_one t := by simp [← Prod.mk_zero_zero]

/-! ### Weakly exact forms and the cap area -/

/-- A two-form is **weakly exact** when its integral over every sphere, a cylinder between two
constant loops, vanishes. For a symplectic form this is the condition that `ω` vanishes on
`π₂(M)`, the area half of symplectic asphericity. -/
def IsWeaklyExact (φ : RoughForm I M F 2) : Prop :=
  ∀ ⦃w : ℝ × ℝ → M⦄ ⦃x y : M⦄, IsLoopCylinder I w (fun _ ↦ x) (fun _ ↦ y) →
    rectangleIntegral φ w (0, 0) (1, 1) = 0

theorem isWeaklyExact_iff {φ : RoughForm I M F 2} :
    IsWeaklyExact φ ↔ ∀ ⦃w : ℝ × ℝ → M⦄ ⦃x y : M⦄,
      IsLoopCylinder I w (fun _ ↦ x) (fun _ ↦ y) → rectangleIntegral φ w (0, 0) (1, 1) = 0 :=
  Iff.rfl

/-- **Weak exactness is natural**: the pullback of a weakly exact form along a `C²` map is weakly
exact, since the image of a sphere is a sphere. -/
theorem IsWeaklyExact.mpullback {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {φ : RoughForm I' M' F 2} (hφ : IsWeaklyExact φ) {f : M → M'}
    (hf : ContMDiff I I' 2 f) : IsWeaklyExact (TauCeti.mpullback I I' f φ) := by
  intro w x y hw
  rw [rectangleIntegral_mpullback φ (fun z _ ↦ hf.mdifferentiable two_ne_zero (w z))
    (fun z _ ↦ hw.contMDiff.mdifferentiable two_ne_zero z)]
  exact hφ (hw.comp hf)

open Classical in
/-- The **cap area** of a loop `γ` for a two-form `φ`: the integral of `φ` over a cap of `γ`,
oriented from `γ` to the centre of the cap, or `0` when `γ` has no cap. For a continuous weakly
exact form it does not depend on the choice of cap
(`TauCeti.IsWeaklyExact.capArea_eq`). -/
def capArea (φ : RoughForm I M F 2) (γ : ℝ → M) : F :=
  if h : ∃ u, IsCap I u γ then rectangleIntegral φ h.choose (0, 0) (1, 1) else 0

/-- The cap area of a loop without a cap is `0`. -/
theorem capArea_of_not_exists_isCap {φ : RoughForm I M F 2} {γ : ℝ → M}
    (h : ¬∃ u, IsCap I u γ) : capArea φ γ = 0 :=
  dite_eq_right h

section Continuous

variable [IsManifold I 1 M] {φ : RoughForm I M F 2}

/-- **Independence of the cap.** For a continuous weakly exact form, any two caps of the same loop
have the same integral: gluing them along the loop gives a sphere. -/
theorem IsWeaklyExact.rectangleIntegral_eq_of_isCap (hφ : IsSmoothForm I 0 φ)
    (hw : IsWeaklyExact φ) {u v : ℝ × ℝ → M} {γ : ℝ → M} (hu : IsCap I u γ)
    (hv : IsCap I v γ) :
    rectangleIntegral φ u (0, 0) (1, 1) = rectangleIntegral φ v (0, 0) (1, 1) := by
  obtain ⟨x, hu⟩ := hu
  obtain ⟨y, hv⟩ := hv
  have hsphere := hw (hu.symm.trans hv)
  rw [rectangleIntegral_rectangleTrans_comp_prodMap_one_sub hφ (hu.contMDiff.of_le one_le_two)
    (hv.contMDiff.of_le one_le_two) fun t ↦ (hu.apply_zero t).trans (hv.apply_zero t).symm,
    sub_eq_zero] at hsphere
  exact hsphere.symm

omit [IsManifold I 1 M] in
/-- **Doubling a disc.** Let `ψ` be a continuous weakly exact form on `N` and `f : M → N` a `C²`
map. For a cap `u₁` of a loop `γ` in `M` and a cap `u₂` of its image `f ∘ γ`, the integral of the
pullback `f^* ψ` over `u₁` equals the integral of `ψ` over `u₂`: the discs `f ∘ u₁` and `u₂` cap
the same loop of `N`, and glued along it they form a sphere. -/
theorem IsWeaklyExact.rectangleIntegral_mpullback_eq_of_isCap {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {ψ : RoughForm J N F 2}
    (hψ : IsSmoothForm J 0 ψ) (hw : IsWeaklyExact ψ) {f : M → N} (hf : ContMDiff I J 2 f)
    {u₁ : ℝ × ℝ → M} {γ : ℝ → M} (hu₁ : IsCap I u₁ γ) {u₂ : ℝ × ℝ → N}
    (hu₂ : IsCap J u₂ (f ∘ γ)) :
    rectangleIntegral (TauCeti.mpullback I J f ψ) u₁ (0, 0) (1, 1) =
      rectangleIntegral ψ u₂ (0, 0) (1, 1) := by
  rw [rectangleIntegral_mpullback ψ (fun z _ ↦ hf.mdifferentiable two_ne_zero (u₁ z))
    fun z _ ↦ hu₁.contMDiff.mdifferentiable two_ne_zero z]
  exact hw.rectangleIntegral_eq_of_isCap hψ (hu₁.comp hf) hu₂

/-- For a continuous weakly exact form, the cap area of a loop is the integral over any of its
caps. -/
theorem IsWeaklyExact.capArea_eq (hφ : IsSmoothForm I 0 φ) (hw : IsWeaklyExact φ)
    {u : ℝ × ℝ → M} {γ : ℝ → M} (hu : IsCap I u γ) :
    capArea φ γ = rectangleIntegral φ u (0, 0) (1, 1) := by
  have h : ∃ u, IsCap I u γ := ⟨u, hu⟩
  rw [capArea, dite_eq_left h]
  exact hw.rectangleIntegral_eq_of_isCap hφ h.choose_spec hu

/-- **The cap area along a cylinder.** For a continuous weakly exact form and a cylinder `w` from
`γ₀` to a loop `γ₁` with a cap, the cap area of `γ₀` is the area of `w` plus the cap area of `γ₁`.
The loop `γ₀` has a cap, obtained by gluing `w` to a cap of `γ₁` (`TauCeti.IsLoopCylinder.trans`).
-/
theorem IsWeaklyExact.capArea_eq_rectangleIntegral_add (hφ : IsSmoothForm I 0 φ)
    (hw : IsWeaklyExact φ) {w v : ℝ × ℝ → M} {γ₀ γ₁ : ℝ → M} (hwc : IsLoopCylinder I w γ₀ γ₁)
    (hv : IsCap I v γ₁) :
    capArea φ γ₀ = rectangleIntegral φ w (0, 0) (1, 1) + capArea φ γ₁ := by
  obtain ⟨x, hv'⟩ := hv
  rw [hw.capArea_eq hφ (hwc.trans hv').isCap, hw.capArea_eq hφ hv'.isCap,
    rectangleIntegral_rectangleTrans hφ (hwc.contMDiff.of_le one_le_two)
      (hv'.contMDiff.of_le one_le_two) fun t ↦ (hwc.apply_one t).trans (hv'.apply_zero t).symm]

omit [IsManifold I 1 M] in
/-- For a weakly exact form, a constant loop has cap area `0`: any cap of it is a sphere. -/
@[simp]
theorem IsWeaklyExact.capArea_const (hw : IsWeaklyExact φ) (x : M) :
    capArea φ (fun _ ↦ x) = 0 := by
  by_cases h : ∃ u, IsCap I u (fun _ ↦ x)
  · obtain ⟨y, hy⟩ := h.choose_spec
    rw [capArea, dite_eq_left h]
    exact hw hy
  · exact capArea_of_not_exists_isCap h

end Continuous

section Exact

variable [IsManifold I 2 M] {α : RoughForm I M F 1}

/-- The integral of an exact form `dα` over a cylinder from `γ₀` to `γ₁` is the difference of the
line integrals of `α` along `γ₁` and `γ₀`, by Green's formula: the contributions of the two sides
`t = 0` and `t = 1` cancel by periodicity. -/
theorem IsLoopCylinder.rectangleIntegral_mextDeriv (hα : IsSmoothForm I 1 α)
    {w : ℝ × ℝ → M} {γ₀ γ₁ : ℝ → M} (hw : IsLoopCylinder I w γ₀ γ₁) :
    rectangleIntegral (mextDeriv α) w (0, 0) (1, 1) =
      pathIntegral α γ₁ 0 1 - pathIntegral α γ₀ 0 1 := by
  have hper : (fun s ↦ w (s, 1)) = fun s ↦ w (s, 0) :=
    funext fun s ↦ by simpa using hw.apply_add_one (s, 0)
  have h₀ : (fun t ↦ w (0, t)) = γ₀ := funext hw.apply_zero
  have h₁ : (fun t ↦ w (1, t)) = γ₁ := funext hw.apply_one
  rw [TauCeti.rectangleIntegral_mextDeriv hα hw.contMDiff, hper, h₀, h₁, sub_self, sub_zero]

/-- **Exact forms are weakly exact.** -/
theorem isWeaklyExact_mextDeriv (hα : IsSmoothForm I 1 α) : IsWeaklyExact (mextDeriv α) :=
  fun _ _ _ hw ↦ by simp [hw.rectangleIntegral_mextDeriv hα]

/-- The cap area of a loop `γ` for an exact form `dα` is minus the line integral of `α` along
`γ`, as soon as `γ` has a cap. -/
theorem capArea_mextDeriv (hα : IsSmoothForm I 1 α) {u : ℝ × ℝ → M} {γ : ℝ → M}
    (hu : IsCap I u γ) : capArea (mextDeriv α) γ = -pathIntegral α γ 0 1 := by
  have h : ∃ u, IsCap I u γ := ⟨u, hu⟩
  obtain ⟨x, hx⟩ := h.choose_spec
  rw [capArea, dite_eq_left h, hx.rectangleIntegral_mextDeriv hα, pathIntegral_const_curve,
    zero_sub]

end Exact

/-! ### The action functional -/

/-- The **Hamiltonian action** of a loop `γ`, for a two-form `ω` and a time-dependent Hamiltonian
`H`: `A_H(γ) = capArea ω γ - ∫₀¹ H(t, γ(t)) dt`. Its area term is the cap area
`TauCeti.capArea ω γ`, the integral of `ω` over a chosen cap of `γ`, which does not depend on the
cap when `ω` is continuous and weakly exact, and is `0` for a loop without a cap. For the action
of a loop with a given cap `u`, see `TauCeti.cylinderAction ω H u`. -/
def contractibleLoopAction (ω : RoughForm I M ℝ 2) (H : ℝ → M → ℝ) (γ : ℝ → M) : ℝ :=
  capArea ω γ - ∫ t in 0..1, H t (γ t)

theorem contractibleLoopAction_def (ω : RoughForm I M ℝ 2) (H : ℝ → M → ℝ) (γ : ℝ → M) :
    contractibleLoopAction ω H γ = capArea ω γ - ∫ t in 0..1, H t (γ t) :=
  (rfl)

section Continuous

variable [IsManifold I 1 M] {ω : RoughForm I M ℝ 2}

/-- For a continuous weakly exact form, the action of a loop is the capped action
`A_H(γ, u) = ∫ u^* ω - ∫₀¹ H(t, γ(t)) dt` for any of its caps `u`. -/
theorem IsWeaklyExact.contractibleLoopAction_eq (hω : IsSmoothForm I 0 ω) (hw : IsWeaklyExact ω)
    (H : ℝ → M → ℝ) {u : ℝ × ℝ → M} {γ : ℝ → M} (hu : IsCap I u γ) :
    contractibleLoopAction ω H γ = cylinderAction ω H u := by
  obtain ⟨x, hu'⟩ := hu
  simp only [contractibleLoopAction_def, cylinderAction_def, hw.capArea_eq hω ⟨x, hu'⟩,
    hu'.apply_zero]

/-- **Weak exactness is independence of the cap.** A continuous two-form is weakly exact exactly
when, for one (equivalently every) Hamiltonian `H`, any two caps of the same loop have the same
capped action. -/
theorem isWeaklyExact_iff_forall_cylinderAction_eq (hω : IsSmoothForm I 0 ω)
    (H : ℝ → M → ℝ) :
    IsWeaklyExact ω ↔ ∀ ⦃u v : ℝ × ℝ → M⦄ ⦃γ : ℝ → M⦄, IsCap I u γ → IsCap I v γ →
      cylinderAction ω H u = cylinderAction ω H v := by
  refine ⟨fun hw u v γ hu hv ↦ ?_, fun h w x y hw ↦ ?_⟩
  · rw [← hw.contractibleLoopAction_eq hω H hu, hw.contractibleLoopAction_eq hω H hv]
  · have hc := h (isLoopCylinder_const x).isCap hw.isCap
    rw [cylinderAction_const, cylinderAction_def] at hc
    simp only [hw.apply_zero] at hc
    linarith

/-- **The action difference along a cylinder.** For a continuous weakly exact form and a cylinder
`w` from `γ₀` to a loop `γ₁` with a cap, the action decreases from `γ₀` to `γ₁` by the area of `w`
minus the change of the Hamiltonian term:
`A_H(γ₀) - A_H(γ₁) = ∫ w^* ω - ∫₀¹ H(t, γ₀(t)) dt + ∫₀¹ H(t, γ₁(t)) dt`. -/
theorem IsWeaklyExact.contractibleLoopAction_sub (hω : IsSmoothForm I 0 ω) (hw : IsWeaklyExact ω)
    (H : ℝ → M → ℝ) {w v : ℝ × ℝ → M} {γ₀ γ₁ : ℝ → M} (hwc : IsLoopCylinder I w γ₀ γ₁)
    (hv : IsCap I v γ₁) :
    contractibleLoopAction ω H γ₀ - contractibleLoopAction ω H γ₁ =
      rectangleIntegral ω w (0, 0) (1, 1) - (∫ t in 0..1, H t (γ₀ t)) +
        ∫ t in 0..1, H t (γ₁ t) := by
  rw [contractibleLoopAction_def, contractibleLoopAction_def,
    hw.capArea_eq_rectangleIntegral_add hω hwc hv]
  ring

omit [IsManifold I 1 M] in
/-- For a weakly exact form, the action of the constant loop at `x` is `-∫₀¹ H(t, x) dt`. -/
@[simp]
theorem IsWeaklyExact.contractibleLoopAction_const
    (hw : IsWeaklyExact ω) (H : ℝ → M → ℝ) (x : M) :
    contractibleLoopAction ω H (fun _ ↦ x) = -∫ t in 0..1, H t x := by
  rw [contractibleLoopAction_def, hw.capArea_const, zero_sub]

omit [IsManifold I 1 M] in
/-- For a weakly exact form, the action of the constant loop at `x` for an autonomous Hamiltonian
`Ham₀` is `-Ham₀ x`. -/
theorem IsWeaklyExact.contractibleLoopAction_const_autonomous {Ham₀ : M → ℝ}
    (hw : IsWeaklyExact ω) (x : M) :
    contractibleLoopAction ω (fun _ ↦ Ham₀) (fun _ ↦ x) = -Ham₀ x := by
  rw [hw.contractibleLoopAction_const, intervalIntegral.integral_const, sub_zero, one_smul]

omit [IsManifold I 1 M] in
/-- For a weakly exact form and an autonomous Hamiltonian `Ham₀`, the interval between the actions
of two constant loops is the interval between the values of `-Ham₀`. -/
theorem IsWeaklyExact.Ioo_contractibleLoopAction_eq_of_const_eq {Ham₀ : M → ℝ}
    (hw : IsWeaklyExact ω) {x y : M} {γ₀ γ₁ : ℝ → M} (hx : (fun _ ↦ x) = γ₀)
    (hy : (fun _ ↦ y) = γ₁) :
    Set.Ioo (contractibleLoopAction ω (fun _ ↦ Ham₀) γ₁)
      (contractibleLoopAction ω (fun _ ↦ Ham₀) γ₀) = Set.Ioo ((-Ham₀) y) ((-Ham₀) x) := by
  rw [← hx, ← hy, hw.contractibleLoopAction_const_autonomous,
    hw.contractibleLoopAction_const_autonomous, Pi.neg_apply, Pi.neg_apply]

end Continuous

/-- For an exact form `ω = dθ`, the action of a loop `γ` with a cap is its action
`A_H(γ) = -∫_γ θ - ∫₀¹ H(t, γ(t)) dt` as a loop of the exact manifold (`TauCeti.exactLoopAction`),
which needs no cap. -/
theorem contractibleLoopAction_mextDeriv [IsManifold I 2 M] {θ : RoughForm I M ℝ 1}
    (hθ : IsSmoothForm I 1 θ) (H : ℝ → M → ℝ) {u : ℝ × ℝ → M} {γ : ℝ → M} (hu : IsCap I u γ) :
    contractibleLoopAction (mextDeriv θ) H γ = exactLoopAction θ H γ := by
  rw [contractibleLoopAction_def, capArea_mextDeriv hθ hu, exactLoopAction_def]

end TauCeti
