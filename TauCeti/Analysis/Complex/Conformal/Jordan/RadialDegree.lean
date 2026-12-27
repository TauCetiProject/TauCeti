/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Circle.FreeLoop
public import TauCeti.Topology.Circle.Normalize
public import TauCeti.Topology.FilledHull

import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.Circle.Lift
import TauCeti.Topology.Homotopy.Punctured.StarConvex

/-!
# Radial degree of a parametrized Jordan curve

The directions from a point off a planar Jordan curve define a circle map with the given
parametrization. At an inside point this map has degree `±1`. A path of inside points gives
a free homotopy of the direction maps.

The degree proof combines the prescribed Schoenflies homeomorphism with the straight-line
radial deformation of each punctured plane onto a circle.

## References

The homotopy inverse argument adapts Section 4 of `BigonPush.lean` by the PaperLib contributors.
[Original proof][bigon-push] · [Apache License 2.0][paperlib-license] ·
[Public lean-low-dimensional-topology copy][retained-proof].

[bigon-push]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/BigonPush.lean#L1206
[paperlib-license]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/LICENSE
[retained-proof]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/BigonPush.lean#L1206
-/

public section

open Set TauCeti
open scoped unitInterval

private theorem homotopic_of_circleDirection_homotopy.{u}
    {X : Type u} [TopologicalSpace X]
    (F : C(I × X, ℂ)) (hne : ∀ w, F w ≠ 0) {f g : C(X, Circle)}
    (h₀ : ∀ z, f z = (F (0, z)).circleDirection)
    (h₁ : ∀ z, g z = (F (1, z)).circleDirection) : f.Homotopic g :=
  ⟨{ toContinuousMap := F.normalizeToCircle hne
     map_zero_left := fun z ↦ (F.normalizeToCircle_apply hne (0, z)).trans (h₀ z).symm
     map_one_left := fun z ↦ (F.normalizeToCircle_apply hne (1, z)).trans (h₁ z).symm }⟩

namespace Homeomorph

variable {J : Set ℂ} (φ : Circle ≃ₜ J) {p q : ℂ}

/-- The radial direction from `p` to each point of a planar Jordan curve, parametrized by `φ`. -/
noncomputable def jordanDirection (hp : p ∉ J) : C(Circle, Circle) :=
  (⟨fun z ↦ (φ z : ℂ) - p, by fun_prop⟩ : C(Circle, ℂ)).normalizeToCircle
    fun z ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem (φ z).property hp)

/-- The value of the direction map at the original parameter `z`. -/
theorem jordanDirection_apply (hp : p ∉ J) (z : Circle) :
    φ.jordanDirection hp z = ((φ z : ℂ) - p).circleDirection :=
  ContinuousMap.normalizeToCircle_apply _ _ _

/-- The radial direction map about an inside point of a parametrized Jordan curve has degree
`1` or `-1`. -/
theorem circleDegree_jordanDirection_eq_one_or_eq_neg_one (hp : p ∈ filledHull J \ J) :
    (φ.jordanDirection hp.2).circleDegree = 1 ∨ (φ.jordanDirection hp.2).circleDegree = -1 := by
  obtain ⟨e, he₀, heφ, -⟩ :=
    exists_homeomorph_sphere_eq_of_mem hp (Circle.homeomorphSphere.symm.trans φ)
  let punctured : ({0}ᶜ : Set ℂ) ≃ₜ ({p}ᶜ : Set ℂ) :=
    e.subtype fun z ↦ by simp [← he₀, e.injective.eq_iff]
  let radial (c : ℂ) :=
    (complSingletonHomotopyEquivSphere c).trans Circle.homeomorphSphere.symm.toHomotopyEquiv
  let d := ((radial 0).symm.trans punctured.toHomotopyEquiv).trans (radial p)
  have hd : d.toFun = φ.jordanDirection hp.2 := by
    apply ContinuousMap.ext
    intro z
    apply Circle.ext
    let w := (complSingletonHomotopyEquivSphere (0 : ℂ)).symm (Circle.homeomorphSphere z)
    have hw : (punctured w : ℂ) = φ z := by
      change e (w : ℂ) = φ z
      simp only [w, coe_complSingletonHomotopyEquivSphere_symm_apply, add_zero, heφ,
        Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    change (Circle.homeomorphSphere.symm
      (complSingletonHomotopyEquivSphere p (punctured w)) : ℂ) = _
    rw [Circle.coe_homeomorphSphere_symm_apply, coe_complSingletonHomotopyEquivSphere_apply, hw,
      jordanDirection_apply,
      Complex.coe_circleDirection (sub_ne_zero.mpr (ne_of_mem_of_not_mem (φ z).property hp.2)),
      Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  rw [← hd]
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := d.invFun.circleDegree)
  rw [mul_comm, ← ContinuousMap.circleDegree_comp, d.left_inv.circleDegree_eq,
    ContinuousMap.circleDegree_id]

/-- Moving the centre within the inside of a Jordan curve gives a free homotopy of the
direction maps with the same parametrization. -/
theorem homotopic_jordanDirection (hp : p ∈ filledHull J \ J) (hq : q ∈ filledHull J \ J) :
    (φ.jordanDirection hp.2).Homotopic (φ.jordanDirection hq.2) := by
  have hJ : IsJordanCurve J := isJordanCurve_iff.mpr ⟨φ.symm⟩
  have hopen := hJ.isClosed.isOpen_filledHull_sdiff
  have hpath := hopen.isConnected_iff_isPathConnected.mp hJ.isConnected_filledHull_sdiff
  obtain ⟨γ, hγ⟩ := hpath.joinedIn p hp q hq
  let F : C(I × Circle, ℂ) := ⟨fun w ↦ (φ w.2 : ℂ) - γ w.1, by fun_prop⟩
  refine homotopic_of_circleDirection_homotopy F
    (fun w ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem (φ w.2).property (hγ w.1).2)) ?_ ?_
  · intro z
    simpa only [F, ContinuousMap.coe_mk, γ.source] using φ.jordanDirection_apply hp.2 z
  · intro z
    simpa only [F, ContinuousMap.coe_mk, γ.target] using φ.jordanDirection_apply hq.2 z

end Homeomorph
