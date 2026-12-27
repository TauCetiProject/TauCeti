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
parametrization. At an inside point this map has degree `±1`. A path of centres in the
complement of the curve gives a free homotopy of the direction maps.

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

open Set TauCeti ContinuousMap
open scoped unitInterval

namespace Homeomorph

variable {J : Set ℂ} (φ : Circle ≃ₜ J) {p q : ℂ}

/-- The radial direction from `p` to each point of a planar Jordan curve, parametrized by `φ`. -/
noncomputable def jordanDirection (hp : p ∉ J) : C(Circle, Circle) :=
  (⟨fun z ↦ (φ z : ℂ) - p, by fun_prop⟩ : C(Circle, ℂ)).normalizeToCircle
    fun z ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem (φ z).property hp)

/-- The value of the direction map at the original parameter `z`. -/
@[simp]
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
  let inclusion := Circle.homeomorphSphere.toHomotopyEquiv.trans
    (complSingletonHomotopyEquivSphere (0 : ℂ)).symm
  let projection :=
    (complSingletonHomotopyEquivSphere p).trans Circle.homeomorphSphere.symm.toHomotopyEquiv
  let d := (inclusion.trans punctured.toHomotopyEquiv).trans projection
  have hd : d.toFun = φ.jordanDirection hp.2 := by
    apply ContinuousMap.ext
    intro z
    apply Circle.ext
    have hw : (punctured (inclusion z) : ℂ) = φ z := by
      simp only [punctured, Homeomorph.subtype_apply_coe, inclusion, HomotopyEquiv.trans_apply,
        Homeomorph.coe_toHomotopyEquiv, coe_complSingletonHomotopyEquivSphere_symm_apply, add_zero,
        heφ, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    simp only [d, projection, HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
      Circle.coe_homeomorphSphere_symm_apply, coe_complSingletonHomotopyEquivSphere_apply, hw,
      jordanDirection_apply,
      Complex.coe_circleDirection (sub_ne_zero.mpr (ne_of_mem_of_not_mem (φ z).property hp.2)),
      Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  rw [← hd]
  exact d.circleDegree_eq_one_or_eq_neg_one

/-- Centres joined by a path in the complement of a Jordan curve have homotopic direction maps. -/
theorem homotopic_jordanDirection_of_joinedIn (h : JoinedIn Jᶜ p q) :
    (φ.jordanDirection h.source_mem).Homotopic (φ.jordanDirection h.target_mem) := by
  obtain ⟨γ, hγ⟩ := h
  let F : C(I × Circle, ℂ) := ⟨fun w ↦ (φ w.2 : ℂ) - γ w.1, by fun_prop⟩
  refine F.homotopic_of_circleDirection_homotopy
    (fun w ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem (φ w.2).property (hγ w.1))) ?_ ?_ <;>
    simp [F]

/-- Moving the centre within the inside of a Jordan curve gives a free homotopy of the
direction maps with the same parametrization. -/
theorem homotopic_jordanDirection (hp : p ∈ filledHull J \ J) (hq : q ∈ filledHull J \ J) :
    (φ.jordanDirection hp.2).Homotopic (φ.jordanDirection hq.2) := by
  have hJ : IsJordanCurve J := isJordanCurve_iff.mpr ⟨φ.symm⟩
  have hopen := hJ.isClosed.isOpen_filledHull_sdiff
  have hpath := hopen.isConnected_iff_isPathConnected.mp hJ.isConnected_filledHull_sdiff
  exact φ.homotopic_jordanDirection_of_joinedIn
    ((hpath.joinedIn p hp q hq).mono (sdiff_subset_compl _ _))

end Homeomorph
