/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Dynamics.Annulus.InvariantRegion.BirkhoffFathi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Order.Hom.OrdConnected
import TauCeti.Topology.Order.LocalExtr

/-!
# Checks for the Birkhoff–Fathi theorem on invariant regions

Checks for `TauCeti.exists_continuousMap_Ioo_frontier_eq_graph`. The first, second and fourth are
on the half-open annulus `AddCircle 1 × [0, 2)` or its strip, and the third is on
`AddCircle 1 × ℝ`:

* for the shear `(x, y) ↦ (x + y, y)` and the region `y < 1` all the hypotheses hold, and the
  frontier of the region is the graph of the constant `1`;
* relative compactness cannot be dropped: the whole half-open annulus is open, homeomorphic to
  `AddCircle 1 × [0, 1)` and invariant under the shear, all its points are non-wandering, and its
  frontier is empty, so it is not a graph;
* the curve `t ↦ (t + sin (8πt) / 10, 1 + sin (8πt) / 10)` in `AddCircle 1 × ℝ` is invariant under
  the rotation `x ↦ x + 1/4`, which does not twist the verticals, and it is not a graph;
* the lift condition excludes the map `(x, y) ↦ (-x - y, y)`, which reverses the orientation: no
  continuous lift of it to the strip commutes with the deck translation.

The third item is not a counterexample to the theorem without the twist condition: that would need
the region below the curve, and the other hypotheses of the theorem for it, which are not formalized
here.
-/

public section

open Function Set Filter Topology MeasureTheory

namespace TauCeti.InvariantRegionExample

/-- The shear `(x, y) ↦ (x + y, y)` of the strip `ℝ × [0, 2)`. -/
noncomputable def stripShear : ℝ × Ico (0 : ℝ) 2 ≃ₜ ℝ × Ico (0 : ℝ) 2 where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem stripShear_apply (p : ℝ × Ico (0 : ℝ) 2) : stripShear p = (p.1 + p.2, p.2) :=
  (rfl)

/-- The shear of the strip commutes with the deck translation. -/
theorem stripShear_add_period (p : ℝ × Ico (0 : ℝ) 2) :
    stripShear (p.1 + 1, p.2) = ((stripShear p).1 + 1, (stripShear p).2) :=
  Prod.ext (by simp only [stripShear_apply]; ring) (by simp only [stripShear_apply])

/-- The shear of the half-open annulus `AddCircle 1 × [0, 2)`. -/
noncomputable def annulusShear :
    AddCircle (1 : ℝ) × Ico (0 : ℝ) 2 ≃ₜ AddCircle (1 : ℝ) × Ico (0 : ℝ) 2 :=
  stripShear.annulusHomeomorphOfLift stripShear_add_period

@[simp]
theorem annulusShear_apply (θ : AddCircle (1 : ℝ)) (y : Ico (0 : ℝ) 2) :
    annulusShear (θ, y) = (θ + ((y : ℝ) : AddCircle (1 : ℝ)), y) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [annulusShear, Homeomorph.annulusHomeomorphOfLift_coe, stripShear_apply, AddCircle.coe_add]

/-- Every point of the annulus is non-wandering for the shear. -/
theorem nonwanderingSet_annulusShear : nonwanderingSet annulusShear = univ := by
  refine eq_univ_of_forall fun ⟨θ, y⟩ ↦ ?_
  -- On the circle at height `y` the shear is a rotation, and rotations have no wandering points.
  have hrot : nonwanderingSet (fun θ : AddCircle (1 : ℝ) ↦ θ + ((y : ℝ) : AddCircle (1 : ℝ))) =
      univ := (measurePreserving_add_right volume _).nonwanderingSet_eq_univ
  exact Semiconj.mapsTo_nonwanderingSet (φ := fun θ : AddCircle (1 : ℝ) ↦ (θ, y))
    (fun θ ↦ (annulusShear_apply θ y).symm) (by fun_prop) (hrot ▸ mem_univ θ)

/-- The region `y < 1` of the half-open annulus `AddCircle 1 × [0, 2)`. -/
def lowRegion : Set (AddCircle (1 : ℝ) × Ico (0 : ℝ) 2) := {z | (z.2 : ℝ) < 1}

@[simp]
theorem mem_lowRegion_iff {z : AddCircle (1 : ℝ) × Ico (0 : ℝ) 2} :
    z ∈ lowRegion ↔ (z.2 : ℝ) < 1 := Iff.rfl

/-- The region `y < 1` is a half-open annulus. -/
def lowRegionHomeomorph : lowRegion ≃ₜ AddCircle (1 : ℝ) × Ico (0 : ℝ) 1 where
  toFun z := (z.val.1, ⟨z.val.2, z.val.2.property.1, z.property⟩)
  invFun w := ⟨(w.1, ⟨w.2, w.2.property.1, w.2.property.2.trans one_lt_two⟩), w.2.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- For the shear and the region `y < 1`, the theorem applies. -/
example : ∃ ψ : C(AddCircle (1 : ℝ), Ioo (0 : ℝ) 2), lowRegion = {z | (z.2 : ℝ) < ψ z.1} ∧
    frontier lowRegion = {z | (z.2 : ℝ) = ψ z.1} := by
  have hcl : IsClosed {z : AddCircle (1 : ℝ) × Ico (0 : ℝ) 2 | (z.2 : ℝ) ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have hcomp : IsCompact {z : AddCircle (1 : ℝ) × Ico (0 : ℝ) 2 | (z.2 : ℝ) ≤ 1} := by
    have h : IsCompact {y : Ico (0 : ℝ) 2 | (y : ℝ) ≤ 1} := by
      rw [IsEmbedding.subtypeVal.isCompact_iff]
      convert (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)) using 1
      ext t
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨y.property.1, hy⟩,
        fun ht ↦ ⟨⟨t, ht.1, ht.2.trans_lt one_lt_two⟩, ht.2, rfl⟩⟩
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    convert (isCompact_univ (X := AddCircle (1 : ℝ))).prod h using 1
    ext z
    simp
  refine exists_continuousMap_Ioo_frontier_eq_graph one_ne_zero (F := stripShear)
    (H := annulusShear) stripShear_add_period
    (fun x y ↦ by simp)
    (.inl fun x y y' h ↦ by simpa [stripShear_apply] using h)
    (isOpen_lt (by fun_prop) continuous_const)
    (hcomp.of_isClosed_subset isClosed_closure
      (hcl.closure_subset_iff.2 fun z (hz : (z.2 : ℝ) < 1) ↦ hz.le))
    lowRegionHomeomorph ?_ (nonwanderingSet_annulusShear ▸ subset_univ _)
  ext ⟨θ, y⟩
  constructor
  · rintro ⟨⟨θ', y'⟩, h, h'⟩
    rw [annulusShear_apply] at h'
    exact (Prod.mk.inj h').2 ▸ h
  · exact fun h ↦ ⟨(θ - ((y : ℝ) : AddCircle (1 : ℝ)), y), h, by simp [annulusShear_apply]⟩

/-- The frontier of the region `y < 1` is the graph of the constant `1`. -/
example : frontier lowRegion = {z | (z.2 : ℝ) = 1} := by
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  have := (OrderEmbedding.subtype (· ∈ Ico (0 : ℝ) 2)).denselyOrdered_of_ordConnected
    (by rw [OrderEmbedding.coe_subtype, Subtype.range_coe]; exact ordConnected_Ico)
  have h := frontier_setOfPred_snd_lt (X := AddCircle (1 : ℝ)) (Y := Ico (0 : ℝ) 2)
    (ψ := fun _ ↦ ⟨1, zero_le_one, one_lt_two⟩) continuous_const
    fun _ ↦ ⟨⟨0, le_rfl, two_pos⟩, Subtype.mk_lt_mk.2 one_pos⟩
  refine Eq.trans h (ext fun z ↦ Subtype.ext_iff)

/-- The whole annulus `AddCircle 1 × [0, 2)` is homeomorphic to `AddCircle 1 × [0, 1)`, by halving
the heights. -/
noncomputable def univHomeomorph :
    (univ : Set (AddCircle (1 : ℝ) × Ico (0 : ℝ) 2)) ≃ₜ AddCircle (1 : ℝ) × Ico (0 : ℝ) 1 where
  toFun z := (z.val.1, ⟨z.val.2 / 2, by linarith [z.val.2.property.1],
    by linarith [z.val.2.property.2]⟩)
  invFun w := ⟨(w.1, ⟨2 * w.2, by linarith [w.2.property.1], by linarith [w.2.property.2]⟩),
    mem_univ _⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ two_ne_zero)))
  right_inv w := Prod.ext rfl (Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Relative compactness cannot be dropped: for the shear, the whole annulus is open, homeomorphic
to `AddCircle 1 × [0, 1)` and invariant, and all its points are non-wandering, but its frontier is
empty, so it is not the graph of a function. -/
example : IsOpen (univ : Set (AddCircle (1 : ℝ) × Ico (0 : ℝ) 2)) ∧
    Nonempty ((univ : Set (AddCircle (1 : ℝ) × Ico (0 : ℝ) 2)) ≃ₜ
      AddCircle (1 : ℝ) × Ico (0 : ℝ) 1) ∧
    annulusShear '' univ = univ ∧ univ ⊆ nonwanderingSet annulusShear ∧
    frontier (univ : Set (AddCircle (1 : ℝ) × Ico (0 : ℝ) 2)) = ∅ :=
  ⟨isOpen_univ, ⟨univHomeomorph⟩, by simp, nonwanderingSet_annulusShear.ge, frontier_univ⟩

/-- A closed curve in `AddCircle 1 × ℝ` invariant under the rotation by `1/4`. -/
noncomputable def wavyCurve (t : ℝ) : AddCircle (1 : ℝ) × ℝ :=
  ((t + Real.sin (8 * Real.pi * t) / 10 : ℝ), 1 + Real.sin (8 * Real.pi * t) / 10)

theorem wavyCurve_apply (t : ℝ) : wavyCurve t =
    (((t + Real.sin (8 * Real.pi * t) / 10 : ℝ) : AddCircle (1 : ℝ)),
      1 + Real.sin (8 * Real.pi * t) / 10) := (rfl)

/-- The curve is invariant under the rotation by `1/4`. -/
example : (fun z : AddCircle (1 : ℝ) × ℝ ↦ (z.1 + ((1 / 4 : ℝ) : AddCircle (1 : ℝ)), z.2)) ''
    range wavyCurve = range wavyCurve := by
  have h (t : ℝ) : ((wavyCurve t).1 + ((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (wavyCurve t).2) =
      wavyCurve (t + 1 / 4) := by
    have hs : Real.sin (8 * Real.pi * (t + 1 / 4)) = Real.sin (8 * Real.pi * t) := by
      rw [show 8 * Real.pi * (t + 1 / 4) = 8 * Real.pi * t + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
    refine Prod.ext ?_ (by simp only [wavyCurve, hs])
    simp only [wavyCurve, hs]
    rw [← AddCircle.coe_add]
    congr 1
    ring
  rw [← range_comp]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨t + 1 / 4, (h t).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨t - 1 / 4, by rw [comp_apply, h, sub_add_cancel]⟩

/-- The curve is not a graph: it has two points on the same vertical. -/
example : ∃ z ∈ range wavyCurve, ∃ w ∈ range wavyCurve, z.1 = w.1 ∧ z.2 ≠ w.2 := by
  have hpi := Real.pi_pos
  obtain ⟨t, ht, h⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 / 16 by norm_num)
    (show Continuous fun t : ℝ ↦ t + Real.sin (8 * Real.pi * t) / 10 by fun_prop).continuousOn
    (show (1 / 8 : ℝ) ∈ _ by
      rw [show 8 * Real.pi * (1 / 16) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num)
  refine ⟨_, ⟨t, rfl⟩, _, ⟨1 / 8, rfl⟩, ?_, ?_⟩
  · simp only [wavyCurve] at h ⊢
    rw [h, show 8 * Real.pi * (1 / 8) = Real.pi by ring, Real.sin_pi]
    simp
  · have hs : 0 < Real.sin (8 * Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) (by nlinarith [ht.2])
    simp only [wavyCurve]
    rw [show 8 * Real.pi * (1 / 8) = Real.pi by ring, Real.sin_pi]
    exact ne_of_gt (by linarith)

/-- No continuous lift to the strip of the map `(x, y) ↦ (-x - y, y)` of the annulus
`AddCircle 1 × [0, 2)` commutes with the deck translation. -/
example {F : ℝ × Ico (0 : ℝ) 2 → ℝ × Ico (0 : ℝ) 2} (hF : Continuous F)
    (hlift : ∀ p, (((F p).1 : AddCircle (1 : ℝ)), (F p).2) =
      (-(p.1 : AddCircle (1 : ℝ)) - ((p.2 : ℝ) : AddCircle (1 : ℝ)), p.2)) :
    ¬ ∀ p, F (p.1 + 1, p.2) = ((F p).1 + 1, (F p).2) := by
  intro hd
  let o : Ico (0 : ℝ) 2 := ⟨0, le_rfl, two_pos⟩
  -- On the bottom line `(F (x, 0)).1 + x` is an integer, and it increases by `2` from `0` to `1`.
  have hint (x : ℝ) : ∃ n : ℤ, (n : ℝ) = (F (x, o)).1 + x := by
    have h : (((F (x, o)).1 + x : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_add, (Prod.mk.inj (hlift (x, o))).1]
      simp [o]
    simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  have h₁ : (F (1, o)).1 = (F (0, o)).1 + 1 := by simpa using congrArg Prod.fst (hd (0, o))
  -- By the intermediate value theorem it also takes a value which is not an integer.
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
    (by fun_prop : Continuous fun x : ℝ ↦ (F (x, o)).1 + x).continuousOn
    (show (F (0, o)).1 + 1 / 2 ∈ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨m, hm⟩ := hint 0
  obtain ⟨n, hn⟩ := hint x
  have h : 2 * n = 2 * m + 1 := by
    have : (2 * n : ℝ) = 2 * m + 1 := by linarith
    exact_mod_cast this
  lia

end TauCeti.InvariantRegionExample
