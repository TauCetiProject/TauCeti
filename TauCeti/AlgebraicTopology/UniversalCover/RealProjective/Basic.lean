/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Sphere.Connected
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Analysis.Normed.Module.Ball.IntUnitsAction
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import Mathlib.Topology.Category.TopCat.Basic

import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.Covering.Quotient

/-!
# Real projective space as an antipodal quotient

Real projective `n`-space is modelled as the quotient of the unit sphere in
`EuclideanSpace ℝ (Fin (n + 1))` by the antipodal action.  The acting group is `ℤˣ`, whose two
elements `1` and `-1` act respectively as the identity and negation.  This file defines the
quotient, characterizes equality of its representatives, and proves that the quotient map from
the sphere is a two-sheeted quotient covering map.

This quotient cover is an input to the computation of `π₁(RPⁿ)`.  The covering argument uses
`isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul` from Mathlib's quotient-covering
API, due to Junyan Xu.  Finiteness of `ℤˣ` supplies proper discontinuity; the only additional
input is that the antipodal action on the unit sphere is free.  The integer-unit sphere action is
provided by `TauCeti.Analysis.Normed.Module.Ball.IntUnitsAction`, while nonemptiness and (for
`1 ≤ n`) connectedness of the covering sphere `Sⁿ` are supplied by
`TauCeti.instNonemptySphere` and `TauCeti.connectedSpace_euclideanSphere`.

## Main declarations

* `TauCeti.RealProjectiveSpace`: real projective `n`-space as an antipodal quotient of `Sⁿ`.
* `TauCeti.RealProjectiveSpace.instCompactSpace`: real projective space is compact.
* `TauCeti.RealProjectiveSpace.inductionOn`, `TauCeti.RealProjectiveSpace.lift`, and
  `TauCeti.RealProjectiveSpace.lift_unique`: elimination principles for the antipodal quotient.
* `TauCeti.RealProjectiveSpace.mk_eq_mk_iff`: two unit vectors define the same projective point
  exactly when they are equal or antipodal.
* `TauCeti.RealProjectiveSpace.isQuotientCoveringMap_mk`: the unit-sphere quotient is a quotient
  covering map with group `ℤˣ`.
* `TauCeti.RealProjectiveSpace.isCoveringMap_mk`: the underlying covering-map statement.
* `TauCeti.RealProjectiveSpace.coverHom`: the antipodal cover as a morphism of `TopCat`, with
  `TauCeti.RealProjectiveSpace.isCoveringMap_coverHom` and
  `TauCeti.RealProjectiveSpace.finite_preimage_coverHom`.
* `TauCeti.RealProjectiveSpace.instUniqueZero`: `RP⁰` has exactly one point.
* `TauCeti.RealProjectiveSpace.instPathConnectedSpace`: `RPⁿ` is path-connected for every `n`.
* `TauCeti.RealProjectiveSpace.instT2Space`: `RPⁿ` is Hausdorff.
* `TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk`: the projection is an open quotient map.
* `TauCeti.RealProjectiveSpace.continuousAt_lift`: continuity of lifted functions.
-/

public section

namespace TauCeti

open CategoryTheory
open Metric
open Topology
open scoped EuclideanSpace

noncomputable section

/-- Real projective `n`-space, modelled as the orbit quotient of the unit sphere `Sⁿ` under the
antipodal action of the two-element group `ℤˣ = {1, -1}`. -/
@[expose] def RealProjectiveSpace (n : ℕ) : Type _ :=
  Quotient (MulAction.orbitRel ℤˣ
    (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

namespace RealProjectiveSpace

variable (n : ℕ)

/-- The quotient topology on real projective space. -/
instance instTopologicalSpace : TopologicalSpace (RealProjectiveSpace n) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel ℤˣ
    (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))))

/-- Real projective space is compact as the quotient of the compact unit sphere. -/
instance instCompactSpace : CompactSpace (RealProjectiveSpace n) :=
  inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel ℤˣ
    (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))))

/-- The quotient map from the unit sphere to real projective space. -/
def mk : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → RealProjectiveSpace n :=
  Quotient.mk
    (MulAction.orbitRel ℤˣ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

/-- The real projective projection is the quotient map for the integer-unit action. -/
theorem mk_def :
    mk n = Quotient.mk
      (MulAction.orbitRel ℤˣ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  (rfl)

/-- Every point of real projective space has a unit-vector representative. -/
theorem mk_surjective : Function.Surjective (mk n) :=
  Quotient.mk_surjective

/-- To prove a property of every point of real projective space, it suffices to prove it on the
image of every unit vector. -/
@[elab_as_elim]
protected theorem inductionOn {motive : RealProjectiveSpace n → Prop}
    (x : RealProjectiveSpace n)
    (h : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, motive (mk n y)) :
    motive x :=
  Quotient.inductionOn x h

/-- An antipodal-invariant function on the unit sphere descends to real projective space. -/
protected def lift {α : Sort*}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → α)
    (h : ∀ x, f (-x) = f x) : RealProjectiveSpace n → α :=
  Quotient.lift f fun x y hxy => by
    obtain ⟨u, hu⟩ :=
      MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
    rw [← hu]
    obtain rfl | rfl := Int.units_eq_one_or u
    · rw [one_smul]
    · simpa using h y

/-- Lifting an antipodal-invariant function and applying it to a representative recovers the
original function. -/
@[simp]
protected theorem lift_mk {α : Sort*}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → α)
    (h : ∀ x, f (-x) = f x)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    RealProjectiveSpace.lift n f h (mk n x) = f x :=
  (rfl)

/-- A function out of real projective space agreeing with an antipodal-invariant function on
representatives is its lift. -/
protected theorem lift_unique {α : Sort*}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → α)
    (h : ∀ x, f (-x) = f x)
    (g : RealProjectiveSpace n → α)
    (hg : ∀ x, g (mk n x) = f x) :
    g = RealProjectiveSpace.lift n f h := by
  funext x
  exact RealProjectiveSpace.inductionOn n x fun y =>
    (hg y).trans (RealProjectiveSpace.lift_mk n f h y).symm

/-- Two unit vectors define the same point of real projective space exactly when they are equal
or antipodal. -/
@[simp]
theorem mk_eq_mk_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    mk n x = mk n y ↔ x = y ∨ x = -y := by
  unfold mk RealProjectiveSpace
  rw [Quotient.eq'', MulAction.orbitRel_apply, Sphere.mem_orbit_intUnits_iff]

/-- Antipodal unit vectors have the same image in real projective space. -/
@[simp]
theorem mk_neg (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    mk n (-x) = mk n x :=
  (mk_eq_mk_iff n (-x) x).2 (Or.inr rfl)

/-- The unit sphere modulo the antipodal action is a quotient covering map.  Its fibres are the
two-element orbits `{x, -x}`. -/
theorem isQuotientCoveringMap_mk : IsQuotientCoveringMap (mk n) ℤˣ := by
  convert
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := ℤˣ) (E := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) using 1 <;>
    rfl

/-- The unit-sphere projection onto real projective space is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk n) :=
  (isQuotientCoveringMap_mk n).toIsQuotientMap

/-- The unit-sphere projection onto real projective space is continuous. -/
theorem continuous_mk : Continuous (mk n) :=
  (isQuotientMap_mk n).continuous

/-- Real projective space is nonempty. -/
instance instNonempty : Nonempty (RealProjectiveSpace n) :=
  ⟨mk n (Nonempty.some inferInstance)⟩

/-- Zero-dimensional real projective space has exactly one point. -/
instance instUniqueZero : Unique (RealProjectiveSpace 0) := by
  letI : Subsingleton (RealProjectiveSpace 0) := ⟨by
    intro a b
    induction a using RealProjectiveSpace.inductionOn
    induction b using RealProjectiveSpace.inductionOn
    rename_i u v
    rw [RealProjectiveSpace.mk_eq_mk_iff]
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      have := u.property
      rw [Metric.mem_sphere, dist_zero_right] at this
      exact this
    have hv_norm : ‖(v : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      have := v.property
      rw [Metric.mem_sphere, dist_zero_right] at this
      exact this
    rw [EuclideanSpace.norm_fin_one] at hu_norm hv_norm
    have hu0 : u.val 0 = 1 ∨ u.val 0 = -1 := sq_eq_one_iff.mp (by
      have := sq_abs (u.val 0)
      rw [hu_norm] at this
      linarith)
    have hv0 : v.val 0 = 1 ∨ v.val 0 = -1 := sq_eq_one_iff.mp (by
      have := sq_abs (v.val 0)
      rw [hv_norm] at this
      linarith)
    have h_ext (x y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (h : x.val 0 = y.val 0) : x = y := by
      ext i
      fin_cases i
      exact h
    have h_ext_neg (x y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (h : x.val 0 = - y.val 0) : x = -y := by
      ext i
      fin_cases i
      exact h
    rcases hu0 with hu | hu <;> rcases hv0 with hv | hv
    · left; exact h_ext u v (by rw [hu, hv])
    · right; exact h_ext_neg u v (by rw [hu, hv, neg_neg])
    · right; exact h_ext_neg u v (by rw [hu, hv])
    · left; exact h_ext u v (by rw [hu, hv])⟩
  exact uniqueOfSubsingleton (Nonempty.some inferInstance)

/-- Real projective space is path-connected for every `n`, as a nonempty subsingleton for `n = 0`
and as the continuous image of the path-connected unit sphere `Sⁿ` for `1 ≤ n`. -/
instance instPathConnectedSpace :
    PathConnectedSpace (RealProjectiveSpace n) := by
  rcases n with _ | n
  · infer_instance
  · have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1 + 1))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]
      omega
    have hpc := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) zero_le_one)
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) := hpc
    exact Quotient.instPathConnectedSpace

/-- The unit-sphere projection onto real projective space is a covering map. -/
theorem isCoveringMap_mk : IsCoveringMap (mk n) :=
  (isQuotientCoveringMap_mk n).isCoveringMap

/-- The projection from the unit sphere onto real projective space is open. -/
theorem isOpenMap_mk : IsOpenMap (mk n) :=
  (isCoveringMap_mk n).isOpenMap

/-- The projection from the unit sphere onto real projective space is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk n) :=
  (isQuotientCoveringMap_mk n).isOpenQuotientMap

/-- Real projective space is Hausdorff, as the quotient of the compact Hausdorff unit sphere by
the properly discontinuous antipodal action. -/
instance instT2Space : T2Space (RealProjectiveSpace n) :=
  inferInstanceAs (T2Space (Quotient (MulAction.orbitRel ℤˣ
    (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))))

section Puncture

open Set TopologicalSpace

local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The complement of the projective point represented by the given unit vector. -/
def puncture (v : S) : Opens (RealProjectiveSpace n) :=
  ⟨{mk n v}ᶜ, isOpen_compl_singleton⟩

/-- The underlying set of a projective puncture is the complement of its omitted point. -/
@[simp]
theorem coe_puncture (v : S) : (puncture n v : Set (RealProjectiveSpace n)) = {mk n v}ᶜ :=
  (rfl)

/-- A projective point belongs to the puncture exactly when it differs from the omitted point. -/
@[simp]
theorem mem_puncture_iff (v : S) (x : RealProjectiveSpace n) :
    x ∈ puncture n v ↔ x ≠ mk n v := Iff.rfl

/-- A sphere representative belongs to a projective puncture exactly when it avoids both poles. -/
theorem mk_mem_puncture_iff (v x : S) :
    mk n x ∈ puncture n v ↔ x ∈ sphereWithoutPoles v := by
  rw [mem_puncture_iff, ne_eq, mk_eq_mk_iff, not_or, mem_sphereWithoutPoles]

end Puncture

/-- The lift of an antipodal-invariant function is continuous at the class of every unit vector
at which the function is continuous, because the quotient map is open. -/
theorem continuousAt_lift {α : Type*} [TopologicalSpace α]
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → α} (h : ∀ x, f (-x) = f x)
    {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hf : ContinuousAt f x) :
    ContinuousAt (RealProjectiveSpace.lift n f h) (mk n x) :=
  (isOpenQuotientMap_mk n).continuousAt_comp_iff.1 hf

/-- The antipodal double cover `Sⁿ → RPⁿ`, the quotient map of the unit sphere, as a morphism of
topological spaces. -/
def coverHom :
    TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ⟶
      TopCat.of (RealProjectiveSpace n) :=
  TopCat.ofHom ⟨mk n, continuous_mk n⟩

@[simp]
theorem coverHom_apply (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    coverHom n x = mk n x :=
  (rfl)

/-- The quotient map `Sⁿ → RPⁿ` is a covering map. -/
theorem isCoveringMap_coverHom : IsCoveringMap (coverHom n) :=
  isCoveringMap_mk n

/-- The fibres of the antipodal cover `Sⁿ → RPⁿ`, the antipodal pairs, are finite. -/
theorem finite_preimage_coverHom (b : RealProjectiveSpace n) : Finite (coverHom n ⁻¹' {b}) :=
  (isQuotientCoveringMap_mk n).finite_fiber b

end RealProjectiveSpace

end


end TauCeti
