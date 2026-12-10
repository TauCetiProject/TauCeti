/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.LowDimTopology.Handlebody.FundamentalGroup
public import TauCeti.Topology.Circle.Degree

import Mathlib.RingTheory.OrzechProperty
import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic

/-!
# The first homology of a handlebody

The first integral homology group of the standard handlebody of genus `g`, `TauCeti.handlebody g`,
is the free abelian group `ℤᵍ`, and the classes of the loops around the `g` holes form a basis of
it (`TauCeti.handlebodyFirstHomologyBasis`). The handlebody is the product of the closed disc of
radius `g + 1` with `g` holes of radius `1 / 2` about the real points `2k + 1 - g`
(`TauCeti.planarSurface g`) with the interval `[-1, 1]`. The loop around the `k`-th hole at height
`h` (`TauCeti.handlebodyHoleLoop`) runs once counterclockwise along the circle of radius `1` about
the centre of that hole.

The isomorphism `H₁(handlebody g; ℤ) ≃ ℤᵍ` (`TauCeti.handlebodyFirstHomologyEquiv`) counts how
many times a class winds around each hole. Seen from the centre of the `j`-th hole, a point
`(z, s)` of the handlebody has the angle `arg (z - (2j + 1 - g))` modulo `2π`, and the `g` angles
form a map to the torus `(ℝ / 2πℤ)ᵍ` (`TauCeti.handlebodyHoleAngles`), whose first homology is
`ℤᵍ` (`TauCeti.torusFirstHomologyEquiv`). The loop around the `k`-th hole goes to the `k`-th basis
vector (`TauCeti.handlebodyFirstHomologyEquiv_holeLoop`): its angle about its own centre turns once,
and its angle about any other centre returns to its starting value, since the circle stays in a
half-plane avoiding that centre. So the map is surjective. The fundamental group of the handlebody
is free of rank `g` (`TauCeti.nonempty_fundamentalGroup_handlebody_mulEquiv_freeGroup`), so by the
Hurewicz theorem its first homology is free abelian of rank `g` as well, and a surjective linear
map between free `ℤ`-modules of the same finite rank is bijective.

The loops around the holes at height `1` lie on the boundary surface of the handlebody, the
frontier of `TauCeti.handlebody g` in `ℂ × ℝ`; these are the longitudes of the handlebody
(`TauCeti.handlebodyLongitude`). Their classes map to the basis of the first homology of the
handlebody (`TauCeti.singularHomologyMap_handlebodyLongitude`), which splits the surjection of
first homology induced by the inclusion of the boundary surface.

## Main definitions

* `TauCeti.handlebodyHoleLoop`: the loop around the `k`-th hole at height `h`.
* `TauCeti.handlebodyHoleAngles`: the angles of a point seen from the centres of the holes.
* `TauCeti.handlebodyFirstHomologyEquiv`: the isomorphism `H₁(handlebody g; ℤ) ≃ₗ[ℤ] ℤᵍ`.
* `TauCeti.handlebodyFirstHomologyBasis`: the basis of `H₁(handlebody g; ℤ)` given by the classes
  of the loops around the holes.
* `TauCeti.handlebodyLongitude`: the loop around the `k`-th hole on the boundary surface.

## Main results

* `TauCeti.handlebodyFirstHomologyEquiv_holeLoop`: the class of the loop around the `k`-th hole
  corresponds to the `k`-th basis vector `Pi.single k 1`.
* `TauCeti.handlebodyFirstHomologyBasis_apply`: the basis vectors are the classes of the loops
  around the holes, at any height.
* `TauCeti.finrank_handlebodyFirstHomology`: the first homology has rank `g`.
* `TauCeti.singularHomologyMap_handlebodyLongitude`: the inclusion of the boundary surface sends
  the class of the `k`-th longitude to the `k`-th basis vector.

## References

* J. Hempel, *3-Manifolds*, Annals of Mathematics Studies 86, Princeton University Press (1976),
  Chapter 2.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Theorem 2A.1 (the Hurewicz
  theorem in degree one).
-/

public section

noncomputable section

open Complex Set TauCeti.HurewiczOne
open ContinuousMap (singularHomologyMap)
open scoped Real

namespace TauCeti

variable {g : ℕ}

/-! ### The holes and the loops around them -/

variable (g) in
/-- The centre `2k + 1 - g` of the `k`-th hole of `TauCeti.planarSurface g`. -/
private def holeCenter (k : Fin g) : ℂ := ((2 * k + 1 - g : ℝ) : ℂ)

/-- The centres of two distinct holes are at distance at least `2`. -/
private theorem two_le_norm_holeCenter_sub {j k : Fin g} (hjk : j ≠ k) :
    2 ≤ ‖holeCenter g k - holeCenter g j‖ := by
  have h : (j : ℕ) ≠ k := Fin.val_injective.ne hjk
  rw [holeCenter, holeCenter, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  rcases h.lt_or_gt with h | h
  · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- A point at distance at most `1` from the centre of a hole lies in the planar surface when it is
at distance at least `1 / 2` from that centre. -/
private theorem add_mem_planarSurface (k : Fin g) {u : ℂ} (hu₁ : ‖u‖ ≤ 1) (hu₂ : 2⁻¹ ≤ ‖u‖) :
    holeCenter g k + u ∈ planarSurface g := by
  rw [mem_planarSurface]
  refine ⟨?_, fun j ↦ ?_⟩
  · have hk : ((k : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
    have hc : ‖holeCenter g k‖ ≤ g - 1 := by
      rw [holeCenter, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    linarith [norm_add_le (holeCenter g k) u]
  · rw [show ((2 * j + 1 - g : ℝ) : ℂ) = holeCenter g j from (rfl)]
    rcases eq_or_ne j k with rfl | hjk
    · simpa using hu₂
    · have h := two_le_norm_holeCenter_sub hjk
      have := norm_sub_norm_le (holeCenter g k - holeCenter g j) (-u)
      rw [sub_neg_eq_add, sub_add_eq_add_sub, norm_neg] at this
      linarith

/-- The circle of radius `1` about the centre `2k + 1 - g` of the `k`-th hole of the handlebody of
genus `g`, at height `h`: the point `u` of the unit circle goes to `(2k + 1 - g + u, h)`. -/
def handlebodyHoleCircle (k : Fin g) (h : Icc (-1 : ℝ) 1) : C(Circle, handlebody g) where
  toFun u := ⟨(holeCenter g k + u, h), mem_handlebody.2
    ⟨add_mem_planarSurface k (by simp) (by norm_num), h.property⟩⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_handlebodyHoleCircle_apply (k : Fin g) (h : Icc (-1 : ℝ) 1) (u : Circle) :
    (handlebodyHoleCircle k h u : ℂ × ℝ) = (((2 * k + 1 - g : ℝ) : ℂ) + u, (h : ℝ)) :=
  (rfl)

/-- The loop going once counterclockwise around the `k`-th hole of the handlebody of genus `g`, at
height `h`: the circle of radius `1` about the centre `2k + 1 - g` of the hole
(`TauCeti.handlebodyHoleCircle`), run through by `Circle.expLoop`, based at `(2k + 2 - g, h)`. -/
def handlebodyHoleLoop (k : Fin g) (h : Icc (-1 : ℝ) 1) :
    Path (handlebodyHoleCircle k h 1) (handlebodyHoleCircle k h 1) :=
  Circle.expLoop.map (handlebodyHoleCircle k h).continuous

@[simp]
theorem coe_handlebodyHoleLoop_apply (k : Fin g) (h : Icc (-1 : ℝ) 1) (t : unitInterval) :
    (handlebodyHoleLoop k h t : ℂ × ℝ) =
      (((2 * k + 1 - g : ℝ) : ℂ) + exp ((2 * π * t : ℝ) * I), (h : ℝ)) := by
  simp [handlebodyHoleLoop, Circle.coe_exp]

/-! ### The angles about the centres of the holes -/

/-- A point of the planar surface is not the centre of a hole. -/
private theorem sub_holeCenter_ne_zero {z : ℂ} (hz : z ∈ planarSurface g) (j : Fin g) :
    z - holeCenter g j ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) ((mem_planarSurface.1 hz).2 j))

variable (g) in
/-- The angles of a point of the handlebody seen from the centres of its `g` holes: the `j`-th
coordinate of the image of `(z, s)` is the argument of `z - (2j + 1 - g)` modulo `2π`, a point of
the circle `AddCircle (2π)` (`Real.Angle`). -/
def handlebodyHoleAngles : C(handlebody g, Fin g → AddCircle (2 * π)) where
  toFun x j := (arg ((x : ℂ × ℝ).1 - holeCenter g j) : Real.Angle)
  continuous_toFun := continuous_pi fun j ↦ continuous_iff_continuousAt.2 fun x ↦
    (continuousAt_arg_coe_angle (sub_holeCenter_ne_zero (mem_handlebody.1 x.property).1 j)).comp
      (f := fun x : handlebody g ↦ (x : ℂ × ℝ).1 - holeCenter g j) (by fun_prop)

@[simp]
theorem handlebodyHoleAngles_apply (x : handlebody g) (j : Fin g) :
    handlebodyHoleAngles g x j = (arg ((x : ℂ × ℝ).1 - ((2 * j + 1 - g : ℝ) : ℂ)) : Real.Angle) :=
  (rfl)

/-- The difference of the centres of two distinct holes is nonzero. -/
private theorem holeCenter_sub_ne_zero {j k : Fin g} (hjk : j ≠ k) :
    holeCenter g k - holeCenter g j ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (two_le_norm_holeCenter_sub hjk))

/-- Seen from the centre of another hole, the circle of radius `1` about the centre of the `k`-th
hole stays in a half-plane: `1 + e^{iθ} / (c_k - c_j)` has positive real part, since
`‖c_k - c_j‖ ≥ 2`. -/
private theorem re_one_add_exp_div_pos {j k : Fin g} (hjk : j ≠ k) (θ : ℝ) :
    0 < (1 + exp (θ * I) / (holeCenter g k - holeCenter g j)).re := by
  have h2 := two_le_norm_holeCenter_sub hjk
  have hnorm : ‖exp (θ * I) / (holeCenter g k - holeCenter g j)‖ ≤ 2⁻¹ := by
    rw [norm_div, norm_exp_ofReal_mul_I, div_le_iff₀ (by linarith)]
    linarith
  have := (abs_le.1 ((abs_re_le_norm _).trans hnorm)).1
  rw [add_re, one_re]
  linarith

/-- The angles about the centres of the holes along the loop around the `k`-th hole lift to a path
in `ℝᵍ` whose `k`-th coordinate gains `2π` and whose other coordinates return to their starting
values. About its own centre the angle is `2πt`. About the centre of another hole the point
`a + e^{2πit}`, with `a` the difference of the two centres, is `a (1 + e^{2πit} / a)`, and the
argument is continuous on the half-plane containing `1 + e^{2πit} / a`. -/
private theorem exists_lift_handlebodyHoleAngles_holeLoop (k : Fin g) (h : Icc (-1 : ℝ) 1) :
    ∃ L : C(unitInterval, Fin g → ℝ),
      (∀ t, (handlebodyHoleLoop k h).map (handlebodyHoleAngles g).continuous t =
        fun j ↦ (L t j : AddCircle (2 * π))) ∧
      L 1 - L 0 = fun j ↦ ((Pi.single k 1 : Fin g → ℤ) j : ℝ) * (2 * π) := by
  -- The difference `a j` of the two centres and the point `w j t = 1 + e^{2πit} / a j`.
  set a : Fin g → ℂ := fun j ↦ holeCenter g k - holeCenter g j with ha
  set w : Fin g → ℝ → ℂ := fun j t ↦ 1 + exp ((2 * π * t : ℝ) * I) / a j with hw
  -- The lift: `2πt` about the own centre, `arg (a j) + arg (w j t)` about the others.
  let L : C(unitInterval, Fin g → ℝ) :=
    { toFun t j := if j = k then 2 * π * t else arg (a j) + arg (w j t)
      continuous_toFun := continuous_pi fun j ↦ by
        split_ifs with hjk
        · fun_prop
        · refine continuous_const.add (continuous_iff_continuousAt.2 fun t ↦ ?_)
          exact (continuousAt_arg (mem_slitPlane_iff.2 (.inl (re_one_add_exp_div_pos hjk _)))).comp
            (f := fun t : unitInterval ↦ w j t) (by simp only [hw]; fun_prop) }
  refine ⟨L, fun t ↦ funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  · simp only [Path.map_coe, Function.comp_apply, handlebodyHoleAngles_apply,
      coe_handlebodyHoleLoop_apply, L, ContinuousMap.coe_mk]
    -- `Real.Angle` is by definition `AddCircle (2 * π)`, and its coercion from `ℝ` is the
    -- quotient map, so the angle identities below are identities in `AddCircle (2 * π)`.
    split_ifs with hjk
    · subst hjk
      rw [add_sub_cancel_left, arg_exp_mul_I]
      exact Real.Angle.coe_toIocMod _ _
    · -- `a j + e^{2πit} = a j * w j t`
      have hmul : ((2 * k + 1 - g : ℝ) : ℂ) + exp ((2 * π * t : ℝ) * I) -
          ((2 * j + 1 - g : ℝ) : ℂ) = a j * w j t := by
        rw [hw, mul_add, mul_one, mul_div_cancel₀ _ (holeCenter_sub_ne_zero hjk), ha]
        simp only [holeCenter]
        ring
      have hw0 : w j t ≠ 0 := fun h0 ↦ by
        have hre : 0 < (w j t).re := re_one_add_exp_div_pos hjk _
        rw [h0, zero_re] at hre
        exact lt_irrefl _ hre
      rw [hmul, arg_mul_coe_angle (holeCenter_sub_ne_zero hjk) hw0]
      exact (Real.Angle.coe_add _ _).symm
  · simp only [Pi.sub_apply, L, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
    split_ifs with hjk
    · subst hjk
      simp
    · simp [hw, hjk, exp_two_pi_mul_I]

/-! ### The first homology of the handlebody -/

/-- The class of the loop around the `k`-th hole, at any height, goes to `Pi.single k 1` under the
map induced on first homology by the angles about the centres of the holes, read in the first
homology `ℤᵍ` of the torus. -/
private theorem torusFirstHomologyEquiv_singularHomologyMap_holeLoop (k : Fin g)
    (h : Icc (-1 : ℝ) 1) :
    torusFirstHomologyEquiv (fun _ : Fin g ↦ 2 * π) (fun _ ↦ Real.two_pi_pos.ne')
        (singularHomologyMap ℤ 1 (handlebodyHoleAngles g)
          (H₁AddEquivHomology ℤ (TopCat.of (handlebody g))
            (loopClass ℤ (X := TopCat.of (handlebody g)) (handlebodyHoleLoop k h)))) =
      Pi.single k 1 := by
  obtain ⟨L, hL, hn⟩ := exists_lift_handlebodyHoleAngles_holeLoop k h
  rw [ContinuousMap.singularHomologyMap_loopClass,
    loopClass_eq_loopClass_torusLoop_of_lift_of_sub_eq ℤ L hL hn,
    torusFirstHomologyEquiv_loopClass]

/-- The first homology of the handlebody of genus `g` is free of rank `g`: the Hurewicz theorem
identifies it with the abelianization of its fundamental group, which is free of rank `g`. -/
private theorem nonempty_basis_handlebodyFirstHomology :
    Nonempty (Module.Basis (Fin g) ℤ
      (((singularChains ℤ).obj (TopCat.of (handlebody g))).homology 1)) := by
  obtain ⟨x⟩ := (inferInstance : PathConnectedSpace (handlebody g)).nonempty
  obtain ⟨φ⟩ := nonempty_fundamentalGroup_handlebody_mulEquiv_freeGroup x
  exact ⟨(FreeGroupBasis.ofRepr φ).abelianizationBasis.map
    (hurewiczHomologyAddEquiv (X := TopCat.of (handlebody g)) x (.refl ℤ)).toIntLinearEquiv⟩

/-- The map induced on first homology by the angles about the centres of the holes, read in the
first homology `ℤᵍ` of the torus, is bijective. It is surjective since the loops around the holes
go to the standard basis, and a surjective linear map between free `ℤ`-modules of the same finite
rank is injective. -/
private theorem bijective_handlebodyFirstHomology :
    Function.Bijective
      ((torusFirstHomologyEquiv (fun _ : Fin g ↦ 2 * π) (fun _ ↦ Real.two_pi_pos.ne')).toLinearMap
        ∘ₗ singularHomologyMap ℤ 1 (handlebodyHoleAngles g)) := by
  set W := (torusFirstHomologyEquiv (fun _ : Fin g ↦ 2 * π)
    (fun _ ↦ Real.two_pi_pos.ne')).toLinearMap ∘ₗ singularHomologyMap ℤ 1 (handlebodyHoleAngles g)
  have hsurj : Function.Surjective W := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℤ (Fin g)).span_eq,
      Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨_, (torusFirstHomologyEquiv_singularHomologyMap_holeLoop k
      ⟨0, by norm_num, by norm_num⟩).trans (Pi.basisFun_apply ℤ (Fin g) k).symm⟩
  obtain ⟨b⟩ := nonempty_basis_handlebodyFirstHomology (g := g)
  have : Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of (handlebody g))).homology 1) :=
    .of_basis b
  refine ⟨Function.Injective.of_comp (f := b.equivFun.symm) ?_, hsurj⟩
  exact OrzechProperty.injective_of_surjective_endomorphism (b.equivFun.symm.toLinearMap ∘ₗ W)
    (b.equivFun.symm.surjective.comp hsurj)

variable (g) in
/-- **The first homology of a handlebody.** The first integral homology group of the standard
handlebody of genus `g` is `ℤᵍ`. The `j`-th coordinate of a class counts how many times it winds
around the `j`-th hole: the isomorphism is the map induced by the angles about the centres of the
holes (`TauCeti.handlebodyHoleAngles`), followed by the identification of the first homology of
the torus `(ℝ / 2πℤ)ᵍ` with `ℤᵍ` (`TauCeti.torusFirstHomologyEquiv`). -/
def handlebodyFirstHomologyEquiv :
    ((singularChains ℤ).obj (TopCat.of (handlebody g))).homology 1 ≃ₗ[ℤ] (Fin g → ℤ) :=
  LinearEquiv.ofBijective _ bijective_handlebodyFirstHomology

theorem handlebodyFirstHomologyEquiv_apply
    (c : ((singularChains ℤ).obj (TopCat.of (handlebody g))).homology 1) :
    handlebodyFirstHomologyEquiv g c =
      torusFirstHomologyEquiv (fun _ : Fin g ↦ 2 * π) (fun _ ↦ Real.two_pi_pos.ne')
        (singularHomologyMap ℤ 1 (handlebodyHoleAngles g) c) :=
  (rfl)

/-- The class of the loop around the `k`-th hole of the handlebody, at any height, corresponds to
the `k`-th basis vector of `ℤᵍ`. -/
theorem handlebodyFirstHomologyEquiv_holeLoop (k : Fin g) (h : Icc (-1 : ℝ) 1) :
    handlebodyFirstHomologyEquiv g (H₁AddEquivHomology ℤ (TopCat.of (handlebody g))
      (loopClass ℤ (X := TopCat.of (handlebody g)) (handlebodyHoleLoop k h))) = Pi.single k 1 :=
  torusFirstHomologyEquiv_singularHomologyMap_holeLoop k h

variable (g) in
/-- **The loops around the holes form a basis of the first homology of a handlebody.** The basis
of the first integral homology group of the standard handlebody of genus `g` whose `k`-th vector is
the class of the loop around the `k`-th hole (`TauCeti.handlebodyFirstHomologyBasis_apply`). -/
def handlebodyFirstHomologyBasis :
    Module.Basis (Fin g) ℤ (((singularChains ℤ).obj (TopCat.of (handlebody g))).homology 1) :=
  .ofEquivFun (handlebodyFirstHomologyEquiv g)

/-- The `k`-th vector of `TauCeti.handlebodyFirstHomologyBasis` is the class of the loop around the
`k`-th hole, at any height `h`. -/
theorem handlebodyFirstHomologyBasis_apply (k : Fin g) (h : Icc (-1 : ℝ) 1) :
    handlebodyFirstHomologyBasis g k = H₁AddEquivHomology ℤ (TopCat.of (handlebody g))
      (loopClass ℤ (X := TopCat.of (handlebody g)) (handlebodyHoleLoop k h)) := by
  rw [handlebodyFirstHomologyBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq,
    handlebodyFirstHomologyEquiv_holeLoop, Pi.single]

instance : Module.Free ℤ (((singularChains ℤ).obj (TopCat.of (handlebody g))).homology 1) :=
  .of_basis (handlebodyFirstHomologyBasis g)

instance : Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of (handlebody g))).homology 1) :=
  .of_basis (handlebodyFirstHomologyBasis g)

/-- **The first homology of a handlebody of genus `g` has rank `g`.** -/
@[simp]
theorem finrank_handlebodyFirstHomology :
    Module.finrank ℤ (((singularChains ℤ).obj (TopCat.of (handlebody g))).homology 1) = g := by
  simp [Module.finrank_eq_card_basis (handlebodyFirstHomologyBasis g)]

/-! ### The longitudes on the boundary surface -/

/-- A point of the handlebody at height `1` lies on its boundary surface. -/
private theorem mem_frontier_handlebody_of_snd_eq_one {y : handlebody g}
    (hy : (y : ℂ × ℝ).2 = 1) : (y : ℂ × ℝ) ∈ frontier (handlebody g) := by
  have h : (y : ℂ × ℝ) ∈ frontier (planarSurface g ×ˢ Icc (-1 : ℝ) 1) := by
    rw [frontier_prod_eq, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    exact .inl ⟨subset_closure (mem_handlebody.1 y.property).1, by simp [hy]⟩
  rwa [← (Set.ext fun _ ↦ mem_handlebody : handlebody g = planarSurface g ×ˢ Icc (-1 : ℝ) 1)]
    at h

/-- The circle of radius `1` about the centre of the `k`-th hole of the handlebody of genus `g`,
at height `1`, as a map to the boundary surface of the handlebody, its frontier in `ℂ × ℝ`. -/
def handlebodyLongitudeCircle (k : Fin g) :
    C(Circle, {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)}) where
  toFun u := ⟨handlebodyHoleCircle k ⟨1, by norm_num, le_rfl⟩ u,
    mem_frontier_handlebody_of_snd_eq_one rfl⟩
  continuous_toFun := (map_continuous _).subtype_mk _

/-- The longitude around the `k`-th hole of the handlebody of genus `g`: the loop around the
`k`-th hole at height `1` (`TauCeti.handlebodyHoleLoop`), a loop on the boundary surface of the
handlebody, its frontier in `ℂ × ℝ`. -/
def handlebodyLongitude (k : Fin g) :
    Path (handlebodyLongitudeCircle k 1) (handlebodyLongitudeCircle k 1) :=
  Circle.expLoop.map (handlebodyLongitudeCircle k).continuous

@[simp]
theorem coe_handlebodyLongitude_apply (k : Fin g) (t : unitInterval) :
    ((handlebodyLongitude k t : handlebody g) : ℂ × ℝ) =
      (((2 * k + 1 - g : ℝ) : ℂ) + exp ((2 * π * t : ℝ) * I), 1) :=
  coe_handlebodyHoleLoop_apply k ⟨1, by norm_num, le_rfl⟩ t

/-- **The longitudes map to the basis of the first homology of the handlebody.** The inclusion of
the boundary surface into the handlebody of genus `g` sends the class of the `k`-th longitude to
the `k`-th vector of `TauCeti.handlebodyFirstHomologyBasis`, the class of the loop around the
`k`-th hole. -/
theorem singularHomologyMap_handlebodyLongitude (k : Fin g) :
    singularHomologyMap ℤ 1
        (ContinuousMap.subtypeVal {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)})
        (H₁AddEquivHomology ℤ _ (loopClass ℤ
          (X := TopCat.of {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)})
          (handlebodyLongitude k))) =
      handlebodyFirstHomologyBasis g k := by
  rw [ContinuousMap.singularHomologyMap_loopClass,
    handlebodyFirstHomologyBasis_apply k ⟨1, by norm_num, le_rfl⟩]
  exact congrArg _ (loopClass_eq_of_apply_eq _ _ fun _ ↦ rfl)

end TauCeti
