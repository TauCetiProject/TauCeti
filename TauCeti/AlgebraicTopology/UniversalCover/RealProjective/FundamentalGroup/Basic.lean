/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.NotSimplyConnected
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Deck
public import TauCeti.Topology.Homotopy.Monodromy.SignCharacter

/-!
# The fundamental group of real projective space

For `2 ≤ n`, real projective `n`-space `RPⁿ` has fundamental group isomorphic to `ℤˣ` via the
two-sheeted antipodal quotient `mk n`.

The antipodal cover is a regular covering map with deck group `ℤˣ`, and the covering sphere `Sⁿ`
is simply connected for `2 ≤ n` by `TauCeti.simplyConnectedSpace_sphere_euclideanSpace`. The
regular-cover comparison `TauCeti.Deck.IsRegular.fundamentalGroupDeckEquiv` therefore identifies
the fundamental group of `RPⁿ` at any basepoint with the deck group itself (the opposite drops
out because the deck group is commutative), yielding

  `FundamentalGroup (RealProjectiveSpace n) x ≃* ℤˣ`.

As consequences, `RPⁿ` (for `2 ≤ n`) has a fundamental group of order 2, a nontrivial fundamental
group, is not simply connected, not contractible, and not homotopy equivalent (in particular, not
homeomorphic) to `ℝ`.

## Main declarations

* `TauCeti.RealProjectiveSpace.fundamentalGroupMulEquiv`: for `2 ≤ n`,
  `FundamentalGroup (RealProjectiveSpace n) x ≃* ℤˣ` for any basepoint `x`
  with a chosen lift `e`.
* `TauCeti.RealProjectiveSpace.fundamentalGroupMulEquiv_apply_eq_iff`: characterization of the
  isomorphism on monodromy.
* `TauCeti.RealProjectiveSpace.monodromy_fundamentalGroupMulEquiv_symm`: inverse equivalence on
  monodromy.
* `TauCeti.RealProjectiveSpace.fundamentalGroupMulEquiv_eq_one_iff`: loop class maps to `1`
  iff monodromy fixes lift.
* `TauCeti.RealProjectiveSpace.signCharacter_coverHom_eq_neg_one_iff`: the sign character of the
  antipodal cover is `-1` exactly on the nontrivial loop class.
* `TauCeti.RealProjectiveSpace.antipodalLoop`: the image of a path in the sphere from a point to
  its antipode, a loop in `RPⁿ`.
* `TauCeti.RealProjectiveSpace.fundamentalGroupMulEquiv_fromPath_antipodalLoop`: its class is sent
  to `-1`, so it generates the fundamental group.
* `TauCeti.RealProjectiveSpace.fundamentalGroupMulEquivAt`: basepoint-unconscious version
  for any `x`.
* `TauCeti.RealProjectiveSpace.isMulCommutative_fundamentalGroup`: the fundamental group is
  commutative.
* `TauCeti.RealProjectiveSpace.card_fundamentalGroup_of_two_le`:
  `Nat.card (FundamentalGroup (RealProjectiveSpace n) x) = 2`.
* `TauCeti.RealProjectiveSpace.nontrivial_fundamentalGroup`: the fundamental group is nontrivial.
* `TauCeti.RealProjectiveSpace.not_simplyConnectedSpace`: `RPⁿ` is not simply connected.
* `TauCeti.RealProjectiveSpace.not_contractibleSpace`: `RPⁿ` is not contractible.
* `TauCeti.RealProjectiveSpace.isEmpty_homotopyEquiv_real`: `RPⁿ` is not homotopy equivalent
  to `ℝ`.

## References

This is the deck-to-fundamental-group part of the computation of `π₁(RPⁿ)`. It consumes
`TauCeti.RealProjectiveSpace.isQuotientCoveringMap_mk` and
`TauCeti.RealProjectiveSpace.deckMulEquiv` from
`TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Deck`, the simple connectivity of the
covering sphere from `TauCeti.AlgebraicTopology.Sphere.SimplyConnected`, and the regular-cover
comparison `TauCeti.Deck.IsRegular.fundamentalGroupEquiv`. The equivalence construction and
monodromy proof pattern are adapted from
`TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup` for the antipodal cover.
-/

public section

namespace TauCeti

namespace RealProjectiveSpace

open Metric Deck
open scoped ContinuousMap

noncomputable section

variable (n : ℕ)

/-- **The fundamental group of real projective space `RPⁿ` (for `2 ≤ n`) is isomorphic to `ℤˣ`**,
for any basepoint `x` with a chosen lift `e` in the sphere:
`FundamentalGroup (RealProjectiveSpace n) x ≃* ℤˣ`. -/
def fundamentalGroupMulEquiv (hn : 2 ≤ n)
    {x : RealProjectiveSpace n} (e : (mk n) ⁻¹' {x}) :
    FundamentalGroup (RealProjectiveSpace n) x ≃* ℤˣ :=
  haveI := simplyConnectedSpace_sphere_euclideanSpace hn
  have hcomm : ∀ a b : deck (mk n), a * b = b * a := by
    intro a b
    obtain rfl | rfl := eq_one_or_eq_antipode n (by omega) a
    · simp
    · obtain rfl | rfl := eq_one_or_eq_antipode n (by omega) b
      · simp
      · simp [antipode_mul_self]
  ((isRegular_mk n).fundamentalGroupDeckEquiv (isCoveringMap_mk n) e hcomm).trans
    (deckMulEquiv n (by omega)).symm

/-- Characterization of the element of `ℤˣ` assigned by `fundamentalGroupMulEquiv`: a loop
class `γ` maps to `u : ℤˣ` exactly when its monodromy translate of the chosen lift `e` is
`u • (e : sphere _ 1)`. -/
@[simp]
lemma fundamentalGroupMulEquiv_apply_eq_iff (hn : 2 ≤ n)
    {x : RealProjectiveSpace n} (e : (mk n) ⁻¹' {x})
    (γ : FundamentalGroup (RealProjectiveSpace n) x) (u : ℤˣ) :
    fundamentalGroupMulEquiv n hn e γ = u ↔
      ((isCoveringMap_mk n).monodromy γ.toPath e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
        u • (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=by
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  rw [fundamentalGroupMulEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_eq,
    Deck.IsRegular.fundamentalGroupDeckEquiv_apply_eq_iff, deck.smul_eq_apply,
    deckMulEquiv_apply, eq_comm]

/-- The inverse equivalence sends an integer unit `u` to the loop class whose monodromy
translates the chosen lift by `u`. -/
@[simp]
lemma monodromy_fundamentalGroupMulEquiv_symm (hn : 2 ≤ n)
    {x : RealProjectiveSpace n} (e : (mk n) ⁻¹' {x}) (u : ℤˣ) :
    ((isCoveringMap_mk n).monodromy ((fundamentalGroupMulEquiv n hn e).symm u).toPath e :
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
        u • (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  exact (fundamentalGroupMulEquiv_apply_eq_iff n hn e
    ((fundamentalGroupMulEquiv n hn e).symm u) u).1
      (MulEquiv.apply_symm_apply _ _)

/-- A loop class maps to `1` under the fundamental group equivalence exactly when its monodromy
fixes the chosen lift. -/
lemma fundamentalGroupMulEquiv_eq_one_iff (hn : 2 ≤ n)
    {x : RealProjectiveSpace n} (e : (mk n) ⁻¹' {x})
    (γ : FundamentalGroup (RealProjectiveSpace n) x) :
    fundamentalGroupMulEquiv n hn e γ = 1 ↔
      (isCoveringMap_mk n).monodromy γ.toPath e = e := by
  rw [fundamentalGroupMulEquiv_apply_eq_iff]
  simpa using (Iff.symm Subtype.ext_iff :
    (((isCoveringMap_mk n).monodromy γ.toPath e :
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
        (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ↔
      (isCoveringMap_mk n).monodromy γ.toPath e = e))

/-- **The sign character of the antipodal cover.** For `2 ≤ n`, a loop class of `RPⁿ` has sign
character `-1`, that is, its lifts exchange the two antipodal points over the basepoint, exactly
when it is nontrivial. -/
theorem signCharacter_coverHom_eq_neg_one_iff (hn : 2 ≤ n) {x : RealProjectiveSpace n}
    (γ : FundamentalGroup (RealProjectiveSpace n) x) :
    (isCoveringMap_coverHom n).signCharacter (Set.finite_coe_iff.1 (finite_preimage_coverHom n x))
        γ = -1 ↔ γ ≠ 1 := by
  -- `coverHom n` is `mk n` only propositionally, so argue for any covering map equal to `mk n`.
  suffices h : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → RealProjectiveSpace n)
      (hp : IsCoveringMap p) (hx : (p ⁻¹' {x}).Finite), p = mk n →
        (hp.signCharacter hx γ = -1 ↔ γ ≠ 1) from
    h _ _ _ (funext (coverHom_apply n))
  rintro p hp hx rfl
  obtain ⟨e, he⟩ := mk_surjective n x
  refine (hp.signCharacter_eq_neg_one_iff (antipode_apply_ne n) (eq_or_eq_antipode_of_mk_eq n) _ γ
    ⟨e, he⟩).trans ?_
  rw [antipode_apply, ← Sphere.neg_one_smul]
  refine (fundamentalGroupMulEquiv_apply_eq_iff n hn ⟨e, he⟩ γ (-1)).symm.trans ?_
  rw [← Int.units_ne_iff_eq_neg, Ne, MulEquiv.map_eq_one_iff]

/-- **The antipodal loop.** The image in `RPⁿ` of a path `γ` in the sphere from a unit vector `v`
to its antipode `-v`. It is a loop at `mk n v`, since `mk n (-v) = mk n v`, and for `2 ≤ n` its
class is the nontrivial element of `π₁(RPⁿ, mk n v)`
(`TauCeti.RealProjectiveSpace.fundamentalGroupMulEquiv_fromPath_antipodalLoop`). -/
def antipodalLoop {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (γ : Path v (-v)) :
    Path (mk n v) (mk n v) :=
  (γ.map (continuous_mk n)).cast rfl (mk_neg n v).symm

@[simp]
theorem antipodalLoop_apply {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (γ : Path v (-v)) (t : unitInterval) : antipodalLoop n γ t = mk n (γ t) :=
  (rfl)

/-- **The antipodal loop generates `π₁(RPⁿ)`.** For `2 ≤ n` and a path `γ` in the sphere from `v`
to `-v`, the class of the antipodal loop of `γ` is sent to `-1` by
`π₁(RPⁿ, mk n v) ≃* ℤˣ` with the lift `v`: its lift from `v` is `γ` itself, which ends at `-v`. -/
theorem fundamentalGroupMulEquiv_fromPath_antipodalLoop (hn : 2 ≤ n)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (γ : Path v (-v)) :
    fundamentalGroupMulEquiv n hn ⟨v, rfl⟩
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (antipodalLoop n γ))) = -1 := by
  rw [fundamentalGroupMulEquiv_apply_eq_iff, Sphere.neg_one_smul]
  have h := (isCoveringMap_mk n).monodromy_eq_apply_one (γ := antipodalLoop n γ) (e := ⟨v, rfl⟩)
    (Γ := γ.toContinuousMap) (funext fun t ↦ (antipodalLoop_apply n γ t).symm) γ.source
  exact h.trans γ.target

/-- For `2 ≤ n`, the antipodal loop of a path in the sphere from `v` to `-v` is not
null-homotopic. -/
theorem fromPath_antipodalLoop_ne_one (hn : 2 ≤ n)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (γ : Path v (-v)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (antipodalLoop n γ)) ≠ 1 := by
  rw [Ne, ← (fundamentalGroupMulEquiv n hn ⟨v, rfl⟩).injective.eq_iff, map_one,
    fundamentalGroupMulEquiv_fromPath_antipodalLoop]
  decide

/-- For `2 ≤ n`, the square of the antipodal loop of a path in the sphere from `v` to `-v` is
null-homotopic. -/
theorem fromPath_antipodalLoop_sq (hn : 2 ≤ n)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (γ : Path v (-v)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (antipodalLoop n γ)) ^ 2 = 1 := by
  rw [← (fundamentalGroupMulEquiv n hn ⟨v, rfl⟩).injective.eq_iff, map_pow, map_one,
    fundamentalGroupMulEquiv_fromPath_antipodalLoop]
  decide

/-- **The fundamental group of real projective space `RPⁿ` (for `2 ≤ n`) is isomorphic to `ℤˣ`
for any basepoint `x`**: `FundamentalGroup (RealProjectiveSpace n) x ≃* ℤˣ`. -/
def fundamentalGroupMulEquivAt (hn : 2 ≤ n)
    (x : RealProjectiveSpace n) :
    FundamentalGroup (RealProjectiveSpace n) x ≃* ℤˣ :=
  let h := mk_surjective n x
  fundamentalGroupMulEquiv n hn ⟨h.choose, Set.mem_singleton_iff.mpr h.choose_spec⟩

/-- For `2 ≤ n`, the fundamental group of `RPⁿ` is commutative, since it is isomorphic to `ℤˣ`. -/
theorem isMulCommutative_fundamentalGroup (hn : 2 ≤ n) (x : RealProjectiveSpace n) :
    IsMulCommutative (FundamentalGroup (RealProjectiveSpace n) x) :=
  (fundamentalGroupMulEquivAt n hn x).isMulCommutative.2 inferInstance

/-- For `2 ≤ n`, the fundamental group of `RPⁿ` has
exactly two elements. -/
theorem card_fundamentalGroup_of_two_le (hn : 2 ≤ n)
    (x : RealProjectiveSpace n) :
    Nat.card (FundamentalGroup (RealProjectiveSpace n) x) = 2 := by
  rw [Nat.card_congr (fundamentalGroupMulEquivAt n hn x).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

/-- For `2 ≤ n`, the fundamental group of `RPⁿ` is
nontrivial. -/
theorem nontrivial_fundamentalGroup (hn : 2 ≤ n)
    (x : RealProjectiveSpace n) :
    Nontrivial (FundamentalGroup (RealProjectiveSpace n) x) := by
  have hunit : Nontrivial ℤˣ := ⟨(1 : ℤˣ), (-1 : ℤˣ), by decide⟩
  exact @Equiv.nontrivial _ _ (fundamentalGroupMulEquivAt n hn x).toEquiv hunit

/-- For `2 ≤ n`, real projective space `RPⁿ` is not simply connected. -/
theorem not_simplyConnectedSpace (hn : 2 ≤ n)
 :
    ¬ SimplyConnectedSpace (RealProjectiveSpace n) := by
  let x : RealProjectiveSpace n := Nonempty.some inferInstance
  have := nontrivial_fundamentalGroup n hn x
  exact not_simplyConnectedSpace_of_nontrivial_fundamentalGroup x

/-- For `2 ≤ n`, real projective space `RPⁿ` is not contractible. -/
theorem not_contractibleSpace (hn : 2 ≤ n)
 :
    ¬ ContractibleSpace (RealProjectiveSpace n) :=
  not_contractibleSpace_of_not_simplyConnectedSpace (not_simplyConnectedSpace n hn)

/-- For `2 ≤ n`, real projective space `RPⁿ` is not homotopy equivalent (in particular, not
homeomorphic) to `ℝ`. -/
theorem isEmpty_homotopyEquiv_real (hn : 2 ≤ n) : IsEmpty (RealProjectiveSpace n ≃ₕ ℝ) :=
  isEmpty_homotopyEquiv_real_of_not_simplyConnectedSpace (not_simplyConnectedSpace n hn)

end

end RealProjectiveSpace

end TauCeti
