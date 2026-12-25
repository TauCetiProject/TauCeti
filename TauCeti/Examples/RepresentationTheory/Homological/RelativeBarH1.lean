/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.LeftInhomogeneousChains
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.H1
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Checks: the relative homology `H₁(G, H; M)` and the left-action differential

Checks of the presentation `TauCeti.RelativeBarH1 H M` of `H₁(G, H; M)` and of the left-action
differential `TauCeti.groupHomology.leftInhomogeneousChains.d`.

* For `G = ℤ`, `H = 1` and trivial `M = k`, for instance `k = ℤ`, the map `[r] ⊗ m ↦ r m` is an
  isomorphism `H₁(ℤ, 1; k) ≅ k` (`intEquiv`).
* For `G = {±1}`, `H = 1` and `M = ℤ/5` with `-1` acting by the sign, `[-1] ⊗ m ↦ m` is an
  isomorphism `H₁(G, 1; M) ≅ ℤ/5` (`signEquiv`). The relation `[1] ⊗ m = [-1] ⊗ (-m) + [-1] ⊗ m`
  imposes nothing; without the action on the coefficient it would make `H₁` vanish.
* For a sign character `ε : G →* {±1}`, the family `α(g, m) = (1 - ε g) m / 2` satisfies the
  cocycle relation, whether or not `G` is commutative (`signLift`). For the sign of `S₃` it takes
  the value `1` on `[s r] ⊗ 1` and on `[s] ⊗ 1`, and `0` on `[r] ⊗ 1`, for a transposition `s` and
  a `3`-cycle `r` (`signLift_perm_three`).
* For the element `2` of `(ℤ/7)ˣ`, of order three, acting on `ℤ/7` by multiplication, the
  left-action boundary of `[2] ⊗ 1` is `1`, while Mathlib's inverse-action boundary is `2⁻¹ - 1 = 3`
  (`d_two`, `inhomogeneousChains_d_two`). Characters of order two do not distinguish the two
  conventions, as their values are their own inverses.
-/

public section

noncomputable section

open CategoryTheory Finsupp TauCeti.groupHomology Multiplicative

namespace TauCeti.Examples.RelativeBarH1

/-! ### `H₁(ℤ, 1; k)` -/

section Int

variable (k : Type*) [CommRing k]

/-- The group `ℤ`, written multiplicatively, acting trivially on `k`. -/
abbrev intRep : Rep k (Multiplicative ℤ) := Rep.trivial k (Multiplicative ℤ) k

variable {k}

/-- For the trivial action, `r ↦ [r] ⊗ m` is additive, so `[r] ⊗ m = [1] ⊗ r m`. -/
theorem mk_int (r : ℤ) (m : k) :
    RelativeBarH1.mk ⊥ (intRep k) (ofAdd r) m =
      RelativeBarH1.mk ⊥ (intRep k) (ofAdd 1) (r * m : k) := by
  let F : ℤ →+ RelativeBarH1 (⊥ : Subgroup (Multiplicative ℤ)) (intRep k) :=
    { toFun r := RelativeBarH1.mk ⊥ (intRep k) (ofAdd r) m
      map_zero' := by rw [ofAdd_zero, RelativeBarH1.mk_one, LinearMap.zero_apply]
      map_add' a b := by rw [ofAdd_add, RelativeBarH1.mk_mul_apply, Rep.trivial_ρ_apply] }
  let F' : ℤ →+ RelativeBarH1 (⊥ : Subgroup (Multiplicative ℤ)) (intRep k) :=
    (RelativeBarH1.mk ⊥ (intRep k) (ofAdd 1)).toAddMonoidHom.comp
      ((AddMonoidHom.mulRight m).comp (Int.castAddHom k))
  have h : F = F' := AddMonoidHom.ext_int <| by simp [F, F']
  simpa [F, F'] using DFunLike.congr_fun h r

variable (k) in
/-- The map `H₁(ℤ, 1; k) → k`, `[r] ⊗ m ↦ r m`, for the trivial action. -/
def intLift : RelativeBarH1 (⊥ : Subgroup (Multiplicative ℤ)) (intRep k) →ₗ[k] k :=
  RelativeBarH1.lift (fun r : Multiplicative ℤ ↦ LinearMap.mulLeft k ((toAdd r : ℤ) : k))
    (fun g g' m ↦ by
      rw [Rep.trivial_ρ_apply, toAdd_mul, Int.cast_add]
      exact add_mul _ _ _)
    (fun g hg ↦ by simp [Subgroup.mem_bot.1 hg])

@[simp]
theorem intLift_mk (r : Multiplicative ℤ) (m : k) :
    intLift k (RelativeBarH1.mk ⊥ (intRep k) r m) = (toAdd r : ℤ) * m :=
  RelativeBarH1.lift_mk ..

variable (k) in
/-- The isomorphism `H₁(ℤ, 1; k) ≅ k`, `[r] ⊗ m ↦ r m`, for the trivial action. -/
def intEquiv : RelativeBarH1 (⊥ : Subgroup (Multiplicative ℤ)) (intRep k) ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap (intLift k) (RelativeBarH1.mk ⊥ (intRep k) (ofAdd 1))
    -- In both composites the carrier of `intRep k` is unfolded to `k`.
    (LinearMap.ext fun m ↦ (intLift_mk (ofAdd 1) m).trans <| by
      rw [toAdd_ofAdd, Int.cast_one, one_mul, LinearMap.id_apply])
    (RelativeBarH1.hom_ext fun r ↦ LinearMap.ext fun (m : k) ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, intLift_mk, LinearMap.id_comp]
      exact (mk_int (toAdd r) m).symm)

@[simp]
theorem intEquiv_mk (r : Multiplicative ℤ) (m : k) :
    intEquiv k (RelativeBarH1.mk ⊥ (intRep k) r m) = (toAdd r : ℤ) * m :=
  intLift_mk r m

end Int

/-! ### Sign characters -/

section Sign

variable {G : Type} [Group G] (ε : G →* ℤˣ)

/-- The representation of `G` on `ℤ/5` through a sign character `ε : G →* {±1}`. -/
abbrev signRep : Rep (ZMod 5) G :=
  Rep.of ((Representation.ofDistribMulAction (ZMod 5) ℤˣ (ZMod 5)).comp ε)

/-- An element `g` acts on `signRep ε` by multiplication by the sign `ε g`. -/
theorem signRep_ρ_apply (g : G) (m : ZMod 5) : (signRep ε).ρ g m = ((ε g : ℤ) : ZMod 5) * m := by
  simp [Units.smul_def]

/-- The map `H₁(G, 1; ℤ/5) → ℤ/5` given by the cocycle `α(g, m) = (1 - ε g) m / 2`, where
`1 / 2 = 3`. -/
def signLift : RelativeBarH1 ⊥ (signRep ε) →ₗ[ZMod 5] ZMod 5 :=
  RelativeBarH1.lift (fun g ↦ LinearMap.mulLeft (ZMod 5) (3 * (1 - ((ε g : ℤ) : ZMod 5))))
    (fun g g' (m : ZMod 5) ↦ by
      rw [signRep_ρ_apply]
      simp only [LinearMap.mulLeft_apply, map_mul, Units.val_mul, Int.cast_mul]
      ring)
    (fun g hg ↦ by simp [Subgroup.mem_bot.1 hg])

@[simp]
theorem signLift_mk (g : G) (m : ZMod 5) :
    signLift ε (RelativeBarH1.mk ⊥ (signRep ε) g m) = 3 * (1 - ((ε g : ℤ) : ZMod 5)) * m :=
  RelativeBarH1.lift_mk ..

end Sign

/-- For the sign action of `{±1}` on `ℤ/5`, the cocycle of `signLift` sends `(-1, m)` to `m`. -/
theorem signLift_mk_neg_one (m : ZMod 5) :
    signLift (.id ℤˣ) (RelativeBarH1.mk ⊥ (signRep (.id ℤˣ)) (-1) m) = m := by
  rw [signLift_mk]
  revert m
  decide

/-- The isomorphism `H₁({±1}, 1; ℤ/5) ≅ ℤ/5` for the sign action, sending `[-1] ⊗ m` to `m`. -/
def signEquiv : RelativeBarH1 ⊥ (signRep (.id ℤˣ)) ≃ₗ[ZMod 5] ZMod 5 :=
  LinearEquiv.ofLinearMap (signLift (.id ℤˣ)) (RelativeBarH1.mk ⊥ (signRep (.id ℤˣ)) (-1))
    (LinearMap.ext signLift_mk_neg_one)
    (RelativeBarH1.hom_ext fun g ↦ LinearMap.ext fun m ↦ by
      obtain rfl | rfl := Int.units_eq_one_or g
      · simp
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, signLift_mk_neg_one, LinearMap.id_comp])

@[simp]
theorem signEquiv_mk_neg_one (m : ZMod 5) :
    signEquiv (RelativeBarH1.mk ⊥ (signRep (.id ℤˣ)) (-1) m) = m :=
  signLift_mk_neg_one m

/-- The cocycle relation in the nonabelian group `S₃`, for the sign action on `ℤ/5`: with
`s = (0 1)` and `r` a `3`-cycle, `α(s r, 1) = 1` is the sum of `α(s, r • 1) = α(s, 1) = 1` and
`α(r, 1) = 0`. -/
theorem signLift_perm_three :
    signLift Equiv.Perm.sign (RelativeBarH1.mk ⊥ (signRep Equiv.Perm.sign)
        (Equiv.swap (0 : Fin 3) 1 * finRotate 3) (1 : ZMod 5)) = 1 ∧
      signLift Equiv.Perm.sign (RelativeBarH1.mk ⊥ (signRep Equiv.Perm.sign)
        (Equiv.swap (0 : Fin 3) 1) (1 : ZMod 5)) = 1 ∧
      signLift Equiv.Perm.sign (RelativeBarH1.mk ⊥ (signRep Equiv.Perm.sign)
        (finRotate 3) (1 : ZMod 5)) = 0 := by
  rw [signLift_mk, signLift_mk, signLift_mk]
  decide

/-! ### An element of order three -/

/-- The element `2` of `(ℤ/7)ˣ`, of order three. -/
def two : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

theorem orderOf_two : orderOf two = 3 := orderOf_eq_prime (by decide) (by decide)

/-- The multiplication action of `(ℤ/7)ˣ` on `ℤ/7`. -/
abbrev unitsRep : Rep (ZMod 7) (ZMod 7)ˣ := Rep.ofDistribMulAction (ZMod 7) (ZMod 7)ˣ (ZMod 7)

/-- A unit `g` acts on `unitsRep` by multiplication by `g`. -/
theorem unitsRep_ρ_apply (g : (ZMod 7)ˣ) (m : ZMod 7) : unitsRep.ρ g m = (g : ZMod 7) * m := by
  rw [Rep.ofDistribMulAction_ρ_apply_apply, Units.smul_def, smul_eq_mul]

/-- The left-action boundary of `[2] ⊗ 1` is `[] ⊗ (2 - 1) = [] ⊗ 1`. -/
theorem d_two : (leftInhomogeneousChains.d unitsRep 0).hom (single ![two] (1 : ZMod 7)) =
    single ![] (1 : ZMod 7) := by
  refine (leftInhomogeneousChains.d₁₀_single (A := unitsRep) two (1 : ZMod 7)).trans ?_
  rw [unitsRep_ρ_apply]
  exact congrArg (single ![]) (by decide : (two : ZMod 7) * 1 - 1 = 1)

/-- The inverse-action boundary of `[2] ⊗ 1` in Mathlib's inhomogeneous chains is
`[] ⊗ (2⁻¹ - 1) = [] ⊗ 3`. -/
theorem inhomogeneousChains_d_two :
    (_root_.groupHomology.inhomogeneousChains.d unitsRep 0).hom (single ![two] (1 : ZMod 7)) =
      single ![] (3 : ZMod 7) := by
  -- The boundary is computed for a general representation `A`, where the chains have coefficients
  -- in `A` itself; the carrier of `unitsRep` is `ZMod 7` only after unfolding.
  have h (A : Rep (ZMod 7) (ZMod 7)ˣ) (g : (ZMod 7)ˣ) (a : A) :
      (_root_.groupHomology.inhomogeneousChains.d A 0).hom (single ![g] a) =
        single ![] (A.ρ g⁻¹ a - a) := by
    refine (_root_.groupHomology.inhomogeneousChains.d_single 0 ![g] a).trans ?_
    simp [Subsingleton.elim _ (![] : Fin 0 → (ZMod 7)ˣ), sub_eq_add_neg]
  refine (h unitsRep two (1 : ZMod 7)).trans ?_
  rw [unitsRep_ρ_apply]
  exact congrArg (single ![]) (by decide : ((two⁻¹ : (ZMod 7)ˣ) : ZMod 7) * 1 - 1 = 3)

end TauCeti.Examples.RelativeBarH1
