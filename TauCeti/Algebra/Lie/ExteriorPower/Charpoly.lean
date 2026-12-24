/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Characteristic polynomials of complementary exterior Lie actions

The perfect wedge pairing identifies the induced Lie action on one exterior power with the
trace-twisted dual action on the complementary exterior power. Consequently these two actions
have the same characteristic polynomial.
-/

public section

namespace exteriorPower

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- **Complementary exterior Lie actions have trace-dual characteristic polynomials.**
If `k + l = finrank K V`, the action induced by `f` on `⋀ᵏ V` has the same characteristic
polynomial as `trace f • id - (lieMap l f)ᵛ` on `(⋀ˡ V)∨`.

This is independent of the chosen trivialization of the top exterior power, although a
trivialization is used to realize the perfect wedge pairing as a linear equivalence. -/
theorem charpoly_lieMap_eq_charpoly_trace_smul_sub_dualMap [Module.Free K V] [Module.Finite K V]
    {k l : ℕ} (hkl : k + l = Module.finrank K V) (f : Module.End K V) :
    (lieMap k f).charpoly =
      (LinearMap.trace K V f • LinearMap.id - (lieMap l f).dualMap).charpoly := by
  classical
  cases subsingleton_or_nontrivial K
  · exact Subsingleton.elim _ _
  let vol := (Module.finBasis K V).exteriorPowerFinrankEquiv
  let e : ⋀[K]^k V ≃ₗ[K] Module.Dual K (⋀[K]^l V) :=
    LinearEquiv.ofBijective (wedgePairing vol hkl)
      (LinearMap.IsPerfPair.bijective_left (wedgePairing vol hkl))
  have hconj : e.conj (lieMap k f) =
      LinearMap.trace K V f • LinearMap.id - (lieMap l f).dualMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change e (lieMap k f (e.symm x)) y =
      LinearMap.trace K V f • x y - x (lieMap l f y)
    calc
      _ = LinearMap.trace K V f * e (e.symm x) y -
          e (e.symm x) (lieMap l f y) := by
        change wedgePairing vol hkl (lieMap k f (e.symm x)) y =
          LinearMap.trace K V f * wedgePairing vol hkl (e.symm x) y -
            wedgePairing vol hkl (e.symm x) (lieMap l f y)
        exact eq_sub_of_add_eq
          (wedgePairing_lieMap_add_wedgePairing_lieMap vol hkl f (e.symm x) y)
      _ = _ := by rw [e.apply_symm_apply]; rfl
  rw [← hconj, LinearEquiv.charpoly_conj]

end exteriorPower
