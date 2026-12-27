/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.TwoTermComplex
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.ZMod

/-!
# A symmetric braiding for which `H¹(G, H) → H¹(G, T → H)` is not a homomorphism

For the trivial braiding of a two-term complex of commutative groups, the map
`H¹(G, H) → H¹(G, T → H)` of the exact sequence of a crossed module is a homomorphism
(`TauCeti.CrossedModule.H1.ofH1Hom`). This file shows that the trivial braiding cannot be replaced
by an arbitrary symmetric braiding, even when `H` is commutative and acts trivially on `T`.

The group `ℤˣ` acts trivially on `C₂ = Multiplicative (ZMod 2)` through the `ℤ`-module structure
of `ZMod 2`, the crossed module `C₂ → C₂` has trivial boundary and trivial action, and its braiding
is `{x, y} = x * y` in `ZMod 2`. For the isomorphism `sign : ℤˣ → C₂`, the class of `sign` squares
to the base point of `H¹(ℤˣ, C₂)`, while the class of `(sign, 1)` does not square to the base point
of `H¹(ℤˣ, C₂ → C₂)`, because the cup square of `sign` is the nonzero class of `H²(ℤˣ, C₂)`.
-/

public section

namespace TauCeti

namespace CrossedModule

namespace TwoTermComplexExample

open NonabelianH1

/-- The crossed module `C₂ → C₂` with trivial boundary and trivial action. -/
abbrev c2 : CrossedModule (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
  ofCommGroup 1

/-- The action of `ℤˣ` on `Multiplicative (ZMod 2)`, through the `ℤ`-module structure of
`ZMod 2`, is trivial. -/
theorem smul_c2 (g : ℤˣ) (a : Multiplicative (ZMod 2)) : g • a = a := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact one_smul _ _
  · revert a; decide

instance : ContinuousSMul ℤˣ (Multiplicative (ZMod 2)) :=
  ⟨continuous_of_discreteTopology⟩

instance : c2.IsEquivariant ℤˣ :=
  ⟨fun _ _ ↦ by simp only [smul_c2], fun _ _ _ ↦ by simp only [smul_c2]⟩

/-- The braiding `{x, y} = x * y` of `c2`, the product of `ZMod 2`. -/
def c2Braiding : c2.Braiding where
  toFun x y := Multiplicative.ofAdd (x.toAdd * y.toAdd)
  boundary_toFun x y := by simp [mul_comm x y]
  toFun_boundary_left a y := by simp
  toFun_boundary_right x b := by simp
  toFun_mul_right x y z := by simp [mul_add, ofAdd_add]
  toFun_mul_left x y z := by
    simp only [ofCommGroup_act, one_apply, MulAut.one_apply]
    rw [← ofAdd_add, toAdd_mul, add_mul, add_comm]

instance : c2Braiding.IsSymmetric :=
  ⟨by decide⟩

instance : c2Braiding.IsEquivariant ℤˣ :=
  ⟨fun _ _ _ ↦ by simp only [smul_c2]⟩

/-- The isomorphism `ℤˣ → Multiplicative (ZMod 2)`, a cocycle for the trivial action. -/
def sign : Cocycle ℤˣ (Multiplicative (ZMod 2)) where
  toFun g := if g = 1 then 1 else Multiplicative.ofAdd 1
  continuous_toFun := continuous_of_discreteTopology
  map_mul' g k := by
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      rcases Int.units_eq_one_or k with rfl | rfl <;> decide

/-- The square of the class of `sign` in `H¹(ℤˣ, C₂)` is the base point. -/
theorem mk_sign_mul_self : NonabelianH1.mk sign * NonabelianH1.mk sign = 1 := by
  rw [← NonabelianH1.mk_mul, ← NonabelianH1.mk_one]
  congr 1
  ext g
  rcases Int.units_eq_one_or g with rfl | rfl <;> decide

/-- The square of the class of `(sign, 1)` in `H¹(ℤˣ, C₂ → C₂)` is not the base point: a gauge `v`
making the defect `(g, k) ↦ {sign g, sign k}` trivial would satisfy `v 1 = 1` and
`v (-1) ^ 2 = {sign (-1), sign (-1)}`, which is the nontrivial element of `C₂`. -/
theorem ofH1_mk_sign_mul_self_ne_one :
    letI := H1.commGroupOfBraiding (G := ℤˣ) c2Braiding
    H1.ofH1 (M := c2) (NonabelianH1.mk sign) * H1.ofH1 (NonabelianH1.mk sign) ≠ 1 := by
  rw [H1.ofH1_mk, ← H1.mk_mul]
  intro h
  obtain ⟨a, v, -, hu⟩ := H1.mk_eq_one_iff.mp h
  have h₁ := hu 1 1
  have h₂ := hu (-1) (-1)
  simp only [OneCocycle.mul_defect, OneCocycle.mul_cochain, OneCocycle.ofCocycle_defect,
    OneCocycle.ofCocycle_cochain, ofCommGroup_act, one_apply, MulAut.one_apply,
    smul_c2, mul_one, Int.units_mul_self] at h₁ h₂
  -- `h₁` and `h₂` only involve the values `v 1` and `v (-1)` in `C₂`: check all four cases.
  revert h₁ h₂
  generalize v 1 = x
  generalize v (-1) = y
  revert x y
  decide

/-- **`H¹(G, H) → H¹(G, T → H)` need not be a homomorphism for a nontrivial braiding.** For the
symmetric braiding `c2Braiding`, which does not vanish identically, the map
`H¹(ℤˣ, C₂) → H¹(ℤˣ, C₂ → C₂)` does not preserve the product of the class of `sign` with itself,
although `C₂` is commutative and acts trivially on itself. -/
theorem ofH1_mk_sign_mul_self_ne :
    letI := H1.commGroupOfBraiding (G := ℤˣ) c2Braiding
    H1.ofH1 (M := c2) (NonabelianH1.mk sign * NonabelianH1.mk sign) ≠
      H1.ofH1 (NonabelianH1.mk sign) * H1.ofH1 (NonabelianH1.mk sign) := by
  rw [mk_sign_mul_self, H1.ofH1_one]
  exact ofH1_mk_sign_mul_self_ne_one.symm

end TwoTermComplexExample

end CrossedModule

end TauCeti
