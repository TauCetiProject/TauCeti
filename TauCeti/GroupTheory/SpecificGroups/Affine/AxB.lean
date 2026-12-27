/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# The positive affine group of the real line

The group of maps `x ↦ a x + b` with `a > 0` is the semidirect product of real translations
by the positive units, using the restriction of `TauCeti.affineAction`. We use coordinates
`(a, b)` in this order for integration.
They identify the group with an open half-plane, with multiplication
`(a, b) (a', b') = (a a', a b' + b)`.

See Klimyk and Vilenkin, *Representations of Lie Groups and Special Functions*, §2.8.
-/

public section

open Topology

namespace TauCeti

/-- The orientation-preserving affine group of the real line. -/
abbrev AxB :=
  Multiplicative ℝ ⋊[(affineAction ℝ).comp (Units.posSubgroup ℝ).subtype] (Units.posSubgroup ℝ)

namespace AxB

/-- The dilation factor of a positive affine map. -/
def a (g : AxB) : ℝ := g.right.val.val

/-- The translation term of a positive affine map. -/
def b (g : AxB) : ℝ := g.left.toAdd

theorem a_def (g : AxB) : g.a = g.right.val.val := (rfl)
theorem b_def (g : AxB) : g.b = g.left.toAdd := (rfl)

/-- Every dilation factor is strictly positive. -/
@[simp]
theorem a_pos (g : AxB) : 0 < g.a := (Units.mem_posSubgroup _).mp g.right.property

@[simp] theorem a_ne_zero (g : AxB) : g.a ≠ 0 := g.a_pos.ne'

@[ext]
theorem ext {g h : AxB} (ha : g.a = h.a) (hb : g.b = h.b) : g = h :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective hb) (Subtype.ext (Units.ext ha))

/-- The affine map with dilation `a` and translation `b`. -/
noncomputable def mk (a b : ℝ) (ha : 0 < a) : AxB :=
  ⟨Multiplicative.ofAdd b, ⟨Units.mk0 a ha.ne', (Units.mem_posSubgroup _).mpr ha⟩⟩

@[simp] theorem a_mk (a b : ℝ) (ha : 0 < a) : (mk a b ha).a = a := (rfl)
@[simp] theorem b_mk (a b : ℝ) (ha : 0 < a) : (mk a b ha).b = b := (rfl)

@[simp] theorem mk_a_b (g : AxB) : mk g.a g.b g.a_pos = g := ext (a_mk ..) (b_mk ..)

@[simp] theorem one_a : (1 : AxB).a = 1 := (rfl)
@[simp] theorem one_b : (1 : AxB).b = 0 := (rfl)

@[simp] theorem mul_a (g h : AxB) : (g * h).a = g.a * h.a := (rfl)

@[simp] theorem mul_b (g h : AxB) : (g * h).b = g.a * h.b + g.b := by
  simp only [a_def, b_def, SemidirectProduct.mul_left, toAdd_mul, MonoidHom.comp_apply,
    Subgroup.coe_subtype, affineAction_apply_toAdd, add_comm]

@[simp] theorem inv_a (g : AxB) : g⁻¹.a = g.a⁻¹ := by
  simp [a_def]

@[simp] theorem inv_b (g : AxB) : g⁻¹.b = -(g.a⁻¹ * g.b) :=
  eq_neg_of_add_eq_zero_left (by
    simpa only [mul_b, inv_a, one_b, add_comm] using congrArg b (inv_mul_cancel g))

/-- Coordinates in the open half-plane, dilation first. -/
def coords (g : AxB) : ℝ × ℝ := (g.a, g.b)

@[simp] theorem coords_apply (g : AxB) : g.coords = (g.a, g.b) := (rfl)

/-- Left translation dilates both coordinates and translates the second. -/
theorem coords_mul_left (g : AxB) :
    coords ∘ (g * ·) = (fun p : ℝ × ℝ ↦ (g.a * p.1, g.a * p.2 + g.b)) ∘ coords := by
  simp only [Function.comp_def, coords_apply, mul_a, mul_b]

/-- Right translation dilates the first coordinate and shears the second. -/
theorem coords_mul_right (g : AxB) :
    coords ∘ (· * g) = (fun p : ℝ × ℝ ↦ (p.1 * g.a, p.1 * g.b + p.2)) ∘ coords := by
  simp only [Function.comp_def, coords_apply, mul_a, mul_b]

/-- The coordinate image is exactly the positive half-plane. -/
theorem range_coords : Set.range coords = {p : ℝ × ℝ | 0 < p.1} := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩
    exact g.a_pos
  · intro hp
    exact ⟨mk p.1 p.2 hp, by simp⟩

/-- The usual coordinate topology of the positive affine group. -/
instance : TopologicalSpace AxB := TopologicalSpace.induced coords inferInstance

/-- Coordinates identify the group with the open right half-plane. -/
theorem isOpenEmbedding_coords : IsOpenEmbedding coords where
  eq_induced := rfl
  injective _ _ h := ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  isOpen_range := by rw [range_coords]; exact isOpen_lt continuous_const continuous_fst

instance : T2Space AxB := isOpenEmbedding_coords.isEmbedding.t2Space
instance : SecondCountableTopology AxB := isOpenEmbedding_coords.isEmbedding.secondCountableTopology
instance : LocallyCompactSpace AxB := isOpenEmbedding_coords.locallyCompactSpace

@[fun_prop]
theorem continuous_a : Continuous a := isOpenEmbedding_coords.continuous.fst

@[fun_prop]
theorem continuous_b : Continuous b := isOpenEmbedding_coords.continuous.snd

/-- A family of affine maps is continuous exactly when both coordinates are continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → AxB} :
    Continuous f ↔ Continuous (fun x ↦ (f x).a) ∧ Continuous (fun x ↦ (f x).b) := by
  rw [isOpenEmbedding_coords.isEmbedding.continuous_iff]
  exact continuous_prodMk

instance : IsTopologicalGroup AxB where
  continuous_mul := by
    simp only [continuous_iff, mul_a, mul_b]
    constructor <;> fun_prop
  continuous_inv := by
    simp only [continuous_iff, inv_a, inv_b]
    have h := continuous_a.inv₀ fun g ↦ g.a_pos.ne'
    exact ⟨h, (h.mul continuous_b).neg⟩

end AxB

end TauCeti
