/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Matrix
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The unitary root subgroup of the Heisenberg group

For an involution `σ` of a commutative ring, the equations `y = σ(x)` and
`z + σ(z) = x σ(x)` define a subgroup of the Heisenberg group. Its matrices are exactly the
upper unitriangular isometries of the signed reversal form
`!![0, 0, 1; 0, -1, 0; 1, 0, 0]`. Over a quadratic finite-field extension this is the twisted
root group in `SU₃`, including in characteristic two. For an arbitrary ring endomorphism `σ` the
same isometry condition reads `y = σ(x)`, `x = σ(y)` and `z + σ(z) = x y`
(`TauCeti.HeisenbergGroup.mem_unitarySubgroup_iff`).

Multiplication and inversion are inherited from the Heisenberg group, so the parameters obey
`(x,z)(x',z') = (x+x', z+z'+x σ(x'))`. The commutator has parameters
`(0, x σ(x') - x' σ(x))` and is central. These formulas use no division by two. Over a
nontrivial commutative ring with an involution the group is nontrivial
(`TauCeti.HeisenbergGroup.nontrivial_unitarySubgroup`).

The construction is functorial in the ring with its endomorphism. An injective ring homomorphism
intertwining `σ` and `τ` whose range contains the fixed points of `τ ∘ τ` maps the unitary root
subgroup for `σ` onto the one for `τ` (`TauCeti.HeisenbergGroup.map_unitarySubgroup`), since the
coordinates of a unitary root element are fixed by `τ ∘ τ`.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), Chapter 13.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
-/

public section

open Matrix
open scoped commutatorElement

namespace TauCeti.HeisenbergGroup

variable {R : Type*} [CommRing R] (σ : R →+* R)

/-- The upper unitriangular isometries of the signed reversal form. For an involution,
the trace of the second free coordinate equals the norm of the first. -/
def unitarySubgroup : Subgroup (HeisenbergGroup R) :=
  (Matrix.specialIsometryGroup !![0, 0, 1; 0, -1, 0; 1, 0, 0] σ).comap toSpecialLinear

/-- The unitary root subgroup is the preimage of the signed reversal isometry group. -/
theorem unitarySubgroup_eq_comap :
    unitarySubgroup σ =
      (Matrix.specialIsometryGroup !![0, 0, 1; 0, -1, 0; 1, 0, 0] σ).comap toSpecialLinear := (rfl)

variable {σ}

/-- Membership in the unitary root subgroup is preservation of the signed reversal form. -/
theorem mem_unitarySubgroup_iff_transpose_map_toMatrix_mul_mul_eq {a : HeisenbergGroup R} :
    a ∈ unitarySubgroup σ ↔
      ((toMatrix a).map σ)ᵀ * !![0, 0, 1; 0, -1, 0; 1, 0, 0] * toMatrix a =
        !![0, 0, 1; 0, -1, 0; 1, 0, 0] := by
  simp only [unitarySubgroup, Subgroup.mem_comap, Matrix.mem_specialIsometryGroup_iff,
    coe_toSpecialLinear]

namespace unitarySubgroup

/-- The middle coordinate of a unitary root element is the image of its first coordinate. -/
@[simp]
theorem y_eq (a : unitarySubgroup σ) :
    (a : HeisenbergGroup R).y = σ (a : HeisenbergGroup R).x := by
  have h := mem_unitarySubgroup_iff_transpose_map_toMatrix_mul_mul_eq.mp a.property
  have hy : -(a : HeisenbergGroup R).y + σ (a : HeisenbergGroup R).x = 0 := by
    simpa [toMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three] using
      congrFun (congrFun h 1) 2
  linear_combination -hy

/-- The square of the endomorphism fixes the first coordinate of every unitary root element. -/
@[simp]
theorem map_map_x (a : unitarySubgroup σ) :
    σ (σ (a : HeisenbergGroup R).x) = (a : HeisenbergGroup R).x := by
  have h := mem_unitarySubgroup_iff_transpose_map_toMatrix_mul_mul_eq.mp a.property
  have hx : (a : HeisenbergGroup R).x - σ (a : HeisenbergGroup R).y = 0 := by
    simpa [toMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg] using
      congrFun (congrFun h 2) 1
  simpa only [y_eq a] using (sub_eq_zero.mp hx).symm

/-- The trace of the last coordinate of a unitary root element is the norm of its first. -/
theorem z_add_map_z (a : unitarySubgroup σ) :
    (a : HeisenbergGroup R).z + σ (a : HeisenbergGroup R).z =
      (a : HeisenbergGroup R).x * σ (a : HeisenbergGroup R).x := by
  have h := mem_unitarySubgroup_iff_transpose_map_toMatrix_mul_mul_eq.mp a.property
  have hz : (a : HeisenbergGroup R).z -
      σ (a : HeisenbergGroup R).y * (a : HeisenbergGroup R).y +
      σ (a : HeisenbergGroup R).z = 0 := by
    simpa [toMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg] using
      congrFun (congrFun h 2) 2
  rw [y_eq a, map_map_x a] at hz
  linear_combination hz

/-- The square of the endomorphism fixes the last coordinate of every unitary root element. -/
@[simp]
theorem map_map_z (a : unitarySubgroup σ) :
    σ (σ (a : HeisenbergGroup R).z) = (a : HeisenbergGroup R).z := by
  have h := congrArg σ (z_add_map_z a)
  rw [map_add, map_mul, map_map_x a] at h
  linear_combination h - z_add_map_z a

end unitarySubgroup

/-- A Heisenberg element preserves the signed reversal form exactly when `y = σ x`, `x = σ y`
and `z + σ z = x * y`. -/
theorem mem_unitarySubgroup_iff {a : HeisenbergGroup R} :
    a ∈ unitarySubgroup σ ↔ a.y = σ a.x ∧ a.x = σ a.y ∧ a.z + σ a.z = a.x * a.y := by
  constructor
  · intro ha
    have hy := unitarySubgroup.y_eq ⟨a, ha⟩
    have hx := unitarySubgroup.map_map_x ⟨a, ha⟩
    have hz := unitarySubgroup.z_add_map_z ⟨a, ha⟩
    simp only at hy hx hz
    exact ⟨hy, by rw [hy, hx], by rw [hz, hy]⟩
  · rintro ⟨hy, hx, hz⟩
    rw [mem_unitarySubgroup_iff_transpose_map_toMatrix_mul_mul_eq]
    ext i j
    by_cases hij : i = 2 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := hij
      -- The (2,2) entry is exactly the trace-norm equation.
      simp [toMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three, ← hx]
      linear_combination hz
    · fin_cases i <;> fin_cases j <;>
        simp [toMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three, ← hx, ← hy] at hij ⊢

section Map

variable {S : Type*} [CommRing S] {τ : S →+* S} {f : R →+* S}

/-- A ring homomorphism `f` with `f ∘ σ = τ ∘ f` carries the unitary root subgroup for `σ` into
the unitary root subgroup for `τ`. -/
theorem map_mem_unitarySubgroup (hf : ∀ r, f (σ r) = τ (f r)) {a : HeisenbergGroup R}
    (ha : a ∈ unitarySubgroup σ) : map f a ∈ unitarySubgroup τ := by
  obtain ⟨hy, hx, hz⟩ := mem_unitarySubgroup_iff.mp ha
  refine mem_unitarySubgroup_iff.mpr ⟨?_, ?_, ?_⟩
  · simp [← hf, ← hy]
  · simp [← hf, ← hx]
  · simp [← hf, ← map_add, ← map_mul, hz]

/-- For an injective ring homomorphism `f` with `f ∘ σ = τ ∘ f`, a Heisenberg element lies in the
unitary root subgroup for `σ` exactly when its image lies in the unitary root subgroup for `τ`. -/
theorem map_mem_unitarySubgroup_iff (hf : ∀ r, f (σ r) = τ (f r)) (hinj : Function.Injective f)
    {a : HeisenbergGroup R} : map f a ∈ unitarySubgroup τ ↔ a ∈ unitarySubgroup σ := by
  refine ⟨fun ha ↦ ?_, map_mem_unitarySubgroup hf⟩
  obtain ⟨hy, hx, hz⟩ := mem_unitarySubgroup_iff.mp ha
  simp only [map_apply, ← hf, ← map_add, ← map_mul] at hy hx hz
  exact mem_unitarySubgroup_iff.mpr ⟨hinj hy, hinj hx, hinj hz⟩

/-- **The unitary root subgroup only depends on the fixed points of the squared endomorphism.**
Let `f` be an injective ring homomorphism with `f ∘ σ = τ ∘ f` whose range contains every element
fixed by `τ ∘ τ`. Then `f` maps the unitary root subgroup for `σ` onto the unitary root subgroup
for `τ`: the coordinates of a unitary root element are fixed by `τ ∘ τ`. -/
theorem map_unitarySubgroup (hf : ∀ r, f (σ r) = τ (f r)) (hinj : Function.Injective f)
    (hrange : ∀ s, τ (τ s) = s → s ∈ Set.range f) :
    (unitarySubgroup σ).map (map f) = unitarySubgroup τ := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun a ↦ map_mem_unitarySubgroup hf) ?_
  intro b hb
  obtain ⟨x, hx⟩ := hrange _ (unitarySubgroup.map_map_x ⟨b, hb⟩)
  obtain ⟨z, hz⟩ := hrange _ (unitarySubgroup.map_map_z ⟨b, hb⟩)
  have hmap : map f ⟨x, σ x, z⟩ = b := by
    ext
    · simpa using hx
    · simpa [hf, hx] using (unitarySubgroup.y_eq ⟨b, hb⟩).symm
    · simpa using hz
  exact ⟨⟨x, σ x, z⟩, (map_mem_unitarySubgroup_iff hf hinj).mp (hmap ▸ hb), hmap⟩

end Map

variable (hσ : Function.Involutive σ)

/-- For an involution `σ`, a Heisenberg element preserves the signed reversal form exactly
when `y = σ x` and `z + σ z = x * σ x`. -/
@[simp]
theorem mem_unitarySubgroup (hσ : Function.Involutive σ) {a : HeisenbergGroup R} :
    a ∈ unitarySubgroup σ ↔ a.y = σ a.x ∧ a.z + σ a.z = a.x * σ a.x := by
  rw [mem_unitarySubgroup_iff]
  constructor
  · rintro ⟨hy, -, hz⟩
    exact ⟨hy, by rw [hz, hy]⟩
  · rintro ⟨hy, hz⟩
    exact ⟨hy, by rw [hy, hσ], by rw [hz, hy]⟩

/-- Construct a unitary root element from parameters whose trace is the norm. -/
def unitaryMk (σ : R →+* R) (hσ : Function.Involutive σ)
    (x z : R) (hz : z + σ z = x * σ x) : unitarySubgroup σ :=
  ⟨⟨x, σ x, z⟩, (mem_unitarySubgroup hσ).mpr ⟨rfl, hz⟩⟩

@[simp]
theorem coe_unitaryMk (x z : R) (hz : z + σ z = x * σ x) :
    (unitaryMk σ hσ x z hz : HeisenbergGroup R) = ⟨x, σ x, z⟩ := (rfl)

namespace unitarySubgroup

/-- The two parameters uniquely determine a unitary root element. -/
@[ext]
theorem ext {a b : unitarySubgroup σ}
    (hx : (a : HeisenbergGroup R).x = (b : HeisenbergGroup R).x)
    (hz : (a : HeisenbergGroup R).z = (b : HeisenbergGroup R).z) : a = b := by
  apply Subtype.ext
  exact HeisenbergGroup.ext hx
    (by rw [unitarySubgroup.y_eq a, unitarySubgroup.y_eq b, hx]) hz

/-- The multiplication law for the two parameters of the twisted root group. -/
theorem coe_mul (a b : unitarySubgroup σ) :
    ((a * b : unitarySubgroup σ) : HeisenbergGroup R) =
      ⟨(a : HeisenbergGroup R).x + (b : HeisenbergGroup R).x,
        σ ((a : HeisenbergGroup R).x + (b : HeisenbergGroup R).x),
        (a : HeisenbergGroup R).z + (b : HeisenbergGroup R).z +
          (a : HeisenbergGroup R).x * σ (b : HeisenbergGroup R).x⟩ := by
  ext <;> simp

/-- Inversion negates the first parameter and applies the involution to the second. -/
theorem coe_inv (a : unitarySubgroup σ) :
    ((a⁻¹ : unitarySubgroup σ) : HeisenbergGroup R) =
      ⟨-(a : HeisenbergGroup R).x, σ (-(a : HeisenbergGroup R).x),
        σ (a : HeisenbergGroup R).z⟩ := by
  apply HeisenbergGroup.ext
  · rfl
  · simp
  · simp only [Subgroup.coe_inv, inv_z, unitarySubgroup.y_eq a]
    linear_combination -(unitarySubgroup.z_add_map_z a)

/-- The commutator formula for the twisted root group. -/
theorem coe_commutatorElement (a b : unitarySubgroup σ) :
    ((⁅a, b⁆ : unitarySubgroup σ) : HeisenbergGroup R) =
      ⟨0, 0, (a : HeisenbergGroup R).x * σ (b : HeisenbergGroup R).x -
        (b : HeisenbergGroup R).x * σ (a : HeisenbergGroup R).x⟩ := by
  exact (map_commutatorElement (unitarySubgroup σ).subtype a b).trans
    ((commutatorElement_eq (a : HeisenbergGroup R) (b : HeisenbergGroup R)).trans
      (by rw [unitarySubgroup.y_eq a, unitarySubgroup.y_eq b]))

/-- Every commutator in the twisted root group is central. -/
theorem commutatorElement_mem_center (a b : unitarySubgroup σ) :
    ⁅a, b⁆ ∈ Subgroup.center (unitarySubgroup σ) := by
  apply Subgroup.mem_center_iff.mpr
  intro c
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp (zAxis_le_center
    (commutatorElement_mem_zAxis (a : HeisenbergGroup R) (b : HeisenbergGroup R))) c

end unitarySubgroup

/-- Every unitary root element is given by its two parameters. -/
@[simp]
theorem unitaryMk_eta (a : unitarySubgroup σ) :
    unitaryMk σ hσ (a : HeisenbergGroup R).x (a : HeisenbergGroup R).z
      (unitarySubgroup.z_add_map_z a) = a := by
  apply unitarySubgroup.ext <;> rfl

/-- Zero parameters give the identity of the unitary root group. -/
@[simp]
theorem unitaryMk_zero_zero : unitaryMk σ hσ 0 0 (by simp) = 1 := by
  apply unitarySubgroup.ext <;> rfl

/-- Multiplication of root elements adds the first parameters and includes the cross term. -/
@[simp]
theorem unitaryMk_mul_unitaryMk (x z x' z' : R)
    (hz : z + σ z = x * σ x) (hz' : z' + σ z' = x' * σ x') :
    unitaryMk σ hσ x z hz * unitaryMk σ hσ x' z' hz' =
      unitaryMk σ hσ (x + x') (z + z' + x * σ x') (by
        simp only [map_add, map_mul, hσ x']
        linear_combination hz + hz') := by
  apply unitarySubgroup.ext <;> rfl

/-- Inversion negates the first parameter and maps the second parameter by `σ`. -/
@[simp]
theorem unitaryMk_inv (x z : R) (hz : z + σ z = x * σ x) :
    (unitaryMk σ hσ x z hz)⁻¹ =
      unitaryMk σ hσ (-x) (σ z) (by simpa [hσ z, add_comm] using hz) := by
  apply Subtype.ext
  exact (unitarySubgroup.coe_inv _).trans (by simp)

/-- Root elements are equal exactly when both parameters agree. -/
@[simp]
theorem unitaryMk_inj (x z x' z' : R)
    (hz : z + σ z = x * σ x) (hz' : z' + σ z' = x' * σ x') :
    unitaryMk σ hσ x z hz = unitaryMk σ hσ x' z' hz' ↔ x = x' ∧ z = z' := by
  constructor
  · intro h
    exact ⟨congrArg (fun a : unitarySubgroup σ ↦ (a : HeisenbergGroup R).x) h,
      congrArg (fun a : unitarySubgroup σ ↦ (a : HeisenbergGroup R).z) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A root element is the identity exactly when both parameters vanish. -/
@[simp]
theorem unitaryMk_eq_one_iff (x z : R) (hz : z + σ z = x * σ x) :
    unitaryMk σ hσ x z hz = 1 ↔ x = 0 ∧ z = 0 := by
  rw [← unitaryMk_zero_zero hσ, unitaryMk_inj]

/-- The commutator of root elements is the central root element given by the alternating norm. -/
theorem commutatorElement_unitaryMk (x z x' z' : R)
    (hz : z + σ z = x * σ x) (hz' : z' + σ z' = x' * σ x') :
    ⁅unitaryMk σ hσ x z hz, unitaryMk σ hσ x' z' hz'⁆ =
      unitaryMk σ hσ 0 (x * σ x' - x' * σ x) (by
        simp only [map_sub, map_mul, hσ x, hσ x', map_zero, zero_mul]
        ring) := by
  apply Subtype.ext
  exact (unitarySubgroup.coe_commutatorElement _ _).trans (by simp)

/-- **The unitary root group is nontrivial** over every nontrivial commutative ring with an
involution `σ`, including `σ = id`. -/
theorem nontrivial_unitarySubgroup [Nontrivial R] (hσ : Function.Involutive σ) :
    Nontrivial (unitarySubgroup σ) := by
  -- The parameters `(2, 2)` satisfy the trace equation, and are nontrivial unless `2 = 0`, in
  -- which case the parameters `(0, 1)` do.
  by_cases h₂ : (2 : R) = 0
  · refine nontrivial_of_ne (unitaryMk σ hσ 0 1 (by simp [one_add_one_eq_two, h₂])) 1 ?_
    simp
  · refine nontrivial_of_ne (unitaryMk σ hσ 2 2 (by rw [map_ofNat]; ring)) 1 ?_
    simpa using h₂

end TauCeti.HeisenbergGroup
