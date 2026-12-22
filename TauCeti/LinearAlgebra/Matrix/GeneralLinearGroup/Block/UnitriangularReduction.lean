/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.GroupTheory.Subgroup.TriangularCoordinates

/-!
# Reduction of upper unitriangular matrices

Let `L` be an additive submonoid of a commutative ring `R` and `D ⊆ R` a set containing exactly one
translate of each element of `R` by `L`. Let `Γ` be a group of upper unitriangular `n × n`
matrices whose entries above the diagonal lie in `L` and which contains the elementary matrices
`1 + single a b l` for `a < b` and `l ∈ L`. Then every upper unitriangular `x` has exactly one
`γ ∈ Γ` such that all entries of `x γ` above the diagonal lie in `D`. For `R = ℝ`, `L = ℤ` and
`D = [0, 1)` this is the usual fundamental domain of the integral upper unitriangular group.

The entries above the diagonal are treated one diagonal after the other: right multiplication by a
matrix whose column agrees with that of `1` strictly between rows `a` and `b` adds its entry
`(a, b)` to that of `x` (`TauCeti.mul_apply_eq_add_of_mem_unitriangularSubgroup`).

## Main results

* `Matrix.BlockUnitriangular.mul_apply_sub_mul_apply`: multiplying on the left by an upper
  unitriangular matrix keeps the difference of the entries `(i, l)` of two matrices whose columns
  `l` agree below row `i`.
* `TauCeti.eq_of_mem_unitriangularSubgroup_of_apply_eq`: an upper unitriangular matrix is
  determined by its entries above the diagonal.
* `TauCeti.mul_apply_eq_add_of_mem_unitriangularSubgroup`: right multiplication by a matrix whose
  column `b` agrees with that of `1` strictly between rows `a` and `b` adds its entry `(a, b)`.
* `TauCeti.existsUnique_mul_apply_mem_of_unitriangularSubgroup`: the reduction.

## References

`TauCeti.existsUnique_mul_apply_mem_of_unitriangularSubgroup` and
`TauCeti.mul_apply_eq_add_of_mem_unitriangularSubgroup` are adapted from
`New.Filling.existsUnique_mul_unitriangular_mem` and its helper
`New.Filling.mul_apply_eq_add_of_unitriangular` in `src/New/Spanning/Unfolding/ReducedPoints.lean`,
and `Matrix.BlockUnitriangular.mul_apply_sub_mul_apply` from
`New.mul_apply_sub_mul_apply_of_unitriangular` in `src/Lib/General/Groups/BesselGroups.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). Here they are
stated for `TauCeti.unitriangularSubgroup` and `Matrix.BlockUnitriangular`, the latter for any
linearly ordered index type.
-/

public section

open Matrix

namespace Matrix

variable {m R : Type*} [Fintype m] [LinearOrder m] [CommRing R]

/-- Multiplying on the left by an upper unitriangular matrix `U` keeps the difference of the
entries `(i, l)` of two matrices whose columns `l` agree below row `i`. -/
theorem BlockUnitriangular.mul_apply_sub_mul_apply {U A B : Matrix m m R}
    (hU : U.BlockUnitriangular id) {i l : m} (h_below : ∀ a, i < a → A a l = B a l) :
    (U * A) i l - (U * B) i l = A i l - B i l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [hU.apply_of_eq rfl, one_apply_eq, one_mul, one_mul]
  · intro a _ ha
    obtain ha | ha := ha.lt_or_gt
    · rw [hU.blockTriangular ha, zero_mul, zero_mul, sub_zero]
    · rw [h_below a ha, sub_self]
  · simp

end Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ}

local notation "𝒰" => unitriangularSubgroup (id : Fin n → Fin n) R

/-- An upper unitriangular matrix is determined by its entries above the diagonal. -/
theorem eq_of_mem_unitriangularSubgroup_of_apply_eq {g h : GL (Fin n) R} (hg : g ∈ 𝒰) (hh : h ∈ 𝒰)
    (h_eq : ∀ a b : Fin n, a < b → g a b = h a b) : g = h := by
  ext a b
  obtain hab | hab := lt_or_ge a b
  · exact h_eq a b hab
  · rw [blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hg) a b hab,
      blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hh) a b hab]

/-- Let `g` and `γ` be upper unitriangular and `a < b`. If column `b` of `γ` agrees with that of `1`
strictly between rows `a` and `b`, then the entry `(a, b)` of `g γ` is `γ a b + g a b`. -/
theorem mul_apply_eq_add_of_mem_unitriangularSubgroup {g γ : GL (Fin n) R} (hg : g ∈ 𝒰)
    (hγ : γ ∈ 𝒰) {a b : Fin n} (hab : a < b)
    (h_between : ∀ l, a < l → l < b → γ l b = (1 : Matrix (Fin n) (Fin n) R) l b) :
    (g * γ : GL (Fin n) R) a b = γ a b + g a b := by
  have h_diff := ((mem_unitriangularSubgroup _).1 hg).mul_apply_sub_mul_apply (A := γ.val)
    (B := 1) (i := a) (l := b) fun k hak ↦ (lt_or_ge k b).elim (h_between k hak)
      (fun hbk ↦ blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hγ) k b hbk)
  rw [Matrix.mul_one, one_apply_ne hab.ne, sub_zero] at h_diff
  rw [Units.val_mul]
  linear_combination h_diff

/-- **Reduction of upper unitriangular matrices.** Let `L` be an additive submonoid of `R` and let
every element of `R` have exactly one translate by `L` in `D`. Let `Γ` be a group of upper
unitriangular matrices whose entries above the diagonal lie in `L` and which contains the
elementary matrices `1 + single a b l` for `a < b` and `l ∈ L`. Then for every upper unitriangular
`x` exactly one `γ ∈ Γ` puts all entries of `x γ` above the diagonal in `D`. -/
theorem existsUnique_mul_apply_mem_of_unitriangularSubgroup (Γ : Subgroup 𝒰) (L : AddSubmonoid R)
    {D : Set R} (hD : ∀ w : R, ∃! l : L, (l : R) + w ∈ D)
    (h_onto : ∀ a b : Fin n, a < b → ∀ l ∈ L, ∃ γ ∈ Γ,
      ((γ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 + single a b l)
    (h_mem : ∀ γ ∈ Γ, ∀ a b : Fin n, a < b → (γ : GL (Fin n) R) a b ∈ L) (x : 𝒰) :
    ∃! γ : Γ, ∀ a b : Fin n, a < b → ((x * γ : 𝒰) : GL (Fin n) R) a b ∈ D := by
  -- The entries above the diagonal are coordinates, graded by their distance from the diagonal.
  let ι := {p : Fin n × Fin n // p.1 < p.2}
  let entry (g : 𝒰) (p : ι) : R := (g : GL (Fin n) R) p.val.1 p.val.2
  let deg (p : ι) : ℕ := p.val.2.val - p.val.1.val
  have h_box (γ : Γ) : entry (x * γ) ∈ Set.univ.pi (fun _ ↦ D) ↔
      ∀ a b : Fin n, a < b → ((x * γ : 𝒰) : GL (Fin n) R) a b ∈ D :=
    ⟨fun h a b hab ↦ h ⟨(a, b), hab⟩ trivial, fun h p _ ↦ h p.val.1 p.val.2 p.property⟩
  refine (existsUnique_congr h_box).1 <|
    Subgroup.existsUnique_mul_mem_pi deg entry Γ (fun γ _ hγ ↦ ?_) (fun _ ↦ L) _ (fun _ ↦ hD)
      (fun ⟨⟨a, b⟩, hab⟩ l hl ↦ ?_) (fun γ hγ p _ ↦ h_mem γ hγ p.val.1 p.val.2 p.property)
      (fun γ _ ⟨⟨a, b⟩, hab⟩ h_low g ↦ ?_) x
  · -- the coordinates tell the elements apart
    exact Subtype.ext <| eq_of_mem_unitriangularSubgroup_of_apply_eq γ.property (one_mem _)
      fun a b hab ↦ congrFun hγ ⟨(a, b), hab⟩
  · -- the elementary matrix `1 + single a b l` moves only the coordinate `(a, b)`
    obtain ⟨γ, hγΓ, hγ⟩ := h_onto a b hab l hl
    refine ⟨γ, hγΓ, by simp [entry, hγ, one_apply_ne hab.ne], ?_⟩
    rintro ⟨⟨a', b'⟩, hab'⟩ h_ne -
    have h_position : ¬(a = a' ∧ b = b') := by
      rintro ⟨rfl, rfl⟩
      exact h_ne rfl
    simp [entry, hγ, h_position]
  · -- right multiplication adds the coordinate once those of lower degree are those of `1`
    refine mul_apply_eq_add_of_mem_unitriangularSubgroup g.property γ.property hab
      fun l hal hlb ↦ ?_
    exact h_low ⟨(l, b), hlb⟩ (Nat.sub_lt_sub_left hab hal)

end TauCeti
