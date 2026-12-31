/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.OfReal
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# The real orthogonal group in the complex unitary group

A real orthogonal matrix `g ∈ O(n)` is unitary as a complex matrix
(`Matrix.map_ofReal_mem_unitaryGroup`), and the entrywise coercion is multiplicative, so `O(n)`
is a subgroup of `U(n)`. Restricted to `SO(n)` this is the inclusion `SO(n) → U(n)`, which lands
in `SU(n)` because the determinant does not change; these are the subgroups by which one forms the
homogeneous spaces `U(n)/SO(n)` and `SU(n)/SO(n)`.

This subgroup is large enough to have only scalar matrices in its commutant: the diagonal
reflections and the transpositions generate every matrix unit, so a complex matrix commuting with
the complex matrices of all real orthogonal matrices is scalar. This is how invariance of a random
complex matrix under real orthogonal conjugation forces its mean to be scalar.

## Main definitions

* `TauCeti.orthogonalComplexMatrix`: the complex unitary matrix of `g ∈ O(n)`, as a monoid
  morphism `O(n) →* U(n)`.
* `Matrix.specialOrthogonalGroup.toUnitaryGroup`: its restriction to `SO(n)`, the inclusion
  `SO(n) →* U(n)`.
* `Matrix.specialOrthogonalGroup.toSpecialUnitaryGroup`: the inclusion `SO(n) →* SU(n)`.

## Main results

* `TauCeti.mem_range_scalar_of_forall_commute_orthogonalComplexMatrix`: a complex matrix commuting
  with every `orthogonalComplexMatrix g` is scalar.
* `Matrix.specialOrthogonalGroup.mem_range_toUnitaryGroup_iff` and
  `Matrix.specialOrthogonalGroup.mem_range_toSpecialUnitaryGroup_iff`: a (special) unitary matrix
  lies in the image of `SO(n)` exactly when it is the complex matrix of a real special orthogonal
  matrix; both inclusions are injective.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complex matrix of an element of `O(n)`, a unitary matrix. -/
def orthogonalComplexMatrix : orthogonalGroup n ℝ →* unitaryGroup n ℂ where
  toFun g := ⟨(g : Matrix n n ℝ).map (↑), map_ofReal_mem_unitaryGroup g.property⟩
  map_one' := Subtype.ext map_ofReal_one
  map_mul' g h := Subtype.ext (by simp)

/-- The entries of the complex matrix of `g ∈ O(n)`. -/
@[simp]
theorem orthogonalComplexMatrix_apply (g : orthogonalGroup n ℝ) (i j : n) :
    (orthogonalComplexMatrix g : Matrix n n ℂ) i j = ((g : Matrix n n ℝ) i j : ℂ) := by
  simp [orthogonalComplexMatrix]

/-- The complex matrix of `g ∈ O(n)` is the entrywise coercion of its real matrix. -/
theorem coe_orthogonalComplexMatrix (g : orthogonalGroup n ℝ) :
    (orthogonalComplexMatrix g : Matrix n n ℂ) = (g : Matrix n n ℝ).map (↑) :=
  (rfl)

/-- A complex matrix commuting with the complex matrix of every real orthogonal matrix is
scalar. -/
theorem mem_range_scalar_of_forall_commute_orthogonalComplexMatrix {M : Matrix n n ℂ}
    (h : ∀ g : orthogonalGroup n ℝ, Commute (orthogonalComplexMatrix g : Matrix n n ℂ) M) :
    M ∈ Set.range (scalar n) := by
  -- The diagonal reflection negating the coordinate `j` is `1 - 2 • single j j 1`, so `M`
  -- commutes with every diagonal matrix unit.
  have hsingle (j : n) : Commute (single j j (1 : ℂ)) M := by
    have hD : (orthogonalComplexMatrix (orthogonalDiagonalReflection ℝ j) : Matrix n n ℂ) =
        1 - (2 : ℂ) • single j j 1 := by
      ext a b
      rcases eq_or_ne a b with rfl | hab
      · rcases eq_or_ne a j with rfl | haj
        · norm_num
        · simp [haj, Ne.symm haj]
      · simp [single_apply, hab]
        grind
    have h2 := ((Commute.one_left M).sub_left (hD ▸ h _)).smul_left (2⁻¹ : ℂ)
    rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h2
  -- The permutation matrix of the transposition of `i` and `j` carries `single j j 1` to
  -- `single i j 1`.
  refine mem_range_scalar_of_commute_single fun i j _ ↦ ?_
  beta_reduce
  have hP : single i j (1 : ℂ) = (orthogonalComplexMatrix
      ⟨(Equiv.swap i j).permMatrix ℝ, permMatrix_mem_orthogonalGroup ℝ _⟩ : Matrix n n ℂ) *
        single j j 1 := by
    rw [coe_orthogonalComplexMatrix]
    ext a b
    rcases eq_or_ne b j with rfl | hbj
    · rw [mul_single_apply_same]
      rcases eq_or_ne a i with rfl | hai
      · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_eq_iff, hai,
          Ne.symm hai]
    · rw [mul_single_apply_of_ne (hbj := hbj)]
      simp [Ne.symm hbj]
  rw [hP]
  exact (h _).mul_left (hsingle j)

end TauCeti

namespace Matrix.specialOrthogonalGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real special orthogonal matrix, read over `ℂ`, is unitary: the inclusion `SO(n) →* U(n)`,
the restriction of `TauCeti.orthogonalComplexMatrix` to `SO(n)`. -/
def toUnitaryGroup : specialOrthogonalGroup n ℝ →* unitaryGroup n ℂ :=
  TauCeti.orthogonalComplexMatrix.comp toOrthogonalGroup

/-- The inclusion `SO(n) → U(n)` reads the entries of a real matrix as complex numbers. -/
@[simp]
theorem coe_toUnitaryGroup (R : specialOrthogonalGroup n ℝ) :
    (toUnitaryGroup R : Matrix n n ℂ) = (R : Matrix n n ℝ).map (↑) := by
  rw [toUnitaryGroup, MonoidHom.comp_apply, TauCeti.coe_orthogonalComplexMatrix,
    coe_toOrthogonalGroup]

/-- The inclusion `SO(n) → U(n)` is injective. -/
theorem toUnitaryGroup_injective :
    Function.Injective (toUnitaryGroup : specialOrthogonalGroup n ℝ →* unitaryGroup n ℂ) :=
  fun _ _ h ↦ Subtype.ext <| map_injective Complex.ofReal_injective <| by
    simpa using congrArg Subtype.val h

/-- A unitary matrix lies in the image of `SO(n)` exactly when it is the complex matrix of a real
special orthogonal matrix. -/
theorem mem_range_toUnitaryGroup_iff {A : unitaryGroup n ℂ} :
    A ∈ (toUnitaryGroup (n := n)).range ↔
      ∃ R ∈ specialOrthogonalGroup n ℝ, (A : Matrix n n ℂ) = R.map (↑) :=
  ⟨fun ⟨R, h⟩ ↦ ⟨R, R.property, h ▸ coe_toUnitaryGroup R⟩,
    fun ⟨R, hR, h⟩ ↦ ⟨⟨R, hR⟩, Subtype.ext ((coe_toUnitaryGroup _).trans h.symm)⟩⟩

/-- A real special orthogonal matrix, read over `ℂ`, is special unitary: the inclusion
`SO(n) →* SU(n)`. -/
def toSpecialUnitaryGroup : specialOrthogonalGroup n ℝ →* specialUnitaryGroup n ℂ :=
  ((unitaryGroup n ℂ).subtype.comp toUnitaryGroup).codRestrict _ fun R ↦
    mem_specialUnitaryGroup_iff.2 ⟨(toUnitaryGroup R).property, by
      simpa using (mem_specialUnitaryGroup_iff.1 R.property).2⟩

/-- The inclusion `SO(n) → SU(n)` reads the entries of a real matrix as complex numbers. -/
@[simp]
theorem coe_toSpecialUnitaryGroup (R : specialOrthogonalGroup n ℝ) :
    (toSpecialUnitaryGroup R : Matrix n n ℂ) = (R : Matrix n n ℝ).map (↑) :=
  coe_toUnitaryGroup R

/-- The inclusion `SO(n) → SU(n)` is injective. -/
theorem toSpecialUnitaryGroup_injective :
    Function.Injective
      (toSpecialUnitaryGroup : specialOrthogonalGroup n ℝ →* specialUnitaryGroup n ℂ) :=
  fun R S h ↦ toUnitaryGroup_injective <| Subtype.ext <| by
    simpa only [coe_toSpecialUnitaryGroup, coe_toUnitaryGroup] using congrArg Subtype.val h

/-- A special unitary matrix lies in the image of `SO(n)` exactly when it is the complex matrix of
a real special orthogonal matrix. -/
theorem mem_range_toSpecialUnitaryGroup_iff {A : specialUnitaryGroup n ℂ} :
    A ∈ (toSpecialUnitaryGroup (n := n)).range ↔
      ∃ R ∈ specialOrthogonalGroup n ℝ, (A : Matrix n n ℂ) = R.map (↑) :=
  ⟨fun ⟨R, h⟩ ↦ ⟨R, R.property, h ▸ coe_toSpecialUnitaryGroup R⟩,
    fun ⟨R, hR, h⟩ ↦ ⟨⟨R, hR⟩, Subtype.ext ((coe_toSpecialUnitaryGroup _).trans h.symm)⟩⟩

end Matrix.specialOrthogonalGroup
