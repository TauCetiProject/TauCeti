/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic

/-!
# String lattices and the map shortening a string

In string-power coordinates the string part of a glued lattice has coefficient lines scaled by
`a^(s-i) * (star a)^(-1-i)` for a string of length `s`. The enlarged string lattice adds an
inverse level factor at nonpositive grades; the intersection lattice adds it only at negative
grades. On these coefficient lattices the string map takes the enlarged lattice onto the
intersection lattice of the next shorter string, scaled by `a`.

The formula and the shortening identity are those of `New.Grading.SpansLattice` in
`New/UpperBound/Seesaw/StandardLines.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti

variable {A : Type*} [CommRing A] [Star A]

/-- The coefficient of the `i`th generator of a length-`s` glued string lattice. The inverse
level factor occurs when `k ≤ 2*i`. The cutoffs `k = s - 1` and `k = s` describe nonpositive
and negative grades, respectively. -/
def gluedStringScale (s k : ℕ) (N a : Aˣ) (i : Fin s) : A :=
  (a : A) ^ (s - i.val) * star (↑a⁻¹ : A) ^ (i.val + 1) *
    (if 2 * i.val < k then 1 else (↑N⁻¹ : A))

/-- The coefficient line is scaled by the powers of `a` and its conjugate and, past the cutoff,
by the inverse level. -/
theorem gluedStringScale_def (s k : ℕ) (N a : Aˣ) (i : Fin s) :
    gluedStringScale s k N a i =
      (a : A) ^ (s - i.val) * star (↑a⁻¹ : A) ^ (i.val + 1) *
        (if 2 * i.val < k then 1 else (↑N⁻¹ : A)) := (rfl)

variable (R : Type*) [CommSemiring R] [Algebra R A]

/-- The `R`-span of the string powers scaled by `gluedStringScale`. Its vectors have zero
coordinates in the definite block `X`. -/
noncomputable def gluedStringPowerLattice (X : Type*) (s k : ℕ) (N a : Aˣ) (c : A) :
    Submodule R (X ⊕ Fin s → A) :=
  Submodule.span R (Set.range fun i : Fin s ↦
    gluedStringScale s k N a i • stringPower X s (N : A) c i.val)

/-- Membership in the string lattice is an expansion with integral coefficients on the
scaled string powers. -/
theorem mem_gluedStringPowerLattice_iff (X : Type*) (s k : ℕ) (N a : Aˣ) (c : A)
    {v : X ⊕ Fin s → A} :
    v ∈ gluedStringPowerLattice R X s k N a c ↔ ∃ t : Fin s → R,
      ∑ i, t i • (gluedStringScale s k N a i • stringPower X s (N : A) c i.val) = v := by
  rw [gluedStringPowerLattice, Submodule.mem_span_range_iff_exists_fun]

/-- A vector is in the string lattice exactly when it vanishes on the definite block and
its string coordinates lie on the corresponding integral coefficient lines. -/
theorem mem_gluedStringPowerLattice_iff_coordinates (X : Type*) (s k : ℕ)
    (N a : Aˣ) (c : A) {v : X ⊕ Fin s → A} :
    v ∈ gluedStringPowerLattice R X s k N a c ↔ (∀ x : X, v (.inl x) = 0) ∧
      ∀ i : Fin s, ∃ t : R, t •
        (gluedStringScale s k N a i * stringPowerCoeff s (N : A) c i.val) = v (.inr i) := by
  have hsum (t : Fin s → R) :
      ∑ i, t i • (gluedStringScale s k N a i • stringPower X s (N : A) c i.val) =
        ∑ i, (t i • gluedStringScale s k N a i) • stringPower X s (N : A) c i.val := by
    simp only [smul_assoc]
  have hcoord (t : Fin s → R) (i : Fin s) :
      (∑ j, t j • (gluedStringScale s k N a j • stringPower X s (N : A) c j.val)) (.inr i) =
        t i • (gluedStringScale s k N a i * stringPowerCoeff s (N : A) c i.val) := by
    rw [hsum, sum_smul_stringPower_inr, smul_mul_assoc]
  rw [mem_gluedStringPowerLattice_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨fun x ↦ by simp, fun i ↦ ⟨t i, (hcoord t i).symm⟩⟩
  · rintro ⟨hX, h⟩
    choose t ht using h
    refine ⟨t, funext fun x ↦ ?_⟩
    rcases x with x | i
    · simp [hX x]
    · exact (hcoord t i).trans (ht i)

/-- The image of the enlarged lattice of a string of length `s + 1` is `a` times the
intersection lattice of a string of length `s`. In these two lattices the inverse level
factor occurs at the same indices: nonpositive grades of the source become negative grades
of the target. The last source line is killed. -/
theorem map_stringMap_gluedStringPowerLattice_plus {X X' : Type*} [Fintype X]
    (s : ℕ) (N a : Aˣ) {c : A} (hc : IsUnit c) :
    (gluedStringPowerLattice R X (s + 1) s N a c).map
        ((stringMap X X' s (N : A) c).mulVecLin.restrictScalars R) =
      (a : A) • gluedStringPowerLattice R X' s s N a c := by
  simp only [gluedStringPowerLattice, Submodule.map_span, Submodule.smul_span]
  let w (i : Fin (s + 1)) :=
    gluedStringScale (s + 1) s N a i • stringPower X' s (N : A) c i.val
  have hw : ((stringMap X X' s (N : A) c).mulVecLin.restrictScalars R) ''
      Set.range (fun i : Fin (s + 1) ↦
        gluedStringScale (s + 1) s N a i • stringPower X (s + 1) (N : A) c i.val) =
      Set.range w := by
    rw [← Set.range_comp']
    congr 1
    funext i
    simp only [LinearMap.restrictScalars_apply, map_smul, mulVecLin_apply,
      stringMap_mulVec_stringPower hc, w]
  rw [hw]
  have hcast (i : Fin s) : w i.castSucc = (a : A) •
      (gluedStringScale s s N a i • stringPower X' s (N : A) c i.val) := by
    have hpow : s + 1 - i.val = (s - i.val) + 1 := by omega
    simp only [w, gluedStringScale_def, Fin.val_castSucc, hpow, pow_succ', mul_assoc, mul_smul]
  have hlast : w (Fin.last s) = 0 := by simp [w]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hlast]
      exact Submodule.zero_mem _
    · rw [hcast]
      exact Submodule.subset_span (Set.smul_mem_smul_set (Set.mem_range_self j))
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    dsimp only
    rw [← hcast i]
    exact Submodule.subset_span (Set.mem_range_self i.castSucc)

end TauCeti
