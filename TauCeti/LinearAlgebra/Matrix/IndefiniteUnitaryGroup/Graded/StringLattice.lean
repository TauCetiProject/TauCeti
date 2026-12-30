/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.StringMap
import TauCeti.LinearAlgebra.Matrix.Triangular.TwoSided

/-!
# The string map on graded lattices

A lattice map that agrees with a scaled string map in degree `-1` induces that string map
from the projection of the source lattice onto the string to the intersection of the target
lattice with the target string. One only needs the lattices to be stable under their grade
projections, not under projection onto the string: the string projection can separate two
coordinates of the same grade, and need not preserve an odd glued lattice.

If a lattice map agrees with the scaled string map in all negative degrees, two Bessel elements
transport it to a map of the moved lattices with the same agreement. When the moved lattices are
stable under the grade projections, `TauCeti.mapsTo_smul_stringMap_of_mem_gradedBesselGroup` gives
the scaled string map from the moved source projection into the moved target intersection.

## References

These are the lattice-transport and homogeneous-component steps of
`New.Grading.smul_map_stringMapFin_latticePlus_le` with
`New.Grading.hasDegreeGe_zero_mul_mul_sub`
in `New/UpperBound/Seesaw/Frequency.lean` of [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/Frequency.lean

## Glued string-power lattices

We define coefficient models for the string projection and intersection of a glued lattice,
with lines scaled by `a^(s-i) * (star (a⁻¹))^(i+1)` for a string of length `s`. The projection
model adds an inverse level factor at nonpositive grades; the intersection model adds it only
at negative grades. For unit `c`, the string map takes the projection model onto the
intersection model of the next shorter string, scaled by `a`.

The formula and the shortening identity are those of `New.Grading.SpansLattice` in
`New/UpperBound/Seesaw/StandardLines.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open Matrix

namespace TauCeti

section

open Set

variable {X X' A : Type*} [Ring A] [Fintype X] {s : ℕ}

/-- Suppose `M` sends `L` into `L'`, both submodules are stable under projection to each
grade, and `M` agrees in degree `-1` with `a` times the string map. Then the scaled string
map sends the string projection of `L` into the string intersection of `L'`. -/
theorem mapsTo_smul_stringMap_of_degreeComponent_eq {R : Type*} [Semiring R] [Module R A]
    {N c a : A} {L : Submodule R (X ⊕ Fin (s + 1) → A)}
    {L' : Submodule R (X' ⊕ Fin s → A)} {M : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) A}
    (hM : MapsTo (M *ᵥ ·) L L')
    (hL : ∀ p : ℤ, MapsTo (fun v : X ⊕ Fin (s + 1) → A ↦
      (gradedGrade X (s + 1) ⁻¹' {p}).indicator v) L L)
    (hL' : ∀ p : ℤ, MapsTo (fun v : X' ⊕ Fin s → A ↦
      (gradedGrade X' s ⁻¹' {p}).indicator v) L' L')
    (hcomp : M.degreeComponent (gradedGrade X (s + 1)) (gradedGrade X' s) (-1) =
      a • stringMap X X' s N c) :
    MapsTo (fun v : Fin (s + 1) → A ↦ (a • stringMap X X' s N c) *ᵥ Sum.elim 0 v)
      ((fun v : X ⊕ Fin (s + 1) → A ↦ v ∘ Sum.inr) '' (L : Set _))
      ((L' : Set _) ∩ {v | ∀ i, v (.inl i) = 0}) := by
  have hmap := M.mapsTo_degreeComponent_mulVec hM hL hL' (-1)
  rw [hcomp] at hmap
  rintro _ ⟨v, hv, rfl⟩
  have hsame : (a • stringMap X X' s N c) *ᵥ Sum.elim 0 (v ∘ Sum.inr) =
      (a • stringMap X X' s N c) *ᵥ v := by
    simp only [smul_mulVec, stringMap_mulVec, Sum.elim_inr, Function.comp_apply]
  have htarget : (a • stringMap X X' s N c) *ᵥ v ∈
      (L' : Set _) ∩ {w | ∀ i, w (.inl i) = 0} := by
    refine ⟨hmap hv, fun i ↦ ?_⟩
    simp [smul_mulVec, stringMap_mulVec]
  simpa only [hsame] using htarget

end

/-! ### Transporting the lattice map by Bessel elements -/

section BesselTransport

open Set

variable {X X' R A : Type*} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Semiring R] [CommRing A] [StarRing A] [Module R A] [IsScalarTower R A A]
  {s : ℕ} {N N' c a : A}

/-- Suppose a matrix `M` sends `L` into `L'` and agrees below degree zero with `a` times the
string map. Move the two lattices by source and target Bessel elements `g` and `δ`. If the
moved lattices are stable under the respective grade projections, the scaled string map sends
the string projection of the moved source into the string intersection of the moved target. -/
theorem mapsTo_smul_stringMap_of_mem_gradedBesselGroup
    {g : unitaryGroupOf (gradedGram X (s + 1) N)} (hg : g ∈ gradedBesselGroup X (s + 1) N)
    {δ : unitaryGroupOf (gradedGram X' s N')} (hδ : δ ∈ gradedBesselGroup X' s N')
    {L : Submodule R (X ⊕ Fin (s + 1) → A)} {L' : Submodule R (X' ⊕ Fin s → A)}
    {M : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) A} (hM : MapsTo (M *ᵥ ·) L L')
    (hcomp : ∀ i j, gradedGrade X' s i < gradedGrade X (s + 1) j →
      M i j = (a • stringMap X X' s N c) i j)
    (hgL : ∀ p : ℤ, MapsTo (fun v : X ⊕ Fin (s + 1) → A ↦
      (gradedGrade X (s + 1) ⁻¹' {p}).indicator v)
      (SetLike.coe (L.map (g.val.val.mulVecLin.restrictScalars R)))
      (SetLike.coe (L.map (g.val.val.mulVecLin.restrictScalars R))))
    (hδL : ∀ p : ℤ, MapsTo (fun v : X' ⊕ Fin s → A ↦
      (gradedGrade X' s ⁻¹' {p}).indicator v)
      (SetLike.coe (L'.map (δ.val.val.mulVecLin.restrictScalars R)))
      (SetLike.coe (L'.map (δ.val.val.mulVecLin.restrictScalars R)))) :
    MapsTo (fun v : Fin (s + 1) → A ↦ (a • stringMap X X' s N c) *ᵥ Sum.elim 0 v)
      ((fun v : X ⊕ Fin (s + 1) → A ↦ v ∘ Sum.inr) ''
        (L.map (g.val.val.mulVecLin.restrictScalars R) : Set _))
      ((L'.map (δ.val.val.mulVecLin.restrictScalars R) : Set _) ∩ {v | ∀ i, v (.inl i) = 0}) := by
  let G := (g⁻¹).val.val
  let D := δ.val.val
  let T := a • stringMap X X' s N c
  have hG := raisesDegree_zero_iff_blockTriangular.mp
    (raisesDegree_of_mem_gradedBesselGroup (inv_mem hg))
  have hD := raisesDegree_zero_iff_blockTriangular.mp (raisesDegree_of_mem_gradedBesselGroup hδ)
  have hdegree : (D * M * G).degreeComponent (gradedGrade X (s + 1)) (gradedGrade X' s) (-1) =
      T := by
    refine Matrix.degreeComponent_eq_iff.2 ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · -- In this entry the surviving terms come from the negative degrees of `M`.
      have hagree : (D * M * G) i j = (D * T * G) i j := by
        refine hD.mul_mul_apply_congr hG fun k l hk hl ↦ ?_
        simp only [Function.comp_apply, OrderDual.toDual_le_toDual] at hk hl
        simpa only [T] using hcomp k l (by omega)
      have hT := mul_stringMap_mul_sub_stringMap_apply_eq_zero c (inv_mem hg) hδ
        (k := i) (l := j) (by omega)
      rw [Matrix.sub_apply, sub_eq_zero] at hT
      refine hagree.trans ?_
      dsimp only [T, D, G]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, hT]
    · dsimp only [T]
      rw [Matrix.smul_apply, stringMap_apply_eq_zero_of_ne N c (k := i) (l := j) (by omega),
        smul_zero]
  have hcancel (x : X ⊕ Fin (s + 1) → A) : G *ᵥ (g.val.val *ᵥ x) = x := by
    dsimp only [G]
    rw [Subgroup.coe_inv, mulVec_mulVec, Units.inv_mul, one_mulVec]
  refine mapsTo_smul_stringMap_of_degreeComponent_eq (M := D * M * G) ?_ hgL hδL hdegree
  intro y hy
  rw [SetLike.mem_coe, Submodule.mem_map] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨M *ᵥ x, hM hx, ?_⟩
  simp only [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec, hcancel, D]

end BesselTransport

open scoped Pointwise

variable {A : Type*}

/-- The coefficient of the `i`th generator of a length-`s` glued string lattice: the product
of the `(s-i)`th power of `a` and the `(i+1)`st power of `star` applied to the inverse of `a`.
The inverse level factor occurs when `k ≤ 2*i`. The cutoffs `k = s - 1` and `k = s` describe
nonpositive and negative grades, respectively. -/
def gluedStringScale [Monoid A] [Star A] (s k : ℕ) (N a : Aˣ) (i : Fin s) : A :=
  (a : A) ^ (s - i.val) * star (↑a⁻¹ : A) ^ (i.val + 1) *
    (if 2 * i.val < k then 1 else (↑N⁻¹ : A))

/-- The scale is the product of the two powers of `a` and its starred inverse, with a
cutoff-dependent level factor. -/
theorem gluedStringScale_def [Monoid A] [Star A] (s k : ℕ) (N a : Aˣ) (i : Fin s) :
    gluedStringScale s k N a i =
      (a : A) ^ (s - i.val) * star (↑a⁻¹ : A) ^ (i.val + 1) *
        (if 2 * i.val < k then 1 else (↑N⁻¹ : A)) := (rfl)

/-- Below the cutoff the scale has no inverse level factor. -/
@[simp] theorem gluedStringScale_of_lt [Monoid A] [Star A] (s k : ℕ) (N a : Aˣ)
    (i : Fin s) (h : 2 * i.val < k) :
    gluedStringScale s k N a i = (a : A) ^ (s - i.val) * star (↑a⁻¹ : A) ^ (i.val + 1) := by
  simp [gluedStringScale_def, h]

/-- At or above the cutoff the scale includes the inverse level factor. -/
@[simp] theorem gluedStringScale_of_le [Monoid A] [Star A] (s k : ℕ) (N a : Aˣ)
    (i : Fin s) (h : k ≤ 2 * i.val) :
    gluedStringScale s k N a i =
      (a : A) ^ (s - i.val) * star (↑a⁻¹ : A) ^ (i.val + 1) * (↑N⁻¹ : A) := by
  simp [gluedStringScale_def, not_lt.mpr h]

/-- The scale is a unit precisely when the starred inverse of `a` is a unit; in particular,
this holds for a multiplicative star. -/
@[simp] theorem isUnit_gluedStringScale_iff [Monoid A] [Star A] (s k : ℕ) (N a : Aˣ)
    (i : Fin s) : IsUnit (gluedStringScale s k N a i) ↔ IsUnit (star (↑a⁻¹ : A)) := by
  rw [gluedStringScale_def, ← Units.val_pow_eq_pow_val]
  split <;> simp only [mul_one, Units.isUnit_mul_units, Units.isUnit_units_mul,
    isUnit_pow_succ_iff]

variable [CommRing A] [Star A] (R : Type*) [CommSemiring R] [Algebra R A]

/-- The `R`-span of the string powers scaled by `gluedStringScale`. Its vectors have zero
coordinates in the definite block `X`. -/
noncomputable def gluedStringPowerLattice (X : Type*) (s k : ℕ) (N a : Aˣ) (c : A) :
    Submodule R (X ⊕ Fin s → A) :=
  Submodule.span R (Set.range fun i : Fin s ↦
    gluedStringScale s k N a i • stringPower X s (N : A) c i.val)

/-- The glued string-power lattice is the `R`-span of the individually scaled string powers. -/
theorem gluedStringPowerLattice_def (X : Type*) (s k : ℕ) (N a : Aˣ) (c : A) :
    gluedStringPowerLattice R X s k N a c =
      Submodule.span R (Set.range fun i : Fin s ↦
        gluedStringScale s k N a i • stringPower X s (N : A) c i.val) := (rfl)

/-- Each scaled string power belongs to the coefficient lattice. -/
@[simp] theorem gluedStringScale_smul_stringPower_mem (X : Type*) (s k : ℕ)
    (N a : Aˣ) (c : A) (i : Fin s) :
    gluedStringScale s k N a i • stringPower X s (N : A) c i.val ∈
      gluedStringPowerLattice R X s k N a c := by
  rw [gluedStringPowerLattice_def]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- To bound the coefficient lattice by a submodule, it suffices to bound its scaled
string powers. -/
theorem gluedStringPowerLattice_le_iff (X : Type*) (s k : ℕ) (N a : Aˣ) (c : A)
    {L : Submodule R (X ⊕ Fin s → A)} :
    gluedStringPowerLattice R X s k N a c ≤ L ↔ ∀ i : Fin s,
      gluedStringScale s k N a i • stringPower X s (N : A) c i.val ∈ L := by
  simp only [gluedStringPowerLattice_def, Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe]

/-- A vector is in the string lattice exactly when it vanishes on the definite block and
its string coordinates are `R`-multiples of the corresponding displayed generators. -/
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
  rw [gluedStringPowerLattice_def, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨fun x ↦ by simp, fun i ↦ ⟨t i, (hcoord t i).symm⟩⟩
  · rintro ⟨hX, h⟩
    choose t ht using h
    refine ⟨t, funext fun x ↦ ?_⟩
    rcases x with x | i
    · simp [hX x]
    · exact (hcoord t i).trans (ht i)

/-- For unit `c`, membership of a sum in string-power coordinates is equivalent to each
coefficient being an `R`-multiple of its corresponding lattice scale. -/
theorem sum_smul_stringPower_mem_gluedStringPowerLattice_iff (X : Type*) (s k : ℕ)
    (N a : Aˣ) {c : A} (hc : IsUnit c) (t : Fin s → A) :
    (∑ i, t i • stringPower X s (N : A) c i.val) ∈ gluedStringPowerLattice R X s k N a c ↔
      ∀ i : Fin s, ∃ r : R, r • gluedStringScale s k N a i = t i := by
  rw [mem_gluedStringPowerLattice_iff_coordinates, and_iff_right (by intro x; simp)]
  simp only [sum_smul_stringPower_inr, ← smul_mul_assoc]
  exact forall_congr' fun i ↦ exists_congr fun r ↦
    (isUnit_stringPowerCoeff (s := s) N.isUnit hc i.val).mul_left_inj

/-- For unit `c`, shortening a string of length `s + 1` gives `a` times the coefficient
lattice of length `s` at the same cutoff `k`. The last source line is killed. At `k = s`,
this is the plus-to-minus identity: nonpositive source grades become negative target grades. -/
@[simp] theorem map_stringMap_gluedStringPowerLattice {X X' : Type*} [Fintype X]
    (s k : ℕ) (N a : Aˣ) {c : A} (hc : IsUnit c) :
    (gluedStringPowerLattice R X (s + 1) k N a c).map
        ((stringMap X X' s (N : A) c).mulVecLin.restrictScalars R) =
      (a : A) • gluedStringPowerLattice R X' s k N a c := by
  simp only [gluedStringPowerLattice_def, Submodule.map_span, Submodule.smul_span]
  let w (i : Fin (s + 1)) :=
    gluedStringScale (s + 1) k N a i • stringPower X' s (N : A) c i.val
  have hw : ((stringMap X X' s (N : A) c).mulVecLin.restrictScalars R) ''
      Set.range (fun i : Fin (s + 1) ↦
        gluedStringScale (s + 1) k N a i • stringPower X (s + 1) (N : A) c i.val) =
      Set.range w := by
    rw [← Set.range_comp']
    congr 1
    funext i
    simp only [LinearMap.restrictScalars_apply, map_smul, mulVecLin_apply,
      stringMap_mulVec_stringPower hc, w]
  rw [hw]
  have hcast (i : Fin s) : w i.castSucc = (a : A) •
      (gluedStringScale s k N a i • stringPower X' s (N : A) c i.val) := by
    have hpow : s + 1 - i.val = (s - i.val) + 1 := by omega
    simp only [w, gluedStringScale, Fin.val_castSucc, hpow, pow_succ', mul_assoc, mul_smul]
  have hlast : w (Fin.last s) = 0 := by simp [w]
  calc
    Submodule.span R (Set.range w) = Submodule.span R (Set.range (Fin.init w)) := by
      conv_lhs => rw [← Fin.snoc_init_self w, hlast, Fin.range_snoc, Submodule.span_insert_zero]
    _ = _ := by
      have hinit : Fin.init w = fun i : Fin s ↦ (a : A) •
          (gluedStringScale s k N a i • stringPower X' s (N : A) c i.val) := funext hcast
      rw [hinit, Set.range_smul]

end TauCeti
