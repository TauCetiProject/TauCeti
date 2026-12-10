/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.NthProduct
public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# Degrees of vertex operators

A field of weight d has a homogeneous n-th mode of degree d - n - 1. The pieces can be any
integer-indexed family of submodules; no direct-sum, locality or characteristic assumption is
needed. The n-th product adds field weights and subtracts n + 1.

## Main definitions

* `VertexOperator.HasWeight`: modewise homogeneity of a field.
* `VertexOperator.weightSubmodule`: the submodule of fields of fixed weight.

## Main results

* `VertexOperator.HasWeight.nthProduct`: the weight of an n-th product.
* `VertexOperator.HasWeight.add`, `VertexOperator.HasWeight.neg`,
  `VertexOperator.HasWeight.sub`, and `VertexOperator.HasWeight.smul`: closure at fixed weight.
* `VertexOperator.hasWeight_idField`: the identity field has weight zero.

## References

* F. K. Popov, VOA project, `VOA/Examples/HeisenbergGrading.lean`, `GradedField.nprod`,
  revision faedf8eb9e3fe275d3ac09e645aac694e496e965. The source project credits
  Leonardo Rastelli; the proof follows its two-composition degree argument.
-/

public section

open scoped VertexOperator

namespace VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A field has weight d if its n-th mode is homogeneous of degree d - n - 1. -/
def HasWeight (G : ℤ → Submodule R V) (d : ℤ) (A : VertexOperator R V) : Prop :=
  ∀ n, (A[[n]]).IsHomogeneous G G (d - n - 1)

/-- Field weight is modewise homogeneity with the corresponding degree shift. -/
theorem hasWeight_iff_isHomogeneous {G : ℤ → Submodule R V} {d : ℤ}
    {A : VertexOperator R V} :
    HasWeight G d A ↔ ∀ n, (A[[n]]).IsHomogeneous G G (d - n - 1) :=
  Iff.rfl

/-- Each mode of a field of weight d is homogeneous of degree d - n - 1. -/
theorem HasWeight.isHomogeneous {G : ℤ → Submodule R V} {d : ℤ}
    {A : VertexOperator R V} (hA : HasWeight G d A) (n : ℤ) :
    (A[[n]]).IsHomogeneous G G (d - n - 1) :=
  hasWeight_iff_isHomogeneous.mp hA n

/-- Field weight is the degree-shift condition on all homogeneous vectors. -/
theorem hasWeight_def {G : ℤ → Submodule R V} {d : ℤ} {A : VertexOperator R V} :
    HasWeight G d A ↔ ∀ (q n : ℤ) (v : V), v ∈ G q → (A[[n]]) v ∈ G (q + d - n - 1) := by
  simp only [HasWeight, LinearMap.isHomogeneous_def]
  constructor
  · intro h q n v hv
    simpa only [add_sub_assoc] using h n q v hv
  · intro h n q v hv
    simpa only [add_sub_assoc] using h q n v hv

/-- Apply a mode of a field of fixed weight to a homogeneous vector. -/
theorem HasWeight.map_mem {G : ℤ → Submodule R V} {d q : ℤ} {A : VertexOperator R V}
    (hA : HasWeight G d A) (n : ℤ) {v : V} (hv : v ∈ G q) :
    (A[[n]]) v ∈ G (q + d - n - 1) := by
  simpa only [add_sub_assoc] using (hA.isHomogeneous n).map_mem hv

/-- The zero field has every weight. -/
@[simp]
theorem hasWeight_zero (G : ℤ → Submodule R V) (d : ℤ) :
    HasWeight G d (0 : VertexOperator R V) := by
  intro n
  simpa only [map_zero, Pi.zero_apply] using LinearMap.isHomogeneous_zero G G (d - n - 1)

/-- Addition preserves field weight. -/
@[grind ←]
theorem HasWeight.add {G : ℤ → Submodule R V} {d : ℤ} {A B : VertexOperator R V}
    (hA : HasWeight G d A) (hB : HasWeight G d B) : HasWeight G d (A + B) := by
  intro n
  simpa only [map_add, Pi.add_apply] using (hA.isHomogeneous n).add (hB.isHomogeneous n)

/-- Negation preserves field weight. -/
@[grind ←]
theorem HasWeight.neg {G : ℤ → Submodule R V} {d : ℤ} {A : VertexOperator R V}
    (hA : HasWeight G d A) : HasWeight G d (-A) := by
  intro n
  simpa only [map_neg, Pi.neg_apply] using (hA.isHomogeneous n).neg

/-- Subtraction preserves field weight. -/
@[grind ←]
theorem HasWeight.sub {G : ℤ → Submodule R V} {d : ℤ} {A B : VertexOperator R V}
    (hA : HasWeight G d A) (hB : HasWeight G d B) : HasWeight G d (A - B) := by
  intro n
  simpa only [map_sub, Pi.sub_apply] using (hA.isHomogeneous n).sub (hB.isHomogeneous n)

/-- Scalar multiplication preserves field weight. -/
@[grind ←]
theorem HasWeight.smul {G : ℤ → Submodule R V} {d : ℤ} {A : VertexOperator R V}
    (hA : HasWeight G d A) (r : R) : HasWeight G d (r • A) := by
  intro n
  simpa only [map_smul, Pi.smul_apply] using (hA.isHomogeneous n).smul r

/-- Fields of fixed weight form a submodule, for any integer-indexed family of state pieces. -/
def weightSubmodule (G : ℤ → Submodule R V) (d : ℤ) :
    Submodule R (VertexOperator R V) where
  carrier := {A | HasWeight G d A}
  zero_mem' := hasWeight_zero G d
  add_mem' hA hB := hA.add hB
  smul_mem' r _ hA := hA.smul r

/-- Membership in the field weight submodule is exactly modewise weight homogeneity. -/
@[simp]
theorem mem_weightSubmodule {G : ℤ → Submodule R V} {d : ℤ} {A : VertexOperator R V} :
    A ∈ weightSubmodule G d ↔ HasWeight G d A :=
  Iff.rfl

/-- The n-th product of fields of weights a and b has weight a + b - n - 1. -/
@[grind ←]
theorem HasWeight.nthProduct {G : ℤ → Submodule R V} {a b : ℤ} {A B : VertexOperator R V}
    (hA : HasWeight G a A) (hB : HasWeight G b B) (n : ℤ) :
    HasWeight G (a + b - n - 1) (nthProduct n A B) := by
  apply hasWeight_def.mpr
  intro q m v hv
  obtain ⟨P, hP⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q, hQ⟩ := B.exists_forall_ncoeff_add_apply_eq_zero v m
  rw [ncoeff_nthProduct_apply_eq_sum n A B m v (K := max P Q)
    (fun i hi ↦ hP i (by omega)) (fun i hi ↦ hQ i (by omega))]
  apply Submodule.sum_mem
  intro i _
  have hAB : ((A[[n - i]]).comp (B[[m + i]])).IsHomogeneous G G
      ((a + b - n - 1) - m - 1) := by
    convert (hA.isHomogeneous (n - i)).comp (hB.isHomogeneous (m + i)) using 1
    omega
  have hBA : ((B[[n + m - i]]).comp (A[[i]])).IsHomogeneous G G
      ((a + b - n - 1) - m - 1) := by
    convert (hB.isHomogeneous (n + m - i)).comp (hA.isHomogeneous i) using 1
    omega
  apply zsmul_mem
  apply zsmul_mem
  apply sub_mem
  · simpa only [LinearMap.comp_apply, add_sub_assoc] using hAB.map_mem hv
  · rw [Units.smul_def]
    apply zsmul_mem
    simpa only [LinearMap.comp_apply, add_sub_assoc] using hBA.map_mem hv

/-- The identity field has weight zero. -/
@[simp]
theorem hasWeight_idField (G : ℤ → Submodule R V) : HasWeight G 0 (idField (R := R) (V := V)) := by
  intro n
  rw [ncoeff_idField]
  split_ifs with hn
  · subst n
    simpa only [Module.End.one_eq_id, show (0 - (-1) - 1 : ℤ) = 0 by omega] using
      LinearMap.isHomogeneous_id (R := R) G
  · exact LinearMap.isHomogeneous_zero G G _

end VertexOperator
