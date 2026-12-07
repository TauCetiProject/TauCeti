/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.HomologyIsoOfScMap

/-!
# Cochain complexes indexed by `ℕ` and by `ℤ` matched with an offset

Let `C` be a cochain complex indexed by `ℕ`, `D` a cochain complex indexed by `ℤ`, and `a : ℤ`.
Suppose given maps `φ i j : C.X i ⟶ D.X j` that carry the differential of `C` from degree `i` to
degree `i + 1` to the differential of `D` from degree `j` to degree `j + 1`, and that are
isomorphisms when `i + a = j`. If moreover `D.X (a - 1)` is zero, then the cohomology of `C` in
degree `i` is isomorphic to the cohomology of `D` in degree `j` whenever `i + a = j`
(`CochainComplex.homologyIsoOfOffset`), and the isomorphism sends the class of a cocycle `x` to the
class of the cocycle `φ i j x` (`CochainComplex.homologyπ_comp_homologyIsoOfOffset_hom`). The
vanishing of `D.X (a - 1)` replaces the missing degree `-1` of `C`; nothing is assumed about `D`
in degrees below `a - 1`, whose cohomology is not identified. The isomorphism is the one induced
on homology by the morphism of short complexes of differentials given by `φ`
(`HomologicalComplex.homologyIsoOfScMap`).

When `C` is also indexed by `ℤ` no vanishing is needed: maps `φ i j : C.X i ⟶ D.X j` commuting
with the differentials and isomorphisms when `i + a = j` identify the cohomology of `C` in degree
`i` with that of `D` in degree `j` (`CochainComplex.homologyIsoOfOffsetInt` and
`CochainComplex.homologyπ_comp_homologyIsoOfOffsetInt_hom`).

This is the homological algebra behind Poincaré duality for Morse homology with local
coefficients, where `C` is the integral Morse cochain complex of a function `f` and `D` the Morse
complex of `-f` with coefficients in a local system, written in the cohomological grading
`C^{-k} = C_k`, and `-a` is the dimension of the manifold.

## Main declarations

* `CochainComplex.iCycles_comp_comp_d_of_comm_int`: such maps send cocycles of `C` to cocycles of
  `D`.
* `CochainComplex.homologyIsoOfOffset`: the cohomology of `C` in degree `i` is the cohomology of
  `D` in degree `j`, for `i + a = j`.
* `CochainComplex.homologyπ_comp_homologyIsoOfOffset_hom`: the isomorphism on classes.
* `CochainComplex.homologyIsoOfOffsetInt` and
  `CochainComplex.homologyπ_comp_homologyIsoOfOffsetInt_hom`: the same for two complexes indexed
  by `ℤ`.
-/

public section

open CategoryTheory Limits

namespace CochainComplex

section Nat

variable {V : Type*} [Category V] [HasZeroMorphisms V] (C : CochainComplex V ℕ)
  (D : CochainComplex V ℤ) (φ : ∀ (i : ℕ) (j : ℤ), C.X i ⟶ D.X j)

section Cycles

variable [CategoryWithHomology V]

/-- Maps from a cochain complex `C` indexed by `ℕ` to a cochain complex `D` indexed by `ℤ` that
carry the differential of `C` from degree `i` to degree `i + 1` to the differential of `D` from
degree `j` to degree `j + 1` send the cocycles of `C` to cocycles of `D`. -/
theorem iCycles_comp_comp_d_of_comm_int
    (comm : ∀ i j j', j + 1 = j' → C.d i (i + 1) ≫ φ (i + 1) j' = φ i j ≫ D.d j j') (i : ℕ)
    (j : ℤ) : (C.iCycles i ≫ φ i j) ≫ D.d j (j + 1) = 0 := by
  rw [Category.assoc, ← comm i j (j + 1) rfl, C.iCycles_d_assoc, zero_comp]

end Cycles

variable {a : ℤ}

/-- The morphism of short complexes, from the differentials of `C` into and out of degree `i` to
the differentials of `D` into and out of degree `j`, given by `φ`. At the end `i = 0` it uses that
`D.X (a - 1)` is zero. -/
private noncomputable def scMapOfOffset
    (comm : ∀ i j j', j + 1 = j' → C.d i (i + 1) ≫ φ (i + 1) j' = φ i j ≫ D.d j j')
    (hD : IsZero (D.X (a - 1))) {i : ℕ} {j : ℤ} (hij : i + a = j) :
    C.sc' (i - 1) i (i + 1) ⟶ D.sc' (j - 1) j (j + 1) where
  τ₁ := φ (i - 1) (j - 1)
  τ₂ := φ i j
  τ₃ := φ (i + 1) (j + 1)
  comm₁₂ := by
    rcases i with _ | i
    · -- At `i = 0` no differential of `C` enters degree `0`, and `D.X (a - 1)` is zero.
      obtain rfl : j = a := by omega
      have hd : (C.sc' (0 - 1) 0 (0 + 1)).f = 0 := C.shape _ _ (by simp)
      rw [hd, zero_comp, hD.eq_of_tgt (φ (0 - 1) (j - 1)) 0, zero_comp]
    · exact (comm i (j - 1) j (by omega)).symm
  comm₂₃ := (comm i j (j + 1) rfl).symm

/-- The first component of `scMapOfOffset` is an epimorphism: at `i = 0` its target `D.X (a - 1)`
is zero, and otherwise it is the isomorphism `φ (i - 1) (j - 1)`. -/
private theorem epi_scMapOfOffset_τ₁
    (comm : ∀ i j j', j + 1 = j' → C.d i (i + 1) ≫ φ (i + 1) j' = φ i j ≫ D.d j j')
    (iso : ∀ (i : ℕ) (j : ℤ), i + a = j → IsIso (φ i j)) (hD : IsZero (D.X (a - 1))) {i : ℕ} {j : ℤ}
    (hij : i + a = j) :
    Epi (scMapOfOffset C D φ comm hD hij).τ₁ := by
  rcases i with _ | i
  · obtain rfl : j = a := by omega
    exact hD.epi _
  · -- `τ₁` is `φ (i + 1 - 1) (j - 1)`, and `i + 1 - 1` reduces to `i` by definition.
    have := iso i (j - 1) (by omega)
    exact inferInstanceAs (Epi (φ i (j - 1)))

/-- The last component `φ (i + 1) (j + 1)` of `scMapOfOffset` is a monomorphism. -/
private theorem mono_scMapOfOffset_τ₃
    (comm : ∀ i j j', j + 1 = j' → C.d i (i + 1) ≫ φ (i + 1) j' = φ i j ≫ D.d j j')
    (iso : ∀ (i : ℕ) (j : ℤ), i + a = j → IsIso (φ i j)) (hD : IsZero (D.X (a - 1))) {i : ℕ} {j : ℤ}
    (hij : i + a = j) :
    Mono (scMapOfOffset C D φ comm hD hij).τ₃ := by
  have := iso (i + 1) (j + 1) (by omega)
  exact inferInstanceAs (Mono (φ (i + 1) (j + 1)))

variable [CategoryWithHomology V]

/-- **Cochain complexes indexed by `ℕ` and by `ℤ` matched with an offset have the same
cohomology.** Let `φ i j : C.X i ⟶ D.X j` carry the differential of the cochain complex `C`
indexed by `ℕ` from degree `i` to degree `i + 1` to the differential of the cochain complex `D`
indexed by `ℤ` from degree `j` to degree `j + 1`, and be an isomorphism when `i + a = j`. If
`D.X (a - 1)` is zero, then for `i + a = j` the cohomology of `C` in degree `i` is isomorphic to
the cohomology of `D` in degree `j`. -/
noncomputable def homologyIsoOfOffset
    (comm : ∀ i j j', j + 1 = j' → C.d i (i + 1) ≫ φ (i + 1) j' = φ i j ≫ D.d j j')
    (iso : ∀ (i : ℕ) (j : ℤ), i + a = j → IsIso (φ i j)) (hD : IsZero (D.X (a - 1))) {i : ℕ} {j : ℤ}
    (hij : i + a = j) :
    C.homology i ≅ D.homology j :=
  haveI := epi_scMapOfOffset_τ₁ C D φ comm iso hD hij
  haveI : IsIso (scMapOfOffset C D φ comm hD hij).τ₂ := iso i j hij
  haveI := mono_scMapOfOffset_τ₃ C D φ comm iso hD hij
  C.homologyIsoOfScMap D (by rcases i with _ | i <;> simp) (by simp) (by simp) (by simp)
    (scMapOfOffset C D φ comm hD hij)

/-- **The identification of the cohomology of `C` with that of `D` on classes.** For `i + a = j`,
`CochainComplex.homologyIsoOfOffset` sends the class of a cocycle `x` of `C` of degree `i` to the
class of the cocycle `φ i j x` of `D` of degree `j`. -/
@[reassoc (attr := simp)]
theorem homologyπ_comp_homologyIsoOfOffset_hom
    (comm : ∀ i j j', j + 1 = j' → C.d i (i + 1) ≫ φ (i + 1) j' = φ i j ≫ D.d j j')
    (iso : ∀ (i : ℕ) (j : ℤ), i + a = j → IsIso (φ i j)) (hD : IsZero (D.X (a - 1))) {i : ℕ} {j : ℤ}
    (hij : i + a = j) :
    C.homologyπ i ≫ (C.homologyIsoOfOffset D φ comm iso hD hij).hom =
      D.liftCycles (C.iCycles i ≫ φ i j) (j + 1) (by simp)
          (C.iCycles_comp_comp_d_of_comm_int D φ comm i j) ≫ D.homologyπ j :=
  haveI := epi_scMapOfOffset_τ₁ C D φ comm iso hD hij
  haveI : IsIso (scMapOfOffset C D φ comm hD hij).τ₂ := iso i j hij
  haveI := mono_scMapOfOffset_τ₃ C D φ comm iso hD hij
  -- The middle component of `scMapOfOffset` is `φ i j`.
  C.homologyπ_comp_homologyIsoOfScMap_hom D _ _ _ _ _

end Nat

section Int

variable {V : Type*} [Category V] [HasZeroMorphisms V] (C D : CochainComplex V ℤ)
  (φ : ∀ i j : ℤ, C.X i ⟶ D.X j) {a : ℤ}

/-- The morphism of short complexes, from the differentials of `C` into and out of degree `i` to
the differentials of `D` into and out of degree `j`, given by `φ`. -/
private noncomputable def scMapOfOffsetInt
    (comm : ∀ {i i' j j' : ℤ}, i + 1 = i' → j + 1 = j' → C.d i i' ≫ φ i' j' = φ i j ≫ D.d j j')
    (i j : ℤ) :
    C.sc' (i - 1) i (i + 1) ⟶ D.sc' (j - 1) j (j + 1) where
  τ₁ := φ (i - 1) (j - 1)
  τ₂ := φ i j
  τ₃ := φ (i + 1) (j + 1)
  comm₁₂ := (comm (by omega) (by omega)).symm
  comm₂₃ := (comm rfl rfl).symm

/-- The components of `scMapOfOffsetInt` are isomorphisms when `i + a = j`. -/
private theorem isIso_scMapOfOffsetInt
    (comm : ∀ {i i' j j' : ℤ}, i + 1 = i' → j + 1 = j' → C.d i i' ≫ φ i' j' = φ i j ≫ D.d j j')
    (iso : ∀ i j : ℤ, i + a = j → IsIso (φ i j)) {i j : ℤ} (hij : i + a = j) :
    IsIso (scMapOfOffsetInt C D φ comm i j).τ₁ ∧ IsIso (scMapOfOffsetInt C D φ comm i j).τ₂ ∧
      IsIso (scMapOfOffsetInt C D φ comm i j).τ₃ :=
  ⟨iso _ _ (by omega), iso _ _ hij, iso _ _ (by omega)⟩

variable [CategoryWithHomology V]

/-- **Cochain complexes indexed by `ℤ` matched with an offset have the same cohomology.** Let
`φ i j : C.X i ⟶ D.X j` carry the differential of `C` from degree `i` to degree `i'` to the
differential of `D` from degree `j` to degree `j'`, whenever `i + 1 = i'` and `j + 1 = j'`, and be
an isomorphism when `i + a = j`. Then for `i + a = j` the cohomology of `C` in degree `i` is
isomorphic to the cohomology of `D` in degree `j`. -/
noncomputable def homologyIsoOfOffsetInt
    (comm : ∀ {i i' j j' : ℤ}, i + 1 = i' → j + 1 = j' → C.d i i' ≫ φ i' j' = φ i j ≫ D.d j j')
    (iso : ∀ i j : ℤ, i + a = j → IsIso (φ i j)) {i j : ℤ} (hij : i + a = j) :
    C.homology i ≅ D.homology j :=
  haveI := (isIso_scMapOfOffsetInt C D φ comm iso hij).1
  haveI := (isIso_scMapOfOffsetInt C D φ comm iso hij).2.1
  haveI := (isIso_scMapOfOffsetInt C D φ comm iso hij).2.2
  C.homologyIsoOfScMap D (by simp) (by simp) (by simp) (by simp) (scMapOfOffsetInt C D φ comm i j)

/-- **The identification of the cohomology of `C` with that of `D` on classes.** For `i + a = j`,
`CochainComplex.homologyIsoOfOffsetInt` sends the class of a cocycle `x` of `C` of degree `i` to
the class of the cocycle `φ i j x` of `D` of degree `j`. -/
@[reassoc (attr := simp)]
theorem homologyπ_comp_homologyIsoOfOffsetInt_hom
    (comm : ∀ {i i' j j' : ℤ}, i + 1 = i' → j + 1 = j' → C.d i i' ≫ φ i' j' = φ i j ≫ D.d j j')
    (iso : ∀ i j : ℤ, i + a = j → IsIso (φ i j)) {i j : ℤ} (hij : i + a = j) :
    C.homologyπ i ≫ (C.homologyIsoOfOffsetInt D φ comm iso hij).hom =
      D.liftCycles (C.iCycles i ≫ φ i j) (j + 1) (by simp)
          (by rw [Category.assoc, ← comm rfl rfl, C.iCycles_d_assoc, zero_comp]) ≫
        D.homologyπ j :=
  haveI := (isIso_scMapOfOffsetInt C D φ comm iso hij).1
  haveI := (isIso_scMapOfOffsetInt C D φ comm iso hij).2.1
  haveI := (isIso_scMapOfOffsetInt C D φ comm iso hij).2.2
  -- The middle component of `scMapOfOffsetInt` is `φ i j`.
  C.homologyπ_comp_homologyIsoOfScMap_hom D _ _ _ _ _

end Int

end CochainComplex
