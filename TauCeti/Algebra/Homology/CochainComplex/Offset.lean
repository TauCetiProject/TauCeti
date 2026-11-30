/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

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
in degrees below `a - 1`, whose cohomology is not identified.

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
-/

public section

open CategoryTheory Limits

namespace CochainComplex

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
  haveI : Epi (scMapOfOffset C D φ comm hD hij).τ₁ := by
    rcases i with _ | i
    · obtain rfl : j = a := by omega
      exact hD.epi _
    · -- `τ₁` is `φ (i + 1 - 1) (j - 1)`, and `i + 1 - 1` reduces to `i` by definition.
      have := iso i (j - 1) (by omega)
      exact inferInstanceAs (Epi (φ i (j - 1)))
  haveI : IsIso (scMapOfOffset C D φ comm hD hij).τ₂ := iso i j hij
  haveI : Mono (scMapOfOffset C D φ comm hD hij).τ₃ := by
    have := iso (i + 1) (j + 1) (by omega)
    exact inferInstanceAs (Mono (φ (i + 1) (j + 1)))
  C.homologyIsoSc' (i - 1) i (i + 1) (by rcases i with _ | i <;> simp) (by simp) ≪≫
    asIso (ShortComplex.homologyMap (scMapOfOffset C D φ comm hD hij)) ≪≫
    (D.homologyIsoSc' (j - 1) j (j + 1) (by simp) (by simp)).symm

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
          (C.iCycles_comp_comp_d_of_comm_int D φ comm i j) ≫ D.homologyπ j := by
  -- Each step of the composite is induced on cycles, where it acts as `φ i j`.
  simp only [homologyIsoOfOffset, Iso.trans_hom, asIso_hom, Iso.symm_hom]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.homologyπ_naturality_assoc,
    HomologicalComplex.π_homologyIsoSc'_inv, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (D.iCycles j)]
  simp only [Category.assoc, HomologicalComplex.cyclesIsoSc'_inv_iCycles,
    ShortComplex.cyclesMap_i, HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc,
    HomologicalComplex.liftCycles_i]
  -- The middle component of `scMapOfOffset` is `φ i j`.
  simp [scMapOfOffset]

end CochainComplex
