/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Dyadic.DensityExponent.JordanSplitting
public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Basic
public import TauCeti.NumberTheory.Padics.BilinearForm.Classification.PartialOddity
import TauCeti.NumberTheory.Padics.BilinearForm.Classification.Basic

/-!
# The `2`-adic symbol of a dyadic Jordan splitting

Let `B` be a symmetric bilinear form on a finite free `ℤ_[2]`-module with a Jordan splitting `N`
with respect to `2`. Its Conway–Sloane symbol
`LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol` records, for each scale `2 ^ i`, the rank
and the type of `N i` (`LinearMap.BilinForm.IsJordanSplitting.dyadicJordanProfile`), the sign
`χ₈(det)` of its unimodular rescaling (`IsJordanSplitting.constituentSign`) and its oddity
(`IsJordanSplitting.constituentOddity`).

The symbol depends on the splitting, which over `ℤ_[2]` is not unique. The main theorem,
`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_eqvGen_move`, says that two forms are
isometric exactly when the symbols of any of their Jordan splittings are related by oddity fusion
and sign walking (`TauCeti.TwoAdicSymbol.Move`). It combines the classification of forms over
`ℤ_[2]` by ranks, types and partial signed oddities
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_partialSignedOddity_eq`) with the
classification of symbols by the same invariants (`TauCeti.TwoAdicSymbol.eqvGen_move_iff`).

## Main definitions

* `LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol`: the `2`-adic symbol of a Jordan
  splitting.

## Main results

* `LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_eqvGen_move`: symmetric forms over
  `ℤ_[2]` are isometric if and only if the `2`-adic symbols of their Jordan splittings are related
  by oddity fusion and sign walking.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
* D. Allcock, I. Gal and A. Mark, *The Conway–Sloane calculus for 2-adic lattices*,
  L'Enseignement Math. 66 (2020).
-/

public section

open Module

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] [Module.Free ℤ_[2] M]
  [Module.Finite ℤ_[2] M] {B : BilinForm ℤ_[2] M} {N : ℕ → Submodule ℤ_[2] M}

/-- A constituent of a dyadic Jordan splitting is of type II, that is, outside the type-I scales
of its profile, exactly when `2 * 2 ^ i` divides `B v v` for every `v ∈ N i`. -/
theorem IsJordanSplitting.notMem_dyadicJordanProfile_typeI_iff (h : B.IsJordanSplitting 2 N)
    (hB : B.IsSymm) {i : ℕ} :
    i ∉ (h.dyadicJordanProfile hB two_ne_zero PadicInt.not_isUnit_two).typeI ↔
      ∀ v ∈ N i, 2 * 2 ^ i ∣ B v v := by
  have := h.free i
  rw [h.mem_dyadicJordanProfile_typeI_iff, not_not, h.isScaleEven_restrict_iff]
  simp only [pow_succ']

/-- **The `2`-adic symbol of a Jordan splitting.** For each scale `2 ^ i` it records the rank and
the type of the constituent `N i`, the sign `χ₈(det)` of its unimodular rescaling
(`IsJordanSplitting.constituentSign`, encoded as `true` for `-1`), and its oddity
(`IsJordanSplitting.constituentOddity`). -/
noncomputable def IsJordanSplitting.twoAdicSymbol (h : B.IsJordanSplitting 2 N)
    (hB : B.IsSymm) : TauCeti.TwoAdicSymbol where
  toDyadicJordanProfile := h.dyadicJordanProfile hB two_ne_zero PadicInt.not_isUnit_two
  sign := h.constituentSignBool
  oddity := h.constituentOddity hB
  sign_eq_false_of_ranks_eq_zero i hi := by
    rw [dyadicJordanProfile_ranks_apply] at hi
    have := h.free i
    rw [Bool.eq_false_iff, ne_eq, h.constituentSignBool_eq_true_iff,
      h.constituentSign_of_eq_bot (Submodule.finrank_eq_zero.mp hi)]
    decide
  oddity_eq_zero_of_notMem_typeI _ hi :=
    h.constituentOddity_of_even hB ((h.notMem_dyadicJordanProfile_typeI_iff hB).mp hi)

variable (h : B.IsJordanSplitting 2 N) (hB : B.IsSymm)

/-- The ranks and types of the symbol of a Jordan splitting are its profile. -/
@[simp]
theorem IsJordanSplitting.twoAdicSymbol_toDyadicJordanProfile :
    (h.twoAdicSymbol hB).toDyadicJordanProfile =
      h.dyadicJordanProfile hB two_ne_zero PadicInt.not_isUnit_two :=
  (rfl)

/-- The signs of the symbol of a Jordan splitting are the constituent signs. -/
@[simp]
theorem IsJordanSplitting.twoAdicSymbol_sign : (h.twoAdicSymbol hB).sign = h.constituentSignBool :=
  (rfl)

/-- The oddities of the symbol of a Jordan splitting are the constituent oddities. -/
@[simp]
theorem IsJordanSplitting.twoAdicSymbol_oddity :
    (h.twoAdicSymbol hB).oddity = h.constituentOddity hB :=
  (rfl)

/-- The partial signed oddities of the symbol of a Jordan splitting are those of the splitting. -/
@[simp]
theorem IsJordanSplitting.twoAdicSymbol_partialSignedOddity (j : ℕ) :
    (h.twoAdicSymbol hB).partialSignedOddity j = h.partialSignedOddity hB j := by
  rw [TauCeti.TwoAdicSymbol.partialSignedOddity_def, h.partialSignedOddity_def]
  simp

/-- **Classification of symmetric bilinear forms over `ℤ_[2]` by `2`-adic symbols.** Symmetric
forms `B` and `B'` on finite free `ℤ_[2]`-modules with Jordan splittings `N` and `N'` with respect
to `2` are isometric if and only if the `2`-adic symbols of the two splittings are related by
oddity fusion and sign walking. -/
theorem IsJordanSplitting.equivalent_iff_eqvGen_move
    {M' : Type*} [AddCommGroup M'] [Module ℤ_[2] M'] [Module.Free ℤ_[2] M']
    [Module.Finite ℤ_[2] M'] {B' : BilinForm ℤ_[2] M'} {N' : ℕ → Submodule ℤ_[2] M'}
    (h' : B'.IsJordanSplitting 2 N') (hB' : B'.IsSymm) :
    B.Equivalent B' ↔
      Relation.EqvGen TauCeti.TwoAdicSymbol.Move (h.twoAdicSymbol hB) (h'.twoAdicSymbol hB') := by
  rw [TauCeti.TwoAdicSymbol.eqvGen_move_iff, h.equivalent_iff_partialSignedOddity_eq h' hB hB']
  have htype := fun i ↦ h.notMem_dyadicJordanProfile_typeI_iff hB (i := i)
  have htype' := fun i ↦ h'.notMem_dyadicJordanProfile_typeI_iff hB' (i := i)
  simp only [twoAdicSymbol_toDyadicJordanProfile, twoAdicSymbol_partialSignedOddity]
  constructor
  · rintro ⟨hrank, hpar, hinv⟩
    refine ⟨?_, fun j hj ↦ hinv j ((htype (j + 1)).mp hj)⟩
    ext i
    · simp [hrank]
    · rw [← not_iff_not, htype, htype', hpar]
  · rintro ⟨hprofile, hinv⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j hj ↦ hinv j ((htype (j + 1)).mpr hj)⟩
    · simpa using congrArg (fun P : TauCeti.DyadicJordanProfile ↦ P.ranks i) hprofile
    · rw [← htype, ← htype', hprofile]

end LinearMap.BilinForm
