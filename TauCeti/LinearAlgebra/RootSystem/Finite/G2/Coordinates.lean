/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.G2
public import TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString

/-!
# Coordinates in an embedded G₂

For the distinguished short root `α` and long root `β` of a `RootPairing.EmbeddedG2`, an integral
combination `a • α + b • β` is a root exactly when `(a, b)` is one of the twelve entries of
`RootPairing.EmbeddedG2.allCoeffs`. The ambient root pairing may be reducible. The roots
`2α + β`, `3α + β` and `3α + 2β` are also written as sums of two preceding roots, which is the
form used for the successive brackets of root vectors.

`RootPairing.EmbeddedG2.ofThreeLeChainTopCoeff` supplies the distinguished pair from a root string
with three ascending steps.

The inputs are Mathlib's enumeration `RootPairing.EmbeddedG2.allRoots_eq_map_allCoeffs` and the
orthogonality `RootPairing.EmbeddedG2.isOrthogonal_short_and_long` of all other roots.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4--6, Plate IX.
-/

public section

namespace RootPairing.EmbeddedG2

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
  (P : RootPairing ι R M N)

/-- Two roots `α` and `β` distinguish an embedded G₂ if the `α`-string through `β` ascends at
least three steps. The root `α` is the short one. -/
@[expose, simps, instance_reducible]
def ofThreeLeChainTopCoeff [P.IsCrystallographic] [P.IsReduced] (long short : ι)
    (h : 3 ≤ P.chainTopCoeff short long) : P.EmbeddedG2 where
  long := long
  short := short
  pairingIn_long_short := pairingIn_eq_neg_three_of_three_le_chainTopCoeff h

variable [P.EmbeddedG2]

/-- The root `2α + β` is the sum of `α` and `α + β`. -/
theorem twoShortAddLongRoot_eq_add :
    twoShortAddLongRoot P = shortRoot P + shortAddLongRoot P := by
  rw [twoShortAddLongRoot_eq, shortAddLongRoot_eq]
  module

/-- The root `3α + β` is the sum of `α` and `2α + β`. -/
theorem threeShortAddLongRoot_eq_add :
    threeShortAddLongRoot P = shortRoot P + twoShortAddLongRoot P := by
  rw [threeShortAddLongRoot_eq, twoShortAddLongRoot_eq]
  module

/-- The root `3α + 2β` is the sum of `2α + β` and `α + β`. -/
theorem threeShortAddTwoLongRoot_eq_add :
    threeShortAddTwoLongRoot P = twoShortAddLongRoot P + shortAddLongRoot P := by
  rw [threeShortAddTwoLongRoot_eq, twoShortAddLongRoot_eq, shortAddLongRoot_eq]
  module

/-- An integral combination of the distinguished short and long roots is a root exactly when
its coefficients occur in the G₂ table. The ambient root pairing may have other components. -/
theorem smul_shortRoot_add_smul_longRoot_mem_range_root_iff (a b : ℤ) :
    a • shortRoot P + b • longRoot P ∈ Set.range P.root ↔ ![a, b] ∈ allCoeffs := by
  classical
  have hinj :=
    ((linearIndependent_short_long P).restrict_scalars' ℤ).fintypeLinearCombination_injective
  have hcomb : a • shortRoot P + b • longRoot P =
      Fintype.linearCombination ℤ ![shortRoot P, longRoot P] ![a, b] := by
    simp [Fintype.linearCombination_apply]
  rw [← List.mem_map_of_injective hinj, ← hcomb, ← allRoots_eq_map_allCoeffs]
  refine ⟨?_, fun h ↦ allRoots_subset_range_root P (List.mem_toFinset.mpr h)⟩
  rintro ⟨k, hk⟩
  rw [← hk]
  -- A root outside the table is orthogonal to both distinguished roots, so it cannot lie in
  -- their span.
  by_contra hn
  obtain ⟨hs, hl⟩ := isOrthogonal_short_and_long P hn
  have hzero (j : ι) (h : P.pairing k j = 0) : P.pairingIn ℤ k j = 0 := by
    simpa [← P.algebraMap_pairingIn ℤ] using h
  have h₁ := P.pairingIn_eq_add_of_root_eq_smul_add_smul (S := ℤ) (j := short P) hk
  have h₂ := P.pairingIn_eq_add_of_root_eq_smul_add_smul (S := ℤ) (j := long P) hk
  simp only [hzero _ hs.1, hzero _ hl.1, P.pairingIn_same,
    pairingIn_long_short, pairingIn_short_long, smul_eq_mul] at h₁ h₂
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  exact P.ne_zero k (by simpa [ha, hb] using hk)

end RootPairing.EmbeddedG2
