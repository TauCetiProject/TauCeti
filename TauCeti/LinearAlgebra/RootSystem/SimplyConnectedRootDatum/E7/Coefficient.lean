/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Fin
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient

/-!
# Numbered simple-root coefficients in type E₇

Since E₇ is simply laced, the numbered simple-root coefficients of its pinned root datum
are the simple-coroot coordinates in `e7Coroot`. The numbering is Bourbaki's, as in
Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VI.
The comparison specializes the uniform simply-laced coefficient identity. The table lists the
positive coroots first and their negatives after them, so a sum over the roots splits into a sum
over the positive table `e7PositiveCoroot` and one over its negatives.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The numbered simple-root coefficients of E₇ agree with its simple-coroot table. -/
theorem simpleRootCoefficients_E7 (ht : E7.Valid) (k : Fin 126) :
    E7.simpleRootCoefficients ht k = e7Coroot k := by
  simpa +instances only [rank, numRoots, simplyConnectedRootDatum_E7,
    e7SimplyConnectedRootDatum_coroot] using
    E7.simpleRootCoefficients_eq_coroot ht isSimplyLaced_E7 k

/-- The highest-root coefficients bound each numbered simple-root coefficient. -/
theorem simpleRootCoefficients_E7_le (ht : E7.Valid) (k : Fin 126) (i : Fin 7) :
    E7.simpleRootCoefficients ht k i ≤ ![2, 2, 3, 4, 3, 2, 1] i := by
  rw [simpleRootCoefficients_E7]
  simpa only [e7Coroot_apply_62] using e7Coroot_le_apply_62 k i

/-- **The E₇ roots, as a positive table and its negatives.** A sum over the roots of the
numbered simple-root columns splits into the sums over the positive coroot table and over its
negatives. -/
theorem sum_comp_simpleRootCoefficients_E7 (ht : E7.Valid) {M : Type*} [AddCommMonoid M]
    (f : (Fin E7.rank → ℤ) → M) :
    ∑ k, f (E7.simpleRootCoefficients ht k) =
      ∑ k, f (e7PositiveCoroot k) + ∑ k, f (-e7PositiveCoroot k) := by
  have hpos (k : Fin 63) :
      (e7Coroot (Fin.castAdd 63 k) : Fin E7.rank → ℤ) = e7PositiveCoroot k := by
    simp [e7Coroot_apply]
  have hneg (k : Fin 63) :
      (e7Coroot (Fin.natAdd 63 k) : Fin E7.rank → ℤ) = -e7PositiveCoroot k := by
    simp [e7Coroot_apply]
  -- The roots are listed with the positive ones first, followed by their negatives.
  calc ∑ k, f (E7.simpleRootCoefficients ht k) = ∑ k : Fin (63 + 63), f (e7Coroot k) :=
        Finset.sum_congr rfl fun k _ ↦ congrArg f (simpleRootCoefficients_E7 ht k)
    _ = _ := Fin.sum_comp_eq_sum_add_sum_neg hpos hneg f

end TauCeti.DynkinType
