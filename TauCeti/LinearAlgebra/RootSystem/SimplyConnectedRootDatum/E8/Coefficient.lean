/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Fin
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.HighestRoot

/-!
# Numbered simple-root coefficients in type E₈

Since E₈ is simply laced, the numbered simple-root coefficients of its pinned root datum
are the simple-coroot coordinates in `e8Coroot`. The numbering is Bourbaki's, as in
Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VII.
The comparison specializes the uniform simply-laced coefficient identity. The table lists the
positive coroots first and their negatives after them, so a sum over the roots splits into a sum
over the positive table `e8PositiveCoroot` and one over its negatives.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- The numbered simple-root coefficients of E₈ agree with its simple-coroot table. -/
theorem simpleRootCoefficients_E8 (ht : E8.Valid) (k : Fin 240) :
    E8.simpleRootCoefficients ht k = e8Coroot k := by
  simpa +instances only [rank, numRoots, simplyConnectedRootDatum_E8,
    e8SimplyConnectedRootDatum_coroot] using
    E8.simpleRootCoefficients_eq_coroot ht isSimplyLaced_E8 k

/-- The highest-root coefficients bound each numbered simple-root coefficient. -/
theorem simpleRootCoefficients_E8_le (ht : E8.Valid) (k : Fin 240) (i : Fin 8) :
    E8.simpleRootCoefficients ht k i ≤ ![2, 3, 4, 6, 5, 4, 3, 2] i := by
  rw [simpleRootCoefficients_E8]
  simpa only [e8Coroot_apply_last_positive] using e8Coroot_le_apply_119 k i

/-- **The E₈ roots, as a positive table and its negatives.** A sum over the roots of the
numbered simple-root columns splits into the sums over the positive coroot table and over its
negatives. -/
theorem sum_comp_simpleRootCoefficients_E8 (ht : E8.Valid) {M : Type*} [AddCommMonoid M]
    (f : (Fin E8.rank → ℤ) → M) :
    ∑ k, f (E8.simpleRootCoefficients ht k) =
      ∑ k, f (e8PositiveCoroot k) + ∑ k, f (-e8PositiveCoroot k) := by
  have hpos (k : Fin 120) :
      (e8Coroot (Fin.castAdd 120 k) : Fin E8.rank → ℤ) = e8PositiveCoroot k :=
    e8Coroot_castAdd k
  have hneg (k : Fin 120) :
      (e8Coroot (Fin.natAdd 120 k) : Fin E8.rank → ℤ) = -e8PositiveCoroot k := by
    rw [Fin.natAdd_eq_addNat, e8Coroot_addNat]
  -- The roots are listed with the positive ones first, followed by their negatives.
  calc ∑ k, f (E8.simpleRootCoefficients ht k) = ∑ k : Fin (120 + 120), f (e8Coroot k) :=
        Finset.sum_congr rfl fun k _ ↦ congrArg f (simpleRootCoefficients_E8 ht k)
    _ = _ := Fin.sum_comp_eq_sum_add_sum_neg hpos hneg f

end TauCeti.DynkinType
