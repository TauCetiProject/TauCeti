/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.Algebra.Homology.ShortComplex.Exact

/-!
# Exactness at a monomorphic or epimorphic differential

A homological complex is exact at a term when the differential which leaves it is a monomorphism,
or when the differential which arrives at it is an epimorphism. In each case the other differential
vanishes. The category only needs zero morphisms and a zero object.

So a cochain complex indexed by `ℕ` is exact when its differentials out of the even degrees are
isomorphisms. The complex of a constant cosimplicial object has zero differentials out
of even degrees and identities out of odd degrees. Removing degree zero and shifting the remaining
degrees down by one gives the stated shape.

## Main results

* `HomologicalComplex.exactAt_of_mono_d`, `HomologicalComplex.exactAt_of_epi_d`: exactness at the
  source of a monomorphic differential and at the target of an epimorphic one.
* `CochainComplex.exactAt_of_forall_even_isIso_d`: a cochain complex whose differentials out of the
  even degrees are isomorphisms is exact in every degree.
-/

public section

open CategoryTheory Limits ZeroObject

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c)

/-- A complex is exact at the source of a differential which is a monomorphism. -/
lemma exactAt_of_mono_d (j k : ι) [Mono (K.d j k)] : K.ExactAt j := by
  by_cases hjk : c.Rel j k
  · have : Mono (K.sc' (c.prev j) j k).g := by dsimp; infer_instance
    exact (K.exactAt_iff' _ j k rfl (c.next_eq' hjk)).2
      (ShortComplex.exact_of_mono_g _)
  · -- The differential vanishes, so its source is zero.
    exact ShortComplex.exact_of_isZero_X₂ _ (IsZero.of_mono_eq_zero (K.d j k) (K.shape _ _ hjk))

/-- A complex is exact at the target of a differential which is an epimorphism. -/
lemma exactAt_of_epi_d (i j : ι) [Epi (K.d i j)] : K.ExactAt j := by
  by_cases hij : c.Rel i j
  · have : Epi (K.sc' i j (c.next j)).f := by dsimp; infer_instance
    exact (K.exactAt_iff' i j _ (c.prev_eq' hij) rfl).2
      (ShortComplex.exact_of_epi_f _)
  · -- The differential vanishes, so its target is zero.
    exact ShortComplex.exact_of_isZero_X₂ _ (IsZero.of_epi_eq_zero (K.d i j) (K.shape _ _ hij))

end HomologicalComplex

namespace CochainComplex

/-- A cochain complex whose differentials out of the even degrees are isomorphisms is exact. Its
differentials out of the odd degrees vanish. -/
theorem exactAt_of_forall_even_isIso_d {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] (K : CochainComplex C ℕ) (hK : ∀ n, Even n → IsIso (K.d n (n + 1)))
    (n : ℕ) : K.ExactAt n := by
  rcases Nat.even_or_odd n with hn | ⟨k, rfl⟩
  · have := hK n hn
    exact K.exactAt_of_mono_d n (n + 1)
  · have := hK (2 * k) (even_two_mul k)
    exact K.exactAt_of_epi_d (2 * k) (2 * k + 1)

end CochainComplex
