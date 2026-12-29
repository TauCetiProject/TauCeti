/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Order.Filter.Cofinite
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Eigenspaces along an injective family eventually vanish

An endomorphism `f` of a finite torsion-free module over a domain has only finitely many
eigenvalues (Mathlib's `Module.End.finite_hasEigenvalue`). Hence for any injective family of
scalars `μ : ι → R`, the eigenspace of `f` at `μ i` is zero for all but finitely many `i`. For
`ι = ℕ` this says that the eigenspaces at, say, the scalars `-n` vanish for all large `n`, which is
the base case of downward inductions on weights.

For `V` finite-dimensional over a field, the eigenvalues of an endomorphism of `V` are roots of
its characteristic polynomial, so there are at most `dim V` of them. Eigenspaces for distinct
scalars are independent, so finitely many of them span `V` exactly when their dimensions add up to
`dim V`.

## Main results

* `Module.End.ncard_spectrum_le_finrank`: the spectrum of an endomorphism of a
  finite-dimensional space has at most `dim V` elements.
* `Module.End.iSup_eigenspace_eq_top_iff_sum_finrank_eq`: the eigenspaces for finitely many distinct
  scalars span `V` exactly when their dimensions add up to `dim V`.
* `Module.End.eventually_cofinite_eigenspace_eq_bot`: along an injective family of scalars, the
  eigenspaces of `f` are cofinitely zero.
-/

public section

namespace Module.End

/-- **An endomorphism has at most `dim V` eigenvalues.** For `V` finite-dimensional over a field,
the spectrum of an endomorphism consists of roots of its characteristic polynomial, which has
degree `dim V`. -/
theorem ncard_spectrum_le_finrank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : End K V) : (spectrum K f).ncard ≤ finrank K V := by
  refine (Set.ncard_le_ncard (fun μ hμ ↦ ?_) (f.charpoly.rootSet_finite K)).trans
    ((f.charpoly.ncard_rootSet_le K).trans (LinearMap.charpoly_natDegree f).le)
  exact (Polynomial.mem_rootSet_of_ne (LinearMap.charpoly_monic f).ne_zero).mpr
    ((mem_spectrum_iff_isRoot_charpoly f μ).mp hμ)

/-- For distinct scalars `a i`, finite in number, the eigenspaces of an endomorphism `f` of a
finite-dimensional space `V` for the `a i` span `V` if and only if their dimensions add up to
`dim V`. -/
theorem iSup_eigenspace_eq_top_iff_sum_finrank_eq {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype ι] [FiniteDimensional K V] (f : End K V) {a : ι → K}
    (ha : Function.Injective a) :
    ⨆ i, f.eigenspace (a i) = ⊤ ↔ ∑ i, finrank K (f.eigenspace (a i)) = finrank K V :=
  TauCeti.iSup_eq_top_iff_sum_finrank_eq_of_iSupIndep (f.eigenspaces_iSupIndep.comp ha)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsDomain R]
  [IsTorsionFree R M] [Module.Finite R M]

/-- Along an injective family of scalars `μ`, the eigenspaces of an endomorphism of a finite
torsion-free module over a domain vanish for all but finitely many indices, since there are only
finitely many eigenvalues. -/
theorem eventually_cofinite_eigenspace_eq_bot (f : End R M) {ι : Type*} {μ : ι → R}
    (hμ : Function.Injective μ) : ∀ᶠ i in Filter.cofinite, f.eigenspace (μ i) = ⊥ :=
  (f.finite_hasEigenvalue.preimage hμ.injOn).eventually_cofinite_notMem.mono fun _ hi ↦
    not_not.mp fun hne ↦ hi (hasEigenvalue_iff.mpr hne)

end Module.End
