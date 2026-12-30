/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Trace

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The roots of a characteristic polynomial in an extension field

The *characteristic roots* of an endomorphism `f` of a free module of finite rank over `R` are
the roots of its characteristic polynomial in a field `L` over `R`, counted with multiplicity:
the multiset `f.charpoly.aroots L`. They are the eigenvalues of `f` after extension of scalars
to `L`, and the multiplicity of a root `μ` is the dimension of the maximal generalized eigenspace
of `f ⊗ L` at `μ`, so it does not see whether `f ⊗ L` is semisimple. Over an algebraically closed
field there are exactly as many characteristic roots as the rank of the module.

This is the multiset of eigenvalues with multiplicities in the sense of Deligne, through which
the weights of a Frobenius module are defined.

## Main results

* `LinearMap.mem_aroots_charpoly_iff`: the characteristic roots of `f` in `S` are the elements
  of `S` annihilating its characteristic polynomial.
* `LinearMap.card_aroots_charpoly`: over an algebraically closed field, the number of
  characteristic roots, counted with multiplicity, is the rank of the module.
* `LinearMap.finrank_maxGenEigenspace_baseChange_eq`: the multiplicity of a characteristic root
  `μ ∈ L` is the dimension of the maximal generalized eigenspace of `f ⊗ L` at `μ`.
* `LinearMap.finrank_maxGenEigenspace_baseChange_algebraMap`: over a field, the algebraic
  multiplicity of an eigenvalue does not change under an extension of fields.
* `LinearMap.algebraMap_det_eq_prod_aroots_charpoly`: when the characteristic polynomial of `f`
  splits over `L`, the image of `f.det` in `L` is the product of its characteristic roots in `L`.
* `Module.End.hasEigenvalue_iff_mem_aroots_charpoly`: over a domain, the eigenvalues of `f` are its
  characteristic roots in that domain.
* `LinearMap.algebraMap_trace_eq_sum_aroots_charpoly`: in the same situation, the image of the
  trace of `f` in `L` is the sum of its characteristic roots in `L`.
* `Module.End.hasEigenvalue_baseChange_iff`: the eigenvalues of `f ⊗ L` are the characteristic
  roots of `f` in `L`.
* `Module.Basis.charpoly_of_apply`, `Module.Basis.roots_charpoly_of_apply`: an endomorphism
  scaling the vectors of a finite basis by `a i` has characteristic polynomial `∏ i, (X - a i)`,
  whose roots are the entries of `a`.

## References

* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), §2, (2.6).
-/

public section

open Module Polynomial

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] (f : Module.End R M) {L : Type*} [Field L] [Algebra R L]

namespace LinearMap

/-- An element `μ` of a domain `S` over `R` is a characteristic root of `f` in `S` exactly when it
annihilates the characteristic polynomial of `f`. -/
theorem mem_aroots_charpoly_iff {S : Type*} [CommRing S] [IsDomain S] [Algebra R S] {μ : S} :
    μ ∈ f.charpoly.aroots S ↔ aeval μ f.charpoly = 0 := by
  rw [mem_aroots', and_iff_right (f.charpoly_monic.map _).ne_zero]

/-- If the characteristic polynomial splits over a domain, its roots there, counted
with multiplicity, are as numerous as the rank of the module. -/
theorem _root_.Polynomial.Splits.card_aroots_charpoly {A : Type*} [CommRing A] [IsDomain A]
    [Algebra R A] {f : Module.End R M} (hs : (f.charpoly.map (algebraMap R A)).Splits) :
    (f.charpoly.aroots A).card = finrank R M := by
  have := (algebraMap R A).domain_nontrivial
  rw [hs.card_aroots_eq_natDegree_of_leadingCoeff_ne_zero
    (by simp [f.charpoly_monic.leadingCoeff]), f.charpoly_natDegree]

/-- Over an algebraically closed field `Ω`, the characteristic polynomial of an endomorphism of a
free module of rank `d` has exactly `d` roots, counted with multiplicity. -/
theorem card_aroots_charpoly (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] :
    (f.charpoly.aroots Ω).card = finrank R M :=
  (IsAlgClosed.splits _).card_aroots_charpoly

/-- The multiplicity of `μ` as a root in a field `L` of the characteristic polynomial of `f` is
the dimension of the maximal generalized eigenspace at `μ` of the extension of scalars `f ⊗ L`. -/
theorem finrank_maxGenEigenspace_baseChange_eq [DecidableEq L] (μ : L) :
    finrank L (Module.End.maxGenEigenspace (f.baseChange L) μ) =
      (f.charpoly.aroots L).count μ := by
  rw [finrank_maxGenEigenspace_eq, charpoly_baseChange, aroots_def, count_roots]

/-- **Algebraic multiplicities do not change under an extension of fields.** For an endomorphism
`g` of a finite-dimensional space over a field `K`, the maximal generalized eigenspace of `g ⊗ L`
at the image of `μ ∈ K` has the same dimension over `L` as that of `g` at `μ` over `K`. -/
@[simp]
theorem finrank_maxGenEigenspace_baseChange_algebraMap {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Algebra K L] (g : Module.End K V) (μ : K) :
    finrank L (Module.End.maxGenEigenspace (g.baseChange L) (algebraMap K L μ)) =
      finrank K (g.maxGenEigenspace μ) := by
  rw [finrank_maxGenEigenspace_eq, finrank_maxGenEigenspace_eq, charpoly_baseChange,
    ← eq_rootMultiplicity_map (algebraMap K L).injective]

/-- If the characteristic polynomial of an endomorphism `f` splits over a field `L` over `R`,
then the image of `f.det` in `L` equals the product of its characteristic roots in `L`. -/
theorem algebraMap_det_eq_prod_aroots_charpoly (hs : (f.charpoly.map (algebraMap R L)).Splits) :
    algebraMap R L (LinearMap.det f) = (f.charpoly.aroots L).prod := by
  rw [← LinearMap.det_baseChange (A := L),
    Module.End.det_eq_prod_roots_charpoly_of_splits
      (by simpa [LinearMap.charpoly_baseChange] using hs),
    LinearMap.charpoly_baseChange, ← aroots_def]

/-- If the characteristic polynomial of an endomorphism `f` splits over a field `L` over `R`,
then the image of the trace of `f` in `L` equals the sum of its characteristic roots in `L`. -/
theorem algebraMap_trace_eq_sum_aroots_charpoly (hs : (f.charpoly.map (algebraMap R L)).Splits) :
    algebraMap R L (LinearMap.trace R M f) = (f.charpoly.aroots L).sum := by
  rw [← LinearMap.trace_baseChange f L,
    Module.End.trace_eq_sum_roots_charpoly_of_splits
      (by simpa [LinearMap.charpoly_baseChange] using hs),
    LinearMap.charpoly_baseChange, ← aroots_def]

end LinearMap

namespace Module.End

/-- Over a domain `R`, the eigenvalues of an endomorphism `f` are its characteristic roots in
`R`. -/
theorem hasEigenvalue_iff_mem_aroots_charpoly [IsDomain R] {μ : R} :
    f.HasEigenvalue μ ↔ μ ∈ f.charpoly.aroots R := by
  rw [hasEigenvalue_iff_isRoot_charpoly, LinearMap.mem_aroots_charpoly_iff, IsRoot.def,
    coe_aeval_eq_eval]

/-- The eigenvalues of the extension of scalars `f ⊗ L` are the roots in `L` of the
characteristic polynomial of `f`. -/
theorem hasEigenvalue_baseChange_iff {μ : L} :
    HasEigenvalue (f.baseChange L) μ ↔ μ ∈ f.charpoly.aroots L := by
  rw [hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange,
    LinearMap.mem_aroots_charpoly_iff, IsRoot.def, eval_map_algebraMap]

end Module.End

namespace Module.Basis

variable {κ : Type*} [Fintype κ] (b : Basis κ R M) {a : κ → R}

/-- **The characteristic polynomial of an endomorphism diagonal in a finite basis.** If `f` scales
each vector `b i` of a basis by `a i`, then its characteristic polynomial is `∏ i, (X - a i)`. -/
theorem charpoly_of_apply (hf : ∀ i, f (b i) = a i • b i) :
    f.charpoly = ∏ i, (X - C (a i)) := by
  classical
  rw [← LinearMap.charpoly_toMatrix f b, (b.toMatrix_eq_diagonal_iff b f a).2 hf,
    Matrix.charpoly_diagonal]

/-- **The characteristic roots of an endomorphism diagonal in a finite basis.** If `f` scales each
vector `b i` of a basis by `a i`, over a domain, then the roots of its characteristic polynomial,
with multiplicity, are the entries of `a`. -/
theorem roots_charpoly_of_apply [IsDomain R] (hf : ∀ i, f (b i) = a i • b i) :
    f.charpoly.roots = Multiset.map a Finset.univ.val := by
  rw [b.charpoly_of_apply f hf,
    roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ ↦ X_sub_C_ne_zero (a i))]
  simp

end Module.Basis
