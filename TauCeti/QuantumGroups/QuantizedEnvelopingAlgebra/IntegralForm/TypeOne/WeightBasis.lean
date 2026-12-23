/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne
import TauCeti.LinearAlgebra.LinearIndependent.NatSpan

/-!
# Bases of weight vectors ordered by weight

A finite-dimensional type-1 `U_k`-module has a basis `b₀, …, b_(n-1)` of weight vectors in which
every higher weight comes first, so that `Eᵢ^(r) b_j`, `r > 0`, is a combination of the `b_l` with
`l < j`. No assumption is made on the Cartan datum: the simple roots of a datum are linearly
independent, so "higher by a nonzero sum of simple roots" is a strict partial order on the weights,
and it extends to a linear order (`LinearIndependent.exists_equiv_fin_lt_of_sub_mem_natSpan`).

## Main statements

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.exists_basis_dividedE_smul_mem_span`.
-/

public section

open LaurentPolynomial Module

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

variable [DecidableEq ι] [DecidableEq X] {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] [FiniteDimensional k M]
  {G : InternalGrading k M X}

/-- **A basis of weight vectors ordered by weight.** A finite-dimensional type-1 module has a basis
`b₀, …, b_(n-1)`, `n = dim M`, of vectors of weights `ν₀, …, ν_(n-1)`,
each weight `μ` occurring `dim M_μ` times, such that higher weights come first and every `Eᵢ^(r)`,
`r > 0`, maps `b_j` into the span of the `b_l` with `l < j`. Here `ν_l` is higher than `ν_j` if
`ν_l - ν_j` is a nonzero sum of simple roots. -/
theorem SatisfiesWeightLaws.exists_basis_dividedE_smul_mem_span
    (h : SatisfiesWeightLaws D M G.piece) :
    ∃ (b : Basis (Fin (finrank k M)) k M) (ν : Fin (finrank k M) → X),
      (∀ j, b j ∈ G.piece (ν j)) ∧
      (∀ μ, Nat.card {j // ν j = μ} = finrank k (G.piece μ)) ∧
      (∀ j l, ν l ≠ ν j → ν l - ν j ∈ AddSubmonoid.closure (Set.range D.root) → l < j) ∧
      ∀ j i r, specializedDividedE D k i (r + 1) • b j ∈
        Submodule.span k (b '' Set.Iio j) := by
  classical
  let b₀ := G.isInternal.collectedBasis fun μ => finBasis k (G.piece μ)
  have := Module.Finite.finite_basis b₀
  have := Fintype.ofFinite (Σ μ, Fin (finrank k (G.piece μ)))
  have hb₀ (a) : b₀ a ∈ G.piece a.1 := G.isInternal.collectedBasis_mem _ a
  have hroot := D.linearIndependent_root.restrict_scalars' ℕ
  obtain ⟨e, he⟩ := hroot.exists_equiv_fin_lt_of_sub_mem_natSpan
    (Sigma.fst : (Σ μ, Fin (finrank k (G.piece μ))) → X) (finrank_eq_card_basis b₀).symm
  replace he (j l) (hne : (e l).1 ≠ (e j).1)
      (hmem : (e l).1 - (e j).1 ∈ AddSubmonoid.closure (Set.range D.root)) : l < j :=
    he j l hne (by rwa [← Submodule.mem_toAddSubmonoid, Submodule.span_nat_eq_addSubmonoidClosure])
  refine ⟨b₀.reindex e.symm, fun j => (e j).1, fun j => ?_, fun μ => ?_, he, fun j i r => ?_⟩
  · simpa using hb₀ (e j)
  · rw [Nat.card_congr ((e.subtypeEquiv fun j => Iff.rfl).trans (Equiv.sigmaSubtype μ))]
    simp
  · have hE := h.dividedE_smul_mem (by simpa using hb₀ (e j) :
      b₀.reindex e.symm j ∈ G.piece (e j).1) i (r + 1)
    refine (Basis.mem_span_image _).mpr fun l hl => ?_
    have hl' : (e l).1 = (e j).1 + (r + 1) • D.root i := by
      by_contra hne
      refine Finsupp.mem_support_iff.mp hl ?_
      rw [Basis.repr_reindex_apply, Equiv.symm_symm]
      exact G.isInternal.collectedBasis_repr_of_mem_ne _ (Ne.symm hne) hE
    refine he j l (fun h0 => ?_) ?_
    · have := congrArg (D.pairing · (D.coroot i)) (h0.symm.trans hl')
      simp only [D.pairing_add_nsmul_root_coroot_self] at this
      omega
    · rw [hl', add_sub_cancel_left]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

end QuantizedEnvelopingAlgebra

end TauCeti
