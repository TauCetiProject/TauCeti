/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.PathIdeal
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.RingTheory.Idempotents.Hom
public import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Classification of the simple modules of a split type-A Hecke algebra

Let `K` be a field and `q : Kˣ` with the additive contents `[d]_Q`, `0 < d ≤ n`, nonzero at
`Q = q ^ 2`, so that `H_n(q)` splits as a product of full matrix algebras over the partitions of
`n` (`TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv`). For a standard tableau `t` of shape `μ`, the
left ideal `H e_t` of the tableau path idempotent `e_t` is a simple module of dimension
`standardCount μ`, a concrete copy of the seminormal module of shape `μ`
(`TauCeti.TypeAHeckeAlgebra.seminormalPathIdealModuleEquiv`). This file proves that these modules
classify the simple `H_n(q)`-modules:

* the left ideals `H e_s` and `H e_t` are isomorphic exactly when `s` and `t` have the same shape;
* a simple module is isomorphic to `H e_t` exactly when `e_t` does not act on it by zero;
* every simple module is isomorphic to `H e_t` for every standard tableau `t` of exactly one
  shape.

So the isomorphism classes of simple `H_n(q)`-modules are in bijection with the partitions of `n`.
The class of a simple module is read off from the path idempotents that do not kill it, and these
are the joint spectral projectors of the additive Jucys–Murphy elements. The key calculation is
that the sandwich `e_s a e_t` vanishes when the shapes of `s` and `t` differ
(`seminormalPathIdempotent_mul_mul_seminormalPathIdempotent_eq_zero_of_fst_ne`).
The detection and existence statements specialise general facts about idempotents
(`IsIdempotentElem.nonempty_linearEquiv_span_singleton_iff_exists_smul_ne_zero` and
`TauCeti.exists_nonempty_linearEquiv_span_singleton_of_sum_eq_one`).

## Main results

All in the namespace `TauCeti.TypeAHeckeAlgebra`:

* `nonempty_linearEquiv_span_singleton_seminormalPathIdempotent_iff`: path ideals are isomorphic
  if and only if their tableaux have the same shape.
* `nonempty_linearEquiv_span_singleton_seminormalPathIdempotent_iff_exists_smul_ne_zero`: a simple
  module is isomorphic to the path ideal of `t` if and only if `e_t` does not act on it by zero.
* `existsUnique_nonempty_linearEquiv_span_singleton_seminormalPathIdempotent`: every simple module
  is isomorphic to the path ideals of exactly one shape.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383,
  Theorem 2.2, for the irreducibility and pairwise non-isomorphism of the tableau representations.
* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3, for the tableau idempotents.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)

/-- Path ideals are isomorphic Hecke modules exactly when their tableaux have the same shape. -/
theorem nonempty_linearEquiv_span_singleton_seminormalPathIdempotent_iff
    (s t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Nonempty (Ideal.span {seminormalPathIdempotent hn s} ≃ₗ[TypeAHeckeAlgebra K q n]
        Ideal.span {seminormalPathIdempotent hn t}) ↔ s.1 = t.1 := by
  have hidem := (completeOrthogonalIdempotents_seminormalPathIdempotent hn).idem
  constructor
  · rintro ⟨φ⟩
    by_contra hst
    -- An isomorphism `H e_s ≅ H e_t` factors `e_s = a b` with `a ∈ e_s H e_t`, which is zero.
    obtain ⟨a, b, hsa, hat, -, -, hab, -⟩ := (hidem s).exists_mul_eq_of_linearEquiv (hidem t) φ
    have ha : a = 0 := by
      rw [← hat, ← hsa,
        seminormalPathIdempotent_mul_mul_seminormalPathIdempotent_eq_zero_of_fst_ne hn hst]
    exact seminormalPathIdempotent_ne_zero hn s (by rw [← hab, ha, zero_mul])
  · obtain ⟨μ, U⟩ := s
    obtain ⟨ν, V⟩ := t
    rintro (rfl : μ = ν)
    -- Both path ideals are equivalent to the seminormal module of their common shape.
    let := Module.compHom (StandardYoungTableau (YoungDiagram.ofPartition μ) → K)
      (seminormalBlockRep hn μ).toRingHom
    exact ⟨(seminormalPathIdealModuleEquiv hn ⟨μ, U⟩).trans
      (seminormalPathIdealModuleEquiv hn ⟨μ, V⟩).symm⟩

variable {M : Type*} [AddCommGroup M] [Module (TypeAHeckeAlgebra K q n) M]
  [IsSimpleModule (TypeAHeckeAlgebra K q n) M]

/-- A simple Hecke module is isomorphic to the path ideal `H e_t` exactly when the path
idempotent `e_t` does not act on it by zero. -/
theorem nonempty_linearEquiv_span_singleton_seminormalPathIdempotent_iff_exists_smul_ne_zero
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Nonempty (Ideal.span {seminormalPathIdempotent hn t} ≃ₗ[TypeAHeckeAlgebra K q n] M) ↔
      ∃ m : M, seminormalPathIdempotent hn t • m ≠ 0 :=
  have := isSimpleModule_span_singleton_seminormalPathIdempotent hn t
  ((completeOrthogonalIdempotents_seminormalPathIdempotent hn).idem t
    ).nonempty_linearEquiv_span_singleton_iff_exists_smul_ne_zero

variable (M) in
/-- Every simple Hecke module is isomorphic to the left ideal of some tableau path idempotent. -/
theorem exists_nonempty_linearEquiv_span_singleton_seminormalPathIdempotent :
    ∃ t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ),
      Nonempty (Ideal.span {seminormalPathIdempotent hn t} ≃ₗ[TypeAHeckeAlgebra K q n] M) :=
  have := isSimpleModule_span_singleton_seminormalPathIdempotent hn
  exists_nonempty_linearEquiv_span_singleton_of_sum_eq_one (sum_seminormalPathIdempotent hn) M

variable (M) in
/-- **Classification of the simple modules.** Every simple module of the split type-A Hecke
algebra is isomorphic to the path ideal `H e_t` of every standard tableau `t` of exactly one shape
`μ`. -/
theorem existsUnique_nonempty_linearEquiv_span_singleton_seminormalPathIdempotent :
    ∃! μ : n.Partition, ∀ U : StandardYoungTableau (YoungDiagram.ofPartition μ),
      Nonempty
        (Ideal.span {seminormalPathIdempotent hn ⟨μ, U⟩} ≃ₗ[TypeAHeckeAlgebra K q n] M) := by
  obtain ⟨t, ⟨φ⟩⟩ := exists_nonempty_linearEquiv_span_singleton_seminormalPathIdempotent hn M
  refine ⟨t.1, fun U => ?_, fun ν hν => ?_⟩
  · obtain ⟨ψ⟩ :=
      (nonempty_linearEquiv_span_singleton_seminormalPathIdempotent_iff hn ⟨t.1, U⟩ t).mpr rfl
    exact ⟨ψ.trans φ⟩
  · obtain ⟨ψ⟩ := hν (StandardYoungTableau.rowSuperstandard _)
    exact
      (nonempty_linearEquiv_span_singleton_seminormalPathIdempotent_iff hn _ t).mp ⟨ψ.trans φ.symm⟩

end TauCeti.TypeAHeckeAlgebra
