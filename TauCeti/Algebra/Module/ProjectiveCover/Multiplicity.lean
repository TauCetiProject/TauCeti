/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.Module.ProjectiveCover.Length
import TauCeti.RingTheory.Length.Free
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Hom out of a projective cover counts composition factors

Let `k` be a field, `A` a `k`-algebra, `S` a simple `A`-module and `f : P →ₗ[A] S` a projective
cover of `S`. This file proves the multiplicity formula

`dim_k Hom_A(P, M) = [M : S] · dim_k End_A(S)`,

for every `A`-module `M` of finite length over `A`, where `[M : S]` is the Jordan–Hölder
multiplicity `TauCeti.jordanHolderMultiplicity`. The formula uses `Module.finrank`, which
returns zero for infinite-dimensional spaces. It follows by applying `ENat.toNat` to the
length formula in `TauCeti/Algebra/Module/ProjectiveCover/Length.lean`. The latter also
records infinite lengths.

When `End_A(S)` has dimension one over `k`, the dimension of `Hom_A(P, M)` gives the
multiplicity directly. This holds in particular when `k` is algebraically closed and `S`
is finite-dimensional over `k`.

## Main results

* `TauCeti.IsProjectiveCover.finrank_linearMap_eq_finrank_end` and
  `TauCeti.IsProjectiveCover.finrank_linearMap_eq_zero`: the diagonal evaluation
  `dim_k Hom_A(Pᵢ, Sⱼ) = δᵢⱼ · dim_k Dᵢ`.
* `TauCeti.IsProjectiveCover.finrank_linearMap_eq_jordanHolderMultiplicity_mul_finrank_end`: **the
  multiplicity formula** `dim_k Hom_A(P, M) = [M : S] · dim_k End_A(S)`.
* `TauCeti.IsProjectiveCover.finrank_linearMap_eq_jordanHolderMultiplicity`: its split form, and
  `TauCeti.IsProjectiveCover.finrank_linearMap_eq_jordanHolderMultiplicity_of_isAlgClosed` over an
  algebraically closed field.

## References

* Peter Webb, *A Course in Finite Group Representation Theory*, Chapter 7, Section 7.4,
  Proposition 7.4.1 and Corollary 7.4.2, for the division-endomorphism form over an arbitrary
  field.
* Ibrahim Assem, Daniel Simson and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras I*, Chapter I, Section 5 and Chapter III, Section 3.
-/

public section

universe w

namespace TauCeti

/-! ### The multiplicity formula -/

section Pairing

variable {k A P S : Type*} [CommSemiring k] [Ring A] [Algebra k A]
  [AddCommGroup P] [Module A P] [AddCommGroup S] [Module A S]
  {T : Type*} [AddCommGroup T] [Module k T] [Module A T] [IsScalarTower k A T]

/-- For a semisimple module `T` isomorphic to `S`, the hom space out of a projective cover of `S`
has the same finrank as `End_A(S)`, over any commutative semiring of scalars. When `S` is simple
and the scalars form a field, this is the diagonal value of the projective/simple pairing. -/
theorem IsProjectiveCover.finrank_linearMap_eq_finrank_end [Module k S] [IsScalarTower k A S]
    [IsSemisimpleModule A T] {f : P →ₗ[A] S} (hf : IsProjectiveCover f) (e : T ≃ₗ[A] S) :
    Module.finrank k (P →ₗ[A] T) = Module.finrank k (Module.End A S) := by
  rw [← (hf.homEquivOfIsSemisimpleModule k (T := T)).finrank_eq,
    ← (LinearEquiv.homCongrRight k (S := S) e).finrank_eq]

/-- **The off-diagonal value of the projective/simple pairing.** Between a projective cover of `S`
and a simple module not isomorphic to `S` the hom space vanishes, by Schur's lemma. -/
theorem IsProjectiveCover.finrank_linearMap_eq_zero [IsSimpleModule A S] [IsSimpleModule A T]
    {f : P →ₗ[A] S} (hf : IsProjectiveCover f) (he : IsEmpty (T ≃ₗ[A] S)) :
    Module.finrank k (P →ₗ[A] T) = 0 := by
  rw [← (hf.homEquivOfIsSemisimpleModule k (T := T)).finrank_eq]
  exact finrank_linearMap_eq_zero_of_isEmpty_linearEquiv ⟨fun e => he.elim e.symm⟩

end Pairing

section Formula

variable {k A P S : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup P] [Module A P]
  [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S] [IsSimpleModule A S]

/-- **The multiplicity formula.** For an `A`-module `M` of finite length and a projective
cover of a simple module `S`, the finrank of `Hom_A(P, M)` equals the multiplicity of `S`
in `M` times the finrank of `End_A(S)`. An infinite-dimensional space has finrank zero. -/
theorem IsProjectiveCover.finrank_linearMap_eq_jordanHolderMultiplicity_mul_finrank_end
    {f : P →ₗ[A] S} (hf : IsProjectiveCover f) (M : Type w) [AddCommGroup M] [Module k M]
    [Module A M] [IsScalarTower k A M] [IsNoetherian A M] [IsArtinian A M] :
    Module.finrank k (P →ₗ[A] M)
      = jordanHolderMultiplicity A M S * Module.finrank k (Module.End A S) := by
  rw [← Module.toNat_length_eq_finrank,
    hf.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end,
    ENat.toNat_mul, ENat.toNat_natCast, Module.toNat_length_eq_finrank]

/-- **The split form of the multiplicity formula.** When the simple module `S` is absolutely
simple -- its endomorphism algebra is one-dimensional -- the dimension of `Hom_A(P, M)` is the
Jordan--Hölder multiplicity of `S` in `M` on the nose. -/
theorem IsProjectiveCover.finrank_linearMap_eq_jordanHolderMultiplicity {f : P →ₗ[A] S}
    (hf : IsProjectiveCover f) (hend : Module.finrank k (Module.End A S) = 1) (M : Type w)
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [IsNoetherian A M] [IsArtinian A M] :
    Module.finrank k (P →ₗ[A] M) = jordanHolderMultiplicity A M S := by
  rw [hf.finrank_linearMap_eq_jordanHolderMultiplicity_mul_finrank_end M, hend, mul_one]

/-- Over an algebraically closed field a finite-dimensional simple module is absolutely simple, so
the dimension of `Hom_A(P, M)` is the Jordan--Hölder multiplicity of `S` in `M`. -/
theorem IsProjectiveCover.finrank_linearMap_eq_jordanHolderMultiplicity_of_isAlgClosed
    [IsAlgClosed k] [FiniteDimensional k S] {f : P →ₗ[A] S} (hf : IsProjectiveCover f)
    (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [IsNoetherian A M] [IsArtinian A M] :
    Module.finrank k (P →ₗ[A] M) = jordanHolderMultiplicity A M S :=
  hf.finrank_linearMap_eq_jordanHolderMultiplicity
    (by rw [(endAlgEquivSelfOfIsSimpleModule (k := k) (A := A) (S := S)).toLinearEquiv.finrank_eq,
      Module.finrank_self]) M

end Formula

end TauCeti
