/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Classification.Simple
public import TauCeti.Algebra.Category.FiniteIsocrystal.Splitting
public import TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField
import TauCeti.NumberTheory.LocalField.Unramified.DifferenceEquation

/-!
# Finite isocrystals over the completed maximal unramified extension

Let `E` be a nonarchimedean local field with uniformizer `π`, `Breve E` the completion of its
maximal unramified extension, and `σ` the arithmetic Frobenius of `Breve E`. Every finite isocrystal
over `(Breve E, σ)` is a direct sum of standard blocks `D(s, r)` with `s` and `r` coprime, and the
multiset of their slopes `s / r` is unique. The simple isocrystals are the blocks `D(s, r)` with `s`
and `r > 0` coprime. Every short exact sequence of finite isocrystals over `(Breve E, σ)` splits.
This holds in both characteristics.

## Main results

* `TauCeti.MaxUnramifiedCompletion.existsUnique_nonempty_iso_standardBlockSum`: the
  Dieudonné–Manin classification over `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.simple_iff_existsUnique_hasBlockSlopes`: an isocrystal over
  `Breve E` is simple exactly when it has a single block slope.
* `TauCeti.MaxUnramifiedCompletion.simple_standardBlock_iff`: over `Breve E`, the block `D(s, r)`
  with `r > 0` is simple exactly when `s` and `r` are coprime.
* `TauCeti.MaxUnramifiedCompletion.isSplitEpi_of_epi` and
  `CategoryTheory.ShortComplex.splittingOfShortExactBreve`: epimorphisms and short exact
  sequences of finite isocrystals over `Breve E` split.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
-/

public section

open CategoryTheory ValuativeRel

universe u v

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- **The Dieudonné–Manin classification of finite isocrystals over `Breve E`.** Let `π` be a
uniformizer of the nonarchimedean local field `E`. Every finite isocrystal over `Breve E`, with the
arithmetic Frobenius, is the direct sum of the standard blocks `D(q.num, q.den)` over the elements
`q` of exactly one finite multiset of rational numbers. -/
theorem existsUnique_nonempty_iso_standardBlockSum {π : 𝒪[E]} (hπ : Irreducible π)
    {hπ₀ : algebraMap E (Breve E) π ≠ 0} (D : FiniteIsocrystal (frobenius E)) :
    ∃! S : Multiset ℚ, Nonempty (D ≅ FiniteIsocrystal.standardBlockSum (frobenius E) hπ₀ S) := by
  simpa only [FiniteIsocrystal.nonempty_iso_standardBlockSum_iff] using
    existsUnique_hasBlockSlopes hπ D.frobenius_injective

/-- **The simple isocrystals over `Breve E` are the coprime standard blocks.** A finite isocrystal
over `Breve E` is simple exactly when its Frobenius has a single block slope `q`, that is, when it
is isomorphic to `D(q.num, q.den)` (`FiniteIsocrystal.nonempty_iso_standardBlock_iff`). The slope
`q` is then unique. -/
theorem simple_iff_existsUnique_hasBlockSlopes {π : 𝒪[E]} (hπ : Irreducible π)
    (D : FiniteIsocrystal.{u} (frobenius E)) :
    Simple D ↔ ∃! q : ℚ, D.frobenius.HasBlockSlopes (algebraMap E (Breve E) π) {q} := by
  obtain ⟨S, hS, hunique⟩ := existsUnique_hasBlockSlopes hπ D.frobenius_injective
  refine (FiniteIsocrystal.simple_iff_exists_eq_singleton (frobenius_valuation_eq (E := E))
    hπ.isUniformizer_algebraMap_breve ((frobenius E).commutes _) hS).trans ?_
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, hS, fun q' hq' => Multiset.singleton_inj.1 (hunique _ hq')⟩
  · rintro ⟨q, hq, _⟩
    exact ⟨q, (hunique _ hq).symm⟩

/-- Over `Breve E`, the standard block `D(s, r)` with `r > 0` is simple exactly when `s` and `r` are
coprime. -/
theorem simple_standardBlock_iff {π : 𝒪[E]} (hπ : Irreducible π) {s : ℤ} {r : ℕ} [NeZero r] :
    Simple (FiniteIsocrystal.standardBlock (frobenius E) hπ.algebraMap_breve_ne_zero s r) ↔
      s.natAbs.Coprime r :=
  FiniteIsocrystal.simple_standardBlock_iff (frobenius_valuation_eq (E := E))
    hπ.isUniformizer_algebraMap_breve ((frobenius E).commutes _)

/-- Every epimorphism of finite isocrystals over `Breve E`, with the arithmetic Frobenius,
splits. -/
theorem isSplitEpi_of_epi {D D' : FiniteIsocrystal.{v} (frobenius E)} (g : D ⟶ D') [Epi g] :
    IsSplitEpi g :=
  FiniteIsocrystal.isSplitEpi_of_surjective_sum_mul_iterate
    (Finset.surjective_sum_mul_iterate_frobenius_breve (E := E)) g

end TauCeti.MaxUnramifiedCompletion

namespace CategoryTheory.ShortComplex

open TauCeti TauCeti.MaxUnramifiedCompletion

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- Every short exact sequence of finite isocrystals over `Breve E`, with the arithmetic Frobenius,
splits. -/
noncomputable def splittingOfShortExactBreve
    (S : ShortComplex (FiniteIsocrystal.{v} (MaxUnramifiedCompletion.frobenius E)))
    (hS : S.ShortExact) : S.Splitting :=
  FiniteIsocrystal.splittingOfShortExactOfSurjectiveSumMulIterate
    (Finset.surjective_sum_mul_iterate_frobenius_breve (E := E)) S hS

end CategoryTheory.ShortComplex
