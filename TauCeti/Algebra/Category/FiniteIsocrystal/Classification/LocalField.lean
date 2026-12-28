/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Classification.Basic
public import TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField

/-!
# Finite isocrystals over the completed maximal unramified extension

Let `E` be a nonarchimedean local field with uniformizer `π`, `Breve E` the completion of its
maximal unramified extension, and `σ` the arithmetic Frobenius of `Breve E`. Every finite isocrystal
over `(Breve E, σ)` is a direct sum of standard blocks `D(s, r)` with `s` and `r` coprime, and the
multiset of their slopes `s / r` is unique. This holds in both characteristics.

## Main results

* `TauCeti.MaxUnramifiedCompletion.existsUnique_nonempty_iso_standardBlockSum`: the
  Dieudonné–Manin classification over `Breve E`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
-/

public section

open CategoryTheory ValuativeRel

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- **The Dieudonné–Manin classification of finite isocrystals over `Breve E`.** Let `π` be a
uniformizer of the nonarchimedean local field `E`. Every finite isocrystal over `Breve E`, with the
arithmetic Frobenius, is the direct sum of the standard blocks `D(q.num, q.den)` over the elements
`q` of exactly one finite multiset of rational numbers. -/
theorem existsUnique_nonempty_iso_standardBlockSum {π : 𝒪[E]} (hπ : Irreducible π)
    {hπ₀ : algebraMap E (Breve E) π ≠ 0} (D : FiniteIsocrystal (frobenius E)) :
    ∃! S : Multiset ℚ, Nonempty (D ≅ FiniteIsocrystal.standardBlockSum (frobenius E) hπ₀ S) := by
  simpa only [FiniteIsocrystal.nonempty_iso_standardBlockSum_iff] using
    existsUnique_hasBlockSlopes hπ D.frobenius_injective

end TauCeti.MaxUnramifiedCompletion
