/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.FiniteDimensional
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Perfect

/-!
# Sections of ample line bundles on perfect schemes

Let `L` be a line bundle on a perfect scheme `X` over `𝔽_p`. Sections of `L^{⊗ p ^ n}` are
`p ^ n`-th powers of sections of `L`, so `L` has a section with the same nonvanishing locus as any
given section of `L^{⊗ p ^ n}`
(`InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow_of_isPerfect`).

If `L` is ample, this makes powers of `L` superfluous. On a general scheme the nonvanishing loci of
the sections of all positive powers of `L` form a basis of the topology. On a perfect scheme the
sections of `L` itself suffice
(`LineBundleClass.IsAmple.isBasis_nonvanishingLocus_of_isPerfect`). In particular `L` is globally
generated (`LineBundleClass.IsAmple.isGloballyGenerated_of_isPerfect`).

There are therefore many sections. If `X` lies over a field `k`, then `Γ(X, L)` is
finite-dimensional over `k` only if `X` is finite over `k`
(`LineBundleClass.IsAmple.finiteDimensional_sections_iff_of_isPerfect`). In particular it is
infinite-dimensional if `X` has positive dimension
(`LineBundleClass.IsAmple.not_finiteDimensional_sections_of_isPerfect`), for example if `X` is the
perfection of a projective variety of positive dimension. The analogous statement for schemes of
finite type fails: `Γ(ℙ¹, 𝒪(1))` has dimension two. On the perfection of `ℙ¹` over a perfect
field `k`, the sections of the pullback of `𝒪(1)` have as a basis over `k` the monomials
`x ^ a * y ^ (1 - a)`, for the `a ∈ ℤ[1/p]` with `0 ≤ a ≤ 1`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.6 and Section 10.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}}

/-- **The sections of an ample line bundle on a perfect scheme separate points from closed
subsets.** Let `L` be ample on a perfect scheme and let `x` be a point of an open `U`. Then `L`
itself, and not only some power of it, has a global section with affine nonvanishing locus which
contains `x` and is contained in `U`. -/
theorem IsAmple.exists_isAffineOpen_nonvanishingLocus_le_of_isPerfect (p : ℕ) [Fact p.Prime]
    [IsPerfect X p] {L : InvertibleSheaf X} (hL : (LineBundleClass.mk L).IsAmple) {x : X}
    {U : X.Opens} (hx : x ∈ U) :
    ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧ L.obj.nonvanishingLocus s ≤ U ∧
      IsAffineOpen (L.obj.nonvanishingLocus s) := by
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (Fact.out : p.Prime).one_lt).eventually
      (hL.eventually_exists_isAffineOpen_nonvanishingLocus_le hx)).exists
  obtain ⟨N, hN⟩ := mk_surjective (LineBundleClass.mk L ^ p ^ n)
  obtain ⟨t, ht⟩ := hn N hN
  obtain ⟨s, hs⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow_of_isPerfect hN t
  exact ⟨s, hs ▸ ht⟩

/-- For an ample line bundle `L` on a perfect scheme, the nonvanishing loci of the global sections
of `L` form a basis of the topology. -/
theorem IsAmple.isBasis_nonvanishingLocus_of_isPerfect (p : ℕ) [Fact p.Prime] [IsPerfect X p]
    {L : InvertibleSheaf X} (hL : (LineBundleClass.mk L).IsAmple) :
    Opens.IsBasis (Set.range fun s : Γ(L.obj, ⊤) ↦ L.obj.nonvanishingLocus s) :=
  Opens.isBasis_iff_nbhd.mpr fun hx ↦
    have ⟨s, hxs, hs, _⟩ := hL.exists_isAffineOpen_nonvanishingLocus_le_of_isPerfect p hx
    ⟨_, ⟨s, rfl⟩, hxs, hs⟩

/-- **Ample line bundles on perfect schemes are globally generated.** -/
theorem IsAmple.isGloballyGenerated_of_isPerfect (p : ℕ) [Fact p.Prime] [IsPerfect X p]
    {a : LineBundleClass X} (ha : a.IsAmple) : a.IsGloballyGenerated := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  exact isGloballyGenerated_mk_iff.mpr <| InvertibleSheaf.isGloballyGenerated_iff.mpr fun x ↦
    (ha.exists_isAffineOpen_nonvanishingLocus_le_of_isPerfect p (Opens.mem_top x)).imp
      fun _ hs ↦ hs.1

section Field

variable (k : Type u) [Field k]

/-- **Finite-dimensional spaces of sections on perfect schemes.** Let `L` be an ample line bundle on
a perfect scheme `X` over a field `k`. The space of global sections of `L` is finite-dimensional
over `k` exactly when `X` is finite over `k`. -/
theorem IsAmple.finiteDimensional_sections_iff_of_isPerfect (p : ℕ) [Fact p.Prime] [IsPerfect X p]
    [X.Over (Spec (.of k))] {L : InvertibleSheaf X} (hL : (LineBundleClass.mk L).IsAmple) :
    FiniteDimensional k Γ(L.obj, ⊤) ↔ IsFinite (X ↘ Spec (.of k)) :=
  L.finiteDimensional_sections_iff_of_isBasis_nonvanishingLocus k
    (hL.isBasis_nonvanishingLocus_of_isPerfect p)

/-- **An ample line bundle on a perfect scheme of positive dimension has infinitely many
independent sections** (Bhatt–Scholze 2017, Section 10). Let `X` be a perfect scheme of positive
dimension over a field `k`. The space of global sections of an ample line bundle on `X` has infinite
dimension over `k`. -/
theorem IsAmple.not_finiteDimensional_sections_of_isPerfect (p : ℕ) [Fact p.Prime] [IsPerfect X p]
    [X.Over (Spec (.of k))] (hX : 0 < topologicalKrullDim X) {L : InvertibleSheaf X}
    (hL : (LineBundleClass.mk L).IsAmple) : ¬ FiniteDimensional k Γ(L.obj, ⊤) :=
  L.not_finiteDimensional_sections_of_isBasis_nonvanishingLocus k
    (hL.isBasis_nonvanishingLocus_of_isPerfect p) hX

end Field

end TauCeti.AlgebraicGeometry.LineBundleClass
