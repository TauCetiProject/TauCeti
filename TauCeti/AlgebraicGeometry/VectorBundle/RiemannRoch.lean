/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-!
# The Riemann–Roch theorem for vector bundles

Let `X` be a scheme over a field `k` whose global functions are the constants, with
`H¹(X, 𝒪_X)` finite-dimensional, and let `E` be a finite locally free sheaf of constant rank
`r`. Then

`χ(X, E) = deg E + r · (1 - g)`,

where `χ(X, M) = dim H⁰(X, M) - dim H¹(X, M)` is the degree-`2` truncation
`Scheme.Modules.eulerCharBelow k X M 2` of the Euler characteristic, `deg E` is
`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree k E` and `g = dim_k H¹(X, 𝒪_X)` is the genus
`Scheme.genus k X`. On a proper scheme of dimension at most one cohomology vanishes above
degree one (`Scheme.Modules.subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one`), so
`χ` is the full Euler characteristic there, and this is the Riemann–Roch theorem for vector
bundles on a proper curve, singular or reducible curves included, as long as `H⁰(X, 𝒪_X) = k`
(Stacks, Definition 0AYR and Section 33.44).

The degree is defined as `χ(X, E) - r · χ(X, 𝒪_X)`, so the content of the theorem is the formula
`χ(X, 𝒪_X) = 1 - g`, that is `dim_k H⁰(X, 𝒪_X) = 1`. This holds when the global functions are the
constants, in particular on a universally closed geometrically integral scheme over `k`
(`Scheme.baseRingToGlobalSections_bijective_of_geometricallyIntegral`, Stacks, Lemma 0BUG), and
on an integral universally closed scheme with a `k`-rational point. The first case covers every
smooth proper geometrically connected curve and the nodal cubic, neither needing a rational point.
In rank one this recovers
`InvertibleSheaf.eulerCharBelow_eq_eulerDegree_add_one_sub_genus_of_surjective`.

Discarding `H¹` gives Riemann's inequality `deg E + r · (1 - g) ≤ dim_k H⁰(X, E)`. It needs only
`dim_k H⁰(X, 𝒪_X) ≥ 1`, which holds on every nonempty scheme with finite-dimensional `H⁰(X, 𝒪_X)`,
for instance every nonempty scheme proper over `k`. On such a scheme a vector bundle of degree
`deg E > r · (g - 1)` therefore has a nonzero global section.

## Main results

In the namespace `FiniteLocallyFreeSheaf.FixedRank`:

* `eulerCharBelow_eq_vectorBundleDegree_add_mul_one_sub_genus_of_surjective`:
  `χ(E) = deg E + r · (1 - g)` when all global functions are constants;
* `eulerCharBelow_eq_vectorBundleDegree_add_mul_one_sub_genus_of_geometricallyIntegral`: the same
  on a universally closed geometrically integral scheme, without a rational point;
* `eulerCharBelow_eq_vectorBundleDegree_add_mul_one_sub_genus`: the same on an integral
  universally closed scheme with a `k`-rational point;
* `vectorBundleDegree_add_mul_one_sub_genus_le_finrank_cohomology_zero`: Riemann's inequality
  `deg E + r · (1 - g) ≤ dim_k H⁰(X, E)` on a nonempty scheme with finite-dimensional
  `H⁰(X, 𝒪_X)`;
* `exists_ne_zero_of_mul_genus_sub_one_lt_vectorBundleDegree`: on such a scheme, a vector bundle
  with `r · (g - 1) < deg E` has a nonzero global section.

In the namespace `FiniteLocallyFreeSheaf`:

* `eulerCharBelow_eq_degree_add_mul_one_sub_genus_of_surjective`: `χ(E) = deg E + rk E · (1 - g)`
  for a vector bundle on an irreducible scheme, with its rank at the generic point.

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYR),
  Definition 0AYR.
* [The Stacks Project, Lemma 0BUG](https://stacks.math.columbia.edu/tag/0BUG): global functions
  on a proper geometrically integral scheme.
* R. Hartshorne, *Algebraic Geometry*, Exercise III.5.3 and Chapter IV, Theorem 1.3.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

namespace FiniteLocallyFreeSheaf.FixedRank

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {r : ℕ}

variable [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]

/-- **The Riemann–Roch theorem for vector bundles.** On a nonempty scheme over a field `k` all of
whose global functions are constants, with `H¹(X, 𝒪_X)` finite-dimensional, every vector bundle `E`
of constant rank `r` satisfies `χ(E) = deg E + r · (1 - g)`. Here `χ` is the truncation
`dim H⁰ - dim H¹`, which on a proper scheme of dimension at most one is the Euler characteristic,
and `g` is the genus. -/
theorem eulerCharBelow_eq_vectorBundleDegree_add_mul_one_sub_genus_of_surjective [Nonempty X]
    (hφ : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X)) (E : FixedRank X r) :
    eulerCharBelow k X E.obj.obj 2 = vectorBundleDegree k E + r * (1 - X.genus k) := by
  rw [vectorBundleDegree_def, eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k hφ]
  ring

/-- **The Riemann–Roch theorem for vector bundles, without a rational point.** On a universally
closed geometrically integral scheme over a field `k` with `H¹(X, 𝒪_X)` finite-dimensional, for
instance a proper geometrically integral curve, every vector bundle `E` of constant rank `r`
satisfies `χ(E) = deg E + r · (1 - g)`. Here `χ` is the truncation `dim H⁰ - dim H¹`, which on a
proper scheme of dimension at most one is the Euler characteristic, and `g` is the genus. -/
theorem eulerCharBelow_eq_vectorBundleDegree_add_mul_one_sub_genus_of_geometricallyIntegral
    [UniversallyClosed (X ↘ Spec (.of k))] [GeometricallyIntegral (X ↘ Spec (.of k))]
    (E : FixedRank X r) :
    eulerCharBelow k X E.obj.obj 2 = vectorBundleDegree k E + r * (1 - X.genus k) := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  exact eulerCharBelow_eq_vectorBundleDegree_add_mul_one_sub_genus_of_surjective k
    (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective E

/-- **The Riemann–Roch theorem for vector bundles with a rational point.** On an integral scheme
universally closed over a field `k` with a `k`-rational point and with `H¹(X, 𝒪_X)`
finite-dimensional, every vector bundle `E` of constant rank `r` satisfies
`χ(E) = deg E + r · (1 - g)`. Here `χ` is the truncation `dim H⁰ - dim H¹`, which on a proper
scheme of dimension at most one is the Euler characteristic, and `g` is the genus. -/
theorem eulerCharBelow_eq_vectorBundleDegree_add_mul_one_sub_genus [IsIntegral X]
    [UniversallyClosed (X ↘ Spec (.of k))] {s : Spec (.of k) ⟶ X}
    (hs : s ≫ X ↘ Spec (.of k) = 𝟙 (Spec (.of k))) (E : FixedRank X r) :
    eulerCharBelow k X E.obj.obj 2 = vectorBundleDegree k E + r * (1 - X.genus k) := by
  rw [vectorBundleDegree_def, eulerCharBelow_trivial_eq_one_sub_genus k hs]
  ring

section Inequality

variable [Nonempty X]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0)]

/-- **Riemann's inequality for vector bundles.** On a nonempty scheme over a field `k` with
`H⁰(X, 𝒪_X)` and `H¹(X, 𝒪_X)` finite-dimensional, for instance any nonempty scheme proper over
`k`, a vector bundle `E` of constant rank `r` has `deg E + r · (1 - g) ≤ dim_k H⁰(X, E)`.
The global functions need not be constants: `dim_k H⁰(X, 𝒪_X) ≥ 1` suffices. -/
theorem vectorBundleDegree_add_mul_one_sub_genus_le_finrank_cohomology_zero (E : FixedRank X r) :
    vectorBundleDegree k E + r * (1 - X.genus k) ≤
      (finrank k (Scheme.Modules.Cohomology E.obj.obj 0) : ℤ) := by
  have h₀ := finrank_cohomology_zero_trivial_pos k (X := X)
  rw [vectorBundleDegree_eq_finrank_sub, Scheme.genus_def]
  have : (r : ℤ) * (1 - finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0))
      ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg r) (by omega)
  linarith [Int.natCast_nonneg (finrank k (Scheme.Modules.Cohomology E.obj.obj 1))]

/-- **Vector bundles of large degree have sections.** On a nonempty scheme over a field `k` with
`H⁰(X, 𝒪_X)` and `H¹(X, 𝒪_X)` finite-dimensional, for instance any nonempty scheme proper over
`k`, a vector bundle `E` of constant rank `r` with `r · (g - 1) < deg E` has a nonzero global
section. -/
theorem exists_ne_zero_of_mul_genus_sub_one_lt_vectorBundleDegree {E : FixedRank X r}
    (hE : r * ((X.genus k : ℤ) - 1) < vectorBundleDegree k E) :
    ∃ s : Γ(E.obj.obj, ⊤), s ≠ 0 := by
  have h := vectorBundleDegree_add_mul_one_sub_genus_le_finrank_cohomology_zero k E
  have : Nontrivial (Scheme.Modules.Cohomology E.obj.obj 0) :=
    Module.nontrivial_of_finrank_pos (R := k) (by linarith)
  obtain ⟨x, hx⟩ := exists_ne (0 : Scheme.Modules.Cohomology E.obj.obj 0)
  exact ⟨Scheme.Modules.cohomologyZeroEquiv E.obj.obj x, by simpa using hx⟩

end Inequality

end FiniteLocallyFreeSheaf.FixedRank

namespace FiniteLocallyFreeSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IrreducibleSpace X]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]

/-- **The Riemann–Roch theorem for vector bundles on an irreducible scheme.** On an irreducible
scheme over a field `k` all of whose global functions are constants, with `H¹(X, 𝒪_X)`
finite-dimensional, every vector bundle `E` satisfies `χ(E) = deg E + rk E · (1 - g)`, where
`rk E` is the rank of `E` at the generic point, `χ` is the truncation `dim H⁰ - dim H¹` and `g` is
the genus. -/
theorem eulerCharBelow_eq_degree_add_mul_one_sub_genus_of_surjective
    (hφ : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    (E : FiniteLocallyFreeSheaf X) :
    eulerCharBelow k X E.obj 2 = degree k E + E.rank (genericPoint X) * (1 - X.genus k) := by
  rw [degree_def, eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k hφ]
  ring

end FiniteLocallyFreeSheaf

end TauCeti.AlgebraicGeometry
