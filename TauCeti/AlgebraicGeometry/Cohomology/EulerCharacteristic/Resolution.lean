/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.CategoryTheory.Exact.Resolution.AdditiveFunction
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Length.Free

/-!
# The Euler characteristic of a sheaf along a finite resolution

Let `X` be a scheme over a commutative ring `R` and `0 ⟶ Kₙ ⟶ ⋯ ⟶ K₀ ⟶ M ⟶ 0` an exact sequence of
sheaves of modules on `X`. If the cohomology of every `Kᵢ` has finite length over `R` and vanishes
in large degrees, then

`χ_R(X, M) = ∑ᵢ (-1)ⁱ χ_R(X, Kᵢ)`.

The resolution is given as a chain complex `K` with a quasi-isomorphism from `K` to `M` placed in
degree `0`, such as the Koszul resolution of the zero scheme of a regular section of a vector
bundle. In that case, when the zero scheme is affine, the left side is the length over `R` of its
ring of functions (its dimension when `R` is a field), and the terms on the right are Euler
characteristics of vector bundles on `X`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.lengthEulerChar_eq_sum_of_quasiIso`: the formula above.
* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_sum_of_quasiIso`: over a field, the same
  formula for the alternating sums of dimensions truncated at a common degree.
* `AlgebraicGeometry.Scheme.Modules.lengthEulerChar_eq_sum_of_quasiIso_of_isProper`: on a proper
  scheme over an Artinian ring it is enough that the `Kᵢ` are finitely presented.
* `AlgebraicGeometry.Scheme.Modules.length_globalSections_eq_sum_of_quasiIso_pushforward`: the
  length of the global sections of a quasi-coherent module on an affine scheme `Z`, for instance an
  affine closed subscheme of `X`, from a finite resolution of its direct image by finitely presented
  modules on a proper scheme `X` over an Artinian ring.
* `AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_sum_of_quasiIso_pushforward`: over a
  field, the same formula for the dimension of the global sections.

## References

* A. Grothendieck, *Éléments de géométrie algébrique* III, première partie, Publ. Math. IHÉS 11
  (1961), 2.5.1 and Proposition 2.5.2, for the Euler characteristic over an Artinian ring and its
  additivity on short exact sequences.
* [The Stacks Project, Lemma 33.33.2, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA), for
  additivity on a proper scheme over a field.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Filter
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

section CommRing

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **The Euler characteristic along a finite resolution.** Let `K` be a chain complex of sheaves of
modules resolving `M`, with `Kₙ₊₁ = 0`. If for every `i ≤ n` the cohomology of `Kᵢ` has finite
length over `R` in every degree and vanishes in large degrees, then
`χ_R(X, M) = ∑_{i ≤ n} (-1)ⁱ χ_R(X, Kᵢ)`. Nothing is assumed about the cohomology of `M`, or about
the terms `Kᵢ` with `i > n + 1`. -/
theorem lengthEulerChar_eq_sum_of_quasiIso {M : X.Modules} {K : ChainComplex X.Modules ℕ}
    (π : K ⟶ (ChainComplex.single₀ X.Modules).obj M) [QuasiIso π] {n : ℕ}
    (hn : IsZero (K.X (n + 1)))
    (hfin : ∀ i ≤ n, ∀ j, IsFiniteLength R (Cohomology (K.X i) j))
    (hvan : ∀ i ≤ n, ∀ᶠ j in atTop, Subsingleton (Cohomology (K.X i) j)) :
    lengthEulerChar R M = ∑ i ∈ Finset.range (n + 1), (-1) ^ i * lengthEulerChar R (K.X i) := by
  let P : ObjectProperty X.Modules := fun N ↦ (∀ j, IsFiniteLength R (Cohomology N j)) ∧
    ∀ᶠ j in atTop, Subsingleton (Cohomology N j)
  have hP (S : ShortComplex X.Modules) (hS : S.ShortExact) (h₁ : P S.X₁) (h₂ : P S.X₂) : P S.X₃ :=
    ⟨fun j ↦ isFiniteLength_cohomology_X₃ R hS j (j + 1) rfl (h₂.1 j) (h₁.1 (j + 1)),
      (h₂.2.and ((tendsto_add_atTop_nat 1).eventually h₁.2)).mono fun j hj ↦
        subsingleton_cohomology_X₃ hS j (j + 1) rfl hj.1 hj.2⟩
  have hv : P.IsAdditiveOn (lengthEulerChar R) :=
    (P.isAdditiveOn_iff _).2 fun S hS h₁ h₂ _ ↦ by
      obtain ⟨m, hm⟩ := eventually_atTop.1 (h₁.2.and h₂.2)
      exact lengthEulerChar_eq_add R hS h₁.1 h₂.1 (fun j hj ↦ (hm j hj).1) fun j hj ↦ (hm j hj).2
  simpa only [smul_eq_mul] using
    hv.eq_sum_of_quasiIso hP π hn fun i hi ↦ ⟨hfin i hi, hvan i hi⟩

/-- On a proper scheme over an Artinian ring, the Euler characteristic of a module with a finite
resolution by finitely presented modules is the alternating sum of the Euler characteristics of the
terms of the resolution. -/
theorem lengthEulerChar_eq_sum_of_quasiIso_of_isProper [IsArtinianRing R]
    [IsProper (X ↘ Spec (.of R))] {M : X.Modules} {K : ChainComplex X.Modules ℕ}
    (π : K ⟶ (ChainComplex.single₀ X.Modules).obj M) [QuasiIso π] {n : ℕ}
    (hn : IsZero (K.X (n + 1))) (hK : ∀ i ≤ n, (K.X i).IsFinitePresentation) :
    lengthEulerChar R M = ∑ i ∈ Finset.range (n + 1), (-1) ^ i * lengthEulerChar R (K.X i) := by
  obtain ⟨m, hm⟩ := (X ↘ Spec (.of R)).exists_subsingleton_cohomology_of_isAffine
  refine lengthEulerChar_eq_sum_of_quasiIso R π hn (fun i hi j ↦ ?_) fun i hi ↦ ?_
  · have := hK i hi
    have := finite_cohomology_of_isProper R (K.X i) j
    exact isFiniteLength_of_finite R _
  · have := hK i hi
    exact eventually_atTop.2 ⟨m, hm (K.X i)⟩

/-- Let `f : Z ⟶ X` be a morphism over an Artinian ring `R` from an affine scheme to a proper
scheme, such as the inclusion of an affine closed subscheme, and `N` a quasi-coherent module on `Z`.
If a chain complex `K` of finitely presented modules on `X` resolves the direct image of `N`, with
`Kₙ₊₁ = 0`, then the length of `Γ(Z, N)` over `R` is `∑_{i ≤ n} (-1)ⁱ χ_R(X, Kᵢ)`. -/
theorem length_globalSections_eq_sum_of_quasiIso_pushforward [IsArtinianRing R]
    [IsProper (X ↘ Spec (.of R))] {Z : Scheme.{u}} [Z.Over (Spec (.of R))] [IsAffine Z] {f : Z ⟶ X}
    [f.IsOver (Spec (.of R))] {N : Z.Modules} [N.IsQuasicoherent]
    {K : ChainComplex X.Modules ℕ}
    (π : K ⟶ (ChainComplex.single₀ X.Modules).obj ((pushforward f).obj N)) [QuasiIso π] {n : ℕ}
    (hn : IsZero (K.X (n + 1))) (hK : ∀ i ≤ n, (K.X i).IsFinitePresentation) :
    ((Module.length R Γ(N, ⊤)).toNat : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1) ^ i * lengthEulerChar R (K.X i) := by
  -- `f` is affine because `X` is separated.
  have : IsAffineHom f := .of_comp f (X ↘ Spec (.of R))
  rw [← lengthEulerChar_eq_sum_of_quasiIso_of_isProper R π hn hK,
    f.lengthEulerChar_pushforward_of_isAffineHom R, lengthEulerChar_eq_length_of_isAffine]

end CommRing

section Field

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Over a field, let `K` be a chain complex of sheaves of modules resolving `M`, with `Kₙ₊₁ = 0`.
If for every `i ≤ n` the cohomology of `Kᵢ` is finite-dimensional in degrees `< m` and vanishes in
degrees `≥ m`, then the alternating sums of dimensions truncated at `m` satisfy
`χ(X, M) = ∑_{i ≤ n} (-1)ⁱ χ(X, Kᵢ)`. -/
theorem eulerCharBelow_eq_sum_of_quasiIso {M : X.Modules} {K : ChainComplex X.Modules ℕ}
    (π : K ⟶ (ChainComplex.single₀ X.Modules).obj M) [QuasiIso π] {n : ℕ}
    (hn : IsZero (K.X (n + 1))) (m : ℕ)
    (hfin : ∀ i ≤ n, ∀ j < m, FiniteDimensional k (Cohomology (K.X i) j))
    (hvan : ∀ i ≤ n, ∀ j, m ≤ j → Subsingleton (Cohomology (K.X i) j)) :
    eulerCharBelow k X M m =
      ∑ i ∈ Finset.range (n + 1), (-1) ^ i * eulerCharBelow k X (K.X i) m := by
  let P : ObjectProperty X.Modules := fun N ↦ ∀ j, m ≤ j → Subsingleton (Cohomology N j)
  have hM : P M := P.prop_of_quasiIso (fun S hS h₁ h₂ j hj ↦
    subsingleton_cohomology_X₃ hS j (j + 1) rfl (h₂ j hj) (h₁ (j + 1) (by omega))) π hn hvan
  rw [← lengthEulerChar_eq_eulerCharBelow k M hM,
    lengthEulerChar_eq_sum_of_quasiIso k π hn (fun i hi j ↦ ?_)
      fun i hi ↦ eventually_atTop.2 ⟨m, hvan i hi⟩]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [lengthEulerChar_eq_eulerCharBelow k _ (hvan i (Finset.mem_range_succ_iff.1 hi))]
  · have : FiniteDimensional k (Cohomology (K.X i) j) := by
      by_cases hj : j < m
      · exact hfin i hi j hj
      · have := hvan i hi j (not_lt.1 hj)
        infer_instance
    exact isFiniteLength_of_finite k _

/-- Let `f : Z ⟶ X` be a morphism over a field `k` from an affine scheme to a proper scheme, and `N`
a quasi-coherent module on `Z`. If a chain complex `K` of finitely presented modules on `X` resolves
the direct image of `N`, with `Kₙ₊₁ = 0`, then `dim_k Γ(Z, N) = ∑_{i ≤ n} (-1)ⁱ χ(X, Kᵢ)`. When `Z`
is a closed subscheme of `X` and `N = 𝒪_Z`, this is the degree of the finite `k`-scheme `Z`. -/
theorem finrank_globalSections_eq_sum_of_quasiIso_pushforward [IsProper (X ↘ Spec (.of k))]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [IsAffine Z] {f : Z ⟶ X}
    [f.IsOver (Spec (.of k))] {N : Z.Modules} [N.IsQuasicoherent] {K : ChainComplex X.Modules ℕ}
    (π : K ⟶ (ChainComplex.single₀ X.Modules).obj ((pushforward f).obj N)) [QuasiIso π] {n : ℕ}
    (hn : IsZero (K.X (n + 1))) (hK : ∀ i ≤ n, (K.X i).IsFinitePresentation) :
    (Module.finrank k Γ(N, ⊤) : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1) ^ i * lengthEulerChar k (K.X i) := by
  rw [← length_globalSections_eq_sum_of_quasiIso_pushforward k π hn hK,
    Module.toNat_length_eq_finrank]

end Field

end AlgebraicGeometry.Scheme.Modules
