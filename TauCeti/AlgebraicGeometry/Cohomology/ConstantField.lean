/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.Trivial
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-!
# Cohomology over the field of constants

Let `X` be a scheme over a field `k` whose ring of global functions `κ = Γ(X, 𝒪_X)` is a field,
for instance a reduced connected scheme universally closed over `k`
(`AlgebraicGeometry.Scheme.isField_globalSections_of_isReduced_of_connectedSpace`), such as an
irreducible component of the special fibre of a proper model of a curve with its reduced
structure. Every cohomology group `Hⁱ(X, M)` is a vector space over `κ`
(`AlgebraicGeometry.Scheme.Modules.cohomologyModule`), and its `k`-structure is the restriction of
scalars along `k → κ`. Since `H⁰(X, 𝒪_X) = κ` is one-dimensional over `κ`
(`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_cohomology_zero_trivial_eq_one`), the
tower law reads

`dim_k Hⁱ(X, M) = dim_k H⁰(X, 𝒪_X) · dim_κ Hⁱ(X, M)`.

In particular `dim_k H⁰(X, 𝒪_X) = [κ : k]` divides the `k`-dimension of every cohomology group
and every truncated Euler characteristic over `k`. For the components `Cᵢ` of the special fibre of
a regular model this is the weight `wᵢ = [κᵢ : k]` of the numerical type, and the genus of `Cᵢ`
over its constant field is `gᵢ = dim_{κᵢ} H¹(Cᵢ, 𝒪_{Cᵢ})`, with `dim_k H¹(Cᵢ, 𝒪_{Cᵢ}) = wᵢ gᵢ`.

Unlike `AlgebraicGeometry.Scheme.Modules.finrank_cohomology_eq_finrank_mul`, which starts from a
factorization of the structure morphism through `Spec κ` for a separately given field `κ`, the
statements here use the canonical action of the global functions on cohomology, so that no
structure morphism to `Spec Γ(X, 𝒪_X)` has to be chosen. No finiteness hypothesis is needed, since
both sides use Mathlib's `finrank`, which is zero on an infinite-dimensional space.

## Main results

* `finrank_cohomology_zero_trivial_eq_one_of_geometricallyReduced_of_geometricallyConnected`:
  `dim_k H⁰(X, 𝒪_X) = 1` for a universally closed, geometrically reduced and geometrically
  connected scheme.
* `AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_zero_trivial_of_universallyClosed`:
  `H⁰(X, 𝒪_X)` is finite-dimensional for integral schemes universally closed and locally of
  finite type over a field.
* `AlgebraicGeometry.Scheme.Modules.finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul`:
  `dim_k Hⁱ(X, M) = dim_k H⁰(X, 𝒪_X) · dim_κ Hⁱ(X, M)` when `κ = Γ(X, 𝒪_X)` is a field.
* `AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_trivial_dvd_finrank_cohomology` and
  `AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_trivial_dvd_eulerCharBelow`: the
  resulting divisibilities.
* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_mul_finrank_cohomology_zero_trivial`: for two
  unrelated structures of `X` over fields `k` and `κ`,
  `χ_k(M) · dim_κ H⁰(X, 𝒪_X) = dim_k H⁰(X, 𝒪_X) · χ_κ(M)`.

## References

* [The Stacks Project, Section 55.3](https://stacks.math.columbia.edu/tag/0C6Y), for numerical
  types with weights `wᵢ` and genera `gᵢ`, and
  [Lemma 55.11.3](https://stacks.math.columbia.edu/tag/0CA4), for the numerical type of a regular
  model, in which `wᵢ = [κᵢ : k]` and `gᵢ` is the genus of `Cᵢ`.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

/-- A universally closed, for instance proper, geometrically reduced and geometrically connected
scheme `X` over a field `k` has only constant global functions: `dim_k H⁰(X, 𝒪_X) = 1`. -/
@[simp↓]
theorem finrank_cohomology_zero_trivial_eq_one_of_geometricallyReduced_of_geometricallyConnected
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [UniversallyClosed (X ↘ Spec (.of k))] [GeometricallyReduced (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))] :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 :=
  (finrank_cohomology_zero_trivial_eq_one_iff_bijective k).mpr
    (X.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected k)

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- The zeroth cohomology of the structure sheaf of an integral scheme universally closed and
locally of finite type over a field is finite-dimensional over that field. -/
theorem finiteDimensional_cohomology_zero_trivial_of_universallyClosed (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsIntegral X] [UniversallyClosed (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) := by
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let _ : Algebra k Γ(X, ⊤) := (baseRingToGlobalSections k X).toAlgebra
  have : Module.Finite k Γ(M, ⊤) :=
    finite_baseRingToGlobalSections X k
  exact Module.Finite.equiv ((trivialCohomologyBaseLinearEquiv k X 0).trans
    (cohomologyZeroBaseLinearEquiv k X M)).symm

/-- **The tower law over the constant field.** If the ring `κ = Γ(X, 𝒪_X)` of global functions of
a scheme over a field `k` is a field, then `dim_k Hⁱ(X, M) = dim_k H⁰(X, 𝒪_X) · dim_κ Hⁱ(X, M)` for
every sheaf of modules `M` and every degree `i`. -/
theorem finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul
    (hX : IsField Γ(X, ⊤)) (M : X.Modules) (i : ℕ) :
    finrank k (Cohomology M i) =
      finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) *
        finrank Γ(X, ⊤) (Cohomology M i) := by
  let _ : Algebra k Γ(X, ⊤) := (baseRingToGlobalSections k X).toAlgebra
  let _ := hX.toField
  have : Nonempty X := not_isEmpty_iff.mp fun _ ↦ not_subsingleton Γ(X, ⊤) inferInstance
  -- The base field acts on cohomology through the global functions.
  have (N : X.Modules) (j : ℕ) : IsScalarTower k Γ(X, ⊤) (Cohomology N j) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  rw [← Module.finrank_mul_finrank k Γ(X, ⊤) (Cohomology M i),
    ← Module.finrank_mul_finrank k Γ(X, ⊤) (Cohomology (InvertibleSheaf.trivial X).obj 0),
    finrank_globalSections_cohomology_zero_trivial_eq_one, mul_one]

/-- If the global functions of a scheme over a field `k` form a field, then `dim_k H⁰(X, 𝒪_X)`
divides the dimension over `k` of every cohomology group of every sheaf of modules. -/
theorem finrank_cohomology_zero_trivial_dvd_finrank_cohomology
    (hX : IsField Γ(X, ⊤)) (M : X.Modules) (i : ℕ) :
    finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) ∣ finrank k (Cohomology M i) :=
  ⟨_, finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul k hX M i⟩

/-- If the global functions of a scheme over a field `k` form a field, then `dim_k H⁰(X, 𝒪_X)`
divides every truncated Euler characteristic over `k`. -/
theorem finrank_cohomology_zero_trivial_dvd_eulerCharBelow
    (hX : IsField Γ(X, ⊤)) (M : X.Modules) (n : ℕ) :
    (finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) : ℤ) ∣ eulerCharBelow k X M n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerCharBelow_succ]
    exact ih.add ((Int.natCast_dvd_natCast.mpr
      (finrank_cohomology_zero_trivial_dvd_finrank_cohomology k hX M n)).mul_left _)

variable (κ : Type u) [Field κ] [X.Over (Spec (.of κ))]

/-- **Truncated Euler characteristics over two base fields.** If the global functions of `X` form
a field, then for two structures of `X` over fields `k` and `κ`, which need not be related,
`χ_k(M) · dim_κ H⁰(X, 𝒪_X) = dim_k H⁰(X, 𝒪_X) · χ_κ(M)` for every truncation. Both sides are
`dim_k H⁰(X, 𝒪_X) · dim_κ H⁰(X, 𝒪_X)` times the truncated Euler characteristic over the
constant field `Γ(X, 𝒪_X)`. -/
theorem eulerCharBelow_mul_finrank_cohomology_zero_trivial
    (hX : IsField Γ(X, ⊤)) (M : X.Modules) (n : ℕ) :
    eulerCharBelow k X M n * finrank κ (Cohomology (InvertibleSheaf.trivial X).obj 0) =
      finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) * eulerCharBelow κ X M n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eulerCharBelow_succ, eulerCharBelow_succ,
      finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul k hX M n,
      finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul κ hX M n]
    push_cast
    linear_combination ih

end AlgebraicGeometry.Scheme.Modules

end
