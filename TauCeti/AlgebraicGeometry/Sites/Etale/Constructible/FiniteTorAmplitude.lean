/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.Derived
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.TorAmplitude
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Constructible complexes of finite Tor amplitude

Let `X` be a scheme and `Λ` a commutative ring. This file defines the full subcategory
`Dᵇ_ctf(X, Λ)` of the derived category `D(X, Λ)` of étale sheaves of `Λ`-modules: its objects are
the bounded complexes with constructible cohomology sheaves which have finite Tor amplitude. The Tor
amplitude is bounded by one interval on all of `X`, as the cohomology is. On a quasi-compact scheme
this is the same as a bound étale locally on `X`, by
`AlgebraicGeometry.Scheme.finiteTorAmplitude_iff_forall_smallEtalePullback`. A criterion for bounded
lisse complexes in terms of their stalks is in
`TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.LisseTorAmplitude`.

For `Λ` Noetherian, `Dᵇ_ctf(X, Λ)` is a triangulated subcategory. It is preserved by inverse images
along arbitrary morphisms of schemes and by extension by zero along quasi-compact open immersions.
Over a field it is all of `Dᵇ_c(X, Λ)`.

Over a general `Λ` it is smaller: on a nonempty scheme the constant sheaf `ℤ/2` is a constructible
sheaf of `ℤ/4`-modules, but not of finite Tor amplitude; see
`TauCeti.Examples.AlgebraicGeometry.Sites.Etale.FiniteTorAmplitude`.

## Main definitions

* `AlgebraicGeometry.Scheme.boundedConstructibleFiniteTor X Λ`: the objects of `Dᵇ_ctf(X, Λ)`.

## Main results

* `AlgebraicGeometry.Scheme.isTriangulated_boundedConstructibleFiniteTor`: `Dᵇ_ctf(X, Λ)` is
  triangulated.
* `AlgebraicGeometry.Scheme.boundedConstructibleFiniteTor_smallEtalePullback` and
  `AlgebraicGeometry.Scheme.boundedConstructibleFiniteTor_smallEtaleExtensionByZero`: inverse
  images and extension by zero.
* `AlgebraicGeometry.Scheme.boundedConstructibleFiniteTor_eq_boundedConstructible`: if every
  `Λ`-module is flat, for instance over a field, `Dᵇ_ctf(X, Λ)` is `Dᵇ_c(X, Λ)`.
* `AlgebraicGeometry.Scheme.boundedConstructibleFiniteTor_constantSheaf_iff`: on a nonempty scheme,
  the constant sheaf on a finitely generated module `M` is in `Dᵇ_ctf(X, Λ)` if and only if `M` has
  finite Tor amplitude.
* `AlgebraicGeometry.Scheme.boundedConstructibleFiniteTor_constantSheaf_of_flat`: constant sheaves
  on finitely generated flat modules.

## References

* The Stacks Project, Tag 03TQ and Tag 03TT.
-/

public section

universe w w' w₀ u

open CategoryTheory Limits Triangulated DerivedCategory TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (Λ : Type u) [CommRing Λ]
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]

/-- The objects of `Dᵇ_ctf(X, Λ)`: the *bounded constructible objects of finite Tor amplitude* in
the derived category `D(X, Λ)` of étale sheaves of `Λ`-modules on `X`. -/
def boundedConstructibleFiniteTor :
    ObjectProperty (DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :=
  X.boundedConstructible Λ ⊓ finiteTorAmplitude _

/-- `Dᵇ_ctf(X, Λ)` as an intersection of properties of objects. -/
lemma boundedConstructibleFiniteTor_def :
    X.boundedConstructibleFiniteTor Λ = X.boundedConstructible Λ ⊓ finiteTorAmplitude _ :=
  (rfl)

lemma boundedConstructibleFiniteTor_le_boundedConstructible :
    X.boundedConstructibleFiniteTor Λ ≤ X.boundedConstructible Λ :=
  inf_le_left

lemma boundedConstructibleFiniteTor_le_finiteTorAmplitude :
    X.boundedConstructibleFiniteTor Λ ≤ finiteTorAmplitude _ :=
  inf_le_right

variable {X Λ} {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))}

lemma boundedConstructibleFiniteTor_iff :
    X.boundedConstructibleFiniteTor Λ K ↔
      X.boundedConstructible Λ K ∧ finiteTorAmplitude _ K :=
  .rfl

/-- An object of finite Tor amplitude is bounded, so it is in `Dᵇ_ctf(X, Λ)` as soon as its
cohomology sheaves are constructible. -/
lemma boundedConstructibleFiniteTor_iff_forall_constructibleSheaf :
    X.boundedConstructibleFiniteTor Λ K ↔ finiteTorAmplitude _ K ∧
      ∀ n : ℤ, X.constructibleSheaf Λ ((homologyFunctor _ n).obj K) := by
  rw [boundedConstructibleFiniteTor_iff, boundedConstructible_iff]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨finiteTorAmplitude_le_bounded _ h.1, h.2⟩, h.1⟩⟩

variable (X Λ)

instance isClosedUnderIsomorphisms_boundedConstructibleFiniteTor :
    (X.boundedConstructibleFiniteTor Λ).IsClosedUnderIsomorphisms :=
  inferInstanceAs (X.boundedConstructible Λ ⊓ finiteTorAmplitude _).IsClosedUnderIsomorphisms

instance isStableUnderShift_boundedConstructibleFiniteTor :
    (X.boundedConstructibleFiniteTor Λ).IsStableUnderShift ℤ :=
  inferInstanceAs ((X.boundedConstructible Λ ⊓ finiteTorAmplitude _).IsStableUnderShift ℤ)

/-- **`Dᵇ_ctf(X, Λ)` is triangulated** for a Noetherian coefficient ring `Λ`. -/
instance isTriangulated_boundedConstructibleFiniteTor [IsNoetherianRing Λ] :
    (X.boundedConstructibleFiniteTor Λ).IsTriangulated :=
  inferInstanceAs (X.boundedConstructible Λ ⊓ finiteTorAmplitude _).IsTriangulated

/-- If every `Λ`-module is flat, for instance if `Λ` is a field, then every object of `Dᵇ_c(X, Λ)`
is in `Dᵇ_ctf(X, Λ)`. -/
theorem boundedConstructibleFiniteTor_eq_boundedConstructible
    [∀ M : ModuleCat.{u} Λ, Module.Flat Λ M] :
    X.boundedConstructibleFiniteTor Λ = X.boundedConstructible Λ := by
  rw [boundedConstructibleFiniteTor_def, finiteTorAmplitude_eq_bounded, inf_eq_left]
  exact fun _ h ↦ (boundedConstructible_iff.1 h).1

variable {X Λ}

section ConstantSheaf

variable [HasDerivedCategory.{w₀} (ModuleCat.{u} Λ)]

/-- For a finitely generated `Λ`-module `M` of finite Tor amplitude, the constant sheaf `M` placed
in any degree is in `Dᵇ_ctf(X, Λ)`. The converse holds on a nonempty scheme, by
`boundedConstructibleFiniteTor_constantSheaf_iff`. -/
theorem boundedConstructibleFiniteTor_constantSheaf {M : ModuleCat.{u} Λ} [Module.Finite Λ M]
    {n : ℤ} (h : finiteTorAmplitude (ModuleCat.{u} Λ) ((singleFunctor _ n).obj M)) :
    X.boundedConstructibleFiniteTor Λ ((singleFunctor _ n).obj
      ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M)) :=
  boundedConstructibleFiniteTor_iff.2 ⟨(boundedConstructible_singleFunctor_obj_iff _ n).2
    (constructibleSheaf_constantSheaf M), finiteTorAmplitude_constantSheaf h⟩

/-- On a nonempty scheme, the constant sheaf on a finitely generated `Λ`-module `M`, placed in any
degree, is in `Dᵇ_ctf(X, Λ)` if and only if `M` has finite Tor amplitude. -/
theorem boundedConstructibleFiniteTor_constantSheaf_iff [Nonempty X] (M : ModuleCat.{u} Λ)
    [Module.Finite Λ M] (n : ℤ) :
    X.boundedConstructibleFiniteTor Λ ((singleFunctor _ n).obj
        ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M)) ↔
      finiteTorAmplitude (ModuleCat.{u} Λ) ((singleFunctor _ n).obj M) :=
  ⟨fun h ↦ (finiteTorAmplitude_constantSheaf_iff M n).1 (boundedConstructibleFiniteTor_iff.1 h).2,
    boundedConstructibleFiniteTor_constantSheaf⟩

end ConstantSheaf

/-- For a finitely generated flat `Λ`-module `M`, for instance `Λ` itself, the constant sheaf `M`
placed in any degree is in `Dᵇ_ctf(X, Λ)`. -/
theorem boundedConstructibleFiniteTor_constantSheaf_of_flat (M : ModuleCat.{u} Λ)
    [Module.Finite Λ M] [Module.Flat Λ M] (n : ℤ) :
    X.boundedConstructibleFiniteTor Λ ((singleFunctor _ n).obj
      ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M)) :=
  let : HasDerivedCategory (ModuleCat.{u} Λ) := .standard _
  have := (Module.Flat.iff_preservesFiniteLimits_tensorLeft M).1 inferInstance
  boundedConstructibleFiniteTor_constantSheaf
    (torAmplitude_le_finiteTorAmplitude n n _ (torAmplitude_singleFunctor_obj_of_flat M n))

section Functoriality

variable {Y : Scheme.{u}}
  [HasDerivedCategory.{w'} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

/-- The inverse image along any morphism of schemes `g : Y ⟶ X` sends `Dᵇ_ctf(X, Λ)` to
`Dᵇ_ctf(Y, Λ)`. -/
theorem boundedConstructibleFiniteTor_smallEtalePullback (g : Y ⟶ X)
    (hK : X.boundedConstructibleFiniteTor Λ K) :
    Y.boundedConstructibleFiniteTor Λ
      ((g.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj K) :=
  ⟨boundedConstructible_smallEtalePullback g hK.1, finiteTorAmplitude_smallEtalePullback g hK.2⟩

/-- Extension by zero along a quasi-compact open immersion `j : Y ⟶ X` sends `Dᵇ_ctf(Y, Λ)` to
`Dᵇ_ctf(X, Λ)`. -/
theorem boundedConstructibleFiniteTor_smallEtaleExtensionByZero (j : Y ⟶ X) [IsOpenImmersion j]
    [QuasiCompact j] {L : DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))}
    (hL : Y.boundedConstructibleFiniteTor Λ L) :
    X.boundedConstructibleFiniteTor Λ
      ((j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategory.obj L) :=
  ⟨boundedConstructible_smallEtaleExtensionByZero j hL.1,
    finiteTorAmplitude_smallEtaleExtensionByZero j hL.2⟩

end Functoriality

end AlgebraicGeometry.Scheme
