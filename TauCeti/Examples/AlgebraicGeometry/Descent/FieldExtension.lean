/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.Descent.Galois
import TauCeti.AlgebraicGeometry.Descent.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.RingTheory.Etale.Torsor.Basic

/-!
# Tests for descent along field extensions

For a field extension `L / K`, the morphism `Spec L ⟶ Spec K` is surjective, flat and
quasi-compact, so every property of morphisms satisfying fpqc descent passes from the base change
`X_L ⟶ Spec L` of a scheme `X ⟶ Spec K` to `X ⟶ Spec K`; for instance being of finite type. For a
finite Galois extension, a `Gal(L/K)`-equivariant morphism `X_L ⟶ Y_L` over `Spec L` is the base
change of a unique morphism `X ⟶ Y` over `Spec K`.
-/

open CategoryTheory Limits AlgebraicGeometry MorphismProperty

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- *test_fpqc*: `Spec L ⟶ Spec K` is surjective, flat and quasi-compact. -/
example :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) (Spec.algebraMap K L) :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- *test_finiteType*: being of finite type descends from `X_L` to `X`. -/
example {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    (h : (@LocallyOfFiniteType ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (pullback.snd f (Spec.algebraMap K L))) :
    (@LocallyOfFiniteType ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) f :=
  of_pullback_snd_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h

/-- *test_quasiSeparated*: quasi-separatedness descends from `X_L` to `X`. -/
example {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [QuasiSeparated (pullback.snd f (Spec.algebraMap K L))] : QuasiSeparated f :=
  of_pullback_snd_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ‹_›

/-- *test_galois*: for a finite Galois extension `L / K`, a `Gal(L/K)`-equivariant morphism of base
changes over `Spec L` descends to a unique morphism over `Spec K`. -/
example [IsGalois K L] [FiniteDimensional K L] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of K))
    (g : Y ⟶ Spec (.of K))
    (σX : Gal(L/K) → (pullback f (Spec.algebraMap K L) ⟶ pullback f (Spec.algebraMap K L)))
    (hσXπ : ∀ τ, σX τ ≫ pullback.fst _ _ = pullback.fst _ _)
    (hσXs : ∀ τ, σX τ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ TauCeti.AffineInvariantQuotient.specComap L Gal(L/K) τ)
    (σY : Gal(L/K) → (pullback g (Spec.algebraMap K L) ⟶ pullback g (Spec.algebraMap K L)))
    (hσYπ : ∀ τ, σY τ ≫ pullback.fst _ _ = pullback.fst _ _)
    (φ : pullback f (Spec.algebraMap K L) ⟶ pullback g (Spec.algebraMap K L))
    (hφs : φ ≫ pullback.snd _ _ = pullback.snd _ _) (hφσ : ∀ τ, σX τ ≫ φ = φ ≫ σY τ) :
    ∃! φ₀ : X ⟶ Y, φ₀ ≫ g = f ∧ pullback.fst _ _ ≫ φ₀ = φ ≫ pullback.fst _ _ :=
  Scheme.existsUnique_comp_eq_and_comp_eq_comp_of_isFiniteEtaleTorsor (.of_hasPullback _ _)
    pullback.condition σX hσXπ hσXs σY hσYπ φ hφs hφσ
