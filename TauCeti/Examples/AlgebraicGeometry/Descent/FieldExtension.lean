/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.Descent.FinitelyGenerated
import TauCeti.AlgebraicGeometry.Descent.FixedField
import TauCeti.AlgebraicGeometry.Descent.Galois
import TauCeti.AlgebraicGeometry.Descent.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.Analysis.Complex.FieldEmbedding
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.RingTheory.Etale.Torsor.Basic

/-!
# Tests for descent along field extensions

For a field extension `L / K`, the morphism `Spec L ⟶ Spec K` is surjective, flat and quasi-compact,
so every property of morphisms satisfying fpqc descent passes from the base change `X_L ⟶ Spec L` of
a scheme `X ⟶ Spec K` to `X ⟶ Spec K`; for instance being of finite type. For a finite Galois
extension, a `Gal(L/K)`-equivariant morphism `X_L ⟶ Y_L` over `Spec L` is the base change of a
unique morphism `X ⟶ Y` over `Spec K`. For an algebraically closed field `L` of characteristic zero,
invariance under all automorphisms of `L` over `K` suffices to descend morphisms and ideal sheaves,
although `L / K` may be transcendental. If moreover `L / K` has infinite transcendence degree, as
for `ℂ / ℚ`, a semilinear system on an affine scheme over `L` which is split over a finitely
generated extension of `K` comes from an affine scheme over `K`, and the system induced by a scheme
over `K` gives back that scheme.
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

section AlgClosed

variable {K L} [CharZero K] [IsAlgClosed L] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
  (σ : Gal(L/K) → (pullback f (Spec.algebraMap K L) ⟶ pullback f (Spec.algebraMap K L)))
  (hσπ : ∀ τ, σ τ ≫ pullback.fst _ _ = pullback.fst _ _)
  (hσs : ∀ τ, σ τ ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ TauCeti.AffineInvariantQuotient.specComap L Gal(L/K) τ)

include hσπ hσs

/-- *test_algClosed_idealSheaf*: an ideal sheaf on `X_L` invariant under `Aut(L/K)` is the pullback
of a unique ideal sheaf on `X`; it need not be radical. -/
example (I : (pullback f (Spec.algebraMap K L)).IdealSheafData) (hI : ∀ τ, I.comap (σ τ) = I) :
    ∃! I₀ : X.IdealSheafData, I₀.comap (pullback.fst _ _) = I :=
  (Scheme.IdealSheafData.existsUnique_comap_eq_iff_of_isInvariant (.of_hasPullback _ _) hσπ hσs
    I).mpr hI

/-- *test_algClosed_inf_eq_bot*: a morphism out of `X_L` invariant under the automorphisms fixing
one of two intermediate fields with intersection `K` descends to `X`. -/
example {E₁ E₂ : IntermediateField K L} (hE : E₁ ⊓ E₂ = ⊥) {Z : Scheme.{u}}
    (h : pullback f (Spec.algebraMap K L) ⟶ Z) (h₁ : ∀ τ ∈ E₁.fixingSubgroup, σ τ ≫ h = h)
    (h₂ : ∀ τ ∈ E₂.fixingSubgroup, σ τ ≫ h = h) : ∃! h₀ : X ⟶ Z, pullback.fst _ _ ≫ h₀ = h :=
  Scheme.existsUnique_comp_eq_of_inf_eq_bot hE (.of_hasPullback _ _) hσπ hσs h h₁ h₂

end AlgClosed

section Effective

variable {P : Scheme.{0}} {s : P ⟶ Spec (.of ℂ)} {σ : Gal(ℂ/ℚ) → (P ⟶ P)}
  (hσs : ∀ τ, σ τ ≫ s = s ≫ TauCeti.AffineInvariantQuotient.specComap ℂ Gal(ℂ/ℚ) τ)

include hσs

/-- *test_effective_complex*: a semilinear system for `ℂ / ℚ` on an affine scheme, split by a model
over a finitely generated field, comes from an affine scheme over `ℚ`. -/
example (hσmul : ∀ τ τ', σ (τ * τ') = σ τ ≫ σ τ') {F : IntermediateField ℚ ℂ} (hF : F.FG)
    {X₀ : Scheme.{0}} [IsAffine X₀] {f₀ : X₀ ⟶ Spec (.of F)} {π₀ : P ⟶ X₀}
    (hP₀ : IsPullback π₀ s f₀ (Spec.algebraMap F ℂ))
    (hσπ₀ : ∀ τ ∈ F.fixingSubgroup, σ τ ≫ π₀ = π₀) :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of ℚ)) (π : P ⟶ X), IsAffine X ∧
      IsPullback π s f (Spec.algebraMap ℚ ℂ) ∧ ∀ τ, σ τ ≫ π = π := by
  obtain ⟨X, f, π, -, hX, hP, hσπ, -⟩ := Scheme.exists_isPullback_of_isPullback_of_fg
    (by rw [TauCeti.Complex.trdeg_eq_continuum]; exact Cardinal.aleph0_le_continuum) hσmul hσs hF
    hP₀ hσπ₀
  exact ⟨X, f, π, hX, hP, hσπ⟩

/-- *test_effective_unique*: if the system is induced by a scheme `X` over `ℚ`, every model over `ℚ`
compatible with it is isomorphic to `X`. -/
example {X X' : Scheme.{0}} {f : X ⟶ Spec (.of ℚ)} {f' : X' ⟶ Spec (.of ℚ)} {π : P ⟶ X}
    {π' : P ⟶ X'} (hP : IsPullback π s f (Spec.algebraMap ℚ ℂ))
    (hP' : IsPullback π' s f' (Spec.algebraMap ℚ ℂ)) (hσπ : ∀ τ, σ τ ≫ π = π)
    (hσπ' : ∀ τ, σ τ ≫ π' = π') :
    ∃! e : X ≅ X', e.hom ≫ f' = f ∧ π ≫ e.hom = π' := by
  simpa using Scheme.existsUnique_iso_comp_eq_and_comp_eq_comp_of_isInvariant hP hσπ hσs hP' hσπ'
    (Iso.refl P) (by simp) (by simp)

end Effective
