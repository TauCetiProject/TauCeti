/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Orthogonality of the outer terms of exact sequences

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence in a balanced preadditive category, for
instance an abelian category. If `X₃` is right orthogonal to a class `P` of objects, then every
morphism from an object of `P` to `X₂` factors uniquely through `X₁`, that is, `X₁ ⟶ X₂` is
`P`-colocal (`CategoryTheory.ShortComplex.Exact.isColocal_f`). Dually, if `X₁` is left orthogonal to
`P`, then `X₂ ⟶ X₃` is `P`-local (`CategoryTheory.ShortComplex.Exact.isLocal_g`).

Short exact sequences with first term in `P` and third term in a class `Q` right orthogonal to `P`
are functorial in their middle term (`CategoryTheory.ShortComplex.Exact.existsUnique_hom`), and
determined by it up to unique isomorphism
(`CategoryTheory.ObjectProperty.existsUnique_shortComplex_iso_of_le_rightOrthogonal`). The torsion
sequences of a torsion pair are of this form.

These are the abelian analogues of the results on distinguished triangles in
`TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic`. No stability under shifts is needed here.
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] [Balanced C] {S S' : ShortComplex C}

namespace ShortComplex.Exact

/-- Let `S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` and `0 ⟶ S'.X₁ ⟶ S'.X₂ ⟶ S'.X₃` be exact. If the composite
`S.X₁ ⟶ S.X₂ ⟶ S'.X₂ ⟶ S'.X₃` with a morphism `f : S.X₂ ⟶ S'.X₂` vanishes, then `f` extends uniquely
to a morphism `S ⟶ S'`. -/
theorem existsUnique_hom (hS : S.Exact) [Epi S.g] (hS' : S'.Exact) [Mono S'.f]
    (f : S.X₂ ⟶ S'.X₂) (hf : S.f ≫ f ≫ S'.g = 0) : ∃! φ : S ⟶ S', φ.τ₂ = f := by
  refine ⟨homMk (hS'.lift (S.f ≫ f) (by simpa using hf)) f (hS.desc (f ≫ S'.g) hf) (by simp)
    (by simp), rfl, fun φ hφ ↦ ?_⟩
  ext
  · simp [← cancel_mono S'.f, φ.comm₁₂, hφ]
  · simpa using hφ
  · simp [← cancel_epi S.g, ← φ.comm₂₃, hφ]

/-- If `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃` is exact and `S.X₃` is right orthogonal to `P`, then every morphism
from an object of `P` to `S.X₂` factors uniquely through `S.X₁`. -/
theorem isColocal_f (hS : S.Exact) [Mono S.f] {P : ObjectProperty C}
    (h : P.rightOrthogonal S.X₃) : P.isColocal S.f :=
  fun _ hY ↦ ⟨fun _ _ ↦ (cancel_mono S.f).1, fun k ↦ hS.lift' k (h _ hY)⟩

/-- If `S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` is exact and `S.X₁` is left orthogonal to `P`, then every morphism
from `S.X₂` to an object of `P` factors uniquely through `S.X₃`. -/
theorem isLocal_g (hS : S.Exact) [Epi S.g] {P : ObjectProperty C}
    (h : P.leftOrthogonal S.X₁) : P.isLocal S.g :=
  fun _ hY ↦ ⟨fun _ _ ↦ (cancel_epi S.g).1, fun k ↦ hS.desc' k (h _ hY)⟩

end ShortComplex.Exact

/-- Let `Q` be a class of objects right orthogonal to `P`. Short exact sequences with first object
in `P` and third object in `Q` are determined by their middle object up to unique isomorphism. -/
theorem ObjectProperty.existsUnique_shortComplex_iso_of_le_rightOrthogonal {P Q : ObjectProperty C}
    (hPQ : Q ≤ P.rightOrthogonal) (hS : S.ShortExact) (hS' : S'.ShortExact) (h₁ : P S.X₁)
    (h₃ : Q S.X₃) (h₁' : P S'.X₁) (h₃' : Q S'.X₃) (e : S.X₂ ≅ S'.X₂) :
    ∃! φ : S ≅ S', φ.hom.τ₂ = e.hom := by
  have := hS.mono_f
  have := hS.epi_g
  have := hS'.mono_f
  have := hS'.epi_g
  obtain ⟨φ, hφ, hφ'⟩ := hS.exact.existsUnique_hom hS'.exact e.hom (hPQ _ h₃' _ h₁)
  obtain ⟨ψ, hψ, -⟩ := hS'.exact.existsUnique_hom hS.exact e.inv (hPQ _ h₃ _ h₁')
  have hφψ : φ ≫ ψ = 𝟙 S :=
    (hS.exact.existsUnique_hom hS.exact (𝟙 _) (by simp)).unique (by simp [hφ, hψ]) rfl
  have hψφ : ψ ≫ φ = 𝟙 S' :=
    (hS'.exact.existsUnique_hom hS'.exact (𝟙 _) (by simp)).unique (by simp [hφ, hψ]) rfl
  exact ⟨⟨φ, ψ, hφψ, hψφ⟩, hφ, fun χ hχ ↦ Iso.ext (hφ' _ hχ)⟩

end CategoryTheory
