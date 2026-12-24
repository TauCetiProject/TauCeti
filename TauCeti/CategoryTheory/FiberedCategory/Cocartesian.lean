/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Families of cocartesian morphisms

Let `P : 𝒳 ⥤ 𝒮` be a functor and `f i : R ⟶ T i` a family of morphisms of `𝒮`. If cocartesian lifts
of the `f i` identify the morphisms `A ⟶ B` over the identity of `R` with the families of morphisms
over the identities of the `T i` between the codomains of the lifts starting at `A` and at `B`,
then, for any cocartesian lifts `l i : B ⟶ C i` of the `f i`, a morphism `A ⟶ B` over the identity
of `R` is the same as an arbitrary family of morphisms `A ⟶ C i` over the `f i`.

## Main results

* `CategoryTheory.Functor.IsCocartesian.existsUnique_comp_eq`: morphisms over an identity are
  determined by their composites with a family of cocartesian morphisms, and every family of
  morphisms over the `f i` arises in this way.
-/

public section

namespace CategoryTheory.Functor.IsCocartesian

/-- Let `v i : A ⟶ M i`, `u i : B ⟶ N i` and `l i : B ⟶ C i` be cocartesian over `f i : R ⟶ T i`.
Suppose that the morphisms `A ⟶ B` over the identity of `R` are the `Φ θ`, that `Φ θ` and `τ θ i`
form commutative squares with `v i` and `u i`, and that every family of morphisms `M i ⟶ N i` over
identities is `τ θ` for a unique `θ`. Then every family of morphisms `ψ i : A ⟶ C i` over the `f i`
is the family of composites with the `l i` of a unique morphism `A ⟶ B` over the identity of `R`. -/
theorem existsUnique_comp_eq {𝒳 𝒮 : Type*} [Category* 𝒳] [Category* 𝒮] (P : 𝒳 ⥤ 𝒮)
    {ι : Type*} {R : 𝒮} {T : ι → 𝒮} {f : ∀ i, R ⟶ T i} {A B : 𝒳} {M N C : ι → 𝒳} {v : ∀ i, A ⟶ M i}
    {u : ∀ i, B ⟶ N i} {l : ∀ i, B ⟶ C i} [∀ i, P.IsCocartesian (f i) (v i)]
    [∀ i, P.IsCocartesian (f i) (u i)] [∀ i, P.IsCocartesian (f i) (l i)]
    {Θ : Type*} {Φ : Θ → (A ⟶ B)} (hΦ : ∀ φ, P.IsHomLift (𝟙 R) φ ↔ ∃ θ, Φ θ = φ)
    {τ : Θ → ∀ i, M i ⟶ N i} [hτ : ∀ θ i, P.IsHomLift (𝟙 (T i)) (τ θ i)]
    (hΦτ : ∀ θ i, Φ θ ≫ u i = v i ≫ τ θ i)
    (h : ∀ χ : ∀ i, M i ⟶ N i, (∀ i, P.IsHomLift (𝟙 (T i)) (χ i)) → ∃! θ, τ θ = χ)
    (ψ : ∀ i, A ⟶ C i) [∀ i, P.IsHomLift (f i) (ψ i)] :
    ∃! φ : A ⟶ B, P.IsHomLift (𝟙 R) φ ∧ ∀ i, φ ≫ l i = ψ i := by
  -- The lifts `l i` and `u i` of the same morphism differ by an isomorphism over an identity.
  let j (i : ι) : N i ⟶ C i := IsCocartesian.map P (f i) (u i) (l i)
  let j' (i : ι) : C i ⟶ N i := IsCocartesian.map P (f i) (l i) (u i)
  let χ (i : ι) : M i ⟶ C i := IsCocartesian.map P (f i) (v i) (ψ i)
  obtain ⟨θ, hθ, hθ'⟩ := h (fun i ↦ χ i ≫ j' i) fun i ↦ inferInstance
  have hj (i : ι) : j' i ≫ j i = 𝟙 _ :=
    (IsCocartesian.codomainUniqueUpToIso P (f i) (u i) (l i)).inv_hom_id
  refine ⟨Φ θ, ⟨(hΦ _).2 ⟨θ, rfl⟩, fun i ↦ ?_⟩, ?_⟩
  · rw [← IsCocartesian.fac P (f i) (u i) (l i), reassoc_of% hΦτ θ i, hθ, Category.assoc, hj,
      Category.comp_id, IsCocartesian.fac]
  · rintro φ ⟨hφ, hφl⟩
    obtain ⟨θ', rfl⟩ := (hΦ φ).1 hφ
    rw [hθ' θ' (funext fun i ↦ IsCocartesian.ext P (f i) (v i) _ _ ?_)]
    rw [← hΦτ, IsCocartesian.fac_assoc, ← hφl, Category.assoc, IsCocartesian.fac]

end CategoryTheory.Functor.IsCocartesian
