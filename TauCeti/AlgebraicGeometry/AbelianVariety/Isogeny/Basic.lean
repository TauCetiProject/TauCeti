/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic

/-!
# Isogenies of abelian varieties

An isogeny of abelian varieties is a homomorphism whose underlying scheme morphism is finite and
surjective. This definition works over an arbitrary field: it does not impose separability, so it
includes inseparable isogenies in positive characteristic.

Rather than duplicate Mathlib's two scheme-morphism properties, `AbelianVariety.isogenies K` is
their infimum pulled back along `AbelianVariety.Hom.toSchemeFunctor`. Consequently identities,
composites, and morphisms isomorphic to isogenies are handled by Mathlib's generic
`MorphismProperty` API. The abbreviation `AbelianVariety.IsIsogeny f` gives the usual predicate on
a homomorphism.

## Main results

* `AbelianVariety.IsIsogeny.comp` composes isogenies;
* `AbelianVariety.isIsogeny_baseChange_iff` shows that field extension preserves and reflects
  isogenies;
* `AbelianVariety.IsIsogeny.tensorHom` shows that a product of isogenies is an isogeny, and
  `AbelianVariety.isIsogeny_tensorHom_iff` that the factors of an isogeny `f × g` are isogenies;
* `AbelianVariety.isIsogeny_mulBy_neg_one` supplies the multiplication-by-negative-one isogeny.

That multiplication by every nonzero integer `n` is an isogeny requires torsion theory that is
not formalized here, and is not asserted. No external formalization is vendored. The definition
and closure proofs reuse Mathlib's `AlgebraicGeometry.IsFinite` and `AlgebraicGeometry.Surjective`
morphism properties, including their stability under composition, isomorphism, and base change.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace AbelianVariety

variable {K : Type u} [Field K]

noncomputable section

/-- The morphism property of being an isogeny of abelian varieties over `K`: the underlying
scheme morphism is finite and surjective. -/
def isogenies (K : Type u) [Field K] : MorphismProperty (AbelianVariety K) :=
  (@IsFinite ⊓ @Surjective : MorphismProperty Scheme).inverseImage Hom.toSchemeFunctor

/-- A homomorphism of abelian varieties is an isogeny if its underlying scheme morphism is finite
and surjective. -/
abbrev IsIsogeny {A B : AbelianVariety K} (f : A ⟶ B) : Prop :=
  isogenies K f

/-- A homomorphism is an isogeny exactly when its underlying scheme morphism is finite and
surjective. -/
@[simp]
lemma isIsogeny_iff {A B : AbelianVariety K} (f : A ⟶ B) :
    IsIsogeny f ↔ IsFinite (Hom.toSchemeHom f) ∧ Surjective (Hom.toSchemeHom f) :=
  by
    have hcancel (P : MorphismProperty Scheme) [P.RespectsIso] :
        P (eqToHom (Hom.toSchemeFunctor_obj A) ≫ Hom.toSchemeHom f ≫
          eqToHom (Hom.toSchemeFunctor_obj B).symm) ↔ P (Hom.toSchemeHom f) := by
      rw [P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]
    -- Unfold through `IsIsogeny`, `inverseImage`, and `⊓` to expose the functor-mapped arrow,
    -- which `Hom.toSchemeFunctor_map` can then rewrite.
    change
      (IsFinite ((Hom.toSchemeFunctor (K := K)).map f) ∧
        Surjective ((Hom.toSchemeFunctor (K := K)).map f)) ↔ _
    rw [Hom.toSchemeFunctor_map]
    exact and_congr (hcancel @IsFinite) (hcancel @Surjective)

/-- Isogenies contain identities and are stable under composition. -/
instance : (isogenies K).IsMultiplicative := by
  unfold isogenies
  let : (@IsFinite ⊓ @Surjective : MorphismProperty Scheme).IsMultiplicative :=
    MorphismProperty.IsMultiplicative.inf
  infer_instance

/-- Being an isogeny is invariant under isomorphisms of arrows. -/
instance : (isogenies K).RespectsIso := by
  apply MorphismProperty.respectsIso_of_isStableUnderComposition
  intro A B f _
  -- Expose the mapped arrow so the scheme-level isomorphism instances close both conjuncts.
  change IsFinite ((Hom.toSchemeFunctor (K := K)).map f) ∧
    Surjective ((Hom.toSchemeFunctor (K := K)).map f)
  constructor <;> infer_instance

/-- The identity homomorphism is an isogeny. -/
lemma isIsogeny_id (A : AbelianVariety K) : IsIsogeny (𝟙 A) :=
  (isogenies K).id_mem A

/-- Every isomorphism of abelian varieties is an isogeny. -/
lemma isIsogeny_of_isIso {A B : AbelianVariety K} (f : A ⟶ B) [IsIso f] : IsIsogeny f :=
  (isogenies K).of_isIso f

namespace IsIsogeny

variable {A B C : AbelianVariety K} {f : A ⟶ B} {g : B ⟶ C}

/-- The underlying scheme morphism of an isogeny is finite. -/
lemma isFinite (hf : IsIsogeny f) : IsFinite (Hom.toSchemeHom f) :=
  (isIsogeny_iff f).mp hf |>.1

/-- The underlying scheme morphism of an isogeny is surjective. -/
lemma surjective (hf : IsIsogeny f) : Surjective (Hom.toSchemeHom f) :=
  (isIsogeny_iff f).mp hf |>.2

/-- A composite of isogenies is an isogeny. -/
lemma comp (hf : IsIsogeny f) (hg : IsIsogeny g) : IsIsogeny (f ≫ g) :=
  (isogenies K).comp_mem f g hf hg

end IsIsogeny

/-- A homomorphism of abelian varieties is an isogeny exactly when its base change along a field
extension is an isogeny. Finiteness descends by
`IsFinite.descendsAlong_surjective_inf_flat_inf_quasiCompact`. -/
@[simp high]
lemma isIsogeny_baseChange_iff {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] : IsIsogeny (Hom.baseChange f L) ↔ IsIsogeny f := by
  rw [isIsogeny_iff, isIsogeny_iff]
  let P : MorphismProperty Scheme.{u} := @IsFinite ⊓ @Surjective
  let Q : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have : P.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  have : P.DescendsAlong Q :=
    MorphismProperty.DescendsAlong.inf (P := @IsFinite) (W := @Surjective)
  have : (@Surjective ⊓ @Flat : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have : Q.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  have hcover : Q (B.baseChangeπ L) :=
    Q.of_isPullback (isPullback_baseChangeπ B L).flip
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact MorphismProperty.iff_of_isPullback (P := P) (Q := Q)
    (isPullback_toSchemeHom_baseChange f L) hcover

/-- Extending the ground field preserves isogenies. -/
lemma IsIsogeny.baseChange {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f)
    (L : Type u) [Field L] [Algebra K L] : IsIsogeny (Hom.baseChange f L) :=
  (isIsogeny_baseChange_iff f L).mpr hf

/-- A tensor product (that is, a product) of two isogenies is an isogeny. -/
theorem IsIsogeny.tensorHom {A B A' B' : AbelianVariety K} {f : A ⟶ A'} {g : B ⟶ B'}
    (hf : IsIsogeny f) (hg : IsIsogeny g) : IsIsogeny (f ⊗ₘ g) := by
  rw [isIsogeny_iff] at hf hg ⊢
  exact ⟨toSchemeHom_tensorHom_mem @IsFinite hf.1 hg.1,
    toSchemeHom_tensorHom_mem @Surjective hf.2 hg.2⟩

open scoped Hom in
/-- If the product of two homomorphisms is an isogeny, then so is the first one. -/
private theorem isIsogeny_of_tensorHom {A B A' B' : AbelianVariety K} {f : A ⟶ A'} {g : B ⟶ B'}
    (hfg : IsIsogeny (f ⊗ₘ g)) : IsIsogeny f := by
  have h : IsIsogeny (prod.lift (prod.fst A B ≫ f) (prod.snd A B ≫ g)) :=
    cartesianMonoidalCategory_tensorHom f g ▸ hfg
  have := h.surjective
  have := h.isFinite
  refine (isIsogeny_iff f).mpr ⟨?_, ?_⟩
  · -- `f` is the restriction of `f × g` to the closed subscheme `A × 0`.
    have := prod.isClosedImmersion_toSchemeHom_lift_of_fst (𝟙 A) (1 : A ⟶ B)
    have hf : prod.lift (𝟙 A) (1 : A ⟶ B) ≫ prod.lift (prod.fst A B ≫ f) (prod.snd A B ≫ g) =
        f ≫ prod.lift (𝟙 A') (1 : A' ⟶ B') := by
      apply prod.hom_ext <;> simp
    have : IsFinite (Hom.toSchemeHom f ≫ Hom.toSchemeHom (prod.lift (𝟙 A') (1 : A' ⟶ B'))) := by
      rw [← Hom.toSchemeHom_comp, ← hf, Hom.toSchemeHom_comp]
      infer_instance
    exact IsFinite.of_comp _ (Hom.toSchemeHom (prod.lift (𝟙 A') (1 : A' ⟶ B')))
  · -- `f` is a quotient of `f × g` through the surjective projections.
    have : Surjective (Hom.toSchemeHom (prod.fst A B) ≫ Hom.toSchemeHom f) := by
      rw [← Hom.toSchemeHom_comp, ← prod.lift_fst (prod.fst A B ≫ f) (prod.snd A B ≫ g),
        Hom.toSchemeHom_comp]
      infer_instance
    exact Surjective.of_comp (Hom.toSchemeHom (prod.fst A B)) _

/-- A tensor product (that is, a product) of two homomorphisms is an isogeny exactly when both of
them are. -/
@[simp high]
theorem isIsogeny_tensorHom_iff {A B A' B' : AbelianVariety K} {f : A ⟶ A'} {g : B ⟶ B'} :
    IsIsogeny (f ⊗ₘ g) ↔ IsIsogeny f ∧ IsIsogeny g := by
  refine ⟨fun h ↦ ⟨isIsogeny_of_tensorHom h, ?_⟩, fun h ↦ h.1.tensorHom h.2⟩
  have hs : g ⊗ₘ f = (β_ B A).hom ≫ (f ⊗ₘ g) ≫ (β_ A' B').hom := by
    simp
  exact isIsogeny_of_tensorHom (f := g) (g := f)
    (hs ▸ (isIsogeny_of_isIso _).comp (h.comp (isIsogeny_of_isIso _)))

/-! ### A multiplication isogeny -/

/-- Multiplication by negative one is an isomorphism. -/
lemma isIso_mulBy_neg_one (A : AbelianVariety K) : IsIso (mulBy A (-1)) := by
  have hsq : mulBy A (-1) ≫ mulBy A (-1) = 𝟙 A := by
    simpa using (mulBy_mul A (-1) (-1)).symm
  exact IsIso.mk ⟨mulBy A (-1), hsq, hsq⟩

/-- Multiplication by negative one is an isogeny. -/
lemma isIsogeny_mulBy_neg_one (A : AbelianVariety K) : IsIsogeny (mulBy A (-1)) := by
  have := isIso_mulBy_neg_one A
  exact isIsogeny_of_isIso _

end

end AbelianVariety

end AlgebraicGeometry

end TauCeti
