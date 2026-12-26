/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.RelativeHom
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Points of an affine scheme as algebra homomorphisms to global sections

Let `T` be a scheme over `Spec R`, and `H` a commutative `R`-algebra. The morphisms `T ⟶ Spec H`
over `Spec R` are the algebra homomorphisms from `H` to the global sections of `T`. In
`AlgebraicGeometry.schemePointsAlgΓEquiv` the `R`-algebra of global sections is that of Mathlib's
functor `AlgebraicGeometry.algΓ`. This file identifies it with `Γ(T, ⊤)`, for the algebra structure
`AlgebraicGeometry.Scheme.Hom.sectionsAlgebra` of the structure morphism, and gives the points as
algebra homomorphisms `H → Γ(T, ⊤)`, with formulas in both directions.

## Main definitions

* `AlgebraicGeometry.algΓSectionsAlgEquiv T`: the algebra `(algΓ R).obj T` is `Γ(T, ⊤)`.
* `AlgebraicGeometry.schemePointsSectionsEquiv H T`: morphisms `T ⟶ Spec H` over `Spec R` are the
  algebra homomorphisms `H → Γ(T, ⊤)`.

## Main results

* `AlgebraicGeometry.schemePointsSectionsEquiv_eq_comp`: this is `schemePointsAlgΓEquiv` followed by
  the identification of the two algebras of global sections.
* `AlgebraicGeometry.schemePointsSectionsEquiv_apply`: a morphism acts on functions by pullback.
* `AlgebraicGeometry.schemePointsSectionsEquiv_symm_apply_left`: the morphism of an algebra
  homomorphism factors through the canonical morphism `T ⟶ Spec Γ(T, ⊤)`.
* `AlgebraicGeometry.schemePointsSectionsEquiv_precomp`: the equivalence is natural in `T`.
* `AlgebraicGeometry.schemePointsSectionsEquiv_comp_specMap`: the equivalence is natural in `H`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

open Scheme.Hom

variable {R : Type u} [CommRing R]

/-- The `R`-algebra of global sections of a scheme over `Spec R` used by Mathlib's relative
`Γ`-`Spec` adjunction is `Γ(T, ⊤)`, with the algebra structure induced by the structure morphism. -/
noncomputable def algΓSectionsAlgEquiv (T : Over (Spec (.of R))) :
    letI := T.hom.sectionsAlgebra ⊤
    ((algΓ (.of R)).obj T).unop ≃ₐ[R] Γ(T.left, ⊤) :=
  letI := T.hom.sectionsAlgebra ⊤
  -- The ring underlying `(algΓ _).obj T` is `Γ(T, ⊤)` by definition. Only the algebra structures
  -- are compared.
  AlgEquiv.ofCommutes (A₁ := ((algΓ (.of R)).obj T).unop) (A₂ := Γ(T.left, ⊤))
    (RingEquiv.refl Γ(T.left, ⊤)) fun r ↦ by
      have h : T.hom.appLE ⊤ ⊤ le_top = T.hom.app ⊤ := T.hom.appLE_eq_app
      rw [algebraMap_sections, h]
      -- By definition `algΓ` uses the ring map `R ≅ Γ(Spec R, ⊤) ⟶ Γ(T, ⊤)`.
      rfl

-- The two sides of `algΓSectionsAlgEquiv_apply` and `algΓSectionsAlgEquiv_symm_apply` have the same
-- type only by definition of `algΓ`. They are not simp lemmas, because `simp` can't see this and
-- would no longer cancel `algΓSectionsAlgEquiv T` with its inverse.

/-- The comparison of the two algebras of global sections is the identity on functions. -/
theorem algΓSectionsAlgEquiv_apply (T : Over (Spec (.of R))) (x : ((algΓ (.of R)).obj T).unop) :
    letI := T.hom.sectionsAlgebra ⊤
    algΓSectionsAlgEquiv T x = x :=
  (rfl)

/-- The inverse comparison of the two algebras of global sections is the identity on functions. -/
theorem algΓSectionsAlgEquiv_symm_apply (T : Over (Spec (.of R))) (x : Γ(T.left, ⊤)) :
    letI := T.hom.sectionsAlgebra ⊤
    (algΓSectionsAlgEquiv T).symm x = x :=
  (rfl)

variable (H : Type u) [CommRing H] [Algebra R H]

/-- **Points with values in a scheme.** For a scheme `T` over `Spec R` and a commutative `R`-algebra
`H`, morphisms `T ⟶ Spec H` over `Spec R` are the algebra homomorphisms `H → Γ(T, ⊤)`, for the
algebra structure `AlgebraicGeometry.Scheme.Hom.sectionsAlgebra` on `Γ(T, ⊤)`. For a bialgebra `H`
this is multiplicative for the convolution product, see
`TauCeti.CommHopfAlgCat.schemePointsSectionsMulEquiv`. -/
noncomputable def schemePointsSectionsEquiv (T : Over (Spec (.of R))) :
    letI := T.hom.sectionsAlgebra ⊤
    (T ⟶ (Spec (.of H)).asOver (Spec (.of R))) ≃ (H →ₐ[R] Γ(T.left, ⊤)) :=
  letI := T.hom.sectionsAlgebra ⊤
  (schemePointsAlgΓEquiv H T).trans (AlgEquiv.refl.arrowCongr (algΓSectionsAlgEquiv T))

variable {H}

/-- The equivalence `schemePointsSectionsEquiv` is `schemePointsAlgΓEquiv` followed by the
comparison of the two algebras of global sections. -/
theorem schemePointsSectionsEquiv_eq_comp {T : Over (Spec (.of R))}
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    letI := T.hom.sectionsAlgebra ⊤
    schemePointsSectionsEquiv H T g =
      (algΓSectionsAlgEquiv T).toAlgHom.comp (schemePointsAlgΓEquiv H T g) := by
  let := T.hom.sectionsAlgebra ⊤
  rw [schemePointsSectionsEquiv, Equiv.trans_apply, AlgEquiv.arrowCongr_apply, AlgEquiv.refl_symm,
    AlgEquiv.refl_toAlgHom, AlgHom.comp_id]

/-- The algebra homomorphism of a morphism `g : T ⟶ Spec H` over `Spec R` is the pullback of
functions along `g`. -/
@[simp]
theorem schemePointsSectionsEquiv_apply {T : Over (Spec (.of R))}
    (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) (x : H) :
    letI := T.hom.sectionsAlgebra ⊤
    schemePointsSectionsEquiv H T g x = g.left.appTop ((Scheme.ΓSpecIso (.of H)).inv x) := by
  let := T.hom.sectionsAlgebra ⊤
  rw [schemePointsSectionsEquiv_eq_comp, AlgHom.comp_apply, schemePointsAlgΓEquiv_apply]
  -- `algΓSectionsAlgEquiv T` is the identity on functions, `algΓ` sends `g` to the pullback of
  -- functions, and the counit of the adjunction is `ΓSpecIso.inv`, all by definition.
  rfl

/-- The morphism of an algebra homomorphism `p : H → Γ(T, ⊤)` is the canonical morphism
`T ⟶ Spec Γ(T, ⊤)` followed by `Spec p`. -/
@[simp]
theorem schemePointsSectionsEquiv_symm_apply_left {T : Over (Spec (.of R))} :
    letI := T.hom.sectionsAlgebra ⊤
    ∀ p : H →ₐ[R] Γ(T.left, ⊤), ((schemePointsSectionsEquiv H T).symm p).left =
      T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (p : H →+* Γ(T.left, ⊤))) := by
  let := T.hom.sectionsAlgebra ⊤
  intro p
  refine (Scheme.toSpecΓ_SpecMap_eq_iff.2 (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))).symm
  exact congr($((schemePointsSectionsEquiv H T).apply_symm_apply p) x).symm.trans
    (schemePointsSectionsEquiv_apply _ x)

/-- The algebra homomorphism of a morphism to `Spec H` is natural in the test scheme: composing with
`f : T ⟶ T'` over `Spec R` is composing the algebra homomorphism with the pullback of functions
along `f`. -/
theorem schemePointsSectionsEquiv_precomp {T T' : Over (Spec (.of R))} (f : T ⟶ T')
    (g : T' ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    letI := T.hom.sectionsAlgebra ⊤
    letI := T'.hom.sectionsAlgebra ⊤
    schemePointsSectionsEquiv H T (f ≫ g) =
      (appLEₐ (U := ⊤) (V := ⊤) f.left (Over.w f) le_top).comp
        (schemePointsSectionsEquiv H T' g) := by
  let := T.hom.sectionsAlgebra ⊤
  let := T'.hom.sectionsAlgebra ⊤
  ext x
  have h : (f ≫ g).left.appTop = g.left.appTop ≫ f.left.appTop := by
    rw [Over.comp_left, comp_appTop]
  rw [AlgHom.comp_apply, schemePointsSectionsEquiv_apply, schemePointsSectionsEquiv_apply]
  -- `rw` can't use `h` here: `Spec H` is the total space of `(Spec H).asOver (Spec R)` only by
  -- definition.
  exact congr($h _).trans <| .symm <| (appLEₐ_apply f.left (Over.w f) le_top _).trans
    congr($(f.left.appLE_eq_app (U := ⊤)).hom _)

/-- The algebra homomorphism of a morphism to `Spec K` is natural in the algebra: composing with
`Spec f`, for a homomorphism `f : H → K` of commutative `R`-algebras, is composing the algebra
homomorphism with `f`. -/
theorem schemePointsSectionsEquiv_comp_specMap {K : Type u} [CommRing K] [Algebra R K]
    {T : Over (Spec (.of R))} (f : H →ₐ[R] K) (g : T ⟶ (Spec (.of K)).asOver (Spec (.of R))) :
    letI := T.hom.sectionsAlgebra ⊤
    schemePointsSectionsEquiv H T
        (g ≫ (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (.of R))) =
      (schemePointsSectionsEquiv K T g).comp f := by
  let := T.hom.sectionsAlgebra ⊤
  ext x
  rw [AlgHom.comp_apply, schemePointsSectionsEquiv_apply, schemePointsSectionsEquiv_apply,
    Over.comp_left, comp_appTop]
  -- `rw` can't use the naturality of `ΓSpecIso` here: the morphism of schemes underlying
  -- `(Spec.map _).asOver _` is `Spec.map _` only by definition.
  exact .symm <|
    congr(g.left.appTop ($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)) x))

end AlgebraicGeometry
