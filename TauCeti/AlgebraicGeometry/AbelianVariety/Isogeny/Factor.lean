/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import TauCeti.AlgebraicGeometry.AbelianVariety.Simple
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension

/-!
# Isogeny factors of abelian varieties

An abelian variety `B` over a field `K` is an *isogeny factor* of `A` over `K`
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenyFactor B A`) if there are an abelian variety `C`
over `K` and an isogeny `B × C → A`. The field `K` is part of the relation: both the complement `C`
and the isogeny are defined over `K`.

If there is an isogeny `B → A`, then `B` is an isogeny factor of `A`, with zero-dimensional
complement, and every zero-dimensional abelian variety is one, with complement `A`. The relation is
transitive, because a product of isogenies is an isogeny
(`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.tensorHom`); in particular it is invariant
under isogenies `B′ → B` and `A → A′`. Each factor `B` of a product `B × C` is an isogeny factor
of it. An isogeny factor over `K` remains one after every extension of the ground field, since the
base change of a product is the product of the base changes
(`TauCeti.AlgebraicGeometry.AbelianVariety.prod.baseChangeIso`).

An isogeny factor `B` of `A` is a direct summand of `A` up to isogeny, in two senses:

* `B` is isogenous to an abelian subvariety of `A`, namely the image of `B` under the isogeny
  `B × C → A` restricted to `B × 0`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenyFactor.exists_isIsogeny_isClosedImmersion`);
* with coefficients in any `ℚ`-algebra `R`, `B` is a retract of `A`: there are
  `f ∈ R ⊗ Hom(B, A)` and `r ∈ R ⊗ Hom(A, B)` with `r ∘ f = 1`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogenyFactor.nonempty_retract`). Here `f` is the
  restriction of the isogeny to `B × 0` and `r` is its rational inverse followed by the projection
  to `B`.

In particular `dim B ≤ dim A`, and if `dim B = dim A` there is an isogeny `B → A`; so two abelian
varieties each an isogeny factor of the other are isogenous. The isogeny factors of a simple
abelian variety `A` are exactly the zero-dimensional abelian varieties and the abelian varieties
with an isogeny to `A` (`TauCeti.AlgebraicGeometry.AbelianVariety.IsSimple.isIsogenyFactor_iff`).

The converse implications are not proved here. Passing from an abelian subvariety back to an
isogeny factor needs Poincaré's complete reducibility theorem, which provides the complement `C`
(over an algebraically closed field this is
`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogenyFactor_of_isClosedImmersion`);
passing from a rational retract to an abelian subvariety needs clearing the denominators of `f` and
`r` and recognizing the resulting surjection onto the image of `B` as an isogeny.

## References

* J. S. Milne, *Abelian Varieties* (2008), §10: isogenies, Poincaré's complete reducibility
  theorem (Proposition 10.1) and the decomposition of an abelian variety up to isogeny into simple
  factors.
* D. Mumford, *Abelian Varieties*, §19, Theorem 1 and its corollaries.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u v

variable {K : Type u} [Field K]

open scoped Hom

/-! ### Isogeny factors -/

/-- An abelian variety `B` over `K` is an *isogeny factor* of `A` if there are an abelian variety
`C` over `K` and an isogeny `B × C → A` over `K`. -/
def IsIsogenyFactor (B A : AbelianVariety K) : Prop :=
  ∃ (C : AbelianVariety K) (φ : prod B C ⟶ A), IsIsogeny φ

variable {A B C D : AbelianVariety K}

/-- Unfolding lemma for `IsIsogenyFactor`, exposing the complement and the isogeny. -/
theorem isIsogenyFactor_def :
    IsIsogenyFactor B A ↔ ∃ (C : AbelianVariety K) (φ : prod B C ⟶ A), IsIsogeny φ :=
  Iff.rfl

/-- An isogeny `B × C → A` exhibits `B` as an isogeny factor of `A`. -/
theorem IsIsogeny.isIsogenyFactor_of_prod {φ : prod B C ⟶ A} (hφ : IsIsogeny φ) :
    IsIsogenyFactor B A :=
  ⟨C, φ, hφ⟩

/-- If there is an isogeny `B → A`, then `B` is an isogeny factor of `A`, with zero-dimensional
complement. -/
theorem IsIsogeny.isIsogenyFactor {f : B ⟶ A} (hf : IsIsogeny f) : IsIsogenyFactor B A := by
  have := prod.isIso_fst_of_isTerminal B (isTerminalTrivial K)
  exact ((isIsogeny_of_isIso (prod.fst B (trivial K))).comp hf).isIsogenyFactor_of_prod

/-- Every abelian variety is an isogeny factor of itself. -/
@[refl, simp]
theorem IsIsogenyFactor.refl (A : AbelianVariety K) : IsIsogenyFactor A A :=
  (isIsogeny_id A).isIsogenyFactor

/-- A zero-dimensional abelian variety is an isogeny factor of every abelian variety. -/
theorem isIsogenyFactor_of_dim_eq_zero (hB : B.dim = 0) (A : AbelianVariety K) :
    IsIsogenyFactor B A := by
  have := prod.isIso_snd_of_isTerminal ((isZero_iff_dim_eq_zero B).mpr hB).isTerminal A
  exact (isIsogeny_of_isIso (prod.snd B A)).isIsogenyFactor_of_prod

/-- The first factor of a product is an isogeny factor of the product. -/
@[simp]
theorem isIsogenyFactor_prod_left (B C : AbelianVariety K) : IsIsogenyFactor B (prod B C) :=
  (isIsogeny_id (prod B C)).isIsogenyFactor_of_prod

/-- The second factor of a product is an isogeny factor of the product. -/
@[simp]
theorem isIsogenyFactor_prod_right (B C : AbelianVariety K) : IsIsogenyFactor C (prod B C) :=
  (isIsogeny_of_isIso (β_ C B).hom).isIsogenyFactor_of_prod

/-- Being an isogeny factor is transitive. -/
@[trans]
theorem IsIsogenyFactor.trans (hDB : IsIsogenyFactor D B) (hBA : IsIsogenyFactor B A) :
    IsIsogenyFactor D A := by
  obtain ⟨E, ψ, hψ⟩ := hDB
  obtain ⟨C, φ, hφ⟩ := hBA
  -- `D × (E × C) ≅ (D × E) × C → B × C → A`.
  exact ((isIsogeny_of_isIso (α_ D E C).inv).comp
    ((hψ.tensorHom (isIsogeny_id C)).comp hφ)).isIsogenyFactor_of_prod

/-- An isogeny factor of `A` is an isogeny factor of the target of every isogeny `A → A′`. -/
theorem IsIsogenyFactor.of_isIsogeny_right (h : IsIsogenyFactor B A) {A' : AbelianVariety K}
    {f : A ⟶ A'} (hf : IsIsogeny f) : IsIsogenyFactor B A' :=
  h.trans hf.isIsogenyFactor

/-- The source of an isogeny `B′ → B` onto an isogeny factor `B` of `A` is an isogeny factor of
`A`. -/
theorem IsIsogenyFactor.of_isIsogeny_left (h : IsIsogenyFactor B A) {B' : AbelianVariety K}
    {f : B' ⟶ B} (hf : IsIsogeny f) : IsIsogenyFactor B' A :=
  hf.isIsogenyFactor.trans h

/-- An isogeny factor of `A` over `K` remains an isogeny factor after any extension `L / K` of
the ground field. -/
theorem IsIsogenyFactor.baseChange (h : IsIsogenyFactor B A) (L : Type u) [Field L]
    [Algebra K L] : IsIsogenyFactor (B.baseChange L) (A.baseChange L) := by
  obtain ⟨C, φ, hφ⟩ := h
  exact ((isIsogeny_of_isIso (prod.baseChangeIso B C L).inv).comp
    (hφ.baseChange L)).isIsogenyFactor_of_prod

/-- An isogeny factor of `A` is isogenous to an abelian subvariety of `A`: there are a closed
abelian subvariety `i : B' → A` and an isogeny `B → B'`. -/
theorem IsIsogenyFactor.exists_isIsogeny_isClosedImmersion (h : IsIsogenyFactor B A) :
    ∃ (B' : AbelianVariety K) (f : B ⟶ B') (i : B' ⟶ A),
      IsIsogeny f ∧ IsClosedImmersion (Hom.toSchemeHom i) := by
  obtain ⟨C, φ, hφ⟩ := h
  -- Restrict `φ` to `B × 0` and take the image.
  let j : B ⟶ prod B C := prod.lift (𝟙 B) 1
  have : IsClosedImmersion (Hom.toSchemeHom j) :=
    prod.isClosedImmersion_toSchemeHom_lift_of_fst (𝟙 B) 1
  have := hφ.isFinite
  have : IsFinite (Hom.toSchemeHom (toImage (j ≫ φ)) ≫ Hom.toSchemeHom (imageι (j ≫ φ))) := by
    rw [← Hom.toSchemeHom_comp, toImage_imageι, Hom.toSchemeHom_comp]
    infer_instance
  have := IsFinite.of_comp (Hom.toSchemeHom (toImage (j ≫ φ))) (Hom.toSchemeHom (imageι (j ≫ φ)))
  exact ⟨image (j ≫ φ), toImage (j ≫ φ), imageι (j ≫ φ),
    (isIsogeny_iff _).mpr ⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- With coefficients in a `ℚ`-algebra `R`, an isogeny factor `B` of `A` is a retract of `A`:
there are `f ∈ R ⊗ Hom(B, A)` and `r ∈ R ⊗ Hom(A, B)` with `r ∘ f = 1`. -/
theorem IsIsogenyFactor.nonempty_retract (R : Type v) [CommRing R] [Algebra ℚ R]
    (h : IsIsogenyFactor B A) :
    Nonempty (Retract ((coefficientFunctor R).obj B) ((coefficientFunctor R).obj A)) := by
  obtain ⟨C, φ, hφ⟩ := h
  have := hφ.isIso_coefficientFunctor_map R
  -- `B` is a retract of `B × C`, and `φ` becomes invertible with coefficients in `R`.
  let r : Retract B (prod B C) := ⟨prod.lift (𝟙 B) 1, prod.fst B C, prod.lift_fst _ _⟩
  exact ⟨(r.map (coefficientFunctor R)).trans
    (Retract.ofIso (asIso ((coefficientFunctor R).map φ)))⟩

/-- An isogeny factor of `A` has dimension at most that of `A`. -/
theorem IsIsogenyFactor.dim_le (h : IsIsogenyFactor B A) : B.dim ≤ A.dim := by
  obtain ⟨C, φ, hφ⟩ := h
  rw [← hφ.dim_eq, dim_prod]
  exact le_add_of_nonneg_right C.dim_nonneg

/-- An isogeny factor `B` of `A` of dimension at least that of `A` has an isogeny `B → A`. -/
theorem IsIsogenyFactor.exists_isIsogeny_of_dim_le (h : IsIsogenyFactor B A)
    (hdim : A.dim ≤ B.dim) : ∃ f : B ⟶ A, IsIsogeny f := by
  obtain ⟨B', f, i, hf, hi⟩ := h.exists_isIsogeny_isClosedImmersion
  -- A closed abelian subvariety of full dimension is everything.
  have : IsIso i := by
    by_contra hne
    exact (dim_lt_of_isClosedImmersion_of_not_isIso i hne).not_ge (hdim.trans hf.dim_eq.le)
  exact ⟨f ≫ i, hf.comp (isIsogeny_of_isIso i)⟩

/-- If each of `A` and `B` is an isogeny factor of the other, there is an isogeny `B → A`. -/
theorem IsIsogenyFactor.exists_isIsogeny_of_isIsogenyFactor (h : IsIsogenyFactor B A)
    (h' : IsIsogenyFactor A B) : ∃ f : B ⟶ A, IsIsogeny f :=
  h.exists_isIsogeny_of_dim_le h'.dim_le

/-- The isogeny factors of a simple abelian variety `A` are the zero-dimensional abelian varieties
and the abelian varieties with an isogeny to `A`. -/
theorem IsSimple.isIsogenyFactor_iff (hA : IsSimple A) :
    IsIsogenyFactor B A ↔ B.dim = 0 ∨ ∃ f : B ⟶ A, IsIsogeny f := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨B', f, i, hf, hi⟩ := h.exists_isIsogeny_isClosedImmersion
    rcases hA.dim_eq_zero_or_isIso i hi with h0 | hiso
    · exact .inl (hf.dim_eq.trans h0)
    · exact .inr ⟨f ≫ i, hf.comp (isIsogeny_of_isIso i)⟩
  · rintro (h0 | ⟨f, hf⟩)
    · exact isIsogenyFactor_of_dim_eq_zero h0 A
    · exact hf.isIsogenyFactor

end TauCeti.AlgebraicGeometry.AbelianVariety
