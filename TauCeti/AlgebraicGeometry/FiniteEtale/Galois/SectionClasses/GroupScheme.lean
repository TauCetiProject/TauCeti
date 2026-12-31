/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses.Lift
import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# Section classes of rational points of group schemes

Let `G` be a quasi-compact, quasi-separated and geometrically connected group scheme over a field
`k`, and let `φ : H ⟶ G` be a finite étale cover with a rational point `r` over the identity. If
`P, Q ∈ G(k)` have the same class of Galois sections, then `Q⁻¹ * P ∈ φ(H(k))`
(`TauCeti.FiniteEtaleScheme.exists_comp_eq_inv_mul_of_sectionClass_eq_of_comp_eq_one`): the finite
étale cover `y ↦ Q * φ(y)` of `G` has the rational point `r` over `Q`, so it has a rational point
over `P`. This applies to every finite étale homomorphism `φ`, with `r = 1`
(`TauCeti.FiniteEtaleScheme.exists_comp_eq_inv_mul_of_sectionClass_eq`).

For `φ` the multiplication by `n` on an abelian variety, or the `n`-th power map of the
multiplicative group, with `n` invertible in `k`, this says that the class of Galois sections of a
rational point determines its image in `G(k)/n`.

## References

* J. Stix, *Rational points and arithmetic of fundamental groups*, Lecture Notes in Math.
  **2054**, Springer, 2013.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.FiniteEtaleScheme

variable {Ω k K : Type u} [Field Ω] [IsSepClosed Ω] [Field k] [Field K] [IsSepClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K] {G H : Over (Spec (.of k))} [GrpObj G]
  [CompactSpace G.left] [QuasiSeparatedSpace G.left]
  [ConnectedSpace ↥(Limits.pullback G.hom (Spec.algebraMap k K))]
  {x : Spec (.of Ω) ⟶ Limits.pullback G.hom (Spec.algebraMap k K)} {x' : Spec (.of Ω) ⟶ G.left}
  {y : Spec (.of Ω) ⟶ Spec (.of k)}

/-- **Points with the same class of Galois sections differ by an element of `φ(H(k))`**, for every
finite étale cover `φ : H ⟶ G` of a geometrically connected group scheme over `k` with a rational
point `r` over the identity of `G`. -/
theorem exists_comp_eq_inv_mul_of_sectionClass_eq_of_comp_eq_one
    (hx : x ≫ Limits.pullback.fst G.hom (Spec.algebraMap k K) = x') (hy : x' ≫ G.hom = y)
    (φ : H ⟶ G) [IsFinite φ.left] [Etale φ.left] {r : 𝟙_ (Over (Spec (.of k))) ⟶ H}
    (hr : r ≫ φ = 1) {P Q : 𝟙_ (Over (Spec (.of k))) ⟶ G}
    (h : sectionClass G.hom hx hy P.left (Over.w P) = sectionClass G.hom hx hy Q.left (Over.w Q)) :
    ∃ R : 𝟙_ (Over (Spec (.of k))) ⟶ H, R ≫ φ = Q⁻¹ * P := by
  -- The finite étale cover `y ↦ Q * φ(y)` has the rational point `r` over `Q`, hence a rational
  -- point over `P`.
  obtain ⟨l, hl⟩ := (exists_comp_eq_iff_of_sectionClass_eq _ hx hy h
    (φ.left ≫ (leftTranslation Q).hom.left)).2 ⟨r.left, by
      rw [← Over.comp_left, ← Over.comp_left, ← Category.assoc, hr,
        one_comp_leftTranslation_hom]⟩
  let R : 𝟙_ (Over (Spec (.of k))) ⟶ H := Over.homMk l <| by
    rw [← Over.w (φ ≫ (leftTranslation Q).hom), Over.comp_left, ← Category.assoc, hl]
    exact Over.w P
  have hR : (R ≫ φ) ≫ (leftTranslation Q).hom = P := by
    ext1
    simpa only [R, Over.comp_left, Over.homMk_left, Category.assoc] using hl
  refine ⟨R, eq_inv_mul_of_mul_eq ?_⟩
  rwa [comp_leftTranslation_hom, toUnit_unit, Category.id_comp] at hR

/-- **Points with the same class of Galois sections differ by an element of `φ(H(k))`**, for every
finite étale homomorphism `φ : H ⟶ G` to a geometrically connected group scheme over `k`. -/
theorem exists_comp_eq_inv_mul_of_sectionClass_eq [MonObj H]
    (hx : x ≫ Limits.pullback.fst G.hom (Spec.algebraMap k K) = x') (hy : x' ≫ G.hom = y)
    (φ : H ⟶ G) [IsMonHom φ] [IsFinite φ.left] [Etale φ.left]
    {P Q : 𝟙_ (Over (Spec (.of k))) ⟶ G}
    (h : sectionClass G.hom hx hy P.left (Over.w P) = sectionClass G.hom hx hy Q.left (Over.w Q)) :
    ∃ R : 𝟙_ (Over (Spec (.of k))) ⟶ H, R ≫ φ = Q⁻¹ * P :=
  exists_comp_eq_inv_mul_of_sectionClass_eq_of_comp_eq_one hx hy φ (MonObj.one_comp φ) h

end TauCeti.FiniteEtaleScheme
