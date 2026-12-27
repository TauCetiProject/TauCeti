/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProjectivePlane
public import TauCeti.AlgebraicGeometry.EnriquesSurface.Family

/-!
# Checks on families of Enriques surfaces

The projective plane `ℙ²` over a field `k` is smooth of relative dimension two, proper and
geometrically integral over `k`, but it is not an Enriques surface: its canonical class `K` has
`K · K = 9`, so it is not numerically trivial. Consequently the constant family `ℙ² ×_k T ⟶ T`
over a nonempty `k`-scheme `T`, for instance over `T = Spec k[t]`, is smooth and proper but is not
a family of Enriques surfaces.

For an Enriques surface `X` over `k`, the constant family over `Spec k[t]` is a family of Enriques
surfaces, and so is its restriction to the nonreduced base `Spec k[t]/(t²)`.

The file also records that families of Enriques surfaces restrict to closed subschemes of the base,
reduced or not, and that they form a category fibred in groupoids over schemes, in which an arrow
over an isomorphism of bases is an isomorphism.

## References

* S. Schröer, *There is no Enriques surface over the integers*, Ann. of Math. 197 (2023), §4,
  pp. 12–13, and §5, p. 14; [arXiv:2004.07025v3](https://arxiv.org/abs/2004.07025v3).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.SymmetricAlgebra
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace TauCeti.Examples

universe u

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- The projective plane is not an Enriques surface, because `K · K = 9`. -/
theorem not_isEnriques_projectivePlane (hV : Module.finrank k V = 3) :
    ¬IsEnriques k (Proj (homogeneousSubmodule k V)) := fun h ↦ by
  have h₉ := classIntersectionNumber_canonicalBundle_self_projectivePlane hV
  rw [h.classIntersectionNumber_canonicalBundle_left_eq_zero] at h₉
  norm_num at h₉

/-- The constant family with fibre the projective plane over a nonempty base is not a family of
Enriques surfaces. -/
theorem not_isEnriquesFamily_projectivePlane (hV : Module.finrank k V = 3) {T : Scheme.{u}}
    [Nonempty T] (t : T ⟶ Spec (.of k)) :
    ¬IsEnriquesFamily (pullback.snd (Proj (homogeneousSubmodule k V) ↘ Spec (.of k)) t) :=
  fun _ ↦ not_isEnriques_projectivePlane hV (isEnriques_of_isEnriquesFamily_pullback_snd t)

/-- In particular the projective plane over the affine line `Spec k[t]` is not a family of
Enriques surfaces. -/
example (hV : Module.finrank k V = 3) :
    ¬IsEnriquesFamily (pullback.snd (Proj (homogeneousSubmodule k V) ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))) :=
  not_isEnriquesFamily_projectivePlane hV _

/-- The constant family over the affine line `Spec k[t]` with fibre an Enriques surface over `k` is
a family of Enriques surfaces. -/
theorem isEnriquesFamily_constant_affineLine {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : IsEnriques k X) :
    IsEnriquesFamily (pullback.snd (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))) :=
  h.isEnriquesFamily_pullback_snd _

/-- The restriction of this constant family to the nonreduced closed subscheme `Spec k[t]/(t²)` of
the affine line is a family of Enriques surfaces. -/
example {X : Scheme.{u}} [X.Over (Spec (.of k))] (h : IsEnriques k X) :
    IsEnriquesFamily (pullback.snd
      (pullback.snd (X ↘ Spec (.of k))
        (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))))
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 : Polynomial k)}))))) :=
  have := isEnriquesFamily_constant_affineLine h
  inferInstance

/-- The constant families over `Spec k[t]/(t²)` and over the affine line, as objects of the category
of families, are related by a cartesian square over the inclusion of the closed subscheme. -/
example {X : Scheme.{u}} [X.Over (Spec (.of k))] (h : IsEnriques k X) :
    ∃ φ : h.constantFamily (Spec.map (CommRingCat.ofHom (algebraMap k
          (Polynomial k ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial k)})))) ⟶
        h.constantFamily (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))),
      φ.base = Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 : Polynomial k)}))) :=
  have H : Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 : Polynomial k)}))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) =
        Spec.map (CommRingCat.ofHom (algebraMap k _)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.mk_comp_algebraMap]
  ⟨h.toEnriquesFamily.baseChangeMap _ _ _ H, h.toEnriquesFamily.baseChangeMap_base _ _ _ _⟩

/-- Restricting a family of Enriques surfaces to a closed subscheme of the base, reduced or not,
gives a family of Enriques surfaces. Here a family over the affine line `Spec k[t]` is restricted
to the first-order thickening `Spec k[t]/(t²)` of the origin. -/
example {Y : Scheme.{u}} (f : Y ⟶ Spec (.of (Polynomial k))) [IsEnriquesFamily f] :
    IsEnriquesFamily (pullback.snd f (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 : Polynomial k)}))))) :=
  inferInstance

/-- The families of Enriques surfaces and cartesian squares form a category fibred in groupoids over
schemes. -/
example : (MorphismProperty.CartesianArrow.forget enriquesFamilies.{u}).IsFiberedInGroupoids :=
  inferInstance

/-- An arrow of families over an isomorphism of bases is an isomorphism. -/
example {X Y : EnriquesFamily.{u}} (φ : X ⟶ Y) [IsIso φ.base] : IsIso φ :=
  (MorphismProperty.CartesianArrow.isIso_iff_isIso_base φ).2 ‹_›

end TauCeti.Examples
