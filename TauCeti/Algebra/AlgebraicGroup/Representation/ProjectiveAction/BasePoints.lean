/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveAction.Action
public import TauCeti.AlgebraicGeometry.GroupAction.ClosedSubscheme

import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Base-valued points of an affine group acting on projective space

The projective translation of a base-valued group point is the ordinary projective linear
automorphism given by its action on the coordinate module. It is obtained by specializing the
universal translation and applying the fixed-parameter comparison
`Comodule.projectivePointsAction_mapValue_algebraOfId_hom_fst`: the same point viewed over any
parameter algebra defines the constant family of this automorphism.

The comparison identifies universal scheme translation with the individual projective
transformations used to describe stabilizers of projective models. In particular it keeps
track of inverse pullback: the projective automorphism pulls coordinates back by the inverse
of the linear point action. The coordinate module is arbitrary, and the base ring and
parameter algebras need not be fields or reduced.

## Scheme actions of base-valued points

Let `H` be a commutative Hopf algebra over `R` and `M` an `H`-comodule, so that the affine group
`G = Spec H` acts on `ℙ = Proj(Sym_R M)` by universal projective translation
(`TauCeti.Comodule.projectiveModObj`). A base-valued point `φ : H →ₐ[R] R` acts on `M` by the
linear automorphism `TauCeti.Comodule.basePointsRepresentation`, and hence on `ℙ` by the projective
transformation `Proj.symmetricAlgebraAut` of that automorphism, which pulls back homogeneous
coordinates along its inverse. This file proves that the scheme action of `φ` is this projective
transformation: translating a point `x` of `ℙ` with values in any scheme `Z` over `Spec R` by the
constant group point `Z ⟶ Spec R ⟶ Spec H` of `φ` is `x` followed by the projective transformation
(`AlgHom.projectiveModObj_smul_left_eq_symmetricAlgebraAut`). Over a field this
describes the underlying points of translates of rational points
(`AlgHom.pointValue_projectiveModObj_smul`).

Consequently, over an algebraically closed field `k`, a reduced affine group of finite type acting
on `ℙ` restricts to a reduced closed subscheme `Y` of `ℙ`, locally of finite type, as soon as the
projective transformation of every rational point maps the image of `Y` into itself
(`CategoryTheory.Over.Hom.existsUnique_modObj_of_mapsTo_range`). The restricted action is
unique, and the inclusion of `Y` is equivariant on points with values in every test scheme. This
is how a closed subgroup of `GLₙ` preserving a projective curve, such as the stabilizer of the
equations of a projective model of a curve, acts on that curve by a morphism of schemes.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.c–7.f.
* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, §2, second lemma, for the action of a projective stabilizer on an invariant curve.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv
  MonoidalCategory CartesianMonoidalCategory
open TauCeti.SymmetricAlgebra
open scoped TensorProduct MonObj

namespace TauCeti.Comodule

universe u

section Universal

variable (R H M : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- Universal projective translation at a base-valued group point is inverse projective
pullback by its linear action, on points valued in every test scheme. -/
@[reassoc (attr := simp)]
theorem lift_basePoint_projectiveTranslationMap {T : Scheme.{u}}
    (g : WithConv (H →ₐ[R] R)) (x : T ⟶ Proj (homogeneousSubmodule R M)) :
    pullback.lift x (x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) ≫
        Spec.map (CommRingCat.ofHom (g.ofConv : H →+* R)))
        (by simp only [Category.assoc, Spec.map_algHom_comp_map_algebraMap_self,
          Category.comp_id]) ≫ projectiveTranslationMap R H M =
      x ≫ (Proj.symmetricAlgebraAut R
        ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M)
          (Representation.asGroupHom
            (basePointsRepresentation (R := R) (H := H) M) g))).asIso.hom := by
  have h := projectivePointsAction_mapValue_algebraOfId_hom_fst R H M R g
  simp only [AlgHom.mapValue_apply, Algebra.ofId_self, AlgHom.id_comp, toConv_ofConv] at h
  let l : T ⟶ pullback (Proj.toSpecCoeff (homogeneousSubmodule R M))
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) :=
    pullback.lift x (x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M)) (by simp)
  have hlift : pullback.lift x
      (x ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) ≫
        Spec.map (CommRingCat.ofHom (g.ofConv : H →+* R)))
        (by simp only [Category.assoc, Spec.map_algHom_comp_map_algebraMap_self,
          Category.comp_id]) =
      l ≫ pullback.mapSnd _ _ _ (Spec.map (CommRingCat.ofHom (g.ofConv : H →+* R)))
        (Spec.map_algHom_comp_map_algebraMap g.ofConv) := by
    ext <;> simp [l]
  rw [hlift, Category.assoc, projectiveTranslationMap_specialize, h]
  simp [l]

end Universal

section CommRing

variable {R H M : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- **Base-valued points act on projective space by projective transformations.** Let `φ` be a
base-valued point of `Spec H` and `g` the constant group point `Z ⟶ Spec R ⟶ Spec H` of `φ` with
values in a scheme `Z` over `Spec R`. Then `g` translates every point `x` of `Proj(Sym_R M)` with
values in `Z` by the projective transformation of the linear automorphism by which `φ` acts on
`M`. -/
theorem _root_.AlgHom.projectiveModObj_smul_left_eq_symmetricAlgebraAut {Z : Over (Spec (.of R))}
    (φ : H →ₐ[R] R) (g : Z ⟶ (Spec (.of H)).asOver (Spec (.of R)))
    (hg : g.left = Z.hom ≫ Spec.map (CommRingCat.ofHom (φ : H →+* R)))
    (x : Z ⟶ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule R M))) :
    letI := projectiveModObj R H M
    (g • x).left = x.left ≫ (Proj.symmetricAlgebraAut R
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M)
        (Representation.asGroupHom (basePointsRepresentation (H := H) M)
          (toConv φ)))).asIso.hom := by
  -- The constant group point factors through the coefficient morphism of `x`.
  have hg' : g.left = x.left ≫ Proj.toSpecCoeff (homogeneousSubmodule R M) ≫
      Spec.map (CommRingCat.ofHom (φ : H →+* R)) := by
    rw [hg, ← Over.w x]
    -- `(Over.mk f).hom` is `f` by unfolding `Over.mk`.
    exact Category.assoc _ _ _
  rw [projectiveModObj_smul_left]
  simp only [hg']
  -- The pullback structure maps agree by unfolding `Over.mk` and `asOver`: they are
  -- `Proj.toSpecCoeff` and the spectrum of the algebra map, respectively.
  exact lift_basePoint_projectiveTranslationMap R H M (toConv φ) x.left

end CommRing

section Field

variable {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- **Translates of rational points.** Over a field, the translate of a rational point `x` of
`Proj(Sym_k M)` by the rational point of `Spec H` given by `φ` has as underlying point the image of
that of `x` under the projective transformation by which `φ` acts. -/
theorem _root_.AlgHom.pointValue_projectiveModObj_smul (φ : H →ₐ[k] k)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of H)).asOver (Spec (.of k)))
    (hg : g.left = Spec.map (CommRingCat.ofHom (φ : H →+* k)))
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule k M))) :
    letI := projectiveModObj k H M
    Over.pointValue (g • x) = (Proj.symmetricAlgebraAut k
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv k M)
        (Representation.asGroupHom (basePointsRepresentation (H := H) M)
          (toConv φ)))).asIso.hom (Over.pointValue x) := by
  rw [Over.pointValue, φ.projectiveModObj_smul_left_eq_symmetricAlgebraAut g
    (hg.trans (Category.id_comp _).symm) x]
  -- The underlying point of a composite is the image of the underlying point.
  rfl

/-- **Restricting the action to an invariant closed subscheme.** Over an algebraically closed
field, let a reduced affine group `Spec H` of finite type act on `Proj(Sym_k M)` through the
comodule `M`, and let `i : Y ⟶ Proj(Sym_k M)` be a closed immersion of a reduced scheme locally of
finite type. If the projective transformation of every rational point of `Spec H` maps the image
of `i` into itself, the action restricts uniquely to an action on `Y` for which `i` is
equivariant. -/
theorem _root_.CategoryTheory.Over.Hom.existsUnique_modObj_of_mapsTo_range [IsAlgClosed k]
    [IsReduced H] [Algebra.FiniteType k H] {Y : Over (Spec (.of k))}
    (i : Y ⟶ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule k M))) [IsClosedImmersion i.left]
    [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (h : ∀ φ : H →ₐ[k] k, Set.MapsTo (Proj.symmetricAlgebraAut k
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv k M)
        (Representation.asGroupHom (basePointsRepresentation (H := H) M)
          (toConv φ)))).asIso.hom (Set.range i.left) (Set.range i.left)) :
    letI := projectiveModObj k H M
    ∃! a : ModObj ((Spec (.of H)).asOver (Spec (.of k))) Y, letI := a;
      IsModHom ((Spec (.of H)).asOver (Spec (.of k))) i := by
  let := projectiveModObj k H M
  have : IsReduced ((Spec (.of H)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsReduced (Spec (.of H)))
  have : LocallyOfFiniteType ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (LocallyOfFiniteType (Spec (.of H) ↘ Spec (.of k)))
  refine (i.existsUnique_modObj_iff_invariantPoints_of_isAlgClosed).mpr fun g y ↦ ?_
  obtain ⟨φ, hφ⟩ := TauCeti.AlgebraicGeometry.exists_algHom_SpecMap_eq (R := k) g.left
    ((Over.w g).trans (Spec.map_algebraMap_self k).symm)
  rw [φ.pointValue_projectiveModObj_smul g hφ.symm, Over.pointValue_comp]
  exact h φ ⟨_, rfl⟩

end Field

end TauCeti.Comodule
