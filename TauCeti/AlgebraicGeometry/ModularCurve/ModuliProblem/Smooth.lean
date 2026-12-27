/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Projections
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-!
# Fine moduli schemes of étale moduli problems are smooth curves

Let `B` be a scheme, and let a relatively representable étale moduli problem over `Ell/B` be
represented by an elliptic curve over a scheme `M`. This file proves that `M` is smooth of relative
dimension one over `B` (`ModuliProblem.RelRepData.smoothOfRelativeDimension_one_structureMap`).

The proof compares the problem with the moduli problem of Tate points, the sections `P` with `P`,
`2P` and `3P` nowhere zero, which is represented by the universal Tate normal form over
`B × Spec ℤ[A, B][Δ⁻¹]` (`ModuliProblem.tatePointRepresentableBy`). The scheme `V` of pairs of a
Tate point and a structure of the given problem has two descriptions. Forgetting the structure, `V`
is étale over `B × Spec ℤ[A, B][Δ⁻¹]`, which has relative dimension two over `B`. Forgetting the
Tate point, `V` is the Tate locus of the universal curve over `M`, an open subscheme of an elliptic
curve, so smooth of relative dimension one over `M`, and surjective because every elliptic curve
over an algebraically closed field has a Tate point. Hence `M` has relative dimension one
(`SmoothOfRelativeDimension.of_comp_surjective`). The same comparison shows that `M` is locally of
finite type over `B` if the problem is only locally of finite type.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.smoothOfRelativeDimension_one_structureMap`:
  an object representing a relatively representable étale moduli problem over `Ell/B` is smooth of
  relative dimension one over `B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.locallyOfFiniteType_structureMap`: an object
  representing a relatively representable moduli problem which is locally of finite type over
  `Ell/B` is locally of finite type over `B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 4.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}}

/-- **Comparison with Tate points.** Let `U` represent a relatively representable moduli problem
over `Ell/B` which has the property `Q`. The scheme of pairs of a Tate point and a structure of the
problem has two projections: `p`, forgetting the Tate point, is smooth of relative dimension one and
surjective over the base of `U`, and `a`, forgetting the structure, has the property `Q` over the
universal Tate normal form. -/
private theorem RelRepData.exists_comp_universalTate_structureMap_eq {P : ModuliProblem B}
    (D : P.RelRepData) {Q : MorphismProperty Scheme.{u}} [Q.RespectsIso] (hD : D.HasProperty Q)
    {U : EllObj B} (R : P.RepresentableBy U) :
    ∃ (V : Scheme.{u}) (p : V ⟶ U.base) (a : V ⟶ (EllObj.universalTate B).base),
      SmoothOfRelativeDimension 1 p ∧ Surjective p ∧ Q a ∧
        a ≫ (EllObj.universalTate B).structureMap = p ≫ U.structureMap := by
  -- The pairs are represented by the universal curve over the base of `U`, pulled back to the Tate
  -- locus `W` of that curve.
  let D' := tatePointRelRepData B
  let W := D'.rep U
  let S := D'.tensorRepresentableBy R
  let a : U.baseChangeFunctor.obj W ⟶ EllObj.universalTate B :=
    (tatePointRepresentableBy B).homEquiv.symm (S.homEquiv (𝟙 _)).1
  -- the base of `U.baseChangeFunctor.obj W` is `W.left`, by definition of `baseChangeFunctor`
  exact ⟨W.left, W.hom, a.base,
    D'.hasProperty_iff.mp hasProperty_smoothOfRelativeDimension_tatePointRelRepData _,
    D'.hasProperty_iff.mp hasProperty_surjective_tatePointRelRepData _,
    D.mem_base_of_forget_snd (tatePointRepresentableBy B) S a (Equiv.apply_symm_apply _ _)
      (D.hasProperty_iff.mp hD _),
    a.base_structureMap.trans (EllObj.baseChangeFunctor_obj_structureMap _ _)⟩

/-- **The fine moduli scheme of an étale moduli problem is a smooth curve.** If a moduli problem
over `Ell/B` is relatively representable and étale, and is represented by an elliptic curve over a
scheme `M`, then `M` is smooth of relative dimension one over `B`. -/
theorem RelRepData.smoothOfRelativeDimension_one_structureMap {P : ModuliProblem B}
    (D : P.RelRepData) (hD : D.HasProperty @Etale) {U : EllObj B} (R : P.RepresentableBy U) :
    SmoothOfRelativeDimension 1 U.structureMap := by
  obtain ⟨V, p, a, _, _, _, h⟩ := D.exists_comp_universalTate_structureMap_eq hD R
  -- `V` is étale over the universal Tate normal form, of relative dimension two over `B`, so `V`
  -- has relative dimension two over `B`.
  have h2 : SmoothOfRelativeDimension (0 + 2) (a ≫ (EllObj.universalTate B).structureMap) :=
    inferInstance
  rw [h] at h2
  -- the numerals `0 + 2` and `1 + 1` are equal by evaluation
  have : SmoothOfRelativeDimension (1 + 1) (p ≫ U.structureMap) := h2
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (p ≫ U.structureMap) := SmoothOfRelativeDimension.smooth (1 + 1) _
  have : LocallyOfFinitePresentation U.structureMap := .of_comp_surjective p _
  exact SmoothOfRelativeDimension.of_comp_surjective (m := 1) p U.structureMap

/-- **Fine moduli schemes are locally of finite type.** If a moduli problem over `Ell/B` is
relatively representable and locally of finite type, and is represented by an elliptic curve over a
scheme `M`, then `M` is locally of finite type over `B`. -/
theorem RelRepData.locallyOfFiniteType_structureMap {P : ModuliProblem B} (D : P.RelRepData)
    (hD : D.HasProperty @LocallyOfFiniteType) {U : EllObj B} (R : P.RepresentableBy U) :
    LocallyOfFiniteType U.structureMap := by
  obtain ⟨V, p, a, _, _, _, h⟩ := D.exists_comp_universalTate_structureMap_eq hD R
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (EllObj.universalTate B).structureMap := SmoothOfRelativeDimension.smooth 2 _
  have : LocallyOfFiniteType (p ≫ U.structureMap) := h ▸ inferInstance
  exact .of_comp_surjective p U.structureMap

end ModuliProblem

end TauCeti.AlgebraicGeometry
