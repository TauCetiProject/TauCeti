/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.Hopf.NormCentralizer
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction

/-!
# The algebraic `σ`-centralizer of a point

Let `G = Spec H` be an affine group over a commutative ring `R`, let `σ` be an endomorphism of a
commutative `R`-algebra `S`, and let `δ ∈ G(S)`. The `σ`-centralizer of `δ` is the functor

`A ↦ {g ∈ G(A ⊗[R] S) | δ σ(g) = g δ}`

of commutative `R`-algebras `A`, where `σ` acts through `id ⊗ σ` and `δ` through the map from `S` to
`A ⊗[R] S`. Equivalently, `g` is fixed by the endomorphism `g ↦ δ σ(g) δ⁻¹` of `G(A ⊗[R] S)`, the
**inner twist** of `σ` by `δ` (`AlgHom.innerTwist`). We write the `σ`-centralizer as
`fixedSubgroup (σ.innerTwist A δ)`.

If `S` is finite projective over `R`, then `A ↦ G(A ⊗[R] S)` is represented by the Weil restriction
of `G_S`. By the Yoneda lemma the inner twist is an endomorphism of this affine group, and its fixed
points form a closed subgroup. So the `σ`-centralizer is an affine group over `R`, of finite type if
`G` is.

## Main definitions and results

* `TauCeti.CommHopfAlgCat.weilRestrictionInnerTwist`: the inner twist as an endomorphism of the Weil
  restriction.
* `TauCeti.CommHopfAlgCat.sigmaCentralizer`: the `σ`-centralizer as an affine group over `R`.
* `TauCeti.CommHopfAlgCat.sigmaCentralizerPointsMulEquiv`: its points, naturally in `A`
  (`TauCeti.CommHopfAlgCat.mapValue_sigmaCentralizerPointsMulEquiv`).

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–4.
* M. Rapoport, Th. Zink, *Period spaces for `p`-divisible groups*, Annals of Mathematics Studies 141
  (1996), Proposition 1.12.
-/

public section

open Algebra.TensorProduct CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u v w

open _root_.TauCeti.Algebra (WeilRestriction)
open _root_.TauCeti.Algebra.WeilRestriction (tensorPointsMulEquiv tensorPointsMulEquiv_mapValue)

namespace CommHopfAlgCat

section Representability

variable {R S H : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S] [CommRing H] [HopfAlgebra R H] (σ : S →ₐ[R] S) (δ : WithConv (H →ₐ[R] S))

/-- The endomorphism of the points of `Res_{S/R} G_S` over `A` that corresponds to the inner twist
of `G(A ⊗[R] S)`. -/
private noncomputable def pointsInnerTwist (A : Type w) [CommRing A] [Algebra R A] :
    WithConv (WeilRestriction R S (S ⊗[R] H) →ₐ[R] A) →*
      WithConv (WeilRestriction R S (S ⊗[R] H) →ₐ[R] A) :=
  ((tensorPointsMulEquiv R S H A).symm : _ →* _).comp <|
    (σ.innerTwist A δ).comp (tensorPointsMulEquiv R S H A : _ →* _)

/-- The defining property of `pointsInnerTwist`. -/
private theorem tensorPointsMulEquiv_pointsInnerTwist {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (WeilRestriction R S (S ⊗[R] H) →ₐ[R] A)) :
    tensorPointsMulEquiv R S H A (pointsInnerTwist σ δ A x) =
      σ.innerTwist A δ (tensorPointsMulEquiv R S H A x) := by
  simp [pointsInnerTwist]

/-- The endomorphism `pointsInnerTwist` is natural in the `R`-algebra `A`. -/
private theorem mapValue_pointsInnerTwist {A : Type v} {B : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : WithConv (WeilRestriction R S (S ⊗[R] H) →ₐ[R] A)) :
    AlgHom.mapValue φ (pointsInnerTwist σ δ A x) =
      pointsInnerTwist σ δ B (AlgHom.mapValue φ x) := by
  apply (tensorPointsMulEquiv R S H B).injective
  rw [tensorPointsMulEquiv_mapValue, tensorPointsMulEquiv_pointsInnerTwist,
    tensorPointsMulEquiv_pointsInnerTwist, tensorPointsMulEquiv_mapValue]
  exact DFunLike.congr_fun (AlgHom.mapValue_map_id_comp_innerTwist φ σ δ) _

/-- The family `pointsInnerTwist` as an endomorphism of the functor of points. -/
private noncomputable def pointsInnerTwistNatTrans :
    HopfAlgebra.pointsFunctor (R := R) (H := WeilRestriction R S (S ⊗[R] H)) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := WeilRestriction R S (S ⊗[R] H)) where
  app A := GrpCat.ofHom (pointsInnerTwist σ δ A)
  naturality _ _ φ :=
    GrpCat.hom_ext <| MonoidHom.ext fun x ↦ (mapValue_pointsInnerTwist σ δ φ.hom x).symm

/-- The defining property of `pointsInnerTwistNatTrans`. -/
private theorem pointsInnerTwistNatTrans_app_apply (A : CommAlgCat.{u} R)
    (x : HopfAlgebra.points (R := R) (H := WeilRestriction R S (S ⊗[R] H)) A) :
    (pointsInnerTwistNatTrans σ δ).app A x = pointsInnerTwist σ δ A x := (rfl)

/-- The endomorphism of the Weil restriction of `G_S` that induces the inner twist of `σ` by `δ` on
points (`tensorPointsMulEquiv_mapDomain_weilRestrictionInnerTwist`). -/
noncomputable def weilRestrictionInnerTwist :
    _root_.CommHopfAlgCat.of R (WeilRestriction R S (S ⊗[R] H)) ⟶
      _root_.CommHopfAlgCat.of R (WeilRestriction R S (S ⊗[R] H)) :=
  homOfPointsMap (pointsInnerTwistNatTrans σ δ)

/-- On the points of the Weil restriction, precomposition with `weilRestrictionInnerTwist σ δ` is
`pointsInnerTwist σ δ`. -/
private theorem mapDomain_weilRestrictionInnerTwist {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (WeilRestriction R S (S ⊗[R] H) →ₐ[R] A)) :
    BialgHom.mapDomain (weilRestrictionInnerTwist σ δ).hom x = pointsInnerTwist σ δ A x := by
  -- By the Yoneda lemma the left side is the image under `x` of the inner twist of the identity
  -- point, and by naturality at `x` this is the inner twist of `x`.
  have h := mapPointsFunctor_homOfPointsMap_app
    (H := .of R (WeilRestriction R S (S ⊗[R] H))) (K := .of R (WeilRestriction R S (S ⊗[R] H)))
    (pointsInnerTwistNatTrans σ δ) (CommAlgCat.of R A) x
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← weilRestrictionInnerTwist,
    pointsInnerTwistNatTrans_app_apply, mapValue_pointsInnerTwist, AlgHom.mapValue_apply,
    ofConv_toConv, AlgHom.comp_id, toConv_ofConv] at h
  rw [BialgHom.mapDomain_apply, h]

/-- On the points `G(A ⊗[R] S)` of the Weil restriction over `A`, the endomorphism
`weilRestrictionInnerTwist σ δ` is the inner twist of `σ` by `δ`. -/
-- Not `@[simp]`: `BialgHom.mapDomain_apply` rewrites the left-hand side first.
theorem tensorPointsMulEquiv_mapDomain_weilRestrictionInnerTwist (A : Type w) [CommRing A]
    [Algebra R A] (x : WithConv (WeilRestriction R S (S ⊗[R] H) →ₐ[R] A)) :
    tensorPointsMulEquiv R S H A
        (BialgHom.mapDomain (weilRestrictionInnerTwist σ δ).hom x) =
      σ.innerTwist A δ (tensorPointsMulEquiv R S H A x) := by
  rw [mapDomain_weilRestrictionInnerTwist, tensorPointsMulEquiv_pointsInnerTwist]

/-- **The algebraic `σ`-centralizer.** For `S` finite projective over `R`, this is the affine group
over `R` whose points over `A` are the `g ∈ G(A ⊗[R] S)` with `δ σ(g) = g δ`
(`sigmaCentralizerPointsMulEquiv`). It is the closed subgroup of the Weil restriction of `G_S` fixed
by the inner twist of `σ` by `δ`. -/
noncomputable abbrev sigmaCentralizer : _root_.CommHopfAlgCat.{u} R :=
  fixedPoints fun _ : Unit ↦ weilRestrictionInnerTwist σ δ

/-- The inclusion of the `σ`-centralizer into the Weil restriction of `G_S`, as a map of coordinate
rings. -/
noncomputable abbrev mkSigmaCentralizer :
    _root_.CommHopfAlgCat.of R (WeilRestriction R S (S ⊗[R] H)) ⟶ sigmaCentralizer σ δ :=
  mkFixedPoints _

/-- The `σ`-centralizer is a closed subgroup of the Weil restriction of `G_S`. -/
theorem mkSigmaCentralizer_surjective : Function.Surjective (mkSigmaCentralizer σ δ).hom :=
  mkFixedPoints_surjective _

/-- The `σ`-centralizer is of finite type if `G` is. -/
instance finiteType_sigmaCentralizer [Algebra.FiniteType R H] :
    Algebra.FiniteType R (sigmaCentralizer σ δ) :=
  .of_surjective (mkSigmaCentralizer σ δ).hom.toAlgHom (mkSigmaCentralizer_surjective σ δ)

/-- **The points of the algebraic `σ`-centralizer.** For every `R`-algebra `A`, the group
`sigmaCentralizer σ δ` has as `A`-points the `g ∈ G(A ⊗[R] S)` fixed by the inner twist of `σ` by
`δ`, that is, with `δ σ(g) = g δ`. -/
noncomputable def sigmaCentralizerPointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    WithConv (sigmaCentralizer σ δ →ₐ[R] A) ≃* ↥(fixedSubgroup (σ.innerTwist A δ)) :=
  ((fixedPointsMulEquiv (fun _ : Unit ↦ weilRestrictionInnerTwist σ δ) A).trans
    (.subgroupCongr iInf_const)).trans <|
      (tensorPointsMulEquiv R S H A : _ →* _).fixedSubgroupCongrOfInjective
        (MonoidHom.ext (tensorPointsMulEquiv_mapDomain_weilRestrictionInnerTwist σ δ A))
        (tensorPointsMulEquiv R S H A).injective
        fun y _ ↦ MonoidHom.mem_range.2 ((tensorPointsMulEquiv R S H A).surjective y)

/-- The identification `sigmaCentralizerPointsMulEquiv` is the inclusion into the Weil restriction,
followed by the identification of the points of the latter with `G(A ⊗[R] S)`. -/
@[simp]
theorem coe_sigmaCentralizerPointsMulEquiv {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (sigmaCentralizer σ δ →ₐ[R] A)) :
    (sigmaCentralizerPointsMulEquiv σ δ A x : WithConv (H →ₐ[R] A ⊗[R] S)) =
      tensorPointsMulEquiv R S H A (BialgHom.mapDomain (mkSigmaCentralizer σ δ).hom x) := by
  rw [sigmaCentralizerPointsMulEquiv, MulEquiv.trans_apply,
    MonoidHom.coe_fixedSubgroupCongrOfInjective_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, coe_fixedPointsMulEquiv, mkSigmaCentralizer,
    MonoidHom.coe_ofClass]

/-- The point of the `σ`-centralizer that corresponds to `g`, regarded as a point of the Weil
restriction, is the point that corresponds to `g` under the identification of the points of the Weil
restriction with `G(A ⊗[R] S)`. -/
theorem mapDomain_mkSigmaCentralizer_sigmaCentralizerPointsMulEquiv_symm {A : Type w} [CommRing A]
    [Algebra R A] (g : fixedSubgroup (σ.innerTwist A δ)) :
    BialgHom.mapDomain (mkSigmaCentralizer σ δ).hom
        ((sigmaCentralizerPointsMulEquiv σ δ A).symm g) =
      (tensorPointsMulEquiv R S H A).symm g := by
  rw [MulEquiv.eq_symm_apply, ← coe_sigmaCentralizerPointsMulEquiv, MulEquiv.apply_symm_apply]

/-- The identification `sigmaCentralizerPointsMulEquiv` is natural in the `R`-algebra `A`. -/
theorem mapValue_sigmaCentralizerPointsMulEquiv {A : Type v} {B : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (x : WithConv (sigmaCentralizer σ δ →ₐ[R] A)) :
    AlgHom.mapValue (map φ (.id R S))
        (sigmaCentralizerPointsMulEquiv σ δ A x : WithConv (H →ₐ[R] A ⊗[R] S)) =
      sigmaCentralizerPointsMulEquiv σ δ B (AlgHom.mapValue φ x) := by
  rw [coe_sigmaCentralizerPointsMulEquiv, coe_sigmaCentralizerPointsMulEquiv,
    ← tensorPointsMulEquiv_mapValue]
  exact congrArg _ (BialgHom.mapDomain_mapValue_apply _ _ _).symm

end Representability

end CommHopfAlgCat

end TauCeti
