/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.Hopf.NormCentralizer

/-!
# The algebraic `σ`-centralizer of a point

Let `G = Spec H` be an affine group over a commutative ring `R`, let `σ` be an endomorphism of a
commutative `R`-algebra `S`, and let `δ ∈ G(S)`. The `σ`-centralizer of `δ` is the functor

`A ↦ {g ∈ G(A ⊗[R] S) | δ σ(g) = g δ}`

of commutative `R`-algebras `A`, where `σ` acts through `id ⊗ σ` and `δ` through the map from `S` to
`A ⊗[R] S`. Equivalently, `g` is fixed by the endomorphism `g ↦ δ σ(g) δ⁻¹` of `G(A ⊗[R] S)`, the
**inner twist** of `σ` by `δ`. We write the `σ`-centralizer as `fixedSubgroup (σ.innerTwist A δ)`.

If `S` is finite projective over `R`, then `A ↦ G(A ⊗[R] S)` is represented by the Weil restriction
of `G_S`. By the Yoneda lemma the inner twist is an endomorphism of this affine group, and its fixed
points form a closed subgroup. So the `σ`-centralizer is an affine group over `R`, of finite type if
`G` is.

## Main definitions and results

* `AlgHom.innerTwist`: the endomorphism `g ↦ δ σ(g) δ⁻¹` of `G(A ⊗[R] S)`.
* `AlgHom.mem_fixedSubgroup_innerTwist_iff`: its fixed points are the `g` with `δ σ(g) = g δ`.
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

section InnerTwist

variable {R S H : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring H]
  [HopfAlgebra R H]

/-- **The inner twist of `σ` by `δ`.** For a point `δ ∈ G(S)` this is the endomorphism
`g ↦ δ σ(g) δ⁻¹` of `G(A ⊗[R] S)`, where `σ` acts through `id ⊗ σ` and `δ` is regarded as a point of
`G(A ⊗[R] S)` through the map `S → A ⊗[R] S`. -/
noncomputable def _root_.AlgHom.innerTwist (σ : S →ₐ[R] S) (A : Type*) [CommSemiring A]
    [Algebra R A] (δ : WithConv (H →ₐ[R] S)) :
    WithConv (H →ₐ[R] A ⊗[R] S) →* WithConv (H →ₐ[R] A ⊗[R] S) :=
  (MulAut.conj (AlgHom.mapValue (includeRight : S →ₐ[R] A ⊗[R] S) δ) : _ →* _).comp
    (AlgHom.mapValue (map (.id R A) σ))

variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- The inner twist is the composite of `σ` with the conjugation by `δ`. -/
theorem _root_.AlgHom.innerTwist_def (σ : S →ₐ[R] S) (δ : WithConv (H →ₐ[R] S)) :
    σ.innerTwist A δ = (MulAut.conj (AlgHom.mapValue (includeRight : S →ₐ[R] A ⊗[R] S) δ) :
      _ →* _).comp (AlgHom.mapValue (map (.id R A) σ)) := (rfl)

/-- The inner twist of `σ` by `δ` sends `g` to `δ σ(g) δ⁻¹`. -/
theorem _root_.AlgHom.innerTwist_apply (σ : S →ₐ[R] S) (δ : WithConv (H →ₐ[R] S))
    (x : WithConv (H →ₐ[R] A ⊗[R] S)) :
    σ.innerTwist A δ x = AlgHom.mapValue (includeRight : S →ₐ[R] A ⊗[R] S) δ *
      AlgHom.mapValue (map (.id R A) σ) x *
        (AlgHom.mapValue (includeRight : S →ₐ[R] A ⊗[R] S) δ)⁻¹ := (rfl)

/-- A point `g` is fixed by the inner twist of `σ` by `δ` if and only if `δ σ(g) = g δ`. -/
theorem _root_.AlgHom.mem_fixedSubgroup_innerTwist_iff {σ : S →ₐ[R] S} {δ : WithConv (H →ₐ[R] S)}
    {x : WithConv (H →ₐ[R] A ⊗[R] S)} :
    x ∈ fixedSubgroup (σ.innerTwist A δ) ↔
      AlgHom.mapValue (includeRight : S →ₐ[R] A ⊗[R] S) δ * AlgHom.mapValue (map (.id R A) σ) x =
        x * AlgHom.mapValue (includeRight : S →ₐ[R] A ⊗[R] S) δ :=
  MonoidHom.mem_fixedSubgroup_conj_comp_iff_mul_eq_mul _ _ _

variable {B S' : Type*} [CommSemiring B] [Algebra R B] [CommSemiring S'] [Algebra R S']

/-- The inner twist is functorial: a map `φ : A → B` and a map `ψ : S → S'` with `ψ σ = σ' ψ`
intertwine the inner twist of `σ` by `δ` with the inner twist of `σ'` by the image of `δ`. -/
theorem _root_.AlgHom.mapValue_map_comp_innerTwist (φ : A →ₐ[R] B) {ψ : S →ₐ[R] S'}
    {σ : S →ₐ[R] S} {σ' : S' →ₐ[R] S'} (hψ : ψ.comp σ = σ'.comp ψ) (δ : WithConv (H →ₐ[R] S)) :
    (AlgHom.mapValue (H := H) (map φ ψ)).comp (σ.innerTwist A δ) =
      (σ'.innerTwist B (AlgHom.mapValue ψ δ)).comp (AlgHom.mapValue (map φ ψ)) := by
  rw [AlgHom.innerTwist_def, AlgHom.innerTwist_def, AlgHom.mapValue_map_comp_conj_comp φ hψ]

/-- The inner twist of `σ` by `δ` is natural in the coefficient algebra `A`. -/
theorem _root_.AlgHom.mapValue_map_id_comp_innerTwist (φ : A →ₐ[R] B) (σ : S →ₐ[R] S)
    (δ : WithConv (H →ₐ[R] S)) :
    (AlgHom.mapValue (H := H) (map φ (.id R S))).comp (σ.innerTwist A δ) =
      (σ.innerTwist B δ).comp (AlgHom.mapValue (map φ (.id R S))) := by
  rw [AlgHom.innerTwist_def, AlgHom.innerTwist_def, AlgHom.mapValue_map_id_comp_conj_comp]

end InnerTwist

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

/-- The endomorphism of the Weil restriction of `G_S` that induces the inner twist of `σ` by `δ` on
points (`tensorPointsMulEquiv_mapDomain_weilRestrictionInnerTwist`). -/
noncomputable def weilRestrictionInnerTwist :
    _root_.CommHopfAlgCat.of R (WeilRestriction R S (S ⊗[R] H)) ⟶
      _root_.CommHopfAlgCat.of R (WeilRestriction R S (S ⊗[R] H)) :=
  homOfPointsMap
    { app A := GrpCat.ofHom (pointsInnerTwist σ δ A)
      naturality _ _ φ :=
        GrpCat.hom_ext <| MonoidHom.ext fun x ↦ (mapValue_pointsInnerTwist σ δ φ.hom x).symm }

/-- On the points `G(A ⊗[R] S)` of the Weil restriction over `A`, the endomorphism
`weilRestrictionInnerTwist σ δ` is the inner twist of `σ` by `δ`. -/
theorem tensorPointsMulEquiv_mapDomain_weilRestrictionInnerTwist (A : Type w) [CommRing A]
    [Algebra R A] (x : WithConv (WeilRestriction R S (S ⊗[R] H) →ₐ[R] A)) :
    tensorPointsMulEquiv R S H A
        (BialgHom.mapDomain (weilRestrictionInnerTwist σ δ).hom x) =
      σ.innerTwist A δ (tensorPointsMulEquiv R S H A x) := by
  rw [← tensorPointsMulEquiv_pointsInnerTwist]
  congr 1
  refine (mapPointsFunctor_homOfPointsMap_app (H := .of R (WeilRestriction R S (S ⊗[R] H)))
    (K := .of R (WeilRestriction R S (S ⊗[R] H))) _ (CommAlgCat.of R A) x).trans ?_
  refine (mapValue_pointsInnerTwist σ δ x.ofConv _).trans (congrArg _ ?_)
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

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
theorem coe_sigmaCentralizerPointsMulEquiv {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (sigmaCentralizer σ δ →ₐ[R] A)) :
    (sigmaCentralizerPointsMulEquiv σ δ A x : WithConv (H →ₐ[R] A ⊗[R] S)) =
      tensorPointsMulEquiv R S H A (BialgHom.mapDomain (mkSigmaCentralizer σ δ).hom x) := by
  rw [sigmaCentralizerPointsMulEquiv, MulEquiv.trans_apply,
    MonoidHom.coe_fixedSubgroupCongrOfInjective_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, coe_fixedPointsMulEquiv, mkSigmaCentralizer,
    MonoidHom.coe_ofClass]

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
