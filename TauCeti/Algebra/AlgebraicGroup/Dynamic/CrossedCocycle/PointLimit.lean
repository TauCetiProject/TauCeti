/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.PointLimit
public import TauCeti.GroupTheory.CrossedCocycle.Coaction

/-!
# Limits of crossed cocycles as limits of points

Let a monoid `Q` act on an affine group `G = Spec H` over a commutative ring `k`, and let `Γ` be a
monoid with a homomorphism to `Q`. Suppose that `Spec A` represents the crossed cocycles of `Γ` with
values in `G`. The limit of a crossed cocycle `c` along a cocharacter `λ` of `G` is the limit of the
gauge transforms `λ(t) • c` as `t → 0`. This file compares it with a limit of points of `Spec A`.

The gauge action is a left action, and `G` acts on `Spec A` from the right by its inverse:
`c · g = g⁻¹ • c`. So the limit of `c` along `λ` corresponds to the limit of the point of `c` along
the opposite cocharacter `λ⁻¹`.

## Main results

* `CategoryTheory.Functor.CorepresentableBy.pointAct_homEquiv_symm_eq_iff_inv_smul_eq` and
  `CategoryTheory.Functor.CorepresentableBy.exists_pointAct_homEquiv_symm_eq_iff`: translates of
  points are gauge transforms of crossed cocycles.
* `CategoryTheory.Functor.CorepresentableBy.isCocharacterLimit_homEquiv_symm_iff`: limits of crossed
  cocycles are limits of points of the representing scheme, along the opposite cocharacter.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory WithConv TauCeti TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ComoduleAlgebra TauCeti.CrossedCocycle TauCeti.crossedCocycleFunctor

universe u v w

namespace CategoryTheory.Functor.CorepresentableBy

/-- The functor of points of the affine group `Spec K`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " K "]" => HopfAlgebra.pointsFunctor (R := k) (H := K)

/-- The action of `Q` on the points of `Spec H` is natural in the algebra of values. -/
local notation "natural[" ρ "]" =>
  fun _ _ f q x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) q x

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type v} [Monoid Q]
  {ρ : Q →* Aut H} {Γ : Type w} [Monoid Γ] {η : Γ →* Q} {A : CommAlgCat.{u} k}
  (e : (crossedCocycleFunctor 𝐏[k, H] (fun R ↦ (pointsAction ρ R).comp η)
    fun _ _ f γ x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) (η γ) x).CorepresentableBy A)
  {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

/-- The point of `d` is the image of the point of `c` under a change of the algebra of values if and
only if the values of `d` are the images of the values of `c`. -/
private theorem comp_homEquiv_symm_hom_eq_iff (f : S →ₐ[k] T)
    {c : CrossedCocycle ((pointsAction ρ S).comp η)}
    {d : CrossedCocycle ((pointsAction ρ T).comp η)} :
    f.comp ((e.homEquiv (Y := .of k S)).symm c).hom = ((e.homEquiv (Y := .of k T)).symm d).hom ↔
      ∀ γ, AlgHom.mapValue f (c γ) = d γ :=
  CommAlgCat.hom_ext_iff.symm.trans <|
    (e.homEquiv_symm_comp_eq_iff_forall_map_apply (CommAlgCat.ofHom f)).trans <|
      forall_congr' fun γ ↦
        Eq.congr_left (HopfAlgebra.pointsFunctor_map_eq_mapValue (CommAlgCat.ofHom f) (c γ))

/-- **Translates of points and gauge transforms.** The translate by `g` of the point of `c` is the
point of `d` if and only if the gauge transform of `c` by `g⁻¹` is `d`. -/
theorem pointAct_homEquiv_symm_eq_iff_inv_smul_eq
    {c d : CrossedCocycle ((pointsAction ρ S).comp η)} {g : WithConv (H →ₐ[k] S)} :
    letI := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
    ((e.homEquiv (Y := .of k S)).symm c).hom.pointAct g = ((e.homEquiv (Y := .of k S)).symm d).hom ↔
      g⁻¹ • c = d := by
  rw [NaturalAction.pointAct_toComoduleAlgebra]
  -- The component of the identity `𝟙 _` at `S` sends `g` to `g`, by definition.
  refine (Eq.congr_left (gaugeAction_act_homEquiv_symm (S := .of k S) 𝐏[k, H]
    (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e c g)).trans ?_
  exact CommAlgCat.hom_ext_iff.symm.trans (e.homEquiv (Y := .of k S)).symm.injective.eq_iff

/-- The point of `d` is a translate of the point of `c` if and only if `d` is a gauge transform of
`c`. -/
theorem exists_pointAct_homEquiv_symm_eq_iff
    {c d : CrossedCocycle ((pointsAction ρ S).comp η)} :
    letI := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
    (∃ g : WithConv (H →ₐ[k] S), ((e.homEquiv (Y := .of k S)).symm c).hom.pointAct g =
      ((e.homEquiv (Y := .of k S)).symm d).hom) ↔ ∃ g : WithConv (H →ₐ[k] S), g • c = d :=
  (Equiv.inv _).exists_congr fun _ ↦ e.pointAct_homEquiv_symm_eq_iff_inv_smul_eq

/-- **Limits of crossed cocycles and limits of points.** Let `Spec A` represent the crossed cocycles
of `Γ` with values in `Spec H`. The crossed cocycle `d` is the limit of `c` along the cocharacter
`λ` if and only if the point of `d` in `Spec A` is the limit of the point of `c` along the opposite
cocharacter: the group acts on `Spec A` from the right, by the inverse of the gauge action. -/
theorem isCocharacterLimit_homEquiv_symm_iff {l : H →ₐc[k] LaurentPolynomial k}
    {c d : CrossedCocycle ((pointsAction ρ S).comp η)} :
    letI := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
    l.oppositeCocharacter.IsCocharacterLimit
        ((e.homEquiv (Y := .of k S)).symm c).hom ((e.homEquiv (Y := .of k S)).symm d).hom ↔
      CrossedCocycle.IsCocharacterLimit l c d := by
  let := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
  let i : S →ₐ[k] LaurentPolynomial S := IsScalarTower.toAlgHom k S (LaurentPolynomial S)
  let ci : CrossedCocycle ((pointsAction ρ (LaurentPolynomial S)).comp η) :=
    c.map (AlgHom.mapValue i) fun γ x ↦ mapValue_pointsAction ρ i (η γ) x
  have hci : i.comp ((e.homEquiv (Y := .of k S)).symm c).hom =
      ((e.homEquiv (Y := .of k (LaurentPolynomial S))).symm ci).hom :=
    (comp_homEquiv_symm_hom_eq_iff e i).mpr fun γ ↦ (map_apply _ _ c γ).symm
  have hpoint : (i.comp ((e.homEquiv (Y := .of k S)).symm c).hom).pointAct
      (genericPoint S l.oppositeCocharacter) =
        ((e.homEquiv (Y := .of k (LaurentPolynomial S))).symm (genericPoint S l • ci)).hom := by
    rw [hci, genericPoint_oppositeCocharacter, pointAct_homEquiv_symm_eq_iff_inv_smul_eq, inv_inv]
  have hval (γ : Γ) : (genericPoint S l • ci) γ = genericPoint S l * constPoint S (c γ) *
      (pointsAction ρ (LaurentPolynomial S) (η γ) (genericPoint S l))⁻¹ := by
    rw [CrossedCocycle.smul_apply, map_apply, MonoidHom.comp_apply, constPoint_apply,
      AlgHom.mapValue_apply]
  rw [BialgHom.isCocharacterLimit_iff, isCocharacterLimit_iff_exists_crossedCocycle, hpoint]
  -- The families over the affine line are the points of `Spec A` with values in `S[X]`.
  have key (E : CrossedCocycle ((pointsAction ρ (Polynomial S)).comp η)) :
      ((Polynomial.toLaurentAlg.restrictScalars k).comp
          ((e.homEquiv (Y := .of k (Polynomial S))).symm E).hom =
            ((e.homEquiv (Y := .of k (LaurentPolynomial S))).symm (genericPoint S l • ci)).hom ∧
        ((Polynomial.aeval (0 : S)).restrictScalars k).comp
          ((e.homEquiv (Y := .of k (Polynomial S))).symm E).hom =
            ((e.homEquiv (Y := .of k S)).symm d).hom) ↔
      ∀ γ, ofPolyPoint S (E γ) = genericPoint S l * constPoint S (c γ) *
          (pointsAction ρ (LaurentPolynomial S) (η γ) (genericPoint S l))⁻¹ ∧
        evalZeroPoint S (E γ) = d γ := by
    refine (and_congr (comp_homEquiv_symm_hom_eq_iff e _)
      (comp_homEquiv_symm_hom_eq_iff e _)).trans ?_
    simp only [← forall_and, hval, ofPolyPoint_def, evalZeroPoint_def]
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨E, hE⟩ ↦ ⟨_, (key E).mpr hE⟩⟩
  obtain ⟨E, hE⟩ := (e.homEquiv (Y := .of k (Polynomial S))).symm.surjective (CommAlgCat.ofHom F)
  obtain rfl : F = ((e.homEquiv (Y := .of k (Polynomial S))).symm E).hom :=
    congrArg CommAlgCat.Hom.hom hE.symm
  exact ⟨E, (key E).mp hF⟩

end CategoryTheory.Functor.CorepresentableBy
