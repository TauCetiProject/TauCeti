/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Twist

/-!
# Points and automorphisms of a pure inner twist

Let `(G', ψ, z)` be a pure inner twist, split by a field extension `L/k`, of an affine group `G`
over `k`. The isomorphism `ψ` identifies `G'(L)` with `G(L)`, and carries the Galois action on
`G'(L)` to the twisted action `σ ⋆ g = z(σ) σ(g) z(σ)⁻¹` on `G(L)`. In other words, `G'(L)` is the
twist of `G(L)` by `z`.

An automorphism `(f, g)` of `(G', ψ, z)` is given by an element `g` fixed by the twisted action,
and `f` is conjugation by `ψ(g)`. If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is
Galois, such a `g` amounts to the element `ψ(g)` of `G'(k)`. So the automorphism group of a pure
inner twist is then `G'(k)`, acting on `G'` by inner automorphisms. For a bare inner twist `(G', ψ)`
the automorphisms are instead conjugations by rational points of the adjoint group, which can
permute the representations of `G'(k)`.

## Main definitions

* `TauCeti.PureInnerTwist.pointsContinuousEquiv`: the continuous equivalence on points.
* `TauCeti.PureInnerTwist.pointsEquiv`: the isomorphism `₍z₎G(L) ≃* G'(L)` given by `ψ`.
* `TauCeti.PureInnerTwist.autEquiv`: the isomorphism `Aut (G', ψ, z) ≃* G'(k)`.

## Main results

* `TauCeti.PureInnerTwist.pointsEquiv_smul`: `ψ` is equivariant for the twisted action.
* `TauCeti.PureInnerTwist.aut_iso_hom_eq_innerConjugationIso_hom`: an automorphism acts on `G'` as
  conjugation by the corresponding element of `G'(k)`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), Fact 5.1.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.3.
-/

public section

open CategoryTheory

namespace TauCeti.PureInnerTwist

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {L : Type u} [Field L]
  [Algebra k L] (P : PureInnerTwist H L)

/-- The isomorphism `ψ : G(L) ≃* G'(L)` of a pure inner twist `(G', ψ, z)`, with source the twist of
`G(L)` by `z`. It commutes with the Galois actions, see
`TauCeti.PureInnerTwist.pointsEquiv_smul`. -/
noncomputable def pointsEquiv : NonabelianH1.Twist P.cocycle ≃* GaloisPoints k P.form L :=
  (NonabelianH1.Twist.continuousMulEquiv P.cocycle).toMulEquiv.trans <|
    (mapOver P.iso.hom).toMulEquiv (mapOver P.iso.inv)
      (MonoidHom.ext fun _ ↦ by
        rw [MonoidHom.comp_apply, mapOver_inv_mapOver_hom, MonoidHom.id_apply])
      (MonoidHom.ext fun _ ↦ by
        rw [MonoidHom.comp_apply, mapOver_hom_mapOver_inv, MonoidHom.id_apply])

/-- The isomorphism `G(L) ≃* G'(L)` is `ψ` on points. -/
theorem pointsEquiv_apply (g : NonabelianH1.Twist P.cocycle) :
    P.pointsEquiv g = mapOver P.iso.hom g.toOriginal := by
  rw [pointsEquiv, MulEquiv.trans_apply, MonoidHom.toMulEquiv_apply,
    ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.coe_toMulEquiv,
    NonabelianH1.Twist.coe_continuousMulEquiv]

/-- The inverse `G'(L) ≃* G(L)` is `ψ⁻¹` on points. -/
@[simp]
theorem toOriginal_pointsEquiv_symm (h : GaloisPoints k P.form L) :
    (P.pointsEquiv.symm h).toOriginal = mapOver P.iso.inv h := by
  obtain ⟨g, rfl⟩ := P.pointsEquiv.surjective h
  rw [MulEquiv.symm_apply_apply, pointsEquiv_apply, mapOver_inv_mapOver_hom]

/-- The isomorphism `ψ` carries the twisted Galois action `σ ⋆ g = z(σ) σ(g) z(σ)⁻¹` on `G(L)` to
the Galois action on `G'(L)`. -/
@[simp]
theorem pointsEquiv_smul (σ : L ≃ₐ[k] L) (g : NonabelianH1.Twist P.cocycle) :
    P.pointsEquiv (σ • g) = σ • P.pointsEquiv g := by
  rw [pointsEquiv_apply, pointsEquiv_apply, smul_mapOver, P.scalarConj_iso,
    _root_.CommHopfAlgCat.ofHom_hom, mapOver_comp, mapOver_conjIso_hom,
    NonabelianH1.Twist.toOriginal_smul]

/-- The equivariant identification of the twisted points with the points of the inner form. -/
noncomputable def pointsContinuousEquiv :
    NonabelianH1.Twist P.cocycle ≃ₜ* GaloisPoints k P.form L where
  toMulEquiv := P.pointsEquiv
  continuous_toFun := by
    refine (continuous_of_discreteTopology (f := mapOver P.iso.hom)).comp
      NonabelianH1.Twist.continuous_toOriginal |>.congr fun x ↦ ?_
    exact (P.pointsEquiv_apply x).symm
  continuous_invFun := continuous_of_discreteTopology

/-- The bundled equivalence acts by the original map on points. -/
@[simp]
theorem pointsContinuousEquiv_apply (x : NonabelianH1.Twist P.cocycle) :
    P.pointsContinuousEquiv x = P.pointsEquiv x :=
  (rfl)

/-- The inverse bundled equivalence acts by the inverse point map. -/
@[simp]
theorem pointsContinuousEquiv_symm_apply (x : GaloisPoints k P.form L) :
    P.pointsContinuousEquiv.symm x = P.pointsEquiv.symm x :=
  (rfl)

/-- The inverse `ψ⁻¹ : G'(L) → G(L)` carries the Galois action on `G'(L)` to the twisted Galois
action `σ ⋆ g = z(σ) σ(g) z(σ)⁻¹` on `G(L)`. -/
-- Leave this expansion out of simp, since it introduces two extra cocycle factors.
theorem mapOver_iso_inv_smul (σ : L ≃ₐ[k] L) (x : GaloisPoints k P.form L) :
    mapOver P.iso.inv (σ • x) =
      P.cocycle σ * σ • mapOver P.iso.inv x * (P.cocycle σ)⁻¹ := by
  have h : P.pointsEquiv.symm (σ • x) = σ • P.pointsEquiv.symm x := by
    rw [MulEquiv.symm_apply_eq, pointsEquiv_smul, MulEquiv.apply_symm_apply]
  simpa only [NonabelianH1.Twist.toOriginal_smul, toOriginal_pointsEquiv_symm] using
    congrArg NonabelianH1.Twist.toOriginal h

/-- The points `g` of the automorphisms `(f, g)` of `(G', ψ, z)` are those fixed by the twisted
Galois action, that is, those for which `ψ(g)` is fixed by the Galois group. -/
private theorem cocycle_eq_iff (g : GaloisPoints k H L) :
    (∀ σ : L ≃ₐ[k] L, P.cocycle σ = g * P.cocycle σ * (σ • g)⁻¹) ↔
      mapOver P.iso.hom g ∈ FixedPoints.subgroup (L ≃ₐ[k] L) (GaloisPoints k P.form L) := by
  rw [FixedPoints.mem_subgroup]
  refine forall_congr' fun σ ↦ ?_
  have h := P.pointsEquiv_smul σ (.ofOriginal g)
  rw [pointsEquiv_apply _ (.ofOriginal g), NonabelianH1.Twist.toOriginal_ofOriginal] at h
  rw [← h, eq_mul_inv_iff_mul_eq, ← NonabelianH1.Twist.smul_eq_self_iff (x := .ofOriginal g),
    ← P.pointsEquiv.injective.eq_iff, pointsEquiv_apply _ (.ofOriginal g)]

section Galois

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- The automorphisms `(f, g)` of `(G', ψ, z)` correspond to the Galois-fixed points `ψ(g)` of
`G'(L)`. -/
private noncomputable def autEquivFixedPoints :
    Aut P ≃* FixedPoints.subgroup (L ≃ₐ[k] L) (GaloisPoints k P.form L) where
  toFun e := ⟨mapOver P.iso.hom (Hom.point e.asIso.hom),
    (P.cocycle_eq_iff _).mp (Hom.cocycle_eq e.asIso.hom)⟩
  invFun x := .of ((Groupoid.isoEquivHom P P).symm (homOfPoint (mapOver P.iso.inv x.val)
    ((P.cocycle_eq_iff _).mpr (by
      rw [mapOver_hom_mapOver_inv]
      exact x.property))))
  left_inv e := by
    ext
    simp only [Groupoid.isoEquivHom_symm_apply_hom, homOfPoint_point, mapOver_inv_mapOver_hom]
  right_inv x := by
    ext1
    simp only [Groupoid.isoEquivHom_symm_apply_hom, homOfPoint_point, mapOver_hom_mapOver_inv]
  map_mul' a b := by
    ext1
    simp only [Aut.mul_asIso, Iso.trans_hom, comp_point, map_mul, Subgroup.coe_mul]

@[simp]
private theorem coe_autEquivFixedPoints_apply (e : Aut P) :
    (P.autEquivFixedPoints e : GaloisPoints k P.form L) =
      mapOver P.iso.hom (Hom.point e.asIso.hom) :=
  (rfl)

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, the automorphism group
of a pure inner twist `(G', ψ, z)` is the group `G'(k)`: the automorphism `(f, g)` corresponds to
`ψ(g)`. -/
noncomputable def autEquiv : Aut P ≃* WithConv (P.form →ₐ[k] k) :=
  P.autEquivFixedPoints.trans (fixedPointsEquiv k P.form L).symm

/-- The rational point of `G'` corresponding to an automorphism `(f, g)` of `(G', ψ, z)` is
`ψ(g)`. -/
@[simp]
theorem ofRational_autEquiv (e : Aut P) :
    ofRational k P.form L (P.autEquiv e) = mapOver P.iso.hom (Hom.point e.asIso.hom) := by
  rw [autEquiv, MulEquiv.trans_apply, ofRational_fixedPointsEquiv_symm,
    coe_autEquivFixedPoints_apply]

/-- The automorphism `(f, g)` of `(G', ψ, z)` corresponding to a rational point `x` of `G'` has
`g = ψ⁻¹(x)`. -/
@[simp]
theorem point_autEquiv_symm (x : WithConv (P.form →ₐ[k] k)) :
    Hom.point (P.autEquiv.symm x).asIso.hom = mapOver P.iso.inv (ofRational k P.form L x) := by
  obtain ⟨e, rfl⟩ := P.autEquiv.surjective x
  rw [MulEquiv.symm_apply_apply, ofRational_autEquiv, mapOver_inv_mapOver_hom]

/-- An automorphism `(f, g)` of a pure inner twist `(G', ψ, z)` acts on `G'` as conjugation by the
corresponding element `ψ(g)` of `G'(k)`. -/
theorem aut_iso_hom_eq_innerConjugationIso_hom (e : Aut P) :
    (Hom.iso e.asIso.hom).hom = (P.form.innerConjugationIso (P.autEquiv e)).hom := by
  apply baseChangeMap_injective_hom (K := L) (algebraMap k L).injective
  rw [← conjIso_ofRational, ofRational_autEquiv, ← cancel_mono P.iso.hom,
    conjIso_mapOver_hom_comp]
  exact Hom.baseChangeMap_comp e.asIso.hom

end Galois

end TauCeti.PureInnerTwist
