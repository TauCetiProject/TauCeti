/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AlgebraicInnerTwist.Basic

/-!
# Points and automorphisms of an inner twist rigidified by an algebraic 1-cocycle

Let `1 → Lˣ → W → Gal(L/k) → 1` be an extension of groups, let `G` be an affine group over `k`, and
let `(G', ψ, b)` be a triple as in `TauCeti.AlgebraicInnerTwist`, with `b = (ν, x)`. For the Weil
group of an archimedean local field this is an extended pure inner twist of `G`.

The isomorphism `ψ` carries the twisted action `g ↦ x(w) σ(g) x(w)⁻¹` on `G(L)`, where `w ∈ W` maps
to `σ`, to the Galois action on `G'(L)`. So it identifies the stabilizer `J_b(k)` of `b` in `G(L)`
with `G'(k)`, if `L` is infinite and `k` is the fixed field of `Gal(L/k)`.

The automorphisms of `(G', ψ, b)` are the pairs `(f, g)` with `g ∈ J_b(k)`, where `f` is conjugation
by `ψ(g) ∈ G'(k)`. So every automorphism of `(G', ψ, b)` acts on `G'` by an inner automorphism of a
rational point, and fixes the isomorphism class of every representation of `G'(k)`.

## Main definitions

* `TauCeti.AlgebraicInnerTwist.autStabilizerEquiv`: the isomorphism `Aut (G', ψ, b) ≃* J_b(k)`.
* `TauCeti.AlgebraicInnerTwist.stabilizerEquiv`: the isomorphism `J_b(k) ≃* G'(k)` given by `ψ`.
* `TauCeti.AlgebraicInnerTwist.autEquiv`: the isomorphism `Aut (G', ψ, b) ≃* G'(k)`.

## Main results

* `TauCeti.AlgebraicInnerTwist.smul_mapOver_iso_hom`: the Galois action on `G'(L)` in terms of
  `G(L)`.
* `TauCeti.AlgebraicInnerTwist.aut_iso_hom_eq_innerConjugationIso_hom`: an automorphism acts on `G'`
  as conjugation by the corresponding element of `G'(k)`.

## Implementation notes

The development is adapted from `TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Automorphism`, in
particular from `TauCeti.PureInnerTwist.pointsEquiv_smul`, `TauCeti.PureInnerTwist.autEquiv` and
`TauCeti.PureInnerTwist.aut_iso_hom_eq_innerConjugationIso_hom`.

## References

* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §4.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §2.6.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicInnerTwist

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {W : Type*} [Group W]
  {S : GroupExtension Lˣ W (L ≃ₐ[k] L)} {H : _root_.CommHopfAlgCat.{u} k}
  (P : AlgebraicInnerTwist S H)

/-- The isomorphism `ψ` carries the twisted action `g ↦ x(w) σ(g) x(w)⁻¹` on `G(L)` to the Galois
action on `G'(L)`, where `w` maps to `σ`. -/
theorem smul_mapOver_iso_hom (w : W) (g : GaloisPoints k H L) :
    S.rightHom w • mapOver P.iso.hom g = mapOver P.iso.hom
      (P.cocycle.toCrossedCocycle w * S.rightHom w • g * (P.cocycle.toCrossedCocycle w)⁻¹) := by
  rw [smul_mapOver, P.scalarConj_iso, _root_.CommHopfAlgCat.ofHom_hom, mapOver_comp,
    mapOver_conjIso_hom]

/-- A point `g ∈ G(L)` stabilizes `b` exactly when `ψ(g)` is fixed by the Galois group, if `L` has
infinitely many units. -/
theorem mapOver_iso_hom_mem_fixedPoints_iff [Infinite Lˣ] {g : GaloisPoints k H L} :
    mapOver P.iso.hom g ∈ FixedPoints.subgroup (L ≃ₐ[k] L) (GaloisPoints k P.form L) ↔
      g ∈ MulAction.stabilizer (GaloisPoints k H L) P.cocycle := by
  have hinj : Function.Injective (mapOver P.iso.hom) :=
    Function.LeftInverse.injective (mapOver_inv_mapOver_hom P.iso)
  rw [FixedPoints.mem_subgroup, S.rightHom_surjective.forall, MulAction.mem_stabilizer_iff,
    ← AlgebraicCocycle.toCrossedCocycle_injective.eq_iff, CrossedCocycle.ext_iff]
  refine forall_congr' fun w ↦ ?_
  rw [smul_mapOver_iso_hom, hinj.eq_iff, mul_inv_eq_iff_eq_mul, eq_comm,
    AlgebraicCocycle.toCrossedCocycle_smul, CrossedCocycle.smul_apply, mul_inv_eq_iff_eq_mul]
  simp

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, the automorphism group
of `(G', ψ, b)` is the stabilizer `J_b(k)` of `b` in `G(L)`: the automorphism `(f, g)` corresponds
to `g`. -/
noncomputable def autStabilizerEquiv :
    Aut P ≃* MulAction.stabilizer (GaloisPoints k H L) P.cocycle where
  toFun e := ⟨Hom.point e.asIso.hom, Hom.smul_cocycle e.asIso.hom⟩
  invFun g := .of ((Groupoid.isoEquivHom P P).symm (homOfPoint g.val g.property))
  left_inv e := by
    ext1
    ext1
    exact hom_ext (homOfPoint_point (P := P) (Q := P) _ (Hom.smul_cocycle e.asIso.hom))
  right_inv g := by
    ext1
    exact homOfPoint_point ..
  map_mul' a b := by
    ext1
    simp only [Aut.mul_asIso, Iso.trans_hom, comp_point, Subgroup.coe_mul]

/-- The element of `J_b(k)` corresponding to an automorphism `(f, g)` is `g`. -/
@[simp]
theorem coe_autStabilizerEquiv_apply (e : Aut P) :
    (P.autStabilizerEquiv e : GaloisPoints k H L) = Hom.point e.asIso.hom :=
  (rfl)

/-- The automorphism `(f, g)` corresponding to an element `g` of `J_b(k)` has the point `g`. -/
@[simp]
theorem point_autStabilizerEquiv_symm
    (g : MulAction.stabilizer (GaloisPoints k H L) P.cocycle) :
    Hom.point (P.autStabilizerEquiv.symm g).asIso.hom = g := by
  rw [← coe_autStabilizerEquiv_apply, MulEquiv.apply_symm_apply]

variable [Infinite Lˣ]

/-- **The group `J_b(k)` is `G'(k)`**: if `L` has infinitely many units and `k` is the fixed field
of `Gal(L/k)`, for instance if `L/k` is a Galois extension of infinite fields, `ψ` restricts to an
isomorphism from the stabilizer of `b` in `G(L)` to `G'(k)`. -/
noncomputable def stabilizerEquiv :
    MulAction.stabilizer (GaloisPoints k H L) P.cocycle ≃* WithConv (P.form →ₐ[k] k) :=
  MulEquiv.trans (N := FixedPoints.subgroup (L ≃ₐ[k] L) (GaloisPoints k P.form L))
    { toFun g := ⟨mapOver P.iso.hom g, P.mapOver_iso_hom_mem_fixedPoints_iff.mpr g.property⟩
      invFun x := ⟨mapOver P.iso.inv x, P.mapOver_iso_hom_mem_fixedPoints_iff.mp <| by
        rw [mapOver_hom_mapOver_inv]
        exact x.property⟩
      left_inv g := Subtype.ext (mapOver_inv_mapOver_hom P.iso g)
      right_inv x := Subtype.ext (mapOver_hom_mapOver_inv P.iso x)
      map_mul' g h := Subtype.ext (map_mul (mapOver P.iso.hom) (g : GaloisPoints k H L) h) }
    (fixedPointsEquiv k P.form L).symm

/-- The rational point of `G'` corresponding to `g ∈ J_b(k)` is `ψ(g)`. -/
@[simp]
theorem ofRational_stabilizerEquiv
    (g : MulAction.stabilizer (GaloisPoints k H L) P.cocycle) :
    ofRational k P.form L (P.stabilizerEquiv g) = mapOver P.iso.hom g := by
  rw [stabilizerEquiv, MulEquiv.trans_apply, ofRational_fixedPointsEquiv_symm, MulEquiv.coe_mk,
    Equiv.coe_fn_mk]

/-- The element of `J_b(k)` corresponding to a rational point `x` of `G'` is `ψ⁻¹(x)`. -/
@[simp]
theorem coe_stabilizerEquiv_symm_apply (x : WithConv (P.form →ₐ[k] k)) :
    (P.stabilizerEquiv.symm x : GaloisPoints k H L) =
      mapOver P.iso.inv (ofRational k P.form L x) := by
  obtain ⟨g, rfl⟩ := P.stabilizerEquiv.surjective x
  rw [MulEquiv.symm_apply_apply, ofRational_stabilizerEquiv, mapOver_inv_mapOver_hom]

/-- If `L` has infinitely many units and `k` is the fixed field of `Gal(L/k)`, for instance if `L/k`
is a Galois extension of infinite fields, the automorphism group of `(G', ψ, b)` is the group
`G'(k)`: the automorphism `(f, g)` corresponds to `ψ(g)`. -/
noncomputable def autEquiv : Aut P ≃* WithConv (P.form →ₐ[k] k) :=
  P.autStabilizerEquiv.trans P.stabilizerEquiv

/-- The rational point of `G'` corresponding to an automorphism `(f, g)` is `ψ(g)`. -/
@[simp]
theorem ofRational_autEquiv (e : Aut P) :
    ofRational k P.form L (P.autEquiv e) = mapOver P.iso.hom (Hom.point e.asIso.hom) := by
  rw [autEquiv, MulEquiv.trans_apply, ofRational_stabilizerEquiv, coe_autStabilizerEquiv_apply]

/-- The automorphism `(f, g)` corresponding to a rational point `x` of `G'` has `g = ψ⁻¹(x)`. -/
@[simp]
theorem point_autEquiv_symm (x : WithConv (P.form →ₐ[k] k)) :
    Hom.point (P.autEquiv.symm x).asIso.hom = mapOver P.iso.inv (ofRational k P.form L x) := by
  obtain ⟨e, rfl⟩ := P.autEquiv.surjective x
  rw [MulEquiv.symm_apply_apply, ofRational_autEquiv, mapOver_inv_mapOver_hom]

/-- An automorphism `(f, g)` of `(G', ψ, b)` acts on `G'` as conjugation by the corresponding
element `ψ(g)` of `G'(k)`. -/
theorem aut_iso_hom_eq_innerConjugationIso_hom (e : Aut P) :
    (Hom.iso e.asIso.hom).hom = (P.form.innerConjugationIso (P.autEquiv e)).hom :=
  hom_eq_innerConjugationIso_hom_of_baseChangeMap_comp_eq (algebraMap k L).injective
    (P.ofRational_autEquiv e) (Hom.baseChangeMap_comp e.asIso.hom)

end TauCeti.AlgebraicInnerTwist
