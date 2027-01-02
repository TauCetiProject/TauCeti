/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Form
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.BaseChange

/-!
# Conjugation by a point over an extension

Let `G` be an affine group over a commutative ring `k` and let `L` be a commutative `k`-algebra. A
point `g ∈ G(L)` defines the inner automorphism `Ad(g) : x ↦ g x g⁻¹` of the extended group `G_L`.
This file constructs the corresponding automorphism of the coordinate Hopf algebra `L ⊗[k] O(G)` and
records how it depends on `g`: it is contravariant for composition, `σ ∈ Gal(L/k)` carries `Ad(g)`
to `Ad(σ g)`, a homomorphism `f` of affine groups over `L` satisfies `f ∘ Ad(g) = Ad(f(g)) ∘ f`,
and for a rational point `Ad(g)` is the extension of scalars of conjugation over `k`.

## Main definitions

* `TauCeti.GaloisPoints.conjIso`: the coordinate automorphism of `G_L` of `Ad(g)`.
* `TauCeti.GaloisPoints.mapOver`: the homomorphism `G(L) → G'(L)` of a homomorphism `G_L → G'_L`,
  which need not be defined over `k`.
* `TauCeti.GaloisPoints.mapOverEquiv`: the isomorphism `G(L) ≃* G'(L)` of an isomorphism
  `G_L ≅ G'_L`.

## Main results

* `TauCeti.GaloisPoints.scalarConj_conjIso`: Galois conjugates of inner automorphisms.
* `TauCeti.GaloisPoints.conjIso_eq_refl_iff`: `Ad(g)` is trivial exactly when `g` is central.
* `TauCeti.GaloisPoints.smul_mapOver`: Galois conjugates of the map on points.
* `TauCeti.GaloisPoints.conjIso_mapOver_hom_comp`: compatibility with homomorphisms over `L`.
* `TauCeti.GaloisPoints.smul_mapOver_hom` and `TauCeti.GaloisPoints.mapOver_inv_smul`: if
  `ψ : G_L ≅ G'_L` satisfies `σ(ψ) = ψ ∘ Ad(g)`, then `ψ` carries `x ↦ g σ(x) g⁻¹` on `G(L)` to the
  action of `σ` on `G'(L)`, and `ψ⁻¹` carries the action back.
* `TauCeti.GaloisPoints.smul_mapOver_hom_eq_self_iff`: under the same relation, `ψ(x)` is fixed by
  `σ` exactly when `x g σ(x)⁻¹ = g`.
* `TauCeti.GaloisPoints.scalarConj_hom_eq_iff`: this relation for `ψ` in terms of `ψ⁻¹`.
* `TauCeti.GaloisPoints.scalarConj_trans_mapIso`: this relation for the composite of `ψ` with an
  isomorphism over `k`.
* `TauCeti.GaloisPoints.scalarConj_refl_hom_of_conjIso_eq_refl`,
  `TauCeti.GaloisPoints.scalarConj_refl_hom_of_isCentralPoint`: the identity satisfies this relation
  if `Ad(g)` is trivial, in particular for a central point `g`.
* `TauCeti.GaloisPoints.scalarConj_eq_self_of_comp_eq`: a homomorphism `F` over `L` with
  `F ∘ ψ₁ = ψ₂ ∘ Ad(g)` is fixed by `σ` if `σ(ψᵢ) = ψᵢ ∘ Ad(zᵢ)` and `z₂ = g z₁ σ(g)⁻¹`.
* `TauCeti.GaloisPoints.conjIso_ofRational`: conjugation by a rational point.
* `TauCeti.GaloisPoints.baseChangeMap_refl_hom_comp`,
  `TauCeti.GaloisPoints.baseChangeMap_trans_hom_comp` and
  `TauCeti.GaloisPoints.baseChangeMap_symm_hom_comp`: the pairs `(f, g)` of an isomorphism `f` over
  `k` and a point `g` with `f ∘ ψ₁ = ψ₂ ∘ Ad(g)` are closed under composition and inverses.
* `TauCeti.GaloisPoints.iso_eq_of_baseChangeMap_hom_comp_eq`: in such a pair, `g` determines `f`.
* `TauCeti.GaloisPoints.hom_eq_innerConjugationIso_hom_of_baseChangeMap_comp_eq`: for `ψ₁ = ψ₂`, the
  automorphism `f` is conjugation by the rational point `ψ₁(g)`.
* `TauCeti.GaloisPoints.mem_range_innerAut_iff` and `TauCeti.GaloisPoints.smul_mem_range_innerAut`:
  the group of the automorphisms `Ad(g)` with `g ∈ G(L)`, and its stability under the scalar
  automorphisms.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct TauCeti.CommHopfAlgCat

namespace TauCeti.GaloisPoints

universe u

open TauCeti.CommHopfAlgCat

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {H H' : _root_.CommHopfAlgCat.{u} k}

/-- The automorphism of the coordinate Hopf algebra of `G_L` given by the inner automorphism
`x ↦ g x g⁻¹` of `G_L`, for a point `g ∈ G(L)`. -/
noncomputable def conjIso (g : GaloisPoints k H L) :
    baseChange (K := L) H ≅ baseChange (K := L) H :=
  (baseChange (K := L) H).innerConjugationIso (baseChangeEquiv k L H g)

/-- The automorphism `Ad(g)` of `G_L` is the inner automorphism of the point of `G_L` that `g`
defines. -/
theorem conjIso_def (g : GaloisPoints k H L) :
    conjIso g = (baseChange (K := L) H).innerConjugationIso (baseChangeEquiv k L H g) :=
  (rfl)

/-- Conjugation by the identity is the identity. -/
@[simp]
theorem conjIso_one : conjIso (1 : GaloisPoints k H L) = Iso.refl _ := by
  rw [conjIso, map_one, CommHopfAlgCat.innerConjugationIso_one]

/-- Pullback of coordinates reverses composition: the coordinate map of `Ad(gh)` is the one of
`Ad(g)` followed by the one of `Ad(h)`. -/
@[simp]
theorem conjIso_mul (g h : GaloisPoints k H L) : conjIso (g * h) = conjIso g ≪≫ conjIso h := by
  rw [conjIso, conjIso, conjIso, map_mul, CommHopfAlgCat.innerConjugationIso_mul]

/-- Conjugation by the inverse is the inverse. -/
@[simp]
theorem conjIso_inv (g : GaloisPoints k H L) : conjIso g⁻¹ = (conjIso g).symm := by
  rw [conjIso, conjIso, map_inv, CommHopfAlgCat.innerConjugationIso_inv_point]

/-- The extension to `G_L` of `σ g` takes the value at `σ x` that `σ` gives to the value of the
extension of `g` at `x`. -/
theorem baseChangeEquiv_smul_apply_smul (σ : L ≃ₐ[k] L) (g : GaloisPoints k H L) (x : L ⊗[k] H) :
    (baseChangeEquiv k L H (σ • g)).ofConv (σ • x) = σ ((baseChangeEquiv k L H g).ofConv x) := by
  rw [baseChangeEquiv_apply, baseChangeEquiv_apply, equiv_symm_smul]
  exact σ.baseChangePointsMulEquiv_mapValue_smul (fun _ ↦ rfl) _ x

/-- Scalar conjugation of the extension of `g` to `G_L` is the extension of `σ g`. -/
@[simp]
theorem toPointsAut_standard_baseChangeEquiv (σ : L ≃ₐ[k] L) (g : GaloisPoints k H L) :
    (SemilinearAut.standard H σ).toPointsAut (baseChangeEquiv k L H g) =
      baseChangeEquiv k L H (σ • g) := by
  apply WithConv.ext
  apply (AlgHom.liftEquiv k L H _).symm.injective
  ext a
  simp only [AlgHom.liftEquiv_symm_apply, SemilinearAut.toPointsAut_standard_one_tmul,
    baseChangeEquiv_apply_tmul, equiv_symm_smul_apply, one_mul]

/-- The Galois conjugate of `Ad(g)` by `σ` is `Ad(σ g)`. -/
@[simp]
theorem scalarConj_conjIso (σ : L ≃ₐ[k] L) (g : GaloisPoints k H L) :
    (conjIso g).hom.hom.scalarConj σ = (conjIso (σ • g)).hom.hom := by
  have hid : (_root_.CommHopfAlgCat.Hom.hom (𝟙 (baseChange (K := L) H))).scalarConj σ =
      _root_.CommHopfAlgCat.Hom.hom (𝟙 (baseChange (K := L) H)) := by
    rw [hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id]
  have h := scalarConj_innerConjugation σ (baseChangeEquiv k L H g) (𝟙 (baseChange (K := L) H))
  rw [Category.comp_id, toPointsAut_standard_baseChangeEquiv, hid,
    _root_.CommHopfAlgCat.ofHom_hom, Category.comp_id] at h
  rw [conjIso, conjIso, h]

/-- Conjugation by a point `g ∈ G(L)` is trivial exactly when `g` is central, that is, when it
commutes with the points of `G_L` over every `L`-algebra. -/
theorem conjIso_eq_refl_iff {g : GaloisPoints k H L} :
    conjIso g = Iso.refl _ ↔ HopfAlgebra.IsCentralPoint (baseChangeEquiv k L H g) := by
  rw [conjIso_def, CommHopfAlgCat.innerConjugationIso_eq_refl_iff]

open _root_.CommHopfAlgCat (ofHom hom_ofHom) in
/-- For an isomorphism in coordinates, the automorphism at `σ` is conjugation by `g` exactly
when the splitting isomorphism has Galois conjugate `ψ ∘ Ad(g)`. -/
-- Both directions are used in the composition proof, with no preferred normal form.
theorem inv_comp_scalarConj_eq_conjIso_iff {σ : L ≃ₐ[k] L}
    {e : baseChange (K := L) H' ≅ baseChange (K := L) H} {g : GaloisPoints k H L} :
    e.inv ≫ ofHom (e.hom.hom.scalarConj σ) = (conjIso g).hom ↔
      e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom := by
  rw [Iso.inv_comp_eq, _root_.CommHopfAlgCat.hom_ext_iff, hom_ofHom]

/-- In a commutative affine group, conjugation is trivial. -/
theorem conjIso_of_isCocomm [Coalgebra.IsCocomm k H] (g : GaloisPoints k H L) :
    conjIso g = Iso.refl _ := by
  apply Iso.ext
  rw [conjIso, Iso.refl_hom, ← Category.comp_id (Iso.hom _),
    ← _root_.CommHopfAlgCat.smul_hom_def]
  exact _root_.CommHopfAlgCat.smul_hom_of_isCocomm _ _

/-- The homomorphism `G(L) → G'(L)` of a homomorphism `G_L → G'_L` of affine groups over `L`, given
by its coordinate map. For a homomorphism defined over `k` it is `TauCeti.GaloisPoints.map`; in
general it does not commute with the Galois actions, see `TauCeti.GaloisPoints.smul_mapOver`. -/
noncomputable def mapOver (f : baseChange (K := L) H' ⟶ baseChange (K := L) H) :
    GaloisPoints k H L →* GaloisPoints k H' L :=
  (baseChangeEquiv k L H').symm.toMonoidHom.comp <|
    (BialgHom.mapDomain f.hom).comp (baseChangeEquiv k L H).toMonoidHom

/-- On the points of the extended groups, `mapOver f` is precomposition with the coordinate map
of `f`. -/
@[simp]
theorem baseChangeEquiv_mapOver (f : baseChange (K := L) H' ⟶ baseChange (K := L) H)
    (g : GaloisPoints k H L) :
    baseChangeEquiv k L H' (mapOver f g) = BialgHom.mapDomain f.hom (baseChangeEquiv k L H g) := by
  simp only [mapOver, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulEquiv.apply_symm_apply]

/-- The values of the image of a point under a homomorphism over `L`. -/
@[simp]
theorem equiv_symm_mapOver_apply (f : baseChange (K := L) H' ⟶ baseChange (K := L) H)
    (g : GaloisPoints k H L) (a : H') :
    ((equiv k H' L).symm (mapOver f g)).ofConv a =
      (baseChangeEquiv k L H g).ofConv (f.hom (1 ⊗ₜ a)) := by
  rw [← BialgHom.mapDomain_apply_apply, ← baseChangeEquiv_mapOver,
    ← equiv_symm_baseChangeEquiv_symm_apply, MulEquiv.symm_apply_apply]

/-- The identity of `G_L` is the identity on points. -/
@[simp]
theorem mapOver_id : mapOver (𝟙 (baseChange (K := L) H)) = MonoidHom.id (GaloisPoints k H L) := by
  ext g a
  simp

/-- The map on points of a composite of homomorphisms over `L`. -/
@[simp]
theorem mapOver_comp {H'' : _root_.CommHopfAlgCat.{u} k}
    (f : baseChange (K := L) H'' ⟶ baseChange (K := L) H')
    (f' : baseChange (K := L) H' ⟶ baseChange (K := L) H) (g : GaloisPoints k H L) :
    mapOver (f ≫ f') g = mapOver f (mapOver f' g) := by
  apply (baseChangeEquiv k L H'').injective
  rw [baseChangeEquiv_mapOver, baseChangeEquiv_mapOver, baseChangeEquiv_mapOver,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- The map on points of an isomorphism over `L` is a left inverse of the one of its inverse. -/
@[simp]
theorem mapOver_hom_mapOver_inv (e : baseChange (K := L) H' ≅ baseChange (K := L) H)
    (g : GaloisPoints k H' L) : mapOver e.hom (mapOver e.inv g) = g := by
  rw [← mapOver_comp, Iso.hom_inv_id, mapOver_id, MonoidHom.id_apply]

/-- The map on points of an isomorphism over `L` is a right inverse of the one of its inverse. -/
@[simp]
theorem mapOver_inv_mapOver_hom (e : baseChange (K := L) H' ≅ baseChange (K := L) H)
    (g : GaloisPoints k H L) : mapOver e.inv (mapOver e.hom g) = g :=
  mapOver_hom_mapOver_inv e.symm g

/-- The isomorphism `G(L) ≃* G'(L)` of an isomorphism `G_L ≅ G'_L` of affine groups over `L`, given
by its coordinate map. It is `BialgEquiv.formPointsMulEquiv` for points with values in `L`. -/
noncomputable def mapOverEquiv (e : baseChange (K := L) H' ≅ baseChange (K := L) H) :
    GaloisPoints k H L ≃* GaloisPoints k H' L :=
  (equiv k H L).symm.trans <|
    ((_root_.CommHopfAlgCat.ofIso e).symm.formPointsMulEquiv L).trans (equiv k H' L)

/-- The isomorphism `mapOverEquiv e` is `BialgEquiv.formPointsMulEquiv` on algebra homomorphisms. -/
theorem mapOverEquiv_def (e : baseChange (K := L) H' ≅ baseChange (K := L) H) :
    mapOverEquiv e = (equiv k H L).symm.trans
      (((_root_.CommHopfAlgCat.ofIso e).symm.formPointsMulEquiv L).trans (equiv k H' L)) :=
  (rfl)

@[simp]
theorem mapOverEquiv_apply (e : baseChange (K := L) H' ≅ baseChange (K := L) H)
    (g : GaloisPoints k H L) : mapOverEquiv e g = mapOver e.hom g := by
  apply (equiv k H' L).symm.injective
  ext a
  rw [equiv_symm_mapOver_apply, ← _root_.CommHopfAlgCat.ofIso_apply]
  simp [mapOverEquiv, baseChangeEquiv_apply]

@[simp]
theorem mapOverEquiv_symm (e : baseChange (K := L) H' ≅ baseChange (K := L) H) :
    (mapOverEquiv e).symm = mapOverEquiv e.symm := by
  ext g : 1
  rw [MulEquiv.symm_apply_eq, mapOverEquiv_apply, mapOverEquiv_apply, Iso.symm_hom,
    mapOver_hom_mapOver_inv]

/-- For a homomorphism defined over `k`, the map on points is `TauCeti.GaloisPoints.map`. -/
@[simp]
theorem mapOver_baseChangeMap (f : H' ⟶ H) (g : GaloisPoints k H L) :
    mapOver (baseChangeMap (K := L) f) g = map L f.hom g := by
  ext a
  simp

/-- The inner automorphism `Ad(h)` acts on points by conjugation. -/
@[simp]
theorem mapOver_conjIso_hom (h g : GaloisPoints k H L) :
    mapOver (conjIso h).hom g = h * g * h⁻¹ := by
  apply (baseChangeEquiv k L H).injective
  rw [conjIso, baseChangeEquiv_mapOver, map_mul, map_mul, map_inv, BialgHom.mapDomain_apply,
    ← HopfAlgebra.comp_pointConjugationAlgHom_self,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]

/-- The inverse of the inner automorphism `Ad(h)` acts on points by conjugation by `h⁻¹`. -/
@[simp]
theorem mapOver_conjIso_inv (h g : GaloisPoints k H L) :
    mapOver (conjIso h).inv g = h⁻¹ * g * h := by
  rw [← Iso.symm_hom, ← conjIso_inv, mapOver_conjIso_hom, inv_inv]

/-- The Galois conjugate of the image of a point is the image of the conjugate point under the
conjugate homomorphism. -/
theorem smul_mapOver (σ : L ≃ₐ[k] L) (f : baseChange (K := L) H' ⟶ baseChange (K := L) H)
    (g : GaloisPoints k H L) :
    σ • mapOver f g = mapOver (_root_.CommHopfAlgCat.ofHom (f.hom.scalarConj σ)) (σ • g) := by
  ext a
  rw [equiv_symm_smul_apply, equiv_symm_mapOver_apply, equiv_symm_mapOver_apply,
    _root_.CommHopfAlgCat.hom_ofHom, BialgHom.scalarConj_one_tmul, baseChangeEquiv_smul_apply_smul]

/-- A homomorphism `f` over `L` satisfies `f ∘ Ad(g) = Ad(f(g)) ∘ f`. -/
@[reassoc]
theorem conjIso_mapOver_hom_comp (f : baseChange (K := L) H' ⟶ baseChange (K := L) H)
    (g : GaloisPoints k H L) :
    (conjIso (mapOver f g)).hom ≫ f = f ≫ (conjIso g).hom := by
  have h := _root_.CommHopfAlgCat.Hom.innerConjugationIso_hom_comp f (baseChangeEquiv k L H g)
  rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  rwa [conjIso, conjIso, baseChangeEquiv_mapOver, BialgHom.mapDomain_apply]

/-- If an isomorphism `ψ : G_L ≅ G'_L` satisfies `σ(ψ) = ψ ∘ Ad(g)`, then its inverse satisfies
`Ad(g) ∘ σ(ψ⁻¹) = ψ⁻¹`. The statement is in coordinates. -/
theorem conjIso_hom_comp_scalarConj_inv {σ : L ≃ₐ[k] L}
    {e : baseChange (K := L) H' ≅ baseChange (K := L) H} {g : GaloisPoints k H L}
    (h : e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom) :
    (conjIso g).hom ≫ _root_.CommHopfAlgCat.ofHom (e.inv.hom.scalarConj σ) = e.inv := by
  rw [← cancel_epi e.hom, e.hom_inv_id, ← Category.assoc,
    ← _root_.CommHopfAlgCat.ofHom_hom (e.hom ≫ (conjIso g).hom), ← h,
    ofHom_scalarConj_comp_eq_id e.hom_inv_id]

/-- If an isomorphism `ψ : G_L ≅ G'_L` satisfies `σ(ψ) = ψ ∘ Ad(g)`, then `ψ` carries the twisted
action `x ↦ g σ(x) g⁻¹` on `G(L)` to the action of `σ` on `G'(L)`. -/
theorem smul_mapOver_hom {σ : L ≃ₐ[k] L}
    {e : baseChange (K := L) H' ≅ baseChange (K := L) H} {g : GaloisPoints k H L}
    (h : e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom) (x : GaloisPoints k H L) :
    σ • mapOver e.hom x = mapOver e.hom (g * σ • x * g⁻¹) := by
  rw [smul_mapOver, h, _root_.CommHopfAlgCat.ofHom_hom, mapOver_comp, mapOver_conjIso_hom]

/-- If an isomorphism `ψ : G_L ≅ G'_L` satisfies `σ(ψ) = ψ ∘ Ad(g)`, then `σ` fixes the point `ψ(x)`
of `G'(L)` exactly when `x g σ(x)⁻¹ = g`. -/
theorem smul_mapOver_hom_eq_self_iff {σ : L ≃ₐ[k] L}
    {e : baseChange (K := L) H' ≅ baseChange (K := L) H} {g : GaloisPoints k H L}
    (h : e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom) {x : GaloisPoints k H L} :
    σ • mapOver e.hom x = mapOver e.hom x ↔ x * g * (σ • x)⁻¹ = g := by
  rw [smul_mapOver_hom h, eq_comm]
  simp only [← mapOverEquiv_apply, EmbeddingLike.apply_eq_iff_eq, eq_mul_inv_iff_mul_eq,
    mul_inv_eq_iff_eq_mul]

/-- If an isomorphism `ψ : G_L ≅ G'_L` satisfies `σ(ψ) = ψ ∘ Ad(g)`, then `ψ⁻¹` carries the action
of `σ` on `G'(L)` to the twisted action `x ↦ g σ(x) g⁻¹` on `G(L)`. -/
theorem mapOver_inv_smul {σ : L ≃ₐ[k] L}
    {e : baseChange (K := L) H' ≅ baseChange (K := L) H} {g : GaloisPoints k H L}
    (h : e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom) (x : GaloisPoints k H' L) :
    mapOver e.inv (σ • x) = g * σ • mapOver e.inv x * g⁻¹ := by
  rw [smul_mapOver, ← mapOver_conjIso_hom, ← mapOver_comp, conjIso_hom_comp_scalarConj_inv h]

/-- **The relation `σ(ψ) = ψ ∘ Ad(g)` in terms of `ψ⁻¹`**: it holds if and only if
`Ad(g) ∘ σ(ψ⁻¹) = ψ⁻¹`. The statement is in coordinates, which reverses the order of composition. -/
theorem scalarConj_hom_eq_iff {σ : L ≃ₐ[k] L}
    {e : baseChange (K := L) H' ≅ baseChange (K := L) H} {g : GaloisPoints k H L} :
    e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom ↔
      (conjIso g).hom ≫ _root_.CommHopfAlgCat.ofHom (e.inv.hom.scalarConj σ) = e.inv := by
  refine ⟨conjIso_hom_comp_scalarConj_inv, fun h ↦ ?_⟩
  have key : _root_.CommHopfAlgCat.ofHom (e.hom.hom.scalarConj σ) = e.hom ≫ (conjIso g).hom := by
    rw [← cancel_epi e.inv, e.inv_hom_id_assoc, ← h, Category.assoc,
      ofHom_scalarConj_comp_eq_id e.inv_hom_id, Category.comp_id]
  exact congrArg _root_.CommHopfAlgCat.Hom.hom key

/-- If an isomorphism `ψ : G_L ≅ G'_L` satisfies `σ(ψ) = ψ ∘ Ad(x)`, then `ψ' = ψ ∘ Ad(g)` satisfies
`σ(ψ') = ψ' ∘ Ad(g⁻¹ x σ(g))`. The statement is in coordinates. -/
theorem scalarConj_trans_conjIso {σ : L ≃ₐ[k] L}
    {e : baseChange (K := L) H' ≅ baseChange (K := L) H} {x : GaloisPoints k H L}
    (h : e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso x).hom).hom) (g : GaloisPoints k H L) :
    (e ≪≫ conjIso g).hom.hom.scalarConj σ =
      ((e ≪≫ conjIso g).hom ≫ (conjIso (g⁻¹ * x * σ • g)).hom).hom := by
  have hx : (conjIso x).hom ≫ (conjIso (σ • g)).hom =
      (conjIso g).hom ≫ (conjIso (g⁻¹ * x * σ • g)).hom := by
    rw [← Iso.trans_hom, ← Iso.trans_hom, ← conjIso_mul, ← conjIso_mul, mul_assoc,
      mul_inv_cancel_left]
  have hσ : (e ≪≫ conjIso g).hom.hom.scalarConj σ =
      (e.hom ≫ (conjIso x).hom ≫ (conjIso (σ • g)).hom).hom := by
    simp only [Iso.trans_hom, _root_.CommHopfAlgCat.hom_comp, BialgHom.scalarConj_comp, h,
      scalarConj_conjIso, BialgHom.comp_assoc]
  rw [hσ, hx, Iso.trans_hom, Category.assoc]

/-- Let an isomorphism `ψ : G_L ≅ G'_L` satisfy `σ(ψ) = ψ ∘ Ad(g)`, and let `G₂ ≅ G` be an
isomorphism over `k`. Then the composite `ψ₂ : G₂_L ≅ G_L ≅ G'_L` satisfies `σ(ψ₂) = ψ₂ ∘ Ad(g₂)`
for the point `g₂` of `G₂` that corresponds to `g`. The statement is in coordinates. -/
theorem scalarConj_trans_mapIso {H₂ : _root_.CommHopfAlgCat.{u} k} {σ : L ≃ₐ[k] L}
    {e : baseChange (K := L) H' ≅ baseChange (K := L) H} {g : GaloisPoints k H L}
    (h : e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom) (i : H ≅ H₂) :
    (e ≪≫ (baseChangeFunctor (K := L)).mapIso i).hom.hom.scalarConj σ =
      ((e ≪≫ (baseChangeFunctor (K := L)).mapIso i).hom ≫
        (conjIso (map L i.inv.hom g)).hom).hom := by
  have hg : map L i.hom.hom (map L i.inv.hom g) = g := by
    simpa only [Functor.mapIso_hom, Functor.mapIso_inv, baseChangeFunctor_map,
      mapOver_baseChangeMap] using mapOver_hom_mapOver_inv ((baseChangeFunctor (K := L)).mapIso i) g
  have hc : (conjIso g).hom ≫ baseChangeMap (K := L) i.hom =
      baseChangeMap (K := L) i.hom ≫ (conjIso (map L i.inv.hom g)).hom := by
    simpa only [mapOver_baseChangeMap, hg] using
      conjIso_mapOver_hom_comp (baseChangeMap (K := L) i.hom) (map L i.inv.hom g)
  have hσ : (e ≪≫ (baseChangeFunctor (K := L)).mapIso i).hom.hom.scalarConj σ =
      (e.hom ≫ (conjIso g).hom ≫ baseChangeMap (K := L) i.hom).hom := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, _root_.CommHopfAlgCat.hom_comp,
      BialgHom.scalarConj_comp, h, hom_baseChangeMap, BialgHom.scalarConj_baseChange,
      BialgHom.comp_assoc]
  rw [hσ, hc, Iso.trans_hom, Functor.mapIso_hom, baseChangeFunctor_map, Category.assoc]

/-- If `Ad(g)` is trivial, then the identity `ψ` of `G_L` satisfies `σ(ψ) = ψ ∘ Ad(g)`. -/
theorem scalarConj_refl_hom_of_conjIso_eq_refl {σ : L ≃ₐ[k] L} {g : GaloisPoints k H L}
    (hg : conjIso g = Iso.refl _) :
    (Iso.refl (baseChange (K := L) H)).hom.hom.scalarConj σ =
      ((Iso.refl (baseChange (K := L) H)).hom ≫ (conjIso g).hom).hom := by
  rw [hg, Iso.refl_hom, Category.comp_id, hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id]

/-- **The identity as an inner twist.** For a central point `b` the identity `ψ` of `G_L` satisfies
`σ(ψ) = ψ ∘ Ad(b)`. -/
theorem scalarConj_refl_hom_of_isCentralPoint {σ : L ≃ₐ[k] L} {b : WithConv (H →ₐ[k] L)}
    (hb : HopfAlgebra.IsCentralPoint b) :
    (Iso.refl (baseChange (K := L) H)).hom.hom.scalarConj σ =
      ((Iso.refl (baseChange (K := L) H)).hom ≫ (conjIso (equiv k H L b)).hom).hom := by
  refine scalarConj_refl_hom_of_conjIso_eq_refl ?_
  rw [conjIso_def, CommHopfAlgCat.innerConjugationIso_eq_refl_iff, baseChangeEquiv_apply,
    ← HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff]
  simpa only [MulEquiv.symm_apply_apply] using hb

/-- Conjugation by a rational point is the extension of scalars of conjugation over `k`. -/
theorem conjIso_ofRational (g : WithConv (H →ₐ[k] k)) :
    (conjIso (ofRational k H L g)).hom = baseChangeMap (K := L) (H.innerConjugationIso g).hom := by
  rw [baseChangeMap_innerConjugationIso_hom, conjIso, baseChangeEquiv_ofRational]

/-- The group `(baseChange (K := L) H).innerAut.range` consists of the automorphisms `Ad(g)` of
`G_L` with `g ∈ G(L)`. -/
theorem mem_range_innerAut_iff {a : Aut (baseChange (K := L) H)} :
    a ∈ (baseChange (K := L) H).innerAut.range ↔
      ∃ g : GaloisPoints k H L, a.asIso = conjIso g := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(baseChangeEquiv k L H).symm g⁻¹, by
      rw [_root_.CommHopfAlgCat.innerAut_asIso, conjIso_def, MulEquiv.apply_symm_apply]⟩
  · rintro ⟨g, hg⟩
    exact ⟨(baseChangeEquiv k L H g)⁻¹, Aut.ext <| by
      rw [_root_.CommHopfAlgCat.innerAut_asIso, inv_inv, hg, conjIso_def]⟩

/-- The scalar automorphisms preserve the group of the automorphisms `Ad(g)` of `G_L` with
`g ∈ G(L)`. -/
theorem smul_mem_range_innerAut {a : Aut (baseChange (K := L) H)}
    (ha : a ∈ (baseChange (K := L) H).innerAut.range) (σ : L ≃ₐ[k] L) :
    σ • a ∈ (baseChange (K := L) H).innerAut.range := by
  obtain ⟨g, hg⟩ := mem_range_innerAut_iff.1 ha
  refine mem_range_innerAut_iff.2 ⟨σ • g, Iso.ext ?_⟩
  rw [AlgEquiv.smul_aut_asIso_hom, hg, scalarConj_conjIso, _root_.CommHopfAlgCat.ofHom_hom]

/-- Let `ψ₁ : G_L ≅ G'₁_L` and `ψ₂ : G_L ≅ G'₂_L` satisfy `σ(ψ₁) = ψ₁ ∘ Ad(z₁)` and
`σ(ψ₂) = ψ₂ ∘ Ad(z₂)`. If `z₂ = g z₁ σ(g)⁻¹`, then a homomorphism `F` over `L` with
`F ∘ ψ₁ = ψ₂ ∘ Ad(g)` is fixed by `σ`. -/
theorem scalarConj_eq_self_of_comp_eq {H₁ H₂ : _root_.CommHopfAlgCat.{u} k} {σ : L ≃ₐ[k] L}
    {ψ₁ : baseChange (K := L) H₁ ≅ baseChange (K := L) H}
    {ψ₂ : baseChange (K := L) H₂ ≅ baseChange (K := L) H} {z₁ z₂ g : GaloisPoints k H L}
    (h₁ : ψ₁.hom.hom.scalarConj σ = (ψ₁.hom ≫ (conjIso z₁).hom).hom)
    (h₂ : ψ₂.hom.hom.scalarConj σ = (ψ₂.hom ≫ (conjIso z₂).hom).hom)
    (hg : z₂ = g * z₁ * (σ • g)⁻¹) {F : baseChange (K := L) H₂ ⟶ baseChange (K := L) H₁}
    (hF : F ≫ ψ₁.hom = ψ₂.hom ≫ (conjIso g).hom) : F.hom.scalarConj σ = F.hom := by
  have hσ := scalarConj_trans_conjIso h₂ g
  have hz : g⁻¹ * z₂ * σ • g = z₁ := by
    rw [hg, mul_assoc g⁻¹ _ (σ • g), inv_mul_cancel_right, inv_mul_cancel_left]
  rw [Iso.trans_hom, ← hF, hz] at hσ
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.scalarConj_comp, h₁] at hσ
  have h : _root_.CommHopfAlgCat.ofHom (F.hom.scalarConj σ) ≫ ψ₁.hom ≫ (conjIso z₁).hom =
      F ≫ ψ₁.hom ≫ (conjIso z₁).hom := by
    apply _root_.CommHopfAlgCat.hom_ext
    simpa only [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
      BialgHom.comp_assoc] using hσ
  rw [← _root_.CommHopfAlgCat.hom_ofHom (F.hom.scalarConj σ), (cancel_mono _).mp h]

/-! ### Isomorphisms over `k` which are inner over `L`

Let `ψᵢ : G_L ≅ G'ᵢ_L` be isomorphisms over `L`, let `f : G'₁ ≅ G'₂` be an isomorphism over `k`, and
let `g ∈ G(L)`. The relation `f ∘ ψ₁ = ψ₂ ∘ Ad(g)` occurs in the definition of isomorphisms of inner
twists that contain a cocycle. The pairs `(f, g)` with this relation form a groupoid, and `g`
determines `f`. All statements are in coordinates, which reverses the order of composition. -/

section BaseChangeMap

variable {H₁ H₂ H₃ : _root_.CommHopfAlgCat.{u} k}
  {ψ₁ : baseChange (K := L) H₁ ≅ baseChange (K := L) H}
  {ψ₂ : baseChange (K := L) H₂ ≅ baseChange (K := L) H}
  {ψ₃ : baseChange (K := L) H₃ ≅ baseChange (K := L) H} {g g' : GaloisPoints k H L}

/-- The pair `(id, 1)` satisfies `id ∘ ψ = ψ ∘ Ad(1)`. -/
theorem baseChangeMap_refl_hom_comp (ψ : baseChange (K := L) H₁ ≅ baseChange (K := L) H) :
    baseChangeMap (K := L) (Iso.refl H₁).hom ≫ ψ.hom =
      ψ.hom ≫ (conjIso (1 : GaloisPoints k H L)).hom := by
  rw [Iso.refl_hom, baseChangeMap_id, conjIso_one, Iso.refl_hom, Category.id_comp,
    Category.comp_id]

/-- If `f ∘ ψ₁ = ψ₂ ∘ Ad(g)` and `f' ∘ ψ₂ = ψ₃ ∘ Ad(g')`, then
`(f' ∘ f) ∘ ψ₁ = ψ₃ ∘ Ad(g' g)`. -/
theorem baseChangeMap_trans_hom_comp {f : H₂ ≅ H₁} {f' : H₃ ≅ H₂}
    (h : baseChangeMap (K := L) f.hom ≫ ψ₁.hom = ψ₂.hom ≫ (conjIso g).hom)
    (h' : baseChangeMap (K := L) f'.hom ≫ ψ₂.hom = ψ₃.hom ≫ (conjIso g').hom) :
    baseChangeMap (K := L) (f' ≪≫ f).hom ≫ ψ₁.hom = ψ₃.hom ≫ (conjIso (g' * g)).hom := by
  rw [Iso.trans_hom, baseChangeMap_comp, Category.assoc, h, reassoc_of% h', conjIso_mul,
    Iso.trans_hom]

/-- If `f ∘ ψ₁ = ψ₂ ∘ Ad(g)`, then `f⁻¹ ∘ ψ₂ = ψ₁ ∘ Ad(g⁻¹)`. -/
theorem baseChangeMap_symm_hom_comp {f : H₂ ≅ H₁}
    (h : baseChangeMap (K := L) f.hom ≫ ψ₁.hom = ψ₂.hom ≫ (conjIso g).hom) :
    baseChangeMap (K := L) f.symm.hom ≫ ψ₂.hom = ψ₁.hom ≫ (conjIso g⁻¹).hom := by
  rw [← baseChangeFunctor_map, ← Functor.mapIso_hom] at h ⊢
  rw [Functor.mapIso_symm, Iso.symm_hom, Iso.inv_comp_eq, conjIso_inv, Iso.symm_hom,
    reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- An isomorphism `f` over `k` with `f ∘ ψ₁ = ψ₂ ∘ Ad(g)` is determined by `g`, if the map
`k → L` is injective and the coordinate algebra of `G'₁` is flat. -/
theorem iso_eq_of_baseChangeMap_hom_comp_eq [Module.Flat k H₁]
    (hL : Function.Injective (algebraMap k L)) {f f' : H₂ ≅ H₁}
    (h : baseChangeMap (K := L) f.hom ≫ ψ₁.hom = ψ₂.hom ≫ (conjIso g).hom)
    (h' : baseChangeMap (K := L) f'.hom ≫ ψ₁.hom = ψ₂.hom ≫ (conjIso g).hom) : f = f' := by
  apply Iso.ext
  apply baseChangeMap_injective_hom (K := L) hL
  rw [← cancel_mono ψ₁.hom, h, h']

/-- An automorphism `f` over `k` of `G'₁` with `f ∘ ψ₁ = ψ₁ ∘ Ad(g)` is conjugation by `x` if
`x ∈ G'₁(k)` is the point `ψ₁(g)`. Here the map `k → L` is injective and the coordinate algebra of
`G'₁` is flat. -/
theorem hom_eq_innerConjugationIso_hom_of_baseChangeMap_comp_eq [Module.Flat k H₁]
    (hL : Function.Injective (algebraMap k L)) {f : H₁ ⟶ H₁} {x : WithConv (H₁ →ₐ[k] k)}
    (hx : ofRational k H₁ L x = mapOver ψ₁.hom g)
    (h : baseChangeMap (K := L) f ≫ ψ₁.hom = ψ₁.hom ≫ (conjIso g).hom) :
    f = (H₁.innerConjugationIso x).hom := by
  apply baseChangeMap_injective_hom (K := L) hL
  rw [← conjIso_ofRational, hx, ← cancel_mono ψ₁.hom, conjIso_mapOver_hom_comp, h]

end BaseChangeMap

end TauCeti.GaloisPoints
