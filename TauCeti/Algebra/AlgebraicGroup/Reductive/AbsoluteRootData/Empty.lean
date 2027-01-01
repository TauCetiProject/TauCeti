/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Empty
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.DualAction

/-!
# The dual group of a reductive group without roots

Let `G` be a reductive group over a field `k` with an absolute root datum `D`. The dual group of `G`
is a pinned group with a root model for the dual of `D`, and the characters of its maximal torus are
the cocharacters of the maximal torus `T` of `G`. If `D` has no roots, the dual group is therefore
the diagonalizable group with character group `X_*(T)`, and every lift of the Galois action on the
dual based root datum is the Galois action on `X_*(T)`.

## Main definitions

* `TauCeti.AbsoluteRootData.dualCharacterMulEquiv`: the characters of the maximal torus of the dual
  group are the cocharacters of `T`.
* `TauCeti.AbsoluteRootData.dualGroupIsoOfIsEmpty`: the dual group of a group without roots is the
  diagonalizable group of the cocharacters of `T`.

## Main results

* `TauCeti.AbsoluteRootData.coordinate_hom_comp_dualGroupIsoOfIsEmpty_hom`: the action on the dual
  group is the action on the cocharacters.
* `TauCeti.AbsoluteRootData.mapDomain_dualGroupIsoOfIsEmpty_hom`,
  `TauCeti.AbsoluteRootData.mapDomain_dualGroupIsoOfIsEmpty_inv`: the isomorphism with the
  diagonalizable group and its inverse on points.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1.
-/

public section

noncomputable section

open CategoryTheory TauCeti.CommHopfAlgCat TauCeti.TorusCommHopfAlgCat

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y)
  {W : Type*} [Group W] {f : W →* Field.absoluteGaloisGroup k}
  {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {p : Pinning R H r}
  (N : p.torus.RootModel p.borel D.base.flip)

/-- The characters of the maximal torus of the dual group of `G` are the cocharacters of the maximal
torus of `G`. -/
def dualCharacterMulEquiv : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ≃*
    Multiplicative (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat D.torusObj)) :=
  AddEquiv.toMultiplicative (N.characterEquiv.symm.trans D.cocharacterEquiv).toAddEquiv

@[simp]
theorem dualCharacterMulEquiv_ofAdd_characterEquiv (y : Y) :
    D.dualCharacterMulEquiv N (.ofAdd (N.characterEquiv y)) = .ofAdd (D.cocharacterEquiv y) := by
  simp [dualCharacterMulEquiv]

section IsEmpty

variable [IsEmpty ι]

/-- **The dual group of a reductive group without roots** is the diagonalizable group whose
characters are the cocharacters of the maximal torus. -/
def dualGroupIsoOfIsEmpty : H ≅ _root_.CommHopfAlgCat.of R (MonoidAlgebra R
    (Multiplicative (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat D.torusObj)))) :=
  p.torus.isoOfDefiningIdealEqBot (N.definingIdeal_eq_bot p.reductive) ≪≫
    _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.domCongrBialgEquiv R R (D.dualCharacterMulEquiv N))

/-- The isomorphism of the dual group with a diagonalizable group restricts functions to the maximal
torus and then identifies the characters with cocharacters. -/
theorem dualGroupIsoOfIsEmpty_hom :
    (D.dualGroupIsoOfIsEmpty N).hom = p.torus.coordinateMap ≫ _root_.CommHopfAlgCat.ofHom
      (MonoidAlgebra.mapDomainBialgHom R (D.dualCharacterMulEquiv N).toMonoidHom) := by
  rw [dualGroupIsoOfIsEmpty, Iso.trans_hom, SplitMaximalTorus.isoOfDefiningIdealEqBot_hom]
  refine congrArg (p.torus.coordinateMap ≫ ·) ?_
  ext x
  simp

/-- The inverse isomorphism identifies the cocharacters with the characters of the maximal torus and
then uses that the torus is the whole dual group. -/
theorem dualGroupIsoOfIsEmpty_inv :
    (D.dualGroupIsoOfIsEmpty N).inv = _root_.CommHopfAlgCat.ofHom
      (MonoidAlgebra.mapDomainBialgHom R (D.dualCharacterMulEquiv N).symm.toMonoidHom) ≫
        (p.torus.isoOfDefiningIdealEqBot (N.definingIdeal_eq_bot p.reductive)).inv := by
  refine Iso.inv_ext ?_
  have h : _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R
      (D.dualCharacterMulEquiv N).toMonoidHom) ≫ _root_.CommHopfAlgCat.ofHom
        (MonoidAlgebra.mapDomainBialgHom R (D.dualCharacterMulEquiv N).symm.toMonoidHom) = 𝟙 _ := by
    ext x
    simp
  rw [dualGroupIsoOfIsEmpty_hom, Category.assoc, reassoc_of% h]
  simp

section Points

variable {A : Type*} [CommRing A] [Algebra R A]

/-- On points, the isomorphism sends a homomorphism `χ` on the cocharacters to the point of the
maximal torus of the dual group given by `χ`. -/
theorem mapDomain_dualGroupIsoOfIsEmpty_hom (χ : Multiplicative
    (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat D.torusObj)) →* Aˣ) :
    BialgHom.mapDomain (D.dualGroupIsoOfIsEmpty N).hom.hom
        ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm χ) =
      N.torusPoints (χ.comp D.cocharacterEquiv.toAddMonoidHom.toMultiplicative) := by
  have hχ : DiagonalizableGroup.pointsMap (D.dualCharacterMulEquiv N).toMonoidHom
      ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm χ) =
        N.torusPointsMulEquiv (χ.comp D.cocharacterEquiv.toAddMonoidHom.toMultiplicative) := by
    refine DiagonalizableGroup.pointsMulEquiv.injective (MonoidHom.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [DiagonalizableGroup.pointsMulEquiv_pointsMap, MulEquiv.apply_symm_apply,
      N.pointsMulEquiv_torusPointsMulEquiv]
    simp [dualCharacterMulEquiv]
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  rw [N.torusPoints_apply, ← hχ, dualGroupIsoOfIsEmpty_hom]
  simp

/-- On points, the inverse isomorphism sends a point of the dual group, which is a homomorphism on
`Y`, to the corresponding homomorphism on the cocharacters. -/
theorem mapDomain_dualGroupIsoOfIsEmpty_inv (g : WithConv (H →ₐ[R] A)) :
    BialgHom.mapDomain (D.dualGroupIsoOfIsEmpty N).inv.hom g =
      (DiagonalizableGroup.pointsMulEquiv (R := R)).symm
        (((N.pointsMulEquivOfIsEmpty A).symm g).comp
          D.cocharacterEquiv.symm.toAddMonoidHom.toMultiplicative) := by
  have hg : g = BialgHom.mapDomain (D.dualGroupIsoOfIsEmpty N).hom.hom
      ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm
        (((N.pointsMulEquivOfIsEmpty A).symm g).comp
          D.cocharacterEquiv.symm.toAddMonoidHom.toMultiplicative)) := by
    rw [mapDomain_dualGroupIsoOfIsEmpty_hom, MonoidHom.comp_assoc]
    conv_lhs => rw [← N.torusPoints_pointsMulEquivOfIsEmpty_symm g]
    congr 1
    ext
    simp
  conv_lhs => rw [hg, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    ← _root_.CommHopfAlgCat.hom_comp, Iso.inv_hom_id]
  simp

end Points

variable {N} (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp f))

/-- The identification of characters with cocharacters is equivariant: a Galois element acts on the
characters of the dual group as on the cocharacters of the torus. -/
theorem dualCharacterMulEquiv_characterAut (σ : Field.absoluteGaloisGroup k)
    (x : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
    D.dualCharacterMulEquiv N (N.characterAut
        (D.base.dualGaloisAction D.basedGaloisAction σ : D.rootDatum.flip.Aut) x) =
      (MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation
        (toMultiplicativeTypeCommHopfAlgCat D.torusObj)).toMulAut σ
          (D.dualCharacterMulEquiv N x) := by
  -- Without roots every automorphism preserves the base.
  have h : D.torusGaloisAction σ ∈ D.base.basedAut :=
    RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr isEmptyElim
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  simpa [dualCharacterMulEquiv] using congrArg Multiplicative.ofAdd
    (D.cocharacterEquiv_dualGaloisAction_galoisAction_smul h (N.characterEquiv.symm x))

/-- **The action on the dual group of a reductive group without roots is the Galois action on the
cocharacters of its torus.** -/
theorem coordinate_hom_comp_dualGroupIsoOfIsEmpty_hom (w : W) :
    (L.coordinate w).asIso.hom ≫ (D.dualGroupIsoOfIsEmpty N).hom =
      (D.dualGroupIsoOfIsEmpty N).hom ≫ (D.torusObj.dualAction R (f w)).asIso.hom := by
  have hL : (L.coordinate w).asIso.hom ≫ p.torus.coordinateMap = p.torus.coordinateMap ≫
      (N.characterAut.diagonalizableAction R
        (D.base.dualGaloisAction D.basedGaloisAction (f w))).asIso.hom := by
    rw [MonoidHom.diagonalizableAction_asIso_hom]
    exact CommHopfAlgCat.hom_ext (L.coordinateMap_comp_coordinate w)
  rw [dualGroupIsoOfIsEmpty_hom, reassoc_of% hL, Category.assoc]
  exact congrArg _ <| MonoidHom.diagonalizableAction_hom_comp_mapDomain R
    (D.dualCharacterMulEquiv_characterAut (f w))

end IsEmpty

end TauCeti.AbsoluteRootData
