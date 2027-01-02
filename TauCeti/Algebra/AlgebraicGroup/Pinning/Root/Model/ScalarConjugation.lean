/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.ScalarConjugation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem
import TauCeti.LinearAlgebra.RootSystem.WeightAction
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# The action of the automorphisms of the base on a based root datum

Let `L` be an algebra over a commutative ring `k`, with connected spectrum, let `G` be an affine
group over `k`, and let `T` be a split maximal torus of `G_L` with a closed subgroup `B`, such as a
Borel subgroup containing it. Let a based root datum `(P, b)` be realized on `T` and `B` by a root
model (`TauCeti.SplitMaximalTorus.RootModel`). An automorphism `σ` of `L` over `k` carries this
model to one of `(P, b)` on the conjugates of `T` and `B`.

If `T` and `B` are stable under all `σ`, the two models live on the same torus and the same
subgroup. Comparing them gives an automorphism of `(P, b)`, and so an action of the group of
automorphisms of `L` over `k` on `(P, b)`. For a quasi-split reductive group over a field `k` and a
finite Galois extension `L` which splits it, this is the usual action of the Galois group on the
based root datum (the `*`-action). On the weight lattice it is the action on the characters of `T`.
For a general reductive group over a field, where no Borel subgroup need be stable, the action of
the absolute Galois group is `TauCeti.AbsoluteRootData.basedGaloisAction`.

## Main declarations

* `TauCeti.SplitMaximalTorus.RootModel.scalarConj`: the conjugate of a root model.
* `TauCeti.SplitMaximalTorus.RootModel.scalarAction`: the action on the based root datum.
* `TauCeti.SplitMaximalTorus.RootModel.characterEquiv_scalarAction_smul`: it is the action on the
  characters of the torus.
* `TauCeti.SplitMaximalTorus.RootModel.weightEquiv_scalarAction_smul`: isomorphisms of groups over
  `k` induce equivariant isomorphisms of root data.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Chapter 7.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k L : Type u} [CommRing k]
  [CommRing L] [Algebra k L] [ConnectedSpace (PrimeSpectrum L)] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Module.Projective k (Bialgebra.CotangentSpace k H)] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base}
  {T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r}
  {B : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)}

/-- **The conjugate of a root model by an automorphism `σ` of the base** realizes the same based
root datum on the conjugate torus and the conjugate subgroup, with the same identification of the
characters. -/
noncomputable def scalarConj (M : T.RootModel B b) (σ : L ≃ₐ[k] L) :
    (T.scalarConj σ).RootModel (CommHopfAlgCat.mapBaseChangeHopfIdeal σ B) b where
  characterEquiv := M.characterEquiv
  range_root_eq := by rw [nontrivialAdjointWeights_scalarConj, M.range_root_eq]
  isSimpleRoot_root_iff i := by rw [isSimpleRoot_scalarConj_iff, M.isSimpleRoot_root_iff]
  weylGroupEquiv := (MulEquiv.subgroupCongr (T.weylGroup_scalarConj σ)).trans M.weylGroupEquiv
  weylGroupEquiv_apply w x := by
    rw [MulEquiv.trans_apply, M.weylGroupEquiv_apply, MulEquiv.subgroupCongr_apply]

/-- The conjugate model identifies the characters as the original model does. -/
@[simp]
theorem scalarConj_characterEquiv (M : T.RootModel B b) (σ : L ≃ₐ[k] L) :
    (M.scalarConj σ).characterEquiv = M.characterEquiv :=
  (rfl)

/-- The conjugate model identifies the Weyl groups as the original model does. -/
@[simp]
theorem scalarConj_weylGroupEquiv (M : T.RootModel B b) (σ : L ≃ₐ[k] L) :
    (M.scalarConj σ).weylGroupEquiv =
      (MulEquiv.subgroupCongr (T.weylGroup_scalarConj σ)).trans M.weylGroupEquiv :=
  (rfl)

section ScalarAction

variable (M : T.RootModel B b)
  (hT : ∀ σ : L ≃ₐ[k] L, ∃ φ, T.scalarConj σ = T.reindex φ)
  (hB : ∀ σ : L ≃ₐ[k] L, CommHopfAlgCat.mapBaseChangeHopfIdeal σ B = B)

/-- The action of the automorphisms of the base on the weight lattice, through their action on the
characters of the torus. -/
private noncomputable def weightAction [Nontrivial L] : (L ≃ₐ[k] L) →* (X ≃ₗ[ℤ] X) where
  toFun σ := M.characterEquiv.trans
    ((T.scalarAction hT σ).toAdd.toIntLinearEquiv.trans M.characterEquiv.symm)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

include hB in
/-- The action of an automorphism of the base on the weight lattice comes from a based
automorphism. -/
private theorem exists_basedAut [Nontrivial L] (σ : L ≃ₐ[k] L) :
    ∃ e ∈ b.basedAut, RootPairing.Equiv.weightHom P e = M.weightAction hT σ := by
  -- The identity of the group matches `T` with its conjugate by `σ⁻¹`, and acts as `σ`.
  have h : T.scalarConj σ⁻¹ = T.reindex (T.scalarAction hT σ).toAdd := by
    rw [T.scalarConj_eq_reindex_scalarAction hT, map_inv, toAdd_inv, AddAut.neg_def,
      AddEquiv.symm_symm]
  obtain ⟨e, he, he'⟩ := M.exists_equiv_map_eq_of_comapOfIso_eq_reindex (M.scalarConj σ⁻¹)
    (f := .refl _) (by rw [comapOfIso_refl, h])
    (by simp only [hB, Iso.refl_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id,
      HopfIdeal.comapOfSurjective_id])
  refine ⟨e, RootPairing.Base.mem_basedAut_iff_map_eq.mpr he, ?_⟩
  rw [RootPairing.Equiv.weightHom_apply, he', scalarConj_characterEquiv]
  ext x
  simp [weightAction]

/-- **The action of the automorphisms of the base on the based root datum.** Let a based root datum
be realized on a split maximal torus `T` and a closed subgroup `B` of `G_L`, both stable under the
automorphisms of `L` over `k`. These then act on the based root datum, through their action on the
characters of `T`. -/
noncomputable def scalarAction : (L ≃ₐ[k] L) →* b.basedAut :=
  have : Nontrivial L := nontrivial_of_connectedSpace_primeSpectrum
  (RootPairing.autOfWeightAction (M.weightAction hT) fun σ ↦ MonoidHom.mem_range.mpr <|
    (M.exists_basedAut hT hB σ).imp fun _ h ↦ h.2).codRestrict b.basedAut fun σ ↦ by
      obtain ⟨e, he, h⟩ := M.exists_basedAut hT hB σ
      rwa [RootPairing.Equiv.weightHom_injective P
        ((RootPairing.weightHom_autOfWeightAction _ _ σ).trans h.symm)]

/-- The action on the weight lattice is the action on the characters of the torus. -/
@[simp]
theorem characterEquiv_scalarAction_smul [Nontrivial L] (σ : L ≃ₐ[k] L) (x : X) :
    M.characterEquiv ((M.scalarAction hT hB σ : P.Aut) • x) =
      (T.scalarAction hT σ).toAdd (M.characterEquiv x) := by
  rw [scalarAction, MonoidHom.codRestrict_apply, RootPairing.autOfWeightAction_smul]
  simp [weightAction]

variable {M hT hB} in
/-- The based automorphism by which an automorphism of the base acts is determined by the action on
the characters of the torus. -/
theorem scalarAction_eq_iff [Nontrivial L] {σ : L ≃ₐ[k] L} {a : b.basedAut} :
    M.scalarAction hT hB σ = a ↔
      ∀ x, (T.scalarAction hT σ).toAdd (M.characterEquiv x) =
        M.characterEquiv ((a : P.Aut) • x) := by
  simp only [← characterEquiv_scalarAction_smul M hT hB, EmbeddingLike.apply_eq_iff_eq]
  exact ⟨by rintro rfl _; rfl, fun h ↦ Subtype.ext (eq_of_smul_eq_smul h)⟩

end ScalarAction

/-- **Equivariance on weights and on characters.** Let an isomorphism `ε` of root data be read as an
isomorphism of the characters of two stable tori
(`TauCeti.SplitMaximalTorus.RootModel.characterCongr`). It intertwines the actions of `σ` on the
characters exactly when `ε` intertwines the actions on the weight lattices. The actions on the
characters are written through their inverses, as in the conjugates of the tori. -/
theorem symm_scalarAction_trans_eq_iff [Nontrivial L] {ι' X' Y' : Type*} [AddCommGroup X']
    [AddCommGroup Y'] {H' : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
    [Module.Projective k (Bialgebra.CotangentSpace k H')] {P' : RootDatum ι' X' Y'} {b' : P'.Base}
    {T' : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H') r}
    {B' : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H')}
    (M : T.RootModel B b) (M' : T'.RootModel B' b') {hT hB hT' hB'} (ε : P.Equiv P')
    (σ : L ≃ₐ[k] L) :
    (T.scalarAction hT σ).toAdd.symm.trans (M.characterCongr M' ε) =
      (M.characterCongr M' ε).trans (T'.scalarAction hT' σ).toAdd.symm ↔
    ∀ x, ε.weightEquiv ((M.scalarAction hT hB σ : P.Aut) • x) =
      (M'.scalarAction hT' hB' σ : P'.Aut) • ε.weightEquiv x := by
  rw [DFunLike.ext_iff, ((T.scalarAction hT σ).toAdd.surjective.comp
    M.characterEquiv.surjective).forall]
  refine forall_congr' fun x ↦ ?_
  rw [← M'.characterEquiv.injective.eq_iff, characterEquiv_scalarAction_smul, Function.comp_apply,
    AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, AddEquiv.eq_symm_apply,
    ← characterEquiv_scalarAction_smul M hT hB, eq_comm]
  simp [-characterEquiv_scalarAction_smul]

/-- **An isomorphism over `k` is equivariant on characters.** Let an isomorphism of groups over `k`
match the stable tori `T` and `T'` over `L`, and let it act on the characters as the isomorphism `ε`
of root data. Then `ε` intertwines the actions of the automorphisms of `L` over `k`. -/
theorem weightEquiv_scalarAction_smul {ι' X' Y' : Type*} [AddCommGroup X']
    [AddCommGroup Y'] {H' : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
    [Module.Projective k (Bialgebra.CotangentSpace k H')] {P' : RootDatum ι' X' Y'} {b' : P'.Base}
    {T' : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H') r}
    {B' : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H')}
    (M : T.RootModel B b) (M' : T'.RootModel B' b') {hT hB hT' hB'} (ε : P.Equiv P') {f : H ≅ H'}
    (hf : T'.comapOfIso ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso f) =
      T.reindex (M.characterCongr M' ε))
    (σ : L ≃ₐ[k] L) (x : X) :
    ε.weightEquiv ((M.scalarAction hT hB σ : P.Aut) • x) =
      (M'.scalarAction hT' hB' σ : P'.Aut) • ε.weightEquiv x := by
  have : Nontrivial L := nontrivial_of_connectedSpace_primeSpectrum
  refine (M.symm_scalarAction_trans_eq_iff M' ε σ).mp ?_ x
  have h := comapOfIso_scalarConjIso_eq_reindex hf (T.scalarConj_eq_reindex_scalarAction hT σ)
    (T'.scalarConj_eq_reindex_scalarAction hT' σ)
  rw [CommHopfAlgCat.scalarConjIso_mapIso_baseChangeFunctor, hf, reindex_inj] at h
  refine AddEquiv.ext fun y ↦ ?_
  have hy := DFunLike.congr_fun h y
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.eq_symm_apply] at hy
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hy]

end TauCeti.SplitMaximalTorus.RootModel
