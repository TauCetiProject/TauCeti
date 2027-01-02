/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Center.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Center.QuotientBaseChange
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.CenterQuotient

/-!
# The action of the adjoint group over a field extension

Let `G` be an affine group of finite type over a field `k`, with coordinate Hopf algebra `H`, and
let `L` be a commutative `k`-algebra. The adjoint group `G_ad = G/Z` acts on `G` by conjugation, so
a point of `G_ad` over `L` gives an automorphism of `G_L`. This file defines the resulting
homomorphism `G_ad(L) → Aut G_L` on the discrete group of `TauCeti.GaloisPoints`. It is injective
and commutes with the actions of `Gal(L/k)`. So the automorphism group of `G_L` contains `G_ad(L)`
as a Galois module, also when the map `G(L) → G_ad(L)` is not surjective.

No point of `G_ad(L)` needs to lift to `G(L)`. This happens over a separable closure of an imperfect
field: the group `PGL_p` has points over it which do not come from `SL_p`.

## Main definitions

* `TauCeti.GaloisPoints.adjointAut`: the homomorphism `G_ad(L) → Aut G_L`.
* `TauCeti.GaloisPoints.adjointEquiv`: the isomorphism of the groups of points of the adjoint groups
  induced by an isomorphism `G_L ≅ G'_L`, for an extension `L` of the base field.

## Main results

* `TauCeti.GaloisPoints.adjointAut_smul`: the homomorphism is equivariant.
* `TauCeti.GaloisPoints.adjointAut_injective`: the homomorphism is injective.
* `TauCeti.GaloisPoints.adjointAut_map_centerQuotientι`: on the image of `G(L)` it gives the inner
  automorphisms.
* `TauCeti.GaloisPoints.range_adjointAut_eq`: over an algebraically closed extension there are no
  other automorphisms in the image.
* `TauCeti.GaloisPoints.adjointAut_adjointEquiv`: naturality under isomorphisms over `L`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §3.3 and §7.1.
* J. S. Milne, *Algebraic Groups* (2017), §5.c.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct AlgEquiv TauCeti.CommHopfAlgCat

namespace TauCeti.GaloisPoints

universe u

open TauCeti.CommHopfAlgCat

section Ring

variable {k : Type u} [Field k] (L : Type u) [CommRing L] [Algebra k L]
  (H : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k H]

/-- **The action of the adjoint group over an extension.** The adjoint group `G_ad = G/Z` acts on
`G`, and a point of `G_ad` over `L` gives an automorphism of `G_L`. It is represented in
`Aut (L ⊗[k] H)` by the pullback along its inverse, so that this is a group homomorphism. On points
it is described by `TauCeti.GaloisPoints.mapDomain_adjointAut`. -/
noncomputable def adjointAut :
    GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L →ₜ*
      Aut (baseChange (K := L) H) where
  toMonoidHom := .comp (centralQuotientAut
      ((FiniteTypeCommHopfAlgCat.of k H).faithfullyFlat_baseChangeMap_centerQuotientι L)
      ((FiniteTypeCommHopfAlgCat.of k H).isCentral_kernelHopfIdeal_baseChangeMap_centerQuotientι L))
    (baseChangeEquiv k L _).toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

variable {L H}

private theorem adjointAut_eq
    (x : GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L) :
    adjointAut L H x = centralQuotientAut
      ((FiniteTypeCommHopfAlgCat.of k H).faithfullyFlat_baseChangeMap_centerQuotientι L)
      ((FiniteTypeCommHopfAlgCat.of k H).isCentral_kernelHopfIdeal_baseChangeMap_centerQuotientι L)
      (baseChangeEquiv k L _ x) :=
  rfl

/-- The automorphism of `x ∈ G_ad(L)` acts on the points of `G` over an `L`-algebra `A` by the
action of `x⁻¹`. The inverse appears because coordinate maps are contravariant. -/
theorem mapDomain_adjointAut {A : Type u} [CommRing A] [Algebra k A] [Algebra L A]
    [IsScalarTower k L A]
    (x : GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L)
    (g : WithConv (H →ₐ[k] A)) :
    BialgHom.mapDomain (adjointAut L H x).asIso.hom.hom (AlgHom.baseChangePointsMulEquiv g) =
      AlgHom.baseChangePointsMulEquiv
        (centralQuotientConj (FiniteTypeCommHopfAlgCat.of k H).faithfullyFlat_centerQuotientι
          (FiniteTypeCommHopfAlgCat.of k H).isCentral_kernelHopfIdeal_centerQuotientι A
          (AlgHom.mapValue (IsScalarTower.toAlgHom k L A) ((equiv k _ L).symm x⁻¹)) g) := by
  have h : (Algebra.ofId L A).restrictScalars k = IsScalarTower.toAlgHom k L A :=
    AlgHom.ext fun _ ↦ rfl
  rw [adjointAut_eq, mapDomain_centralQuotientAut, ← map_inv, baseChangeEquiv_apply,
    AlgHom.mapValue_baseChangePointsMulEquiv, h]
  exact centralQuotientConj_baseChangePointsMulEquiv _ _ _ _ _ _

/-- The coordinate map of the automorphism of `x ∈ G_ad(L)` on `H`: apply the coaction
`H → O(G_ad) ⊗ H` of the conjugation action and evaluate the first factor at `x⁻¹`. -/
theorem adjointAut_asIso_hom_one_tmul
    (x : GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L) (h : H) :
    (adjointAut L H x).asIso.hom.hom (1 ⊗ₜ h) =
      Algebra.TensorProduct.map ((equiv k _ L).symm x⁻¹).ofConv (AlgHom.id k H)
        (centralQuotientConjugationAlgHom
          (FiniteTypeCommHopfAlgCat.of k H).faithfullyFlat_centerQuotientι
          (FiniteTypeCommHopfAlgCat.of k H).isCentral_kernelHopfIdeal_centerQuotientι h) := by
  have key := congrArg (fun p ↦ p.ofConv (1 ⊗ₜ[k] h))
    (mapDomain_adjointAut x (toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] L ⊗[k] H)))
  have hid : (AlgHom.baseChangePointsMulEquiv (K := L)
      (toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] L ⊗[k] H))).ofConv =
        AlgHom.id L (L ⊗[k] H) := by
    ext a
    simp
  have hmap : Algebra.TensorProduct.productMap
      (AlgHom.mapValue (IsScalarTower.toAlgHom k L (L ⊗[k] H)) ((equiv k _ L).symm x⁻¹)).ofConv
      (Algebra.TensorProduct.includeRight : H →ₐ[k] L ⊗[k] H) =
        Algebra.TensorProduct.map ((equiv k _ L).symm x⁻¹).ofConv (AlgHom.id k H) := by
    ext a <;> simp [AlgHom.mapValue_apply, Algebra.TensorProduct.algebraMap_apply]
  simp only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, hid, AlgHom.id_apply,
    AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul, ofConv_centralQuotientConj, hmap] at key
  exact key

/-- **The action of the adjoint group is equivariant**: for `σ ∈ Gal(L/k)`, the automorphism of
`σ(x)` is the `σ`-conjugate of the automorphism of `x`. -/
@[simp]
theorem adjointAut_smul (σ : L ≃ₐ[k] L)
    (x : GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L) :
    adjointAut L H (σ • x) = σ • adjointAut L H x := by
  refine Aut.ext <| Iso.ext <| _root_.CommHopfAlgCat.hom_ext <| BialgHom.coe_toAlgHom_injective <|
    Algebra.TensorProduct.ext_ring <| AlgHom.ext fun h ↦ ?_
  have hσ : Algebra.TensorProduct.map ((equiv k _ L).symm (σ • x)⁻¹).ofConv (AlgHom.id k H) =
      (Algebra.TensorProduct.map (σ : L →ₐ[k] L) (AlgHom.id k H)).comp
        (Algebra.TensorProduct.map ((equiv k _ L).symm x⁻¹).ofConv (AlgHom.id k H)) := by
    rw [← smul_inv', ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
    exact congrArg (Algebra.TensorProduct.map · _) (AlgHom.ext (equiv_symm_smul_apply σ x⁻¹))
  have h₁ := adjointAut_asIso_hom_one_tmul (σ • x) h
  rw [hσ, AlgHom.comp_apply, ← adjointAut_asIso_hom_one_tmul,
    ScalarAut.algebraTensorProductMap_eq_smul] at h₁
  refine h₁.trans ?_
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.smul_aut_asIso_hom]
  exact (BialgHom.scalarConj_one_tmul σ (adjointAut L H x).asIso.hom.hom h).symm

/-- The points of the adjoint group over an extension act faithfully. -/
theorem adjointAut_injective : Function.Injective (adjointAut L H) := by
  refine (centralQuotientAut_injective _ _ fun {A} _ _ a ha ↦ ?_).comp
    (baseChangeEquiv k L _).injective
  rw [BialgHom.mapDomain_apply]
  refine (mapPointsFunctor_app_eq_one_iff (baseChangeMap (K := L)
    (FiniteTypeCommHopfAlgCat.of k H).centerQuotientι) (CommAlgCat.of L A) a).mpr ?_
  rw [(FiniteTypeCommHopfAlgCat.of k H).kernelHopfIdeal_baseChangeMap_centerQuotientι L]
  exact (mem_centerPointsSubgroup_iff ..).mpr ha

/-- The action embeds `G_ad(L)` in the group of automorphisms of `G_L`. Both are discrete. -/
theorem isEmbedding_adjointAut : Topology.IsEmbedding (adjointAut L H) :=
  (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (adjointAut L H).continuous
    adjointAut_injective fun _ _ ↦ isClosed_discrete _).isEmbedding

/-- The image in `G_ad(L)` of a point `g ∈ G(L)` acts as the inner automorphism of `g`. -/
@[simp]
theorem adjointAut_map_centerQuotientι (g : GaloisPoints k H L) :
    adjointAut L H (map L (FiniteTypeCommHopfAlgCat.of k H).centerQuotientι.hom g) =
      (baseChange (K := L) H).innerAut (baseChangeEquiv k L H g) := by
  rw [adjointAut_eq, baseChangeEquiv_map]
  exact centralQuotientAut_mapDomain _ _ _

variable (L H) in
/-- The inner automorphisms of the points of `G` over `L` come from the adjoint group. -/
theorem range_innerAut_subset_range_adjointAut :
    Set.range (baseChange (K := L) H).innerAut ⊆ Set.range (adjointAut L H) := by
  rintro _ ⟨g, rfl⟩
  exact ⟨map L (FiniteTypeCommHopfAlgCat.of k H).centerQuotientι.hom
    ((baseChangeEquiv k L H).symm g),
    (adjointAut_map_centerQuotientι _).trans <| by rw [MulEquiv.apply_symm_apply]⟩

end Ring

section Field

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]
  {H K : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.FiniteType k K]

variable (L H) in
/-- Over an algebraically closed extension, the automorphisms given by the adjoint group are the
inner automorphisms of points of `G`. -/
theorem range_adjointAut_eq [IsAlgClosed L] :
    Set.range (adjointAut L H) = Set.range (baseChange (K := L) H).innerAut := by
  refine Set.Subset.antisymm ?_ (range_innerAut_subset_range_adjointAut L H)
  rintro _ ⟨x, rfl⟩
  obtain ⟨g, rfl⟩ :=
    (isGroupExtension_centerGaloisPointsHom (FiniteTypeCommHopfAlgCat.of k H) L).surjective x
  exact ⟨_, (adjointAut_map_centerQuotientι g).symm⟩

/-- The isomorphism `G_ad(L) ≅ G'_ad(L)` induced by an isomorphism `G_L ≅ G'_L`, written here from
the points of `G'_ad` to those of `G_ad` because `e` is the coordinate map. In general it does not
commute with the Galois actions. -/
noncomputable def adjointEquiv (e : baseChange (K := L) K ≅ baseChange (K := L) H) :
    GaloisPoints k (FiniteTypeCommHopfAlgCat.of k K).centerQuotient.obj L ≃*
      GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L :=
  (mapOverEquiv (FiniteTypeCommHopfAlgCat.centerQuotientIsoOver (K := .of k K) (H := .of k H)
    e)).symm

/-- **The action of the adjoint group is natural under isomorphisms over the extension**: the
isomorphism of adjoint groups induced by an isomorphism `G_L ≅ G'_L` corresponds to conjugation with
it. -/
@[simp]
theorem adjointAut_adjointEquiv (e : baseChange (K := L) K ≅ baseChange (K := L) H)
    (x : GaloisPoints k (FiniteTypeCommHopfAlgCat.of k K).centerQuotient.obj L) :
    adjointAut L H (adjointEquiv e x) = e.conjAut (adjointAut L K x) := by
  rw [adjointAut_eq, adjointAut_eq, conjAut_centralQuotientAut _ _
    ((FiniteTypeCommHopfAlgCat.of k H).faithfullyFlat_baseChangeMap_centerQuotientι L)
    ((FiniteTypeCommHopfAlgCat.of k H).isCentral_kernelHopfIdeal_baseChangeMap_centerQuotientι L)
    (FiniteTypeCommHopfAlgCat.centerQuotientIsoOver_inv_comp_baseChangeMap
      (K := .of k K) (H := .of k H) e).symm, adjointEquiv, mapOverEquiv_symm, mapOverEquiv_apply,
    Iso.symm_hom, baseChangeEquiv_mapOver]

/-- The identity induces the identity of the points of the adjoint group. -/
@[simp]
theorem adjointEquiv_refl : adjointEquiv (Iso.refl (baseChange (K := L) H)) = .refl _ :=
  MulEquiv.ext fun x ↦ adjointAut_injective <| by
    refine (adjointAut_adjointEquiv _ x).trans <| Aut.ext ?_
    rw [Iso.conjAut_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl, MulEquiv.refl_apply]

/-- The isomorphism of the points of the adjoint groups induced by a composite. -/
theorem adjointEquiv_trans {K' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k K']
    (f : baseChange (K := L) K' ≅ baseChange (K := L) K)
    (e : baseChange (K := L) K ≅ baseChange (K := L) H) :
    adjointEquiv (f ≪≫ e) = (adjointEquiv f).trans (adjointEquiv e) :=
  MulEquiv.ext fun x ↦ adjointAut_injective <| by
    rw [adjointAut_adjointEquiv, MulEquiv.trans_apply, adjointAut_adjointEquiv,
      adjointAut_adjointEquiv, Iso.trans_conjAut]

/-- The isomorphism of the points of the adjoint groups induced by the inverse. -/
@[simp]
theorem adjointEquiv_symm (e : baseChange (K := L) K ≅ baseChange (K := L) H) :
    (adjointEquiv e).symm = adjointEquiv e.symm :=
  MulEquiv.ext fun x ↦ by
    rw [MulEquiv.symm_apply_eq, ← MulEquiv.trans_apply, ← adjointEquiv_trans, Iso.symm_self_id,
      adjointEquiv_refl, MulEquiv.refl_apply]

end Field

end TauCeti.GaloisPoints
