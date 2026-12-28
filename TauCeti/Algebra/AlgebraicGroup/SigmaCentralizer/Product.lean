/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Representable

/-!
# The `σ`-centralizer of a point of a product

Let `G = Spec H` and `G' = Spec H'` be affine groups over `K`, and let `σ` be an endomorphism of a
`K`-algebra `L`. A point `b` of `G × G'` with values in `L` is a pair `(b₁, b₂)`, where `b₁` and
`b₂` are the restrictions of `b` to `H` and to `H'`. The equation `g b = b σ(g)` can be checked on
the two components, so the `σ`-centralizer of `b` is the product of the `σ`-centralizers of `b₁` and
`b₂`.

## Main declarations

* `AlgHom.map_pointsMulEquiv_twistedCentralizerBaseChange`: the statement for the groups of points.
* `TauCeti.CommHopfAlgCat.twistedCentralizerTensorProductIso`: the isomorphism of affine groups
  `J_b ≅ J_{b₁} × J_{b₂}` when `L` is a field with fixed field `K`. Its components on points are
  given by `mapDomain_includeLeft_twistedCentralizerTensorProductIso_hom`,
  `mapDomain_includeLeft_twistedCentralizerTensorProductIso_inv` and the versions for `includeRight`
  in the same namespace.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
-/

public section

open CategoryTheory WithConv
open TauCeti.AffineGroup.Product TauCeti.Bialgebra.TensorProduct
open scoped TensorProduct

universe u

/-- **The `σ`-centralizer of a point of a product**, on points: the `σ`-centralizer of `b` in
`(G × G')(A ⊗[R] L) = G(A ⊗[R] L) × G'(A ⊗[R] L)` is the product of the `σ`-centralizers of the
components of `b`. -/
theorem AlgHom.map_pointsMulEquiv_twistedCentralizerBaseChange {R H H' L A : Type*}
    [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring H'] [HopfAlgebra R H']
    [CommSemiring L] [Algebra R L] [CommSemiring A] [Algebra R A] (σ : L →ₐ[R] L)
    (b : WithConv (H ⊗[R] H' →ₐ[R] L)) :
    (AlgHom.twistedCentralizerBaseChange σ A b).map
      (pointsMulEquiv (R := R) (H₁ := H) (H₂ := H') (A := A ⊗[R] L) : _ →* _) =
      (AlgHom.twistedCentralizerBaseChange σ A (BialgHom.mapDomain includeLeft b)).prod
        (AlgHom.twistedCentralizerBaseChange σ A (BialgHom.mapDomain includeRight b)) := by
  ext p
  obtain ⟨g, rfl⟩ := pointsMulEquiv.surjective p
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply,
    Subgroup.mem_prod]
  simp only [AlgHom.mem_twistedCentralizerBaseChange_iff]
  rw [← (pointsMulEquiv (R := R) (H₁ := H) (H₂ := H') (A := A ⊗[R] L)).injective.eq_iff, map_mul,
    map_mul, pointsMulEquiv_mapValue, pointsMulEquiv_mapValue, Prod.ext_iff]
  simp only [pointsMulEquiv_apply, Prod.fst_mul, Prod.snd_mul]

namespace TauCeti.CommHopfAlgCat

variable {K H H' L : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [CommRing H']
  [HopfAlgebra K H'] [Field L] [Algebra K L]
  {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L))
  (b : WithConv (H ⊗[K] H' →ₐ[K] L))

/-- If an isomorphism `e : G ≃* N × M` carries a subgroup `S` to `T × U`, then `S` is isomorphic to
`T × U`. -/
private def subgroupProdMulEquiv {G N M : Type*} [Group G] [Group N] [Group M] (e : G ≃* N × M)
    {S : Subgroup G} {T : Subgroup N} {U : Subgroup M} (h : S.map (e : G →* N × M) = T.prod U) :
    S ≃* T × U :=
  (e.subgroupMap S).trans ((MulEquiv.subgroupCongr h).trans (T.prodEquiv U))

private theorem coe_subgroupProdMulEquiv_symm {G N M : Type*} [Group G] [Group N] [Group M]
    (e : G ≃* N × M) {S : Subgroup G} {T : Subgroup N} {U : Subgroup M}
    (h : S.map (e : G →* N × M) = T.prod U) (y : T × U) :
    ((subgroupProdMulEquiv e h).symm y : G) = e.symm (↑y.1, ↑y.2) := by
  -- Mathlib has no lemma for the components of `Subgroup.prodEquiv`, which are the projections.
  have hprod : ((T.prodEquiv U).symm y : N × M) = (↑y.1, ↑y.2) := rfl
  rw [subgroupProdMulEquiv, MulEquiv.eq_symm_apply, ← MulEquiv.coe_subgroupMap_apply,
    MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply, MulEquiv.symm_trans_apply,
    MulEquiv.subgroupCongr_symm_apply, hprod]

private noncomputable def tensorProductPointsMulEquiv (A : Type u) [CommRing A] [Algebra K A] :
    WithConv (twistedCentralizer hσ (BialgHom.mapDomain includeLeft b) ⊗[K]
        twistedCentralizer hσ (BialgHom.mapDomain includeRight b) →ₐ[K] A) ≃*
      AlgHom.twistedCentralizerBaseChange σ A b :=
  (pointsMulEquiv (A := A)).trans (((twistedCentralizerPointsMulEquiv hσ _ A).prodCongr
    (twistedCentralizerPointsMulEquiv hσ _ A)).trans
      (subgroupProdMulEquiv pointsMulEquiv
        (AlgHom.map_pointsMulEquiv_twistedCentralizerBaseChange σ b)).symm)

variable {A : Type u} [CommRing A] [Algebra K A]
  (x : WithConv (twistedCentralizer hσ (BialgHom.mapDomain includeLeft b) ⊗[K]
    twistedCentralizer hσ (BialgHom.mapDomain includeRight b) →ₐ[K] A))
  (y : WithConv (twistedCentralizer hσ b →ₐ[K] A))

private theorem coe_tensorProductPointsMulEquiv :
    (tensorProductPointsMulEquiv hσ b A x : WithConv (H ⊗[K] H' →ₐ[K] A ⊗[K] L)) =
      pointsMulEquiv.symm
        ((twistedCentralizerPointsMulEquiv hσ _ A (BialgHom.mapDomain includeLeft x) :
            WithConv (H →ₐ[K] A ⊗[K] L)),
          (twistedCentralizerPointsMulEquiv hσ _ A (BialgHom.mapDomain includeRight x) :
            WithConv (H' →ₐ[K] A ⊗[K] L))) := by
  -- Mathlib has no lemma for the components of `MulEquiv.prodCongr`, which are the two maps.
  have hcongr {G G' N N' : Type _} [Group G] [Group G'] [Group N] [Group N'] (e : G ≃* G')
      (f : N ≃* N') (p : G × N) : e.prodCongr f p = (e p.1, f p.2) := rfl
  rw [tensorProductPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, hcongr,
    coe_subgroupProdMulEquiv_symm, pointsMulEquiv_apply]

private theorem mapDomain_tensorProductPointsMulEquiv :
    BialgHom.mapDomain includeLeft
          (tensorProductPointsMulEquiv hσ b A x : WithConv (H ⊗[K] H' →ₐ[K] A ⊗[K] L)) =
        twistedCentralizerPointsMulEquiv hσ _ A (BialgHom.mapDomain includeLeft x) ∧
      BialgHom.mapDomain includeRight
          (tensorProductPointsMulEquiv hσ b A x : WithConv (H ⊗[K] H' →ₐ[K] A ⊗[K] L)) =
        twistedCentralizerPointsMulEquiv hσ _ A (BialgHom.mapDomain includeRight x) := by
  rw [coe_tensorProductPointsMulEquiv]
  exact Prod.ext_iff.1 ((pointsMulEquiv_apply _).symm.trans
    ((pointsMulEquiv (R := K) (H₁ := H) (H₂ := H')).apply_symm_apply _))

private theorem mapValue_tensorProductPointsMulEquiv {B : Type u} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) :
    AlgHom.mapValue (Algebra.TensorProduct.map φ (.id K L))
        (tensorProductPointsMulEquiv hσ b A x : WithConv (H ⊗[K] H' →ₐ[K] A ⊗[K] L)) =
      tensorProductPointsMulEquiv hσ b B (AlgHom.mapValue φ x) := by
  rw [coe_tensorProductPointsMulEquiv, coe_tensorProductPointsMulEquiv,
    mapValue_pointsMulEquiv_symm_apply, mapValue_twistedCentralizerPointsMulEquiv,
    mapValue_twistedCentralizerPointsMulEquiv, BialgHom.mapDomain_mapValue_apply,
    BialgHom.mapDomain_mapValue_apply]

/-- **The `σ`-centralizer of a point of a product of affine groups** is the product of the
`σ`-centralizers of its two components. -/
noncomputable def twistedCentralizerTensorProductIso :
    twistedCentralizer hσ b ≅ _root_.CommHopfAlgCat.of K
      (twistedCentralizer hσ (BialgHom.mapDomain includeLeft b) ⊗[K]
        twistedCentralizer hσ (BialgHom.mapDomain includeRight b)) :=
  twistedCentralizerIsoOfPoints hσ b _ (fun A ↦ tensorProductPointsMulEquiv hσ b A)
    fun φ x ↦ mapValue_tensorProductPointsMulEquiv hσ b x φ.hom

private theorem twistedCentralizerPointsMulEquiv_mapDomain_tensorProductIso_hom :
    twistedCentralizerPointsMulEquiv hσ b A (BialgHom.mapDomain
      (twistedCentralizerTensorProductIso hσ b).hom.hom x) =
        tensorProductPointsMulEquiv hσ b A x := by
  rw [BialgHom.mapDomain_apply]
  exact twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoOfPoints_hom hσ b
    (.of K (twistedCentralizer hσ (BialgHom.mapDomain includeLeft b) ⊗[K]
      twistedCentralizer hσ (BialgHom.mapDomain includeRight b)))
    (fun A ↦ tensorProductPointsMulEquiv hσ b A)
    (fun φ x ↦ mapValue_tensorProductPointsMulEquiv hσ b x φ.hom) (.of K A) x

private theorem tensorProductPointsMulEquiv_mapDomain_tensorProductIso_inv :
    tensorProductPointsMulEquiv hσ b A (BialgHom.mapDomain
      (twistedCentralizerTensorProductIso hσ b).inv.hom y) =
        twistedCentralizerPointsMulEquiv hσ b A y := by
  rw [BialgHom.mapDomain_apply (twistedCentralizerTensorProductIso hσ b).inv.hom y]
  exact apply_comp_twistedCentralizerIsoOfPoints_inv hσ b
    (.of K (twistedCentralizer hσ (BialgHom.mapDomain includeLeft b) ⊗[K]
      twistedCentralizer hσ (BialgHom.mapDomain includeRight b)))
    (fun A ↦ tensorProductPointsMulEquiv hσ b A)
    (fun φ x ↦ mapValue_tensorProductPointsMulEquiv hσ b x φ.hom) (.of K A) y

/-- The first component of `twistedCentralizerTensorProductIso` on points. -/
theorem mapDomain_includeLeft_twistedCentralizerTensorProductIso_hom :
    BialgHom.mapDomain includeLeft (twistedCentralizerPointsMulEquiv hσ b A (BialgHom.mapDomain
        (twistedCentralizerTensorProductIso hσ b).hom.hom x) :
          WithConv (H ⊗[K] H' →ₐ[K] A ⊗[K] L)) =
      twistedCentralizerPointsMulEquiv hσ _ A (BialgHom.mapDomain includeLeft x) := by
  rw [twistedCentralizerPointsMulEquiv_mapDomain_tensorProductIso_hom,
    (mapDomain_tensorProductPointsMulEquiv hσ b x).1]

/-- The first component of the inverse of `twistedCentralizerTensorProductIso` on points. -/
theorem mapDomain_includeLeft_twistedCentralizerTensorProductIso_inv :
    (twistedCentralizerPointsMulEquiv hσ _ A (BialgHom.mapDomain includeLeft (BialgHom.mapDomain
        (twistedCentralizerTensorProductIso hσ b).inv.hom y)) : WithConv (H →ₐ[K] A ⊗[K] L)) =
      BialgHom.mapDomain includeLeft
        (twistedCentralizerPointsMulEquiv hσ b A y : WithConv (H ⊗[K] H' →ₐ[K] A ⊗[K] L)) := by
  rw [← tensorProductPointsMulEquiv_mapDomain_tensorProductIso_inv,
    (mapDomain_tensorProductPointsMulEquiv hσ b _).1]

/-- The second component of `twistedCentralizerTensorProductIso` on points. -/
theorem mapDomain_includeRight_twistedCentralizerTensorProductIso_hom :
    BialgHom.mapDomain includeRight (twistedCentralizerPointsMulEquiv hσ b A (BialgHom.mapDomain
        (twistedCentralizerTensorProductIso hσ b).hom.hom x) :
          WithConv (H ⊗[K] H' →ₐ[K] A ⊗[K] L)) =
      twistedCentralizerPointsMulEquiv hσ _ A (BialgHom.mapDomain includeRight x) := by
  rw [twistedCentralizerPointsMulEquiv_mapDomain_tensorProductIso_hom,
    (mapDomain_tensorProductPointsMulEquiv hσ b x).2]

/-- The second component of the inverse of `twistedCentralizerTensorProductIso` on points. -/
theorem mapDomain_includeRight_twistedCentralizerTensorProductIso_inv :
    (twistedCentralizerPointsMulEquiv hσ _ A (BialgHom.mapDomain includeRight (BialgHom.mapDomain
        (twistedCentralizerTensorProductIso hσ b).inv.hom y)) : WithConv (H' →ₐ[K] A ⊗[K] L)) =
      BialgHom.mapDomain includeRight
        (twistedCentralizerPointsMulEquiv hσ b A y : WithConv (H ⊗[K] H' →ₐ[K] A ⊗[K] L)) := by
  rw [← tensorProductPointsMulEquiv_mapDomain_tensorProductIso_inv,
    (mapDomain_tensorProductPointsMulEquiv hσ b _).2]

end TauCeti.CommHopfAlgCat
