/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.PointsAction
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Representable
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.QuotientIso
import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.InnerForm
import TauCeti.GroupTheory.FixedSubgroup.Orbit.Fiber

/-!
# Closed subgroups of the twisted centralizer

Let `G` be an affine group over a field `K` with coordinate ring `H`, let `σ` be an endomorphism of
a field extension `L / K` with fixed field `K`, and let `b ∈ G(L)`. The twisted centralizer `J_b`
(`TauCeti.CommHopfAlgCat.twistedCentralizer`) is an affine group over `K` with a closed embedding
`i : (J_b)_L → G_L`. This file describes the closed subgroups of `J_b` through their images in
`G_L`. As everywhere, a closed subgroup is given by its Hopf ideal, so inclusions are reversed.

* A closed subgroup `N` of `J_b` is determined by the image `i(N_L)`. If `σ` is an automorphism, a
  closed subgroup `Q` of `G_L` occurs as an image if and only if it is contained in `i((J_b)_L)` and
  satisfies `b σ(Q) b⁻¹ = Q`.
* Let `M` be a closed subgroup of `G` over `K` and suppose that `i(N_L) = y M_L y⁻¹` for some
  `y ∈ G(L)` such that `t = y⁻¹ b σ(y)` lies in `M(L)`. Then conjugation by `y` is an isomorphism
  over `K` from the twisted centralizer of `t` in `M` to `N`.

For the Frobenius of the completed maximal unramified extension of a nonarchimedean local field,
this is how Levi subgroups of `J_b` are again groups of the form `J_t`.

## Main definitions

* `TauCeti.CommHopfAlgCat.twistedCentralizerImage`: the image in `G_L` of a closed subgroup of
  `J_b`.
* `TauCeti.CommHopfAlgCat.twistedCentralizerIsoQuotient`: the isomorphism of the twisted centralizer
  of `t` in `M` with a closed subgroup of `J_b` with image `y M_L y⁻¹`.

## Main results

* `TauCeti.CommHopfAlgCat.twistedCentralizerImage_conjugate`: the map from closed subgroups of `J_b`
  to closed subgroups of `G_L` is equivariant for conjugation by `J_b(K)`.
* `TauCeti.CommHopfAlgCat.mem_range_twistedCentralizerImage_iff`: the closed subgroups of `G_L` that
  come from `J_b`.
* `TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff_of_twistedCentralizerImage_eq_smul`: the
  points of a closed subgroup of `J_b` with image `y M_L y⁻¹`.
* `TauCeti.CommHopfAlgCat.twistedCentralizerPointsMulEquiv_mapDomain_mkQuotient`,
  `TauCeti.CommHopfAlgCat.twistedCentralizerPointsMulEquiv_mapDomain_isoQuotient_inv`:
  on points, `twistedCentralizerIsoQuotient` is conjugation by `y⁻¹` from `N` to the twisted
  centralizer of `t`, and its inverse is conjugation by `y`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
* J. S. Milne, *Algebraic Groups* (2017), Appendix A (descent of closed subgroups).
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u

variable {K H L : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [Field L] [Algebra K L]

section Endomorphism

variable {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L))
  (b : WithConv (H →ₐ[K] L))

/-- **The image in `G_L` of a closed subgroup `N` of `J_b`**, under the closed embedding
`(J_b)_L → G_L`. The Hopf ideal of the image is the inverse image in `L ⊗[K] H` of the Hopf ideal of
`N_L`. The image determines `N`, and it determines inclusions, so this is an order embedding. -/
noncomputable def twistedCentralizerImage :
    HopfIdeal K (twistedCentralizer hσ b) ↪o HopfIdeal L (baseChange (K := L) (.of K H)) :=
  OrderEmbedding.ofMapLEIff
    (fun I ↦ (baseChangeHopfIdeal (K := L) I).comapOfSurjective
      (toBaseChangeTwistedCentralizer hσ b).hom (toBaseChangeTwistedCentralizer_surjective hσ b))
    fun I J ↦ (HopfIdeal.comapOfSurjective_le_comapOfSurjective_iff _ _).trans
      (baseChangeHopfIdeal_le_iff_of_faithfullyFlat I J)

/-- A function on `G_L` vanishes on the image of a closed subgroup of `J_b` exactly when its
restriction to `(J_b)_L` vanishes on the base change of this subgroup. -/
@[simp]
theorem mem_twistedCentralizerImage_iff {I : HopfIdeal K (twistedCentralizer hσ b)}
    {x : L ⊗[K] H} :
    x ∈ twistedCentralizerImage hσ b I ↔
      (toBaseChangeTwistedCentralizer hσ b).hom x ∈ baseChangeHopfIdeal (K := L) I :=
  HopfIdeal.mem_comapOfSurjective

/-- The Hopf ideal of the image is the inverse image of the base change under the coordinate map of
`(J_b)_L → G_L`. -/
theorem twistedCentralizerImage_apply (I : HopfIdeal K (twistedCentralizer hσ b)) :
    twistedCentralizerImage hσ b I = (baseChangeHopfIdeal (K := L) I).comapOfSurjective
      (toBaseChangeTwistedCentralizer hσ b).hom (toBaseChangeTwistedCentralizer_surjective hσ b) :=
  (rfl)

/-- **The image is equivariant for conjugation**: if `x ∈ J_b(K)` corresponds to `g ∈ G(L)`, then
the image of `x N x⁻¹` is the conjugate by `g` of the image of `N`. -/
theorem twistedCentralizerImage_conjugate (I : HopfIdeal K (twistedCentralizer hσ b))
    (x : WithConv (twistedCentralizer hσ b →ₐ[K] K)) :
    twistedCentralizerImage hσ b (I.conjugate x) =
      (twistedCentralizerRationalPointsMulEquiv hσ b x : WithConv (H →ₐ[K] L)) •
        twistedCentralizerImage hσ b I := by
  have h : baseChangeHopfIdeal (K := L) (I.conjugate x) =
      (baseChangeHopfIdeal (K := L) I).conjugate (AlgHom.pointsBaseChange L x) := by
    rw [AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ← smul_hopfIdeal_def]
    exact baseChangeHopfIdeal_conjugate_eq_smul I x
  rw [smul_hopfIdeal_def, ← mapDomain_toBaseChangeTwistedCentralizer_pointsBaseChange,
    twistedCentralizerImage_apply, twistedCentralizerImage_apply, h, BialgHom.mapDomain_apply]
  exact (HopfIdeal.conjugate_comapOfSurjective _ _
    (toBaseChangeTwistedCentralizer_surjective hσ b) _).symm

/-- A point `x` of `J_b` with values in `A` lies in the closed subgroup cut out by `I` exactly when
the point of `G_L` with values in `L ⊗[K] A` that it defines lies in the image of this subgroup. -/
theorem baseChangePointsMulEquiv_mem_quotientPointsSubgroup_twistedCentralizerImage_iff
    {A : Type u} [CommRing A] [Algebra K A] {I : HopfIdeal K (twistedCentralizer hσ b)}
    (x : WithConv (twistedCentralizer hσ b →ₐ[K] A)) :
    AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (R := L ⊗[K] A)
        (AlgHom.mapValue (Algebra.TensorProduct.comm K A L : A ⊗[K] L →ₐ[K] L ⊗[K] A)
          (twistedCentralizerPointsMulEquiv hσ b A x)) ∈
        quotientPointsSubgroup (baseChange (K := L) (.of K H)) (twistedCentralizerImage hσ b I)
          (CommAlgCat.of L (L ⊗[K] A)) ↔
      x ∈ quotientPointsSubgroup (twistedCentralizer hσ b) I (CommAlgCat.of K A) := by
  have h : (Algebra.TensorProduct.productMap (.id K (L ⊗[K] A))
      (IsScalarTower.toAlgHom K L (L ⊗[K] A))).comp
        (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (.id K L)) =
          (Algebra.TensorProduct.comm K A L : A ⊗[K] L →ₐ[K] L ⊗[K] A) := by
    ext <;> simp
  have hx := mapDomain_toBaseChangeTwistedCentralizer hσ b (A := L ⊗[K] A)
    (AlgHom.baseChangePointsMulEquiv
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A) x))
  rw [MulEquiv.symm_apply_apply, ← mapValue_twistedCentralizerPointsMulEquiv,
    AlgHom.mapValue_mapValue, h] at hx
  rw [← hx, twistedCentralizerImage_apply]
  refine (BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff _ _ _ _ _).trans ?_
  refine (mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem I _).symm.trans ?_
  exact mapValue_mem_quotientPointsSubgroup_iff _ I
    (Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective) x

/-- **The points of a closed subgroup of `J_b` with image `y M_L y⁻¹`.** Let `M` be a closed
subgroup of `G` over `K` and let `y ∈ G(L)`. If a closed subgroup of `J_b` has the image
`y M_L y⁻¹` in `G_L`, then its points over `A` are the `g ∈ J_b(A)` with `y⁻¹ g y ∈ M(A ⊗[K] L)`. -/
theorem mem_quotientPointsSubgroup_iff_of_twistedCentralizerImage_eq_smul
    {A : Type u} [CommRing A] [Algebra K A] {I : HopfIdeal K (twistedCentralizer hσ b)}
    {M : HopfIdeal K H} {y : WithConv (H →ₐ[K] L)}
    (hI : twistedCentralizerImage hσ b I = y • baseChangeHopfIdeal (K := L) (H := .of K H) M)
    (x : WithConv (twistedCentralizer hσ b →ₐ[K] A)) :
    x ∈ quotientPointsSubgroup (twistedCentralizer hσ b) I (CommAlgCat.of K A) ↔
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y)⁻¹ *
          twistedCentralizerPointsMulEquiv hσ b A x *
          AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y ∈
        quotientPointsSubgroup (.of K H) M (CommAlgCat.of K (A ⊗[K] L)) := by
  let c : A ⊗[K] L →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.comm K A L
  have hc : c.comp Algebra.TensorProduct.includeRight =
      (Algebra.ofId L (L ⊗[K] A)).restrictScalars K := by
    ext; simp [c, Algebra.ofId_apply]
  rw [← baseChangePointsMulEquiv_mem_quotientPointsSubgroup_twistedCentralizerImage_iff, hI,
    smul_hopfIdeal_def]
  refine (extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate _ _ _ _).symm.trans
    ?_
  have hy : HopfAlgebra.extendPoint (baseChange (K := L) (.of K H)) (CommAlgCat.of L (L ⊗[K] A))
      (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) y) =
        AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (AlgHom.mapValue c
          (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y)) := by
    rw [AlgHom.mapValue_mapValue, hc, ← AlgHom.mapValue_baseChangePointsMulEquiv,
      HopfAlgebra.extendPoint_apply, AlgHom.mapValue_apply]
  have hcinj : Function.Injective c := (Algebra.TensorProduct.comm K A L).injective
  rw [hy, ← mapValue_mem_quotientPointsSubgroup_iff (.of K H) M hcinj]
  refine Iff.trans ?_ (mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem
    (H := .of K H) (K := L) (R := L ⊗[K] A) M _).symm
  simp only [map_mul, map_inv, c]

section Iso

open _root_.CommHopfAlgCat (quotient mkQuotient mkQuotient_surjective)

variable {I : HopfIdeal K (twistedCentralizer hσ b)} {M : HopfIdeal K H} {y : WithConv (H →ₐ[K] L)}
  {t : WithConv (quotient (.of K H) M →ₐ[K] L)}

/-- The relation `t = y⁻¹ b σ(y)` for the images in `A ⊗[K] L`. -/
private theorem mapDomain_mapValue_includeRight_eq
    (ht : BialgHom.mapDomain (mkQuotient (.of K H) M).hom t = y⁻¹ * b * AlgHom.mapValue σ y)
    (A : Type u) [CommRing A] [Algebra K A] :
    BialgHom.mapDomain (mkQuotient (.of K H) M).hom
        (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) t) =
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y)⁻¹ *
        AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) b *
        AlgHom.mapValue (Algebra.TensorProduct.map (.id K A) σ)
          (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y) := by
  rw [BialgHom.mapDomain_mapValue_apply, ht, map_mul, map_mul, map_inv, AlgHom.mapValue_mapValue,
    AlgHom.mapValue_mapValue, Algebra.TensorProduct.map_comp_includeRight]

/-- The twisted centralizer with coefficients in `A` as the fixed subgroup of an inner twist. -/
private theorem twistedCentralizerBaseChange_eq {H : Type u} [CommRing H] [HopfAlgebra K H]
    (σ : L →ₐ[K] L) (b : WithConv (H →ₐ[K] L)) (A : Type u) [CommRing A] [Algebra K A] :
    AlgHom.twistedCentralizerBaseChange σ A b =
      fixedSubgroup ((MulAut.conj (AlgHom.mapValue
        (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) b) :
          WithConv (H →ₐ[K] A ⊗[K] L) →* WithConv (H →ₐ[K] A ⊗[K] L)).comp
            (AlgHom.mapValue (Algebra.TensorProduct.map (.id K A) σ))) := by
  rw [AlgHom.twistedCentralizerBaseChange_eq_fixedSubgroup, AlgHom.innerTwist_def]

section

variable (hI : twistedCentralizerImage hσ b I = y • baseChangeHopfIdeal (K := L) (H := .of K H) M)
  (ht : BialgHom.mapDomain (mkQuotient (.of K H) M).hom t = y⁻¹ * b * AlgHom.mapValue σ y)

include hI in
/-- The points of the closed subgroup of `J_b` with image `y M_L y⁻¹` are the stabilizer of the
coset `y M` in `J_b`. -/
private theorem mem_quotientPointsSubgroup_iff_mem_stabilizer (A : Type u) [CommRing A]
    [Algebra K A] (x : WithConv (twistedCentralizer hσ b →ₐ[K] A)) :
    x ∈ quotientPointsSubgroup (twistedCentralizer hσ b) I (CommAlgCat.of K A) ↔
      (twistedCentralizerPointsMulEquiv hσ b A).trans
          (.subgroupCongr (twistedCentralizerBaseChange_eq σ b A)) x ∈
        MulAction.stabilizer _ (AlgHom.mapValue
          (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y •
            ((1 : WithConv (H →ₐ[K] A ⊗[K] L)) : WithConv (H →ₐ[K] A ⊗[K] L) ⧸
              (BialgHom.mapDomain (A := A ⊗[K] L) (mkQuotient (.of K H) M).hom).range)) := by
  rw [mem_quotientPointsSubgroup_iff_of_twistedCentralizerImage_eq_smul hσ b hI,
    MulAction.mem_stabilizer_iff, Subgroup.smul_def, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, ← inv_smul_eq_iff, smul_smul, smul_smul,
    ← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]
  exact (Set.ext_iff.mp (_root_.CommHopfAlgCat.range_mapDomain_mkQuotient (.of K H) M) _).symm

/-- The points of the closed subgroup of `J_b` with image `y M_L y⁻¹` are those of the
`σ`-centralizer of `t` in `M`, if `t = y⁻¹ b σ(y)`. -/
private noncomputable def quotientPointsMulEquiv (A : Type u) [CommRing A] [Algebra K A] :
    WithConv (quotient (twistedCentralizer hσ b) I →ₐ[K] A) ≃*
      AlgHom.twistedCentralizerBaseChange σ A t :=
  (quotientPointsMulEquivOfMemIff (A := CommAlgCat.of K A) _ I _ _
    (mem_quotientPointsSubgroup_iff_mem_stabilizer hσ b hI A)).trans <|
      ((BialgHom.mapDomain (mkQuotient (.of K H) M).hom).fixedSubgroupEquivStabilizer
        (BialgHom.mapValue_mapDomain _ _)
        (BialgHom.mapDomain_injective_of_surjective _ (mkQuotient_surjective (.of K H) M))
        (MulAction.stabilizer_quotient _).symm
        (mapDomain_mapValue_includeRight_eq b ht A)).symm.trans
          (.subgroupCongr (twistedCentralizerBaseChange_eq σ t A).symm)

/-- The bijection `quotientPointsMulEquiv` is conjugation by `y⁻¹` in `G`. -/
private theorem mapDomain_quotientPointsMulEquiv (A : Type u) [CommRing A] [Algebra K A]
    (x : WithConv (quotient (twistedCentralizer hσ b) I →ₐ[K] A)) :
    BialgHom.mapDomain (mkQuotient (.of K H) M).hom (quotientPointsMulEquiv hσ b hI ht A x :
        WithConv (quotient (.of K H) M →ₐ[K] A ⊗[K] L)) =
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y)⁻¹ *
        twistedCentralizerPointsMulEquiv hσ b A
          (BialgHom.mapDomain (mkQuotient (twistedCentralizer hσ b) I).hom x) *
        AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y := by
  rw [quotientPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.map_fixedSubgroupEquivStabilizer_symm_apply,
    coe_quotientPointsMulEquivOfMemIff, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    coe_quotientPointsHom]

private theorem mapValue_quotientPointsMulEquiv {A B : Type u} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (x : WithConv (quotient (twistedCentralizer hσ b) I →ₐ[K] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.map φ (.id K L))
        (quotientPointsMulEquiv hσ b hI ht A x :
          WithConv (quotient (.of K H) M →ₐ[K] A ⊗[K] L)) =
      quotientPointsMulEquiv hσ b hI ht B (AlgHom.mapValue φ x) := by
  refine BialgHom.mapDomain_injective_of_surjective _ (mkQuotient_surjective (.of K H) M) ?_
  rw [BialgHom.mapDomain_mapValue_apply, mapDomain_quotientPointsMulEquiv,
    mapDomain_quotientPointsMulEquiv, BialgHom.mapDomain_mapValue_apply,
    ← mapValue_twistedCentralizerPointsMulEquiv]
  simp only [map_mul, map_inv, AlgHom.mapValue_mapValue,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]

/-- **Closed subgroups of `J_b` as twisted centralizers.** Let `M` be a closed subgroup of `G` over
`K` and `y ∈ G(L)`. Suppose that a closed subgroup `N` of `J_b` has the image `y M_L y⁻¹` in `G_L`,
and let `t ∈ M(L)` be the element `y⁻¹ b σ(y)`. Then `N` is isomorphic over `K` to the
`σ`-centralizer of `t` in `M`. The isomorphism is given by its coordinate map. So on points `.hom`
induces the map `x ↦ y⁻¹ x y` from `N` to the twisted centralizer of `t`
(`twistedCentralizerPointsMulEquiv_mapDomain_mkQuotient`), and `.inv` induces the map `m ↦ y m y⁻¹`
in the opposite direction
(`twistedCentralizerPointsMulEquiv_mapDomain_isoQuotient_inv`). -/
noncomputable def twistedCentralizerIsoQuotient :
    twistedCentralizer hσ t ≅ quotient (twistedCentralizer hσ b) I :=
  twistedCentralizerIsoOfPoints hσ t _ (fun A ↦ quotientPointsMulEquiv hσ b hI ht A)
    fun φ x ↦ mapValue_quotientPointsMulEquiv hσ b hI ht φ.hom x

/-- On points, `(twistedCentralizerIsoQuotient hσ b hI ht).hom` is conjugation by `y⁻¹`: a point `x`
of the closed subgroup of `J_b`, as an element of `G(A ⊗[K] L)`, is `y m y⁻¹` for its image `m` in
the `σ`-centralizer of `t` in `M`. -/
theorem twistedCentralizerPointsMulEquiv_mapDomain_mkQuotient {A : Type u} [CommRing A]
    [Algebra K A] (x : WithConv (quotient (twistedCentralizer hσ b) I →ₐ[K] A)) :
    (twistedCentralizerPointsMulEquiv hσ b A
        (BialgHom.mapDomain (mkQuotient (twistedCentralizer hσ b) I).hom x) :
          WithConv (H →ₐ[K] A ⊗[K] L)) =
      AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y *
        BialgHom.mapDomain (mkQuotient (.of K H) M).hom
          (twistedCentralizerPointsMulEquiv hσ t A (BialgHom.mapDomain
            (twistedCentralizerIsoQuotient hσ b hI ht).hom.hom x) :
              WithConv (quotient (.of K H) M →ₐ[K] A ⊗[K] L)) *
        (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y)⁻¹ := by
  have key : twistedCentralizerPointsMulEquiv hσ t A (BialgHom.mapDomain
      (twistedCentralizerIsoQuotient hσ b hI ht).hom.hom x) =
        quotientPointsMulEquiv hσ b hI ht A x := by
    rw [BialgHom.mapDomain_apply]
    exact twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoOfPoints_hom hσ t _
      (fun A ↦ quotientPointsMulEquiv hσ b hI ht A)
      (fun φ x ↦ mapValue_quotientPointsMulEquiv hσ b hI ht φ.hom x) (CommAlgCat.of K A) x
  rw [key, mapDomain_quotientPointsMulEquiv]
  group

/-- On points, `(twistedCentralizerIsoQuotient hσ b hI ht).inv` is conjugation by `y`: it sends a
point `m` of the `σ`-centralizer of `t` in `M` to the point `y m y⁻¹` of the closed subgroup of
`J_b`. -/
theorem twistedCentralizerPointsMulEquiv_mapDomain_isoQuotient_inv {A : Type u}
    [CommRing A] [Algebra K A] (m : WithConv (twistedCentralizer hσ t →ₐ[K] A)) :
    (twistedCentralizerPointsMulEquiv hσ b A
        (BialgHom.mapDomain (mkQuotient (twistedCentralizer hσ b) I).hom
          (BialgHom.mapDomain (twistedCentralizerIsoQuotient hσ b hI ht).inv.hom m)) :
          WithConv (H →ₐ[K] A ⊗[K] L)) =
      AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y *
        BialgHom.mapDomain (mkQuotient (.of K H) M).hom
          (twistedCentralizerPointsMulEquiv hσ t A m :
            WithConv (quotient (.of K H) M →ₐ[K] A ⊗[K] L)) *
        (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L) y)⁻¹ := by
  rw [twistedCentralizerPointsMulEquiv_mapDomain_mkQuotient hσ b hI ht, ← MonoidHom.comp_apply
    (BialgHom.mapDomain (twistedCentralizerIsoQuotient hσ b hI ht).hom.hom),
    ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, Iso.hom_inv_id,
    hom_id_eq_bialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]

end

end Iso

end Endomorphism

section Automorphism

variable {σ : L ≃ₐ[K] L}
  (hσ : ∀ x, (σ : L →ₐ[K] L) x = x → x ∈ Set.range (algebraMap K L)) (b : WithConv (H →ₐ[K] L))

/-- **The operator `Ad(b) ∘ σ` on the subgroups of `(J_b)_L`**: the image under `(J_b)_L → G_L` of
the conjugate `σ(N)` of a closed subgroup `N` of `(J_b)_L` is `b σ(i(N)) b⁻¹`. -/
theorem smul_mapBaseChangeHopfIdeal_comapOfSurjective_toBaseChangeTwistedCentralizer
    (I : HopfIdeal L (baseChange (K := L) (twistedCentralizer hσ b))) :
    b • mapBaseChangeHopfIdeal σ (I.comapOfSurjective (toBaseChangeTwistedCentralizer hσ b).hom
        (toBaseChangeTwistedCentralizer_surjective hσ b)) =
      (mapBaseChangeHopfIdeal σ I).comapOfSurjective (toBaseChangeTwistedCentralizer hσ b).hom
        (toBaseChangeTwistedCentralizer_surjective hσ b) := by
  ext x
  have h := DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom
    (conjIso_hom_comp_scalarConj_toBaseChangeTwistedCentralizer hσ b)) x
  rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom, BialgHom.comp_apply,
    BialgHom.scalarConj_apply] at h
  rw [mem_smul_hopfIdeal_iff, mem_mapBaseChangeHopfIdeal_iff, HopfIdeal.mem_comapOfSurjective,
    HopfIdeal.mem_comapOfSurjective, mem_mapBaseChangeHopfIdeal_iff, ← h]
  simp only [ScalarAut.tensorProductMap_eq_smul, ← AlgEquiv.aut_inv, ScalarAut.inv_smul_smul_tensor]

/-- If `σ` has fixed field `K`, then a closed subgroup of `G_L` that is fixed by `σ` is the base
change of a closed subgroup of `G`. -/
private theorem exists_baseChangeHopfIdeal_eq {H : _root_.CommHopfAlgCat.{u} K}
    (hσ : ∀ x, (σ : L →ₐ[K] L) x = x → x ∈ Set.range (algebraMap K L))
    {I : HopfIdeal L (baseChange (K := L) H)} (hI : mapBaseChangeHopfIdeal σ I = I) :
    ∃ J : HopfIdeal K H, baseChangeHopfIdeal (K := L) J = I := by
  -- `I` descends to `K` as a subspace. Hence it is stable under all automorphisms of `L / K`, and
  -- its coefficient Hopf ideal descends it as a Hopf ideal.
  have : Algebra.IsInvariant K L (L ≃ₐ[K] L) := ⟨fun x hx ↦ hσ x (hx σ)⟩
  let W : Submodule L (L ⊗[K] H) := I.toIdeal.restrictScalars L
  have hW := W.baseChange_comap_eq_of_forall_algEquiv_smul_mem hσ fun x hx ↦ by
    rw [← ScalarAut.tensorProductMap_eq_smul]
    exact HopfIdeal.mem_toIdeal.mpr
      (hI ▸ (mem_mapBaseChangeHopfIdeal_map_iff σ I x).mpr (HopfIdeal.mem_toIdeal.mp hx))
  classical
  exact ⟨_, Module.Basis.baseChangeHopfIdeal_coefficientHopfIdeal_of_forall_map_mem
    (Module.Free.chooseBasis K L) I (W.existsUnique_baseChange_eq_iff_forall_map_mem.mp
      ⟨_, hW, fun p hp ↦ Submodule.baseChange_injective (hp.trans hW.symm)⟩)⟩

/-- **The closed subgroups of `G_L` that come from `J_b`.** A closed subgroup `Q` of `G_L` is the
image of a closed subgroup of `J_b` over `K` if and only if it is contained in the image of
`(J_b)_L` and satisfies `b σ(Q) b⁻¹ = Q`. -/
theorem mem_range_twistedCentralizerImage_iff
    {Q : HopfIdeal L (baseChange (K := L) (.of K H))} :
    Q ∈ Set.range (twistedCentralizerImage hσ b) ↔
      HopfIdeal.kerOfSurjective (toBaseChangeTwistedCentralizer hσ b).hom
          (toBaseChangeTwistedCentralizer_surjective hσ b) ≤ Q ∧
        b • mapBaseChangeHopfIdeal σ Q = Q := by
  constructor
  · rintro ⟨I, rfl⟩
    rw [twistedCentralizerImage_apply,
      smul_mapBaseChangeHopfIdeal_comapOfSurjective_toBaseChangeTwistedCentralizer,
      mapBaseChangeHopfIdeal_baseChangeHopfIdeal]
    exact ⟨fun x hx ↦ HopfIdeal.mem_comapOfSurjective.mpr <|
      ((HopfIdeal.mem_kerOfSurjective _ _).mp hx).symm ▸ zero_mem _, rfl⟩
  · rintro ⟨hle, hQ⟩
    obtain ⟨I, hI⟩ := (HopfIdeal.relIsoOfSurjective _ _).surjective ⟨Q, hle⟩
    obtain rfl := congrArg Subtype.val hI
    rw [HopfIdeal.coe_relIsoOfSurjective_apply,
      smul_mapBaseChangeHopfIdeal_comapOfSurjective_toBaseChangeTwistedCentralizer,
      HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff] at hQ
    obtain ⟨J, rfl⟩ := exists_baseChangeHopfIdeal_eq hσ hQ
    exact ⟨J, by rw [twistedCentralizerImage_apply, HopfIdeal.coe_relIsoOfSurjective_apply]⟩

end Automorphism

end TauCeti.CommHopfAlgCat
