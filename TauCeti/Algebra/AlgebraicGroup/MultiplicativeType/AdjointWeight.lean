/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
public import TauCeti.Algebra.Bialgebra.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.Lift
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv

/-!
# Adjoint weights and Weyl groups over a splitting field, with their Galois action

Let `f : H → A` be the coordinate map of a homomorphism `T → G` of affine groups over a field `k`,
and let `K / k` be an extension over which `T` becomes diagonalizable: `K ⊗[k] A` is spanned by its
group-like elements, the characters `X` of `T_K`. Then `K ⊗[k] A` is the group algebra `K[X]`, and
`f` becomes a map `K ⊗[k] H → K[X]` (`BialgHom.characterRestriction`), to which the adjoint weights
and the Weyl group of a diagonalizable subgroup apply. No choice of coordinates on `T_K` enters, so
the automorphisms of `K` over `k` act on everything.

This file proves that the nontrivial adjoint weights and the Weyl group are defined over `k`:

* the nontrivial adjoint weights are unchanged by a further extension of `K`, and are permuted by
  `K ≃ₐ[k] K`;
* `K ≃ₐ[k] K` normalizes the Weyl group in the automorphism group of `X`.

For a maximal torus `T` of a reductive group and `K` an algebraic closure, the nontrivial adjoint
weights are the absolute roots, and these are the Galois actions on the absolute roots and on the
absolute Weyl group.

It also compares two homomorphisms `T → G` and `T' → G'` of affine groups over `k`, where `T` and
`T'` become diagonalizable over `K`, through a homomorphism `ψ : G_K → G'_K` which need not be
defined over `k`. An isomorphism between the characters of `T_K` and `T'_K` can be induced by
conjugation by a `K`-point of `G'` (`BialgHom.IsConjugationEquiv`), after `T_K` is mapped to `G'_K`
by `ψ`. An automorphism `σ` of `K` over `k` carries the isomorphisms induced through `ψ` to those
induced through the conjugate of `ψ` by `σ`. The Weyl group is the case in which both homomorphisms
are the same closed immersion `T → G` and `ψ` is the identity of `G_K`.

## Main definitions

* `BialgHom.characterRestriction`: the restriction of functions on `G_K` to `T_K`, as a map to the
  group algebra of the characters of `T_K`.

## Main results

* `BialgHom.characterRestriction_comp`: the restriction of functions to characters is natural.
* `BialgHom.characterRestriction_eq_domCongr_of_map_eq`: the restriction does not depend on the
  ground field.
* `BialgHom.characterRestriction_mkQuotient_eq_zero_iff`: the kernel of the restriction to a closed
  subgroup `T` is the base change of the ideal of `T`.
* `BialgHom.groupLikeScalarTowerEquiv_mem_nontrivialAdjointWeights_iff`: the nontrivial adjoint
  weights are unchanged by an extension of the splitting field.
* `BialgHom.mem_nontrivialAdjointWeights_iff_of_val_eq_map`: the same for an embedding of splitting
  fields.
* `BialgHom.smul_mem_nontrivialAdjointWeights_iff`: the automorphisms of the splitting field permute
  the nontrivial adjoint weights.
* `BialgHom.symm_trans_trans_groupLikeScalarTowerEquiv_mem_weylGroup`: an extension of the splitting
  field carries the Weyl group into the Weyl group.
* `BialgHom.isConjugationEquiv_characterRestriction_iff`: the isomorphisms induced by conjugation in
  terms of the `K`-points of `G'`.
* `BialgHom.scalarConjCocharacter_cocharacter_characterRestriction`: the action of the
  automorphisms of the splitting field on the cocharacters of `T_K`.
* `BialgHom.IsConjugationEquiv.scalarConj` and `BialgHom.IsConjugationEquiv.conj_toMulAut`:
  the automorphisms of the splitting field carry the isomorphisms induced by conjugation through `ψ`
  to those through the conjugates of `ψ`.
* `BialgHom.characterRestriction_map_of_val_eq_map`: restriction to `T` in terms of characters
  commutes with an embedding of splitting fields.
* `BialgHom.characterRestriction_smul`: restriction to `T_K` is semilinear for the automorphisms of
  the splitting field, which act on the characters of `T_K` and on the coefficients.
* `BialgHom.toMulAut_mem_weylGroup`: an automorphism of the splitting field which fixes the
  characters of a conjugate of `T_K` acts on the characters of `T_K` through the Weyl group.
* `BialgHom.conj_toMulAut_mem_weylGroup`: the automorphisms of the splitting field normalize the
  Weyl group.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12 and §21.1.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace BialgHom

open TauCeti

universe u

variable {k : Type u} [Field k] {H A : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing A] [HopfAlgebra k A] (f : H →ₐc[k] A)
  {K : Type u} [Field K] [Algebra k K]
  (hK : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[k] A))) = ⊤)

/-- **Restriction of functions on `G_K` to `T_K`**, as a map to the group algebra of the characters
of `T_K`, for a homomorphism `T → G` over `k` with coordinate map `f : H → A` and an extension `K`
of `k` over which `T` is diagonalizable. -/
noncomputable def characterRestriction :
    K ⊗[k] H →ₐc[K] MonoidAlgebra K (GroupLike K (K ⊗[k] A)) :=
  (GroupLike.evaluationBialgEquiv K (K ⊗[k] A) hK).symm.toBialgHom.comp
    (Bialgebra.TensorProduct.map (BialgHom.id K K) f)

/-- Evaluating the formal combination of characters `f.characterRestriction hK x` gives the
restriction of `x` to `T_K`. -/
theorem liftGroupLikeBialgHom_characterRestriction (x : K ⊗[k] H) :
    MonoidAlgebra.liftGroupLikeBialgHom (f.characterRestriction hK x) =
      Bialgebra.TensorProduct.map (BialgHom.id K K) f x := by
  rw [← GroupLike.evaluationBialgEquiv_apply K (K ⊗[k] A) hK, characterRestriction,
    BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, BialgEquiv.apply_symm_apply]

/-- `f.characterRestriction hK x` is the formal combination of characters whose evaluation is the
restriction of `x` to `T_K`. -/
theorem characterRestriction_eq_iff {x : K ⊗[k] H}
    {y : MonoidAlgebra K (GroupLike K (K ⊗[k] A))} :
    f.characterRestriction hK x = y ↔
      Bialgebra.TensorProduct.map (BialgHom.id K K) f x =
        MonoidAlgebra.liftGroupLikeBialgHom y := by
  rw [← liftGroupLikeBialgHom_characterRestriction f hK,
    (GroupLike.liftGroupLikeBialgHom_injective K (K ⊗[k] A)).eq_iff]

/-- Restriction to `T` along `T → G → G'` is the pullback along `G → G'` followed by restriction to
`T`. -/
theorem characterRestriction_comp {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    (g : H' →ₐc[k] H) :
    (f.comp g).characterRestriction hK =
      (f.characterRestriction hK).comp (Bialgebra.TensorProduct.map (BialgHom.id K K) g) := by
  rw [characterRestriction, characterRestriction, TauCeti.Bialgebra.TensorProduct.map_id_comp,
    BialgHom.comp_assoc]

variable {f} in
/-- If `T → G` is a closed immersion, then so is `D(X) = T_K → G_K`. -/
theorem characterRestriction_surjective (hf : Function.Surjective f) :
    Function.Surjective (f.characterRestriction hK) := by
  have h : Function.Surjective (Bialgebra.TensorProduct.map (BialgHom.id K K) f) :=
    Algebra.TensorProduct.map_surjective (AlgHom.id K K) f.toAlgHom Function.surjective_id hf
  intro y
  obtain ⟨x, hx⟩ := h (MonoidAlgebra.liftGroupLikeBialgHom y)
  exact ⟨x, (characterRestriction_eq_iff f hK).mpr hx⟩

variable {f} in
/-- **Restriction to `T` in terms of characters does not depend on the ground field.** Let `K` be an
extension of the ground fields `k` and `k'`, and let `f` and `f'` be the coordinate maps of
homomorphisms `T → G` over `k` and `T' → G'` over `k'`. Let `b` identify `T` and `T'` over `K`. If
`b` matches the restrictions to `T` and to `T'` of a function on `G_K` and of one on `G'_K`, then
the isomorphism of characters given by `b` matches these restrictions in terms of characters. -/
theorem characterRestriction_eq_domCongr_of_map_eq {k' H' A' : Type u} [Field k'] [Algebra k' K]
    [CommRing H'] [HopfAlgebra k' H'] [CommRing A'] [HopfAlgebra k' A'] {f' : H' →ₐc[k'] A'}
    (hK' : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[k'] A'))) = ⊤)
    (b : K ⊗[k] A ≃ₐc[K] K ⊗[k'] A') {x : K ⊗[k] H} {x' : K ⊗[k'] H'}
    (h : Bialgebra.TensorProduct.map (BialgHom.id K K) f' x' =
      b (Bialgebra.TensorProduct.map (BialgHom.id K K) f x)) :
    f'.characterRestriction hK' x' =
      MonoidAlgebra.domCongr K K b.mapGroupLike (f.characterRestriction hK x) := by
  rw [characterRestriction_eq_iff, h, ← liftGroupLikeBialgHom_characterRestriction f hK]
  have hb := DFunLike.congr_fun (BialgHom.comp_liftGroupLikeBialgHom b.toBialgHom)
    (f.characterRestriction hK x)
  have hg : b.toBialgHom.mapGroupLike = b.mapGroupLike.toMonoidHom := by ext; simp
  rw [BialgHom.comp_apply, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, hg,
    ← MonoidAlgebra.domCongrBialgEquiv_toBialgHom, BialgEquiv.coe_toBialgHom] at hb
  -- `MonoidAlgebra.domCongrBialgEquiv` has the function of `MonoidAlgebra.domCongr` by definition.
  exact hb

/-- **The kernel of the restriction to a closed subgroup** `T` which is diagonalizable over `K`, in
terms of the characters of `T_K`: it is the base change of the ideal of `T`. -/
theorem characterRestriction_mkQuotient_eq_zero_iff {G : CommHopfAlgCat.{u} k} {T : HopfIdeal k G}
    (hT : Submodule.span K (Set.range
      (GroupLike.val (R := K) (A := K ⊗[k] CommHopfAlgCat.quotient G T))) = ⊤)
    {x : K ⊗[k] G} :
    (CommHopfAlgCat.mkQuotient G T).hom.characterRestriction hT x = 0 ↔
      x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := K) T := by
  rw [CommHopfAlgCat.mem_baseChangeHopfIdeal_iff, CommHopfAlgCat.hom_baseChangeMap,
    characterRestriction_eq_iff, map_zero]

/-- **Restriction of functions to characters is natural**, for homomorphisms `T → G` and `T' → G'`
over two fields `k` and `k'` with a common extension `K`. Let `p` and `r` be the coordinate maps of
homomorphisms `G'_K → G_K` and `T'_K → T_K` compatible with the homomorphisms `T_K → G_K` and
`T'_K → G'_K`. Then restriction of the pullback along `p` is the pullback of characters along
`r`. -/
theorem characterRestriction_comp {k' : Type u} [Field k'] [Algebra k' K] {H' A' : Type u}
    [CommRing H'] [HopfAlgebra k' H'] [CommRing A'] [HopfAlgebra k' A'] {f' : H' →ₐc[k'] A'}
    (hK' : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[k'] A'))) = ⊤)
    {p : K ⊗[k] H →ₐc[K] K ⊗[k'] H'} {r : K ⊗[k] A →ₐc[K] K ⊗[k'] A'}
    (h : (Bialgebra.TensorProduct.map (.id K K) f').comp p =
      r.comp (Bialgebra.TensorProduct.map (.id K K) f)) :
    (f'.characterRestriction hK').comp p =
      (MonoidAlgebra.mapDomainBialgHom K r.mapGroupLike).comp (f.characterRestriction hK) := by
  refine BialgHom.ext fun x ↦ (characterRestriction_eq_iff f' hK').mpr ?_
  refine (DFunLike.congr_fun h x).trans ?_
  rw [BialgHom.comp_apply, ← liftGroupLikeBialgHom_characterRestriction f hK]
  exact DFunLike.congr_fun r.comp_liftGroupLikeBialgHom _

section Tower

variable {L : Type u} [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  (hL : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)

/-- Restriction to `T` in terms of characters commutes with an extension `L / K` of the splitting
field. -/
theorem characterRestriction_baseChange (x : K ⊗[k] H) :
    f.characterRestriction hL
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K L) (AlgHom.id k H) x) =
      MonoidAlgebra.domCongr L L (groupLikeScalarTowerEquiv hK)
        (MonoidAlgebra.mapAlgHom _ (Algebra.ofId K L) (f.characterRestriction hK x)) := by
  rw [characterRestriction_eq_iff]
  -- Extension of coefficients commutes with evaluation of a combination of characters.
  have hev (y : MonoidAlgebra K (GroupLike K (K ⊗[k] A))) :
      MonoidAlgebra.liftGroupLikeBialgHom (MonoidAlgebra.domCongr L L
          (groupLikeScalarTowerEquiv hK) (MonoidAlgebra.mapAlgHom _ (Algebra.ofId K L) y)) =
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K L) (AlgHom.id k A)
          (MonoidAlgebra.liftGroupLikeBialgHom y) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | single χ a =>
      have hsmul (z : K ⊗[k] A) :
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K L) (AlgHom.id k A) (a • z) =
            algebraMap K L a • Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K L)
              (AlgHom.id k A) z := by
        induction z using TensorProduct.inductionOn with
        | add y z hy hz => simp only [smul_add, map_add, hy, hz]
        | tmul b c => simp [Algebra.smul_def]
      simp [hsmul]
  rw [hev, liftGroupLikeBialgHom_characterRestriction]
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul b c => simp

omit [Algebra K L] [IsScalarTower k K L] in
/-- Restriction to `T` in terms of characters commutes with an embedding `φ : K → L` of splitting
fields, where `e` is the isomorphism of characters given by `φ`. Here `L` need not be given as an
extension of `K`, so this applies to an automorphism of `K`. -/
theorem characterRestriction_map_of_val_eq_map (φ : K →ₐ[k] L)
    {e : GroupLike K (K ⊗[k] A) ≃* GroupLike L (L ⊗[k] A)}
    (he : ∀ χ, (e χ).val = Algebra.TensorProduct.map φ (AlgHom.id k A) χ.val) (x : K ⊗[k] H) :
    f.characterRestriction hL (Algebra.TensorProduct.map φ (AlgHom.id k H) x) =
      MonoidAlgebra.domCongr L L e (MonoidAlgebra.mapAlgHom _ φ (f.characterRestriction hK x)) := by
  let _ : Algebra K L := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  -- The structure map of the algebra structure just defined is `φ`.
  have hφ : IsScalarTower.toAlgHom k K L = φ := AlgHom.ext fun _ ↦ rfl
  obtain rfl : e = groupLikeScalarTowerEquiv hK := MulEquiv.ext fun χ ↦
    GroupLike.val_injective (by rw [he, val_groupLikeScalarTowerEquiv, hφ])
  rw [← hφ, characterRestriction_baseChange f hK hL]
  refine congrArg _ ?_
  ext
  simp [Algebra.ofId_apply]

variable [Algebra.FiniteType k H]

/-- **The nontrivial adjoint weights are unchanged by an extension of the splitting field**: a
character of `T_K` is a nontrivial adjoint weight exactly when its extension to `L` is one. -/
theorem groupLikeScalarTowerEquiv_mem_nontrivialAdjointWeights_iff
    (χ : GroupLike K (K ⊗[k] A)) :
    groupLikeScalarTowerEquiv hK χ ∈
        Derivation.nontrivialAdjointWeights (f.characterRestriction hL) ↔
      χ ∈ Derivation.nontrivialAdjointWeights (f.characterRestriction hK) := by
  let e : GroupLike K (K ⊗[k] A) ≃* GroupLike L (L ⊗[k] A) := groupLikeScalarTowerEquiv hK
  let t := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H L
  -- The restriction over `L`, on `L ⊗[K] (K ⊗[k] H)`, is the base change of the one over `K`.
  rw [← Derivation.nontrivialAdjointWeights_comp_bialgEquiv t]
  refine Derivation.apply_mem_nontrivialAdjointWeights_iff_of_baseChange
    (f.characterRestriction hK) _ e fun x ↦ ?_
  rw [BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
    TensorProduct.baseChangeTowerBialgEquiv_one_tmul, characterRestriction_baseChange f hK hL]

omit [Algebra K L] [IsScalarTower k K L] in
/-- **The nontrivial adjoint weights are unchanged by an embedding of splitting fields**: if the
`k`-embedding `φ : K → L` carries the character `χ` of `T_K` to the character `ψ` of `T_L`, then one
is a nontrivial adjoint weight exactly when the other is. Here `L` need not be given as an
extension of `K`, so this applies to an automorphism of `K`. -/
theorem mem_nontrivialAdjointWeights_iff_of_val_eq_map (φ : K →ₐ[k] L)
    {χ : GroupLike K (K ⊗[k] A)} {ψ : GroupLike L (L ⊗[k] A)}
    (h : ψ.val = Algebra.TensorProduct.map φ (AlgHom.id k A) χ.val) :
    ψ ∈ Derivation.nontrivialAdjointWeights (f.characterRestriction hL) ↔
      χ ∈ Derivation.nontrivialAdjointWeights (f.characterRestriction hK) := by
  let _ : Algebra K L := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  -- The structure map of the algebra structure just defined is `φ`.
  have hφ : IsScalarTower.toAlgHom k K L = φ := AlgHom.ext fun _ ↦ rfl
  obtain rfl : ψ = groupLikeScalarTowerEquiv hK χ :=
    GroupLike.val_injective (by rw [h, val_groupLikeScalarTowerEquiv, hφ])
  exact groupLikeScalarTowerEquiv_mem_nontrivialAdjointWeights_iff f hK hL χ

end Tower

/-- **The automorphisms of the splitting field permute the nontrivial adjoint weights.** -/
theorem smul_mem_nontrivialAdjointWeights_iff [Algebra.FiniteType k H] (σ : K ≃ₐ[k] K)
    (χ : GroupLike K (K ⊗[k] A)) :
    σ • χ ∈ Derivation.nontrivialAdjointWeights (f.characterRestriction hK) ↔
      χ ∈ Derivation.nontrivialAdjointWeights (f.characterRestriction hK) :=
  mem_nontrivialAdjointWeights_iff_of_val_eq_map f hK hK σ.toAlgHom <| by
    rw [ScalarAut.val_smul]
    induction χ.val using TensorProduct.inductionOn with
    | add y z hy hz => simp only [ScalarAut.smul_add_tensor, map_add, hy, hz]
    | tmul a b => simp

/-- **Restriction to `T` in terms of characters is semilinear**: applying an automorphism `σ` of the
splitting field to a function on `G_K` applies `σ` both to the characters of `T_K` and to the
coefficients. -/
theorem characterRestriction_smul (σ : K ≃ₐ[k] K) (x : K ⊗[k] H) :
    f.characterRestriction hK (σ • x) =
      MonoidAlgebra.domCongr K K
        (MulDistribMulAction.toMulAut (K ≃ₐ[k] K) (GroupLike K (K ⊗[k] A)) σ)
        (MonoidAlgebra.mapAlgHom _ (σ : K →ₐ[k] K) (f.characterRestriction hK x)) := by
  rw [← ScalarAut.algebraTensorProductMap_eq_smul]
  refine characterRestriction_map_of_val_eq_map f hK hK _ (fun χ ↦ ?_) x
  rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply, ScalarAut.val_smul,
    ← ScalarAut.algebraTensorProductMap_eq_smul]

/-- **The automorphisms of the splitting field act on the cocharacters of `T_K` through their action
on the characters**: the conjugate by `σ` of the cocharacter `ψ` of `T_K`, seen as a cocharacter of
`G_K`, is the cocharacter `χ ↦ ψ (σ⁻¹ χ)`. -/
theorem scalarConjCocharacter_cocharacter_characterRestriction (σ : K ≃ₐ[k] K)
    (ψ : GroupLike K (K ⊗[k] A) →* Multiplicative ℤ) :
    ((f.characterRestriction hK).cocharacter ψ).scalarConjCocharacter σ =
      (f.characterRestriction hK).cocharacter
        (ψ.comp (MulDistribMulAction.toMulAut (K ≃ₐ[k] K) _ σ⁻¹).toMonoidHom) := by
  -- The cocharacter of `G_K` is the composite of `T_K → G_K` with a cocharacter `ν ψ` of `T_K`.
  let ν (ψ : GroupLike K (K ⊗[k] A) →* Multiplicative ℤ) : K ⊗[k] A →ₐc[K] LaurentPolynomial K :=
    ((BialgHom.id K _).cocharacter ψ).comp
      (GroupLike.evaluationBialgEquiv K (K ⊗[k] A) hK).symm.toBialgHom
  have hν (ψ) : (f.characterRestriction hK).cocharacter ψ =
      (ν ψ).comp (Bialgebra.TensorProduct.map (BialgHom.id K K) f) := by
    rw [← cocharacter_id_comp, characterRestriction, BialgHom.comp_assoc]
  have hval (ψ χ) : ν ψ χ.val = AddMonoidAlgebra.single (ψ χ).toAdd 1 := by
    simp only [ν, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
      GroupLike.evaluationBialgEquiv_symm_val, cocharacter_id_single]
  rw [hν, hν, scalarConjCocharacter_comp, scalarConj_baseChange]
  congr 1
  refine BialgHom.coe_toAlgHom_injective (AlgHom.ext_of_span_groupLike hK fun χ ↦ ?_)
  obtain ⟨χ, rfl⟩ := MulAction.surjective σ χ
  rw [coe_toAlgHom, coe_toAlgHom, hval, ScalarAut.val_smul, scalarConjCocharacter_smul, hval,
    AddMonoidAlgebra.mapRingEquiv_single]
  simp

section Conjugation

variable {f} {H' B : Type u} [CommRing H'] [HopfAlgebra k H'] [CommRing B] [HopfAlgebra k B]
  {f' : H' →ₐc[k] B} {e : K ⊗[k] H' →ₐc[K] K ⊗[k] H}
  (hK' : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[k] B))) = ⊤)

/-- Let `T → G` and `T' → G'` be homomorphisms over `k`, and let `e` be the coordinate map of a
homomorphism `ψ : G_K → G'_K`. An isomorphism `w` between the characters of `T_K` and `T'_K` is
induced by conjugation in `G'_K` exactly when conjugation by some `K`-point `g` of `G'` carries
`T'_K` to the image of `T_K` through a homomorphism with character map `w`. -/
theorem isConjugationEquiv_characterRestriction_iff
    {w : GroupLike K (K ⊗[k] A) ≃* GroupLike K (K ⊗[k] B)} :
    ((f.characterRestriction hK).comp e).IsConjugationEquiv (f'.characterRestriction hK') w ↔
      ∃ (g : WithConv (K ⊗[k] H' →ₐ[K] K)) (u : K ⊗[k] A →ₐc[K] K ⊗[k] B),
        (∀ χ, u χ.val = (w χ).val) ∧
          ∀ x, Bialgebra.TensorProduct.map (BialgHom.id K K) f'
              (HopfAlgebra.pointConjugationAlgHom g x) =
            u (Bialgebra.TensorProduct.map (BialgHom.id K K) f (e x)) := by
  let ev := GroupLike.evaluationBialgEquiv K (K ⊗[k] A) hK
  let ev' := GroupLike.evaluationBialgEquiv K (K ⊗[k] B) hK'
  have hev (χ : GroupLike K (K ⊗[k] A)) : ev (MonoidAlgebra.single χ 1) = χ.val := by
    simp [ev]
  have hev' (χ : GroupLike K (K ⊗[k] B)) : ev' (MonoidAlgebra.single χ 1) = χ.val := by
    simp [ev']
  have hρ (x : K ⊗[k] H) : ev (f.characterRestriction hK x) =
      Bialgebra.TensorProduct.map (BialgHom.id K K) f x := by
    rw [GroupLike.evaluationBialgEquiv_apply, liftGroupLikeBialgHom_characterRestriction]
  have hρ' (x : K ⊗[k] H') : ev' (f'.characterRestriction hK' x) =
      Bialgebra.TensorProduct.map (BialgHom.id K K) f' x := by
    rw [GroupLike.evaluationBialgEquiv_apply, liftGroupLikeBialgHom_characterRestriction]
  rw [isConjugationEquiv_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, (ev'.toBialgHom.comp (MonoidAlgebra.domCongrBialgEquiv K K w).toBialgHom).comp
      ev.symm.toBialgHom, fun χ ↦ ?_, fun x ↦ ?_⟩
    · simp only [BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, ← hev, ← hev',
        BialgEquiv.symm_apply_apply, MonoidAlgebra.domCongrBialgEquiv_single]
    · simp only [BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, ← hρ, ← hρ',
        BialgEquiv.symm_apply_apply]
      rw [← MonoidAlgebra.domCongrBialgEquiv_toAlgHom] at hg
      have hx := AlgHom.congr_fun hg x
      simp only [AlgHom.comp_apply, coe_toAlgHom, BialgHom.comp_apply,
        BialgEquiv.coe_toBialgHom] at hx
      rw [hx]
  · rintro ⟨g, u, hu, hg⟩
    refine ⟨g, AlgHom.ext fun x ↦ (show Function.Injective ev' from ev'.injective) ?_⟩
    -- Both sides of `u ∘ ev = ev' ∘ w` are linear, so they may be compared on characters.
    have huw (y : MonoidAlgebra K (GroupLike K (K ⊗[k] A))) :
        u (ev y) = ev' (MonoidAlgebra.domCongr K K w y) := by
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | single χ a =>
        rw [MonoidAlgebra.domCongr_single]
        simp [ev, ev', hu]
    simp only [AlgHom.comp_apply, coe_toAlgHom, BialgHom.comp_apply, AlgEquiv.coe_toAlgHom, hρ, hρ',
      hg, ← huw]

variable {hK hK'}

/-- **The automorphisms of the splitting field carry the isomorphisms induced by conjugation through
`ψ` to those induced through the conjugates of `ψ`**, for an arbitrary diagonalizable target: let
`D(Y) → G'_K` be a homomorphism with coordinate map `ρ`, and suppose that the action of `σ` on
functions on `G'_K` corresponds under `ρ` to the action on `K[Y]` through the coefficients and an
automorphism `τ` of `Y`. If `w` is induced by conjugation in `G'_K`, through the homomorphism
`ψ : G_K → G'_K` with coordinate map `e`, then the conjugate of `w` by the action of `σ` on the
characters of `T_K` and by `τ` is induced by conjugation through the conjugate of `ψ` by `σ`. -/
theorem IsConjugationEquiv.scalarConj {Y : Type*} [CommGroup Y] {σ : K ≃ₐ[k] K}
    {ρ : K ⊗[k] H' →ₐc[K] MonoidAlgebra K Y} {τ : Y ≃* Y}
    (hρ : ∀ x, ρ (σ • x) =
      MonoidAlgebra.domCongr K K τ (MonoidAlgebra.mapAlgHom Y (σ : K →ₐ[k] K) (ρ x)))
    {w : GroupLike K (K ⊗[k] A) ≃* Y}
    (hw : ((f.characterRestriction hK).comp e).IsConjugationEquiv ρ w) :
    ((f.characterRestriction hK).comp (e.scalarConj σ)).IsConjugationEquiv ρ
      (((MulDistribMulAction.toMulAut (K ≃ₐ[k] K) (GroupLike K (K ⊗[k] A)) σ).symm.trans w).trans
        τ) := by
  obtain ⟨g, hg⟩ := isConjugationEquiv_iff.mp hw
  have hinner (g' y) : ((CommHopfAlgCat.baseChange (K := K)
      (CommHopfAlgCat.of k H')).innerConjugationIso g').hom.hom y =
        HopfAlgebra.pointConjugationAlgHom g' y :=
    AlgHom.congr_fun (CommHopfAlgCat.innerConjugationIso_hom_toAlgHom _ g') y
  -- Conjugation by the transport of `g` by `σ` is the conjugate by `σ` of conjugation by `g`.
  have hconj (x : K ⊗[k] H') : HopfAlgebra.pointConjugationAlgHom
      ((SemilinearAut.standard H' σ).toPointsAut g) x =
        σ • HopfAlgebra.pointConjugationAlgHom g (σ⁻¹ • x) := by
    have h := DFunLike.congr_fun (TauCeti.CommHopfAlgCat.scalarConj_innerConjugation
      (H := .of k H') (G := .of k H') σ g (CommHopfAlgCat.ofHom (.id K _))) x
    simp only [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom, AlgEquiv.scalarConj_bialgHom_id,
      id_comp, scalarConj_apply, hinner] at h
    exact h.symm
  refine isConjugationEquiv_iff.mpr
    ⟨(SemilinearAut.standard H' σ).toPointsAut g, AlgHom.ext fun x ↦ ?_⟩
  have hgx := AlgHom.congr_fun hg (σ⁻¹ • x)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, coe_toAlgHom, comp_apply] at hgx ⊢
  rw [hconj, hρ, hgx, scalarConj_apply, characterRestriction_smul]
  induction f.characterRestriction hK (e (σ⁻¹ • x)) using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single χ a => simp

/-- **The automorphisms of the splitting field carry the isomorphisms induced by conjugation through
`ψ` to those induced through the conjugates of `ψ`**: if `w` is induced by conjugation in `G'_K`,
through the homomorphism `ψ : G_K → G'_K` with coordinate map `e`, then the conjugate of `w` by the
actions of `σ` on the characters of `T_K` and of `T'_K` is induced by conjugation through the
conjugate of `ψ` by `σ`. -/
theorem IsConjugationEquiv.conj_toMulAut (σ : K ≃ₐ[k] K)
    {w : GroupLike K (K ⊗[k] A) ≃* GroupLike K (K ⊗[k] B)}
    (hw : ((f.characterRestriction hK).comp e).IsConjugationEquiv
      (f'.characterRestriction hK') w) :
    ((f.characterRestriction hK).comp (e.scalarConj σ)).IsConjugationEquiv
      (f'.characterRestriction hK')
      (((MulDistribMulAction.toMulAut (K ≃ₐ[k] K) (GroupLike K (K ⊗[k] A)) σ).symm.trans w).trans
        (MulDistribMulAction.toMulAut (K ≃ₐ[k] K) (GroupLike K (K ⊗[k] B)) σ)) :=
  hw.scalarConj (characterRestriction_smul f' hK' σ)

end Conjugation

section Weyl

variable {f} (hf : Function.Surjective f)

/-- An automorphism `w` of the characters of `T_K` lies in the Weyl group exactly when some
`K`-point `g` of `G` normalizes `T_K` and acts on it through an endomorphism with character map
`w`. -/
theorem mem_weylGroup_characterRestriction_iff {w : MulAut (GroupLike K (K ⊗[k] A))} :
    w ∈ weylGroup (f.characterRestriction hK) (characterRestriction_surjective hK hf) ↔
      ∃ (g : WithConv (K ⊗[k] H →ₐ[K] K)) (u : K ⊗[k] A →ₐc[K] K ⊗[k] A),
        (∀ χ, u χ.val = (w χ).val) ∧
          ∀ x, Bialgebra.TensorProduct.map (BialgHom.id K K) f
              (HopfAlgebra.pointConjugationAlgHom g⁻¹ x) =
            u (Bialgebra.TensorProduct.map (BialgHom.id K K) f x) := by
  have h := isConjugationEquiv_characterRestriction_iff (f := f) (f' := f) (w := w)
    (e := .id K (K ⊗[k] H)) hK hK
  rw [comp_id] at h
  rw [← isConjugationEquiv_self_iff, h]
  exact (Equiv.inv _).exists_congr_left.trans (by simp)

/-- **The Weyl group is carried into itself by an extension of the splitting field**: the
automorphism of the characters of `T_L` that corresponds to an element of the Weyl group over `K`
lies in the Weyl group over `L`. -/
theorem symm_trans_trans_groupLikeScalarTowerEquiv_mem_weylGroup {L : Type u} [Field L]
    [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    (hL : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)
    {w : MulAut (GroupLike K (K ⊗[k] A))}
    (hw : w ∈ weylGroup (f.characterRestriction hK) (characterRestriction_surjective hK hf)) :
    ((groupLikeScalarTowerEquiv (K := L) hK).symm.trans w).trans
        (groupLikeScalarTowerEquiv (K := L) hK) ∈
      weylGroup (f.characterRestriction hL) (characterRestriction_surjective hL hf) := by
  let e : GroupLike K (K ⊗[k] A) ≃* GroupLike L (L ⊗[k] A) := groupLikeScalarTowerEquiv hK
  let t := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H L
  have hsurj := characterRestriction_surjective hL hf
  have ht : Function.Surjective ((f.characterRestriction hL).comp t.toBialgHom) :=
    hsurj.comp t.surjective
  -- The restriction over `L`, on `L ⊗[K] (K ⊗[k] H)`, is the base change of the one over `K`.
  have h := conj_mem_weylGroup_of_baseChange (characterRestriction_surjective hK hf) ht e
    (fun x ↦ by rw [comp_apply, BialgEquiv.coe_toBialgHom,
      TensorProduct.baseChangeTowerBialgEquiv_one_tmul, characterRestriction_baseChange f hK hL]) hw
  have hid : (MonoidAlgebra.domCongrBialgEquiv L L (.refl (GroupLike L (L ⊗[k] A)))).toBialgHom =
      .id L _ := by
    rw [MonoidAlgebra.domCongrBialgEquiv_toBialgHom]
    exact MonoidAlgebra.mapDomainBialgHom_id
  exact (symm_trans_trans_mem_weylGroup_iff_of_comp_eq ht hsurj (f := t) (u := .refl _)
    (by rw [hid, id_comp])).mpr h

/-- **The automorphisms of the splitting field normalize the Weyl group**: conjugating an element of
the Weyl group by the action of `σ` on the characters of `T_K` gives an element of the Weyl
group. -/
theorem conj_toMulAut_mem_weylGroup (σ : K ≃ₐ[k] K) {w : MulAut (GroupLike K (K ⊗[k] A))}
    (hw : w ∈ weylGroup (f.characterRestriction hK) (characterRestriction_surjective hK hf)) :
    MulDistribMulAction.toMulAut (K ≃ₐ[k] K) (GroupLike K (K ⊗[k] A)) σ * w *
        (MulDistribMulAction.toMulAut (K ≃ₐ[k] K) (GroupLike K (K ⊗[k] A)) σ)⁻¹ ∈
      weylGroup (f.characterRestriction hK) (characterRestriction_surjective hK hf) := by
  rw [← isConjugationEquiv_self_iff] at hw ⊢
  rw [← (f.characterRestriction hK).comp_id] at hw
  have h := hw.conj_toMulAut σ
  rw [AlgEquiv.scalarConj_bialgHom_id, comp_id] at h
  convert h using 1
  ext1 χ
  simp only [MulAut.mul_apply, MulAut.inv_def, MulEquiv.trans_apply]

/-- **An automorphism of the splitting field which fixes the characters of a conjugate torus acts
through the Weyl group**: let `D(Y) → G_K` be a homomorphism whose coordinate map `ρ` commutes with
the action of `σ`, where `σ` acts on `K[Y]` through the coefficients. If conjugation by a `K`-point
of `G` carries `D(Y)` to `T_K`, then `σ` acts on the characters of `T_K` as an element of the Weyl
group. -/
theorem toMulAut_mem_weylGroup {Y : Type*} [CommGroup Y] {σ : K ≃ₐ[k] K}
    {ρ : K ⊗[k] H →ₐc[K] MonoidAlgebra K Y}
    (hρ : ∀ x, ρ (σ • x) = MonoidAlgebra.mapAlgHom Y (σ : K →ₐ[k] K) (ρ x))
    {w : GroupLike K (K ⊗[k] A) ≃* Y}
    (hw : (f.characterRestriction hK).IsConjugationEquiv ρ w) :
    MulDistribMulAction.toMulAut (K ≃ₐ[k] K) (GroupLike K (K ⊗[k] A)) σ ∈
      weylGroup (f.characterRestriction hK) (characterRestriction_surjective hK hf) := by
  rw [← isConjugationEquiv_self_iff]
  rw [← (f.characterRestriction hK).comp_id] at hw
  have h := hw.scalarConj (σ := σ) (τ := .refl Y) fun x ↦ by rw [hρ]; simp
  rw [AlgEquiv.scalarConj_bialgHom_id, comp_id] at h
  rw [comp_id] at hw
  convert hw.trans h.symm using 1
  ext1 χ
  simp only [MulEquiv.trans_apply, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    MulEquiv.refl_symm, MulEquiv.refl_apply, MulEquiv.symm_apply_apply]

end Weyl

end BialgHom
