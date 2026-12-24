/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange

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

## Main definitions

* `BialgHom.characterRestriction`: the restriction of functions on `G_K` to `T_K`, as a map to the
  group algebra of the characters of `T_K`.

## Main results

* `BialgHom.groupLikeScalarTowerEquiv_mem_nontrivialAdjointWeights_iff`: the nontrivial adjoint
  weights are unchanged by an extension of the splitting field.
* `BialgHom.mem_nontrivialAdjointWeights_iff_of_val_eq_map`: the same for an embedding of splitting
  fields.
* `BialgHom.smul_mem_nontrivialAdjointWeights_iff`: the automorphisms of the splitting field permute
  the nontrivial adjoint weights.
* `BialgHom.conj_toMulAut_mem_weylGroup`: they normalize the Weyl group.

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

variable {f} in
/-- If `T → G` is a closed immersion, then so is `D(X) = T_K → G_K`. -/
theorem characterRestriction_surjective (hf : Function.Surjective f) :
    Function.Surjective (f.characterRestriction hK) := by
  have h : Function.Surjective (Bialgebra.TensorProduct.map (BialgHom.id K K) f) :=
    Algebra.TensorProduct.map_surjective (AlgHom.id K K) f.toAlgHom Function.surjective_id hf
  intro y
  obtain ⟨x, hx⟩ := h (MonoidAlgebra.liftGroupLikeBialgHom y)
  exact ⟨x, (characterRestriction_eq_iff f hK).mpr hx⟩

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
  -- The restriction over `L`, on `L ⊗[K] (K ⊗[k] H)` and labelled by the characters over `K`.
  let π := (MonoidAlgebra.domCongrBialgEquiv L L e.symm).toBialgHom.comp
    ((f.characterRestriction hL).comp t.toBialgHom)
  -- Relabelling the characters along `e` and back is the identity.
  have he (y : MonoidAlgebra L (GroupLike K (K ⊗[k] A))) :
      MonoidAlgebra.domCongrBialgEquiv L L e.symm (MonoidAlgebra.domCongr L L e y) = y := by
    -- `domCongrBialgEquiv` is by definition `domCongr` with its coalgebra compatibility.
    change MonoidAlgebra.domCongr L L e.symm (MonoidAlgebra.domCongr L L e y) = y
    rw [← MonoidAlgebra.domCongr_symm, AlgEquiv.symm_apply_apply]
  have hπ (x : K ⊗[k] H) : π (1 ⊗ₜ x) =
      MonoidAlgebra.mapAlgHom _ (Algebra.ofId K L) (f.characterRestriction hK x) := by
    simp only [π, t, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
      TensorProduct.baseChangeTowerBialgEquiv_one_tmul, characterRestriction_baseChange f hK hL]
    exact he _
  have hspace : Derivation.adjointWeightSpace π χ =
      Derivation.adjointWeightSpace ((f.characterRestriction hL).comp t.toBialgHom) (e χ) := by
    simpa only [MulEquiv.symm_apply_apply] using
      Derivation.adjointWeightSpace_domCongr e.symm
        ((f.characterRestriction hL).comp t.toBialgHom) (e χ)
  rw [← Derivation.nontrivialAdjointWeights_baseChange _ π hπ,
    ← Derivation.nontrivialAdjointWeights_comp_bialgEquiv t,
    Derivation.mem_nontrivialAdjointWeights, Derivation.mem_nontrivialAdjointWeights, hspace]
  exact and_congr_left' (not_congr e.map_eq_one_iff)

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
  let ev := GroupLike.evaluationBialgEquiv K (K ⊗[k] A) hK
  have hev (χ : GroupLike K (K ⊗[k] A)) : ev (MonoidAlgebra.single χ 1) = χ.val := by
    simp [ev]
  have hρ (x : K ⊗[k] H) : ev (f.characterRestriction hK x) =
      Bialgebra.TensorProduct.map (BialgHom.id K K) f x := by
    rw [GroupLike.evaluationBialgEquiv_apply, liftGroupLikeBialgHom_characterRestriction]
  rw [mem_weylGroup_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, (ev.toBialgHom.comp (MonoidAlgebra.domCongrBialgEquiv K K w).toBialgHom).comp
      ev.symm.toBialgHom, fun χ ↦ ?_, fun x ↦ ?_⟩
    · simp only [BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, ← hev,
        BialgEquiv.symm_apply_apply, MonoidAlgebra.domCongrBialgEquiv_single]
    · simp only [BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, ← hρ, BialgEquiv.symm_apply_apply]
      exact congrArg ev (AlgHom.congr_fun hg x)
  · rintro ⟨g, u, hu, hg⟩
    refine ⟨g, AlgHom.ext fun x ↦ (show Function.Injective ev from ev.injective) ?_⟩
    -- Both sides of `u ∘ ev = ev ∘ w` are linear, so they may be compared on characters.
    have huw (y : MonoidAlgebra K (GroupLike K (K ⊗[k] A))) :
        u (ev y) = ev (MonoidAlgebra.domCongr K K w y) := by
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | single χ a =>
        rw [MonoidAlgebra.domCongr_single]
        simp [ev, hu]
    simp only [AlgHom.comp_apply, coe_toAlgHom, AlgEquiv.coe_toAlgHom, hρ, hg, ← huw]

/-- **The automorphisms of the splitting field normalize the Weyl group**: conjugating an element of
the Weyl group by the action of `σ` on the characters of `T_K` gives an element of the Weyl
group. -/
theorem conj_toMulAut_mem_weylGroup (σ : K ≃ₐ[k] K) {w : MulAut (GroupLike K (K ⊗[k] A))}
    (hw : w ∈ weylGroup (f.characterRestriction hK) (characterRestriction_surjective hK hf)) :
    MulDistribMulAction.toMulAut (K ≃ₐ[k] K) (GroupLike K (K ⊗[k] A)) σ * w *
        (MulDistribMulAction.toMulAut (K ≃ₐ[k] K) (GroupLike K (K ⊗[k] A)) σ)⁻¹ ∈
      weylGroup (f.characterRestriction hK) (characterRestriction_surjective hK hf) := by
  rw [mem_weylGroup_characterRestriction_iff hK hf] at hw ⊢
  obtain ⟨g, u, hu, hg⟩ := hw
  -- If the point `g` induces `w`, then its transport by `σ` induces the conjugate of `w`.
  refine ⟨CommHopfAlgCat.scalarConjGroundPoint (H := CommHopfAlgCat.of k H) σ g, u.scalarConj σ,
    fun χ ↦ ?_, fun x ↦ ?_⟩
  · rw [← map_inv]
    simp only [scalarConj_apply, ← ScalarAut.val_smul, hu, MulAut.mul_apply,
      MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply]
  · let F := CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.ofHom f)
    have hF : F.hom = Bialgebra.TensorProduct.map (BialgHom.id K K) f :=
      CommHopfAlgCat.hom_baseChangeMap _
    -- Apply `σ` to the normalization equation for `g`; the restriction map is defined over `k`.
    have hcomp : F.hom.comp ((CommHopfAlgCat.baseChange (K := K)
        (CommHopfAlgCat.of k H)).innerConjugationIso g⁻¹).hom.hom = u.comp F.hom :=
      BialgHom.coe_toAlgHom_injective <| by
        rw [comp_toAlgHom, CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
        exact AlgHom.ext hg
    have h := congrArg toAlgHom (TauCeti.CommHopfAlgCat.scalarConj_innerConjugation σ g⁻¹ F)
    rw [CommHopfAlgCat.hom_comp, hcomp, scalarConj_comp, hF, scalarConj_baseChange] at h
    simp only [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom, comp_toAlgHom, map_inv] at h
    rw [CommHopfAlgCat.innerConjugationIso_hom_toAlgHom] at h
    exact (AlgHom.congr_fun h x).symm

end Weyl

end BialgHom
