/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Embeddings
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.GroupTheory.TransversalWord
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Identifying algebraic closures compatibly with the Galois embedding

An embedding σ of L into a separable closure of K gives a chosen
identification of separable closures. Its extension to algebraic closures is
`algebraicClosureRingEquiv`, and `algebraicClosureAlgEquivOfEmbedding` is the same
map as an isomorphism over K.

For finite extensions L/K, this identification intertwines the two Galois actions.
Pure inseparability lets us check this on the separable closure even in positive
characteristic.

For K = ℚₚ and L a completion of a number field, this permits the same
choice of label in the diagram of embeddings and the action on periods.

The image of the absolute Galois group of `L` in that of `K` is the stabilizer of σ, seen as an
embedding of `L` in the algebraic closure of `K`. So representatives of its cosets move σ to the
distinct embeddings of `L`.
-/

public section

noncomputable section

namespace TauCeti

open Field.absoluteGaloisGroup

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-- The Galois embedding acts through the same identification on the full algebraic closure. -/
theorem absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv [FiniteDimensional K L]
    (τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure L) :
    toAlgEquiv (absoluteGaloisGroupExtend K L σ τ) (algebraicClosureRingEquiv K L σ x) =
      algebraicClosureRingEquiv K L σ (toAlgEquiv τ x) := by
  let e := (algebraicClosureRingEquiv K L σ).toRingHom
  let f := (toAlgEquiv (absoluteGaloisGroupExtend K L σ τ)).toRingEquiv.toRingHom
  let g := (toAlgEquiv τ).toRingEquiv.toRingHom
  -- Agreement on the separable closure suffices by pure inseparability.
  suffices f.comp e = e.comp g from DFunLike.congr_fun this x
  refine IsPurelyInseparable.injective_comp_algebraMap (SeparableClosure L)
    (AlgebraicClosure L) (AlgebraicClosure K) (RingHom.ext fun y ↦ ?_)
  simp only [e, f, g, RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    IntermediateField.algebraMap_apply]
  rw [algebraicClosureRingEquiv_coe,
    ← coe_absoluteGaloisGroupRestrictEquiv_apply L (toAlgEquiv τ) y, algebraicClosureRingEquiv_coe]
  -- The transport formula views both Galois automorphisms as algebra automorphisms directly.
  exact absoluteGaloisGroupExtend_apply_coe_separableClosureRingEquiv K L σ τ y

/-- Compatibility of the inverse identification with the Galois embedding. -/
theorem algebraicClosureRingEquiv_symm_absoluteGaloisGroupExtend_apply [FiniteDimensional K L]
    (τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    (algebraicClosureRingEquiv K L σ).symm
        (toAlgEquiv (absoluteGaloisGroupExtend K L σ τ) x) =
      toAlgEquiv τ ((algebraicClosureRingEquiv K L σ).symm x) := by
  apply (algebraicClosureRingEquiv K L σ).injective
  rw [RingEquiv.apply_symm_apply,
    ← absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv, RingEquiv.apply_symm_apply]

/-- The identification `algebraicClosureRingEquiv K L σ` of the algebraic closures attached to the
embedding `σ`, as an isomorphism over `K`. The isomorphism `algebraicClosureAlgEquiv K L` in the
other direction comes from an algebra structure on `AlgebraicClosure L` instead of an embedding. -/
def algebraicClosureAlgEquivOfEmbedding : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure K :=
  .ofCommutes (algebraicClosureRingEquiv K L σ) (algebraicClosureRingEquiv_algebraMap_base K L σ)

/-- `algebraicClosureAlgEquivOfEmbedding K L σ` is `algebraicClosureRingEquiv K L σ` on elements. -/
@[simp]
theorem algebraicClosureAlgEquivOfEmbedding_apply (x : AlgebraicClosure L) :
    algebraicClosureAlgEquivOfEmbedding K L σ x = algebraicClosureRingEquiv K L σ x :=
  AlgEquiv.ofCommutes_apply _ (algebraicClosureRingEquiv_algebraMap_base K L σ) x

/-- The inverse of `algebraicClosureAlgEquivOfEmbedding K L σ` is the inverse of
`algebraicClosureRingEquiv K L σ` on elements. -/
@[simp]
theorem algebraicClosureAlgEquivOfEmbedding_symm_apply (x : AlgebraicClosure K) :
    (algebraicClosureAlgEquivOfEmbedding K L σ).symm x = (algebraicClosureRingEquiv K L σ).symm x :=
  AlgEquiv.ofCommutes_symm_apply _ (algebraicClosureRingEquiv_algebraMap_base K L σ) x

/-- The image in `G_K` of an element `τ` of `G_L` acts on the algebraic closure of `L` as `τ`, if
the algebraic closures are identified through `σ`. -/
@[simp↓]
theorem autCongr_absoluteGaloisGroupExtend [FiniteDimensional K L]
    (τ : Field.absoluteGaloisGroup L) :
    (algebraicClosureAlgEquivOfEmbedding K L σ).symm.autCongr
        (toAlgEquiv (absoluteGaloisGroupExtend K L σ τ)) = (toAlgEquiv τ).restrictScalars K :=
  AlgEquiv.ext fun x ↦ by
    simp [algebraicClosureRingEquiv_symm_absoluteGaloisGroupExtend_apply]

/-- **The image of `G_L` in `G_K` is the stabilizer of the embedding `σ`**, for the action of `G_K`
on the embeddings of `L` in the algebraic closure of `K`. -/
theorem range_absoluteGaloisGroupExtend_eq_stabilizer [FiniteDimensional K L] :
    (absoluteGaloisGroupExtend K L σ).range = MulAction.stabilizer (Field.absoluteGaloisGroup K)
      ((IsScalarTower.toAlgHom K (SeparableClosure K) (AlgebraicClosure K)).comp σ) := by
  ext g
  rw [mem_range_absoluteGaloisGroupExtend_iff, mem_galoisSubgroup_iff, MulAction.mem_stabilizer_iff,
    AlgHom.ext_iff]
  refine forall_congr' fun x ↦ Subtype.ext_iff.trans (Eq.congr ?_ (by simp))
  rw [Field.absoluteGaloisGroup.smul_algHom_apply, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    IntermediateField.algebraMap_apply]
  exact coe_absoluteGaloisGroupRestrictEquiv_apply K g _

variable {K L} in
/-- **Representatives of the cosets of `G_L` in `G_K` move `σ` to the distinct embeddings of `L`**
in the algebraic closure of `K`. -/
theorem _root_.AlgHom.bijective_leftTransversalRep_smul [FiniteDimensional K L]
    {U : Subgroup (Field.absoluteGaloisGroup K)} (hU : (absoluteGaloisGroupExtend K L σ).range = U)
    (s : U.LeftTransversal) :
    Function.Bijective fun t : Field.absoluteGaloisGroup K ⧸ U ↦ U.leftTransversalRep s t •
      (IsScalarTower.toAlgHom K (SeparableClosure K) (AlgebraicClosure K)).comp σ := by
  convert ((Subgroup.quotientEquivOfEq (hU.symm.trans
    (range_absoluteGaloisGroupExtend_eq_stabilizer K L σ))).trans
      (quotientStabilizerEquiv (Field.absoluteGaloisGroup K) _)).bijective using 2 with t
  conv_rhs => rw [← U.leftTransversalRep_mk s t]
  rw [Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk, quotientStabilizerEquiv_mk]

variable {K L} in
/-- **Representatives of the cosets of `G_L` in `G_K` move the structure map of the algebraic
closure of `L` to the distinct embeddings of `L` over `K`**, if the algebraic closures are
identified through `σ`. This is `AlgHom.bijective_leftTransversalRep_smul`, read on the algebraic
closure of `L`. -/
theorem _root_.AlgHom.bijective_autCongr_leftTransversalRep_smul [FiniteDimensional K L]
    {U : Subgroup (Field.absoluteGaloisGroup K)} (hU : (absoluteGaloisGroupExtend K L σ).range = U)
    (s : U.LeftTransversal) :
    Function.Bijective fun t : Field.absoluteGaloisGroup K ⧸ U ↦
      (algebraicClosureAlgEquivOfEmbedding K L σ).symm.autCongr
        (toAlgEquiv (U.leftTransversalRep s t)) •
          IsScalarTower.toAlgHom K L (AlgebraicClosure L) := by
  convert ((AlgEquiv.refl (R := K) (A₁ := L)).arrowCongr
    (algebraicClosureAlgEquivOfEmbedding K L σ).symm).bijective.comp
      (σ.bijective_leftTransversalRep_smul hU s) using 2 with t
  rw [Function.comp_apply, smul_algHom_def]
  ext x
  simp

end TauCeti
