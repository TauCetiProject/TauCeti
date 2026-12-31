/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
public import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.BaseChange
public import TauCeti.FieldTheory.IntermediateField.Adjoin.BaseChange

/-!
# The absolute root datum under extension of the ground field

Let `G` be a reductive group over a field `k`, let `D` be an absolute root datum of `G`, let `K / k`
be a field extension, and let `φ` be an embedding over `k` of the algebraic closure of `k` in that
of `K`. The example to have in mind is a number field `k` with a completion `K`. This file
constructs an absolute root datum `D.baseChange φ` of `G_K`, for the base change of the torus
of `D`. The root datum and its base are those of `D`, and `φ` identifies the weights with the
characters of the torus of `G_K`.

An element `σ` of the absolute Galois group of `K` acts on `D.baseChange φ` as its restriction along
`φ` acts on `D`. So the based root datum of `G_K` with its Galois action is that of `G`, with the
action restricted to the absolute Galois group of `K`.

Any other embedding is `φ ∘ γ` for an element `γ` of the absolute Galois group of `k`. The canonical
equivalence from the based root datum of `D.baseChange (φ ∘ γ)` to that of `D.baseChange φ` is the
action of `γ`. The two restrictions to the absolute Galois group of `K` are conjugate by `γ`
(`Field.absoluteGaloisGroup.mapOfProlongation_comp_toAlgEquiv`).

## Main definitions

* `TauCeti.AbsoluteRootData.baseChange`: the absolute root datum of `G_K` given by one of `G` and an
  embedding of algebraic closures.

## Main results

* `TauCeti.AbsoluteRootData.torusGaloisAction_baseChange`,
  `TauCeti.AbsoluteRootData.galoisAction_baseChange` and
  `TauCeti.AbsoluteRootData.dualGaloisAction_baseChange`: the Galois actions are restricted along
  `φ`.
* `TauCeti.AbsoluteRootData.comparison_baseChange_comp_toAlgEquiv`: the canonical equivalence
  between the based root data for two embeddings.
* `TauCeti.AbsoluteRootData.dualGaloisAction_baseChange_eq_autCongr`: the dual action of `γ`
  intertwines the dual Galois actions for the two embeddings.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.1.
* A. Borel, *Automorphic L-functions*, §§1--2.
-/

public section

open CategoryTheory

namespace TauCeti.AbsoluteRootData

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)
  (φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K)

include D in
/-- The base change of the torus of an absolute root datum is maximal over the algebraic closure. -/
private theorem isMaximalTorus_baseChange_torus :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure K)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure K)
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure K)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) D.torus)) := by
  let φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  exact (HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff (E := K)
    (AlgebraicClosure K)).mpr <|
      (HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff
        (E := AlgebraicClosure k) (AlgebraicClosure K)).mp <|
          D.isMaximalTorus_baseChange.baseChange (AlgebraicClosure K)

/-- The base change of the torus of an absolute root datum splits over the compositum of `K` with a
splitting field. -/
private theorem split_baseChange :
    splitTorusCommHopfAlgProperty (D.splittingField.baseChange K φ)
      (FiniteTypeCommHopfAlgCat.baseChange (K := D.splittingField.baseChange K φ)
        (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
          (CommHopfAlgCat.baseChangeHopfIdeal (K := K) D.torus))) := by
  let E := D.splittingField
  let L := E.baseChange K φ
  let i : E →ₐ[k] L := (φ.comp E.toIntermediateField.val).codRestrict
    (L.toIntermediateField.restrictScalars k).toSubalgebra fun x ↦
      E.apply_mem_baseChange K φ x.property
  let _ : Algebra E L := i.toRingHom.toAlgebra
  have : IsScalarTower k E L := .of_algebraMap_eq fun a ↦ (i.commutes a).symm
  let T := FiniteTypeCommHopfAlgCat.quotient H D.torus
  exact (splitTorusCommHopfAlgProperty L).prop_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := E) k L T ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) k L T).symm ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := L)).mapIso
        (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := K) D.torus).symm))
    (D.split.baseChange L)

/-- **The absolute root datum of `G_K`** given by an absolute root datum `D` of `G` and an embedding
`φ` of the algebraic closure of `k` in that of `K`. The torus is the base change of that of `D`, the
root datum and its base are those of `D`, and the weights are identified with the characters of the
torus of `G_K` through `φ`. -/
-- It unfolds in implicit arguments, because the root datum of `D.baseChange φ` has to agree there
-- with that of `D`. Otherwise a statement that compares automorphisms of the two is not
-- type-correct for `rw` and `simp`.
@[expose, implicit_reducible]
noncomputable def baseChange :
    AbsoluteRootData (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) ι X Y where
  reductive := D.reductive.baseChange
  torus := CommHopfAlgCat.baseChangeHopfIdeal (K := K) D.torus
  isMaximalTorus_baseChange := by exact D.isMaximalTorus_baseChange_torus
  rootDatum := D.rootDatum
  isReduced := D.isReduced
  base := D.base
  characterEquiv := D.characterEquiv.trans
    (MulEquiv.toAdditive (D.torus.characterBaseChangeEquiv
      (D.isTorus.multiplicativeType k _) φ)).toIntLinearEquiv
  image_range_root := by
    let e := MulEquiv.toAdditive
      (D.torus.characterBaseChangeEquiv (D.isTorus.multiplicativeType k _) φ)
    refine (Set.image_congr (g := fun x ↦ e (D.characterEquiv x)) fun x _ ↦ by
      rw [LinearEquiv.trans_apply, AddEquiv.coe_toIntLinearEquiv]).trans ?_
    rw [← Set.image_image, D.image_range_root]
    ext χ
    obtain ⟨χ, rfl⟩ := e.surjective χ
    have hχ : e χ = Additive.ofMul (D.torus.characterBaseChangeEquiv
        (D.isTorus.multiplicativeType k _) φ χ.toMul) := by
      simp [e]
    rw [e.injective.mem_set_image, hχ, HopfIdeal.characterBaseChangeEquiv_mem_absoluteRoots_iff,
      ofMul_toMul]
  exists_reflection i := by
    obtain ⟨w, hw, h⟩ := D.exists_reflection i
    refine ⟨_, D.torus.conj_characterBaseChangeEquiv_mem_absoluteWeylGroup D.isTorus φ hw,
      fun x ↦ ?_⟩
    simp [h]
  splittingField := D.splittingField.baseChange K φ
  split := by exact D.split_baseChange φ

@[simp]
theorem torus_baseChange :
    (D.baseChange φ).torus = CommHopfAlgCat.baseChangeHopfIdeal (K := K) D.torus := (rfl)

@[simp]
theorem rootDatum_baseChange : (D.baseChange φ).rootDatum = D.rootDatum := (rfl)

@[simp]
theorem base_baseChange : (D.baseChange φ).base = D.base := (rfl)

@[simp]
theorem splittingField_baseChange :
    (D.baseChange φ).splittingField = D.splittingField.baseChange K φ := (rfl)

/-- The character of the torus of `G_K` attached to a weight `x` is the extension along `φ` of the
character of the torus of `G` attached to `x`. -/
@[simp]
theorem toMul_characterEquiv_baseChange (x : X) :
    ((D.baseChange φ).characterEquiv x).toMul =
      D.torus.characterBaseChangeEquiv (D.isTorus.multiplicativeType k _) φ
        (D.characterEquiv x).toMul := (rfl)

/-- **The Galois action on the root datum of the torus of `G_K` is the restriction along `φ` of the
action on that of the torus of `G`.** -/
@[simp]
theorem torusGaloisAction_baseChange :
    (D.baseChange φ).torusGaloisAction =
      D.torusGaloisAction.comp (Field.absoluteGaloisGroup.mapOfProlongation φ).toMonoidHom := by
  refine MonoidHom.ext fun σ ↦ RootPairing.Equiv.weightHom_injective _ <|
    (D.baseChange φ).characterMulEquiv_injective (D.baseChange φ) ?_
  rw [RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.weightHom_apply,
    characterMulEquiv_torusGaloisAction]
  refine ((characterMulEquiv_eq_iff _ _).mpr fun x ↦ ?_).symm
  rw [toMul_characterEquiv_baseChange, toMul_characterEquiv_baseChange, MonoidHom.comp_apply,
    toMul_characterEquiv_weightEquiv_torusGaloisAction]
  simp

/-- **The Galois action on the based root datum of `G_K` is the restriction along `φ` of the action
on that of `G`.** -/
@[simp]
theorem galoisAction_baseChange :
    (D.baseChange φ).galoisAction =
      D.galoisAction.comp (Field.absoluteGaloisGroup.mapOfProlongation φ).toMonoidHom := by
  have := D.finite_index
  refine MonoidHom.ext fun σ ↦ ((D.baseChange φ).galoisAction_apply σ).trans ?_
  rw [torusGaloisAction_baseChange, MonoidHom.comp_apply, MonoidHom.comp_apply,
    D.galoisAction_apply]
  -- The root datum and the base of `D.baseChange φ` are those of `D` by definition.
  rfl

/-- The Galois action on the based root datum of `G_K`, with values in the based automorphisms, is
the restriction along `φ` of the action for `G`. -/
@[simp]
theorem basedGaloisAction_baseChange :
    (D.baseChange φ).basedGaloisAction =
      D.basedGaloisAction.comp (Field.absoluteGaloisGroup.mapOfProlongation φ).toMonoidHom :=
  MonoidHom.ext fun σ ↦ Subtype.ext <| by
    rw [coe_basedGaloisAction_apply, galoisAction_baseChange, MonoidHom.comp_apply,
      MonoidHom.comp_apply, D.coe_basedGaloisAction_apply]

/-- **The dual Galois action for `G_K` is the restriction along `φ` of that for `G`.** -/
theorem dualGaloisAction_baseChange :
    (D.baseChange φ).base.dualGaloisAction (D.baseChange φ).basedGaloisAction =
      (D.base.dualGaloisAction D.basedGaloisAction).comp
        (Field.absoluteGaloisGroup.mapOfProlongation φ).toMonoidHom := by
  rw [basedGaloisAction_baseChange, RootPairing.Base.dualGaloisAction_comp]
  -- The root datum and the base of `D.baseChange φ` are those of `D` by definition.
  rfl

section Embedding

variable (γ : Field.absoluteGaloisGroup k)

/-- The action of `γ` on the root datum of the torus is induced by an inner automorphism, as an
equivalence from the absolute root datum of `G_K` for `φ ∘ γ` to that for `φ`. In fact the inner
automorphism is trivial: the two identifications of the weights with the characters of the torus of
`G_K` differ by the action of `γ`. -/
theorem isConjugation_baseChange_comp_toAlgEquiv :
    (D.baseChange (φ.comp (Field.absoluteGaloisGroup.toAlgEquiv γ).toAlgHom)).IsConjugation
      (D.baseChange φ) (.refl _) (D.torusGaloisAction γ) := by
  rw [isConjugation_iff]
  have h : (D.baseChange
      (φ.comp (Field.absoluteGaloisGroup.toAlgEquiv γ).toAlgHom)).characterMulEquiv
      (D.baseChange φ) (D.torusGaloisAction γ).weightEquiv = .refl _ := by
    refine (characterMulEquiv_eq_iff _ _).mpr fun x ↦ ?_
    rw [MulEquiv.refl_apply, toMul_characterEquiv_baseChange, toMul_characterEquiv_baseChange,
      HopfIdeal.characterBaseChangeEquiv_comp_toAlgEquiv,
      toMul_characterEquiv_weightEquiv_torusGaloisAction]
  rw [h]
  exact HopfIdeal.isCharacterConjugation_refl (D.baseChange φ).isTorus

/-- **Dependence on the embedding of algebraic closures.** The canonical equivalence from the based
root datum of `G_K` for `φ ∘ γ` to that for `φ` is the action of `γ` on the based root datum
of `G`. -/
theorem comparison_baseChange_comp_toAlgEquiv :
    (D.baseChange (φ.comp (Field.absoluteGaloisGroup.toAlgEquiv γ).toAlgHom)).comparison
      (D.baseChange φ) (.refl _) = D.galoisAction γ := by
  obtain ⟨w, hw, h⟩ := D.exists_weylGroup_mul_eq_galoisAction γ
  refine comparison_eq_iff.mpr ⟨?_, ?_⟩
  · rw [← h]
    have h' : (D.baseChange φ).IsConjugation (D.baseChange φ) (.refl _) w :=
      isConjugation_self_iff.mpr hw
    have := h'.comp (D.isConjugation_baseChange_comp_toAlgEquiv φ γ)
    simpa using this
  · exact D.base.map_eq_of_mem_basedAut (D.galoisAction_mem_basedAut γ)

/-- **The dual action of `γ` intertwines the dual Galois actions** on the root data of `G_K` for
`φ ∘ γ` and for `φ`. -/
theorem dualGaloisAction_baseChange_eq_autCongr (σ : Field.absoluteGaloisGroup K) :
    ((D.baseChange φ).base.dualGaloisAction (D.baseChange φ).basedGaloisAction σ :
        (D.baseChange φ).rootDatum.flip.Aut) =
      RootPairing.Equiv.autCongr
        (D.base.dualGaloisAction D.basedGaloisAction γ : D.rootDatum.flip.Aut)
        ((D.baseChange
            (φ.comp (Field.absoluteGaloisGroup.toAlgEquiv γ).toAlgHom)).base.dualGaloisAction
          (D.baseChange
            (φ.comp (Field.absoluteGaloisGroup.toAlgEquiv γ).toAlgHom)).basedGaloisAction σ :
          (D.baseChange
            (φ.comp (Field.absoluteGaloisGroup.toAlgEquiv γ).toAlgHom)).rootDatum.flip.Aut) := by
  rw [D.dualGaloisAction_baseChange, D.dualGaloisAction_baseChange, MonoidHom.comp_apply,
    MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass, MonoidHom.coe_ofClass,
    Field.absoluteGaloisGroup.mapOfProlongation_comp_toAlgEquiv,
    RootPairing.Equiv.autCongr_eq_mul_mul_inv, map_mul, map_mul, map_inv, Subgroup.coe_mul,
    Subgroup.coe_mul, Subgroup.coe_inv]
  group

end Embedding

end TauCeti.AbsoluteRootData
