/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Conjugation
public import TauCeti.LinearAlgebra.RootSystem.DualAction.Based
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# The based root datum of a reductive group does not depend on choices

An absolute root datum `D` of a reductive group `G` over a field `k`
(`TauCeti.AbsoluteRootData`) consists of a torus `T` of `G` which is maximal over an algebraic
closure, and a based root datum `Ψ` with an identification of its weights with the characters of
`T`. This file compares two of them, `D` and `D'`, for the same group.

Over the algebraic closure there is a point `g` of `G` with `T = g T' g⁻¹`, and conjugation by `g`
identifies `X^*(T)` with `X^*(T')`. It matches the roots, and it matches the reflections because it
matches the absolute Weyl groups, so it is an equivalence of root data. Another choice of `g`
changes it by an element of the Weyl group. As the Weyl group permutes the bases simply
transitively, exactly one of these equivalences matches the bases. This is the canonical equivalence
`D.comparison D'`.

If `σ` is an absolute Galois automorphism, then conjugation by `σ(g)` also identifies the two tori.
So `D.comparison D'` intertwines the Galois actions on the characters of the tori up to the Weyl
group, and the Galois actions on the based root data exactly. Hence the based root datum with its
Galois action, from which the dual group and the `L`-group are constructed, depends only on `G`, up
to a canonical isomorphism.

## Main definitions

* `TauCeti.AbsoluteRootData.IsConjugation`: an equivalence between two absolute root data is induced
  by conjugation by a point of `G` over the algebraic closure.
* `TauCeti.AbsoluteRootData.comparison`: the canonical equivalence of based root data.

## Main results

* `TauCeti.AbsoluteRootData.characterMulEquiv_mem_absoluteWeylGroup_iff`: an automorphism of the
  root datum acts on the characters of the torus through the absolute Weyl group exactly when it
  belongs to the Weyl group of the root datum.
* `TauCeti.AbsoluteRootData.isConjugation_self_iff`: the automorphisms of one absolute root datum
  induced by conjugation are the Weyl group.
* `TauCeti.AbsoluteRootData.existsUnique_isConjugation_map_base_eq`: exactly one equivalence is
  induced by conjugation and matches the bases.
* `TauCeti.AbsoluteRootData.comparison_self`, `TauCeti.AbsoluteRootData.comp_comparison` and
  `TauCeti.AbsoluteRootData.symm_comparison`: the canonical equivalences are compatible.
* `TauCeti.AbsoluteRootData.IsConjugation.torusGaloisAction_mul_inv_mem_weylGroup`: conjugations
  intertwine the Galois actions on the root data of the tori up to the Weyl group.
* `TauCeti.AbsoluteRootData.autCongr_comparison_galoisAction`: the canonical equivalence intertwines
  the Galois actions on the based root data, and
  `TauCeti.AbsoluteRootData.coe_dualGaloisAction_basedGaloisAction` states this for the duals.
* `TauCeti.AbsoluteRootData.galoisAction_eq_one_congr`: whether a Galois automorphism acts trivially
  on the based root datum depends only on the group.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.10 and §21.1.
-/

public section

open CategoryTheory RootPairing
open scoped TensorProduct

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']
  (D : AbsoluteRootData H ι X Y) (D' : AbsoluteRootData H ι' X' Y')
  (D'' : AbsoluteRootData H ι'' X'' Y'')

/-! ### The absolute Weyl group -/

/-- The root datum transported to the characters of the torus. -/
private noncomputable abbrev characterDatum : RootDatum ι
    (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus))
    (Module.Dual ℤ
      (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus))) :=
  D.rootDatum.mapDual (.refl ι) D.characterEquiv

/-- The equivalence of the root datum with its transport to the characters of the torus. -/
private noncomputable abbrev characterDatumEquiv : D.rootDatum.Equiv D.characterDatum :=
  D.rootDatum.equivMapDual (.refl ι) D.characterEquiv

/-- The characters of the torus, with the type tags `Multiplicative (Additive _)` which arise from
the weight lattice of `D.characterDatum`. -/
private noncomputable abbrev characterTag :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus) ≃*
      Multiplicative (CommHopfAlgCat.additiveCharacterGroup
        (CommHopfAlgCat.quotient H.obj D.torus)) :=
  (MulEquiv.multiplicativeAdditive _).symm

/-- The restriction to the torus over the algebraic closure, with values in the group algebra of its
characters. -/
private noncomputable abbrev torusRestriction :=
  (CommHopfAlgCat.mkQuotient H.obj D.torus).hom.characterRestriction
    (D.isTorus.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top

/-- `D.torusRestriction` with the type tags of `D.characterTag`. -/
private noncomputable abbrev taggedTorusRestriction :=
  (MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure k) (AlgebraicClosure k)
    D.characterTag).toBialgHom.comp D.torusRestriction

private theorem toMulAut_autCongr_characterDatumEquiv (f : D.rootDatum.Aut) :
    MulDistribMulAction.toMulAut D.characterDatum.Aut (Multiplicative
        (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus)))
        (D.characterDatumEquiv.autCongr f) =
      (D.characterTag.symm.trans (D.characterMulEquiv D f.weightEquiv)).trans D.characterTag := by
  ext1 χ
  obtain ⟨x, rfl⟩ : ∃ x, Multiplicative.ofAdd (D.characterEquiv x) = χ :=
    ⟨D.characterEquiv.symm χ.toAdd, by rw [LinearEquiv.apply_symm_apply, ofAdd_toAdd]⟩
  have he (x : X) : D.characterDatumEquiv.weightEquiv x = D.characterEquiv x :=
    LinearEquiv.congr_fun (D.rootDatum.equivMapDual_weightEquiv _ _) x
  have hsmul := (D.characterDatumEquiv.autCongr_smul f x).trans (he (f • x))
  rw [he] at hsmul
  simp only [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
    ← Multiplicative.ofAdd_smul, hsmul, ← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply,
    MulEquiv.symm_symm, MulEquiv.trans_apply, MulEquiv.multiplicativeAdditive_apply, toAdd_ofAdd,
    characterMulEquiv_apply, MulEquiv.multiplicativeAdditive_symm_apply, ofMul_toMul]

private theorem nontrivialAdjointWeights_taggedTorusRestriction :
    Derivation.nontrivialAdjointWeights D.taggedTorusRestriction =
      Set.range fun i ↦ Multiplicative.ofAdd (D.characterDatum.root i) := by
  ext χ
  obtain ⟨χ, rfl⟩ := D.characterTag.surjective χ
  have hχ := D.torus.mem_absoluteRoots_iff D.isTorus (χ := .ofMul χ)
  rw [toMul_ofMul] at hχ
  rw [(BialgHom.isConjugationEquiv_domCongr _ _).apply_mem_nontrivialAdjointWeights_iff, ← hχ,
    D.mem_absoluteRoots_iff]
  refine exists_congr fun i ↦ ?_
  simp only [mapDual_root_apply, _root_.Equiv.refl_symm, _root_.Equiv.refl_apply,
    MulEquiv.multiplicativeAdditive_symm_apply, Multiplicative.ofAdd.injective.eq_iff]

/-- **An automorphism of the root datum acts on the characters of the torus through the absolute
Weyl group exactly when it belongs to the Weyl group of the root datum.** -/
theorem characterMulEquiv_mem_absoluteWeylGroup_iff {f : D.rootDatum.Aut} :
    D.characterMulEquiv D f.weightEquiv ∈ D.torus.absoluteWeylGroup D.isTorus ↔
      f ∈ D.rootDatum.weylGroup := by
  have hsurj : Function.Surjective D.torusRestriction :=
    BialgHom.characterRestriction_surjective _ (CommHopfAlgCat.mkQuotient_surjective H.obj D.torus)
  have hsurj' : Function.Surjective D.taggedTorusRestriction :=
    (MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure k) (AlgebraicClosure k)
      D.characterTag).surjective.comp hsurj
  -- The statement can be tested on the root datum transported to the characters of the torus.
  have key (f : D.rootDatum.Aut) :
      D.characterMulEquiv D f.weightEquiv ∈ D.torus.absoluteWeylGroup D.isTorus ↔
        MulDistribMulAction.toMulAut D.characterDatum.Aut _ (D.characterDatumEquiv.autCongr f) ∈
          BialgHom.weylGroup D.taggedTorusRestriction hsurj' := by
    rw [toMulAut_autCongr_characterDatumEquiv, D.torus.absoluteWeylGroup_def,
      (BialgHom.isConjugationEquiv_domCongr _ _).symm_trans_trans_mem_weylGroup_iff hsurj hsurj']
  have hrefl (i : ι) : MulDistribMulAction.toMulAut D.characterDatum.Aut _
      (Equiv.reflection D.characterDatum i) ∈
        BialgHom.weylGroup D.taggedTorusRestriction hsurj' := by
    have h := (key (Equiv.reflection D.rootDatum i)).mp <| by
      rw [Equiv.reflection_weightEquiv]
      exact D.characterMulEquiv_reflection_mem_absoluteWeylGroup i
    rwa [Equiv.autCongr_reflection, D.rootDatum.equivMapDual_indexEquiv] at h
  -- The group is smooth and connected over the algebraic closure.
  have hH := (reductiveCommHopfAlgProperty_iff k H).mp D.reductive
  have hsmooth : Algebra.Smooth k H.obj := hH.1
  have hconn : ConnectedSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] H.obj)) :=
    hH.2.1.connectedSpace_algebraicClosureBaseChange
  -- An automorphism acts on the weights through its weight map, which determines it.
  have hinj : Function.Injective (MulDistribMulAction.toMulAut D.characterDatum.Aut (Multiplicative
      (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus)))) :=
    fun a b h ↦ Equiv.weightHom_injective _ <| LinearEquiv.ext fun m ↦
      Multiplicative.ofAdd.injective <| by
        simpa only [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
          ← Multiplicative.ofAdd_smul, Equiv.weightHom_apply_eq_smul] using
          DFunLike.congr_fun h (Multiplicative.ofAdd m)
  rw [key, BialgHom.weylGroup_eq_map_weylGroup (D.base.map D.characterDatumEquiv)
    D.nontrivialAdjointWeights_taggedTorusRestriction hrefl, Subgroup.mem_map_iff_mem hinj,
    ← D.characterDatumEquiv.map_weylGroup]
  exact Subgroup.mem_map_iff_mem
    (f := (D.characterDatumEquiv.autCongr : D.rootDatum.Aut →* D.characterDatum.Aut))
    D.characterDatumEquiv.autCongr.injective

/-! ### Equivalences of root data induced by conjugation -/

/-- An equivalence between two absolute root data of `G` is **induced by conjugation** if it is so
on the characters of the tori: some point `g` of `G` over the algebraic closure satisfies
`T = g T' g⁻¹`, and the weight map `X^*(T) → X^*(T')` is the pullback of characters along
`T' → T`, `t ↦ g t g⁻¹`. -/
def IsConjugation (e : D.rootDatum.Equiv D'.rootDatum) : Prop :=
  HopfIdeal.IsCharacterConjugation D.isTorus D'.isTorus (D.characterMulEquiv D' e.weightEquiv)

variable {D D' D''}

/-- An equivalence of absolute root data is induced by conjugation exactly when it is so on the
characters of the tori. -/
theorem isConjugation_iff {e : D.rootDatum.Equiv D'.rootDatum} :
    D.IsConjugation D' e ↔ HopfIdeal.IsCharacterConjugation D.isTorus D'.isTorus
      (D.characterMulEquiv D' e.weightEquiv) :=
  Iff.rfl

/-- **The automorphisms of an absolute root datum induced by conjugation are the Weyl group.** -/
theorem isConjugation_self_iff {f : D.rootDatum.Aut} :
    D.IsConjugation D f ↔ f ∈ D.rootDatum.weylGroup := by
  rw [isConjugation_iff, HopfIdeal.isCharacterConjugation_self_iff,
    characterMulEquiv_mem_absoluteWeylGroup_iff]

variable (D) in
/-- The identity of an absolute root datum is induced by conjugation. -/
theorem isConjugation_id : D.IsConjugation D (Equiv.id D.rootDatum) := by
  rw [← Equiv.one_eq_id]
  exact isConjugation_self_iff.mpr (one_mem _)

/-- The inverse of an equivalence induced by conjugation is induced by conjugation. -/
theorem IsConjugation.symm {e : D.rootDatum.Equiv D'.rootDatum} (h : D.IsConjugation D' e) :
    D'.IsConjugation D (RootPairing.Equiv.symm _ _ e) := by
  rw [isConjugation_iff, Equiv.weightEquiv_symm, characterMulEquiv_symm]
  exact (isConjugation_iff.mp h).symm

/-- Equivalences induced by conjugation compose. -/
theorem IsConjugation.comp {f : D'.rootDatum.Equiv D''.rootDatum}
    {e : D.rootDatum.Equiv D'.rootDatum} (hf : D'.IsConjugation D'' f)
    (he : D.IsConjugation D' e) : D.IsConjugation D'' (Equiv.comp f e) := by
  rw [isConjugation_iff, Equiv.weightEquiv_comp, D.characterMulEquiv_trans D' D'']
  exact (isConjugation_iff.mp he).trans (isConjugation_iff.mp hf)

/-- **Two equivalences induced by conjugation differ by an element of the Weyl group.** -/
theorem IsConjugation.exists_weylGroup_comp_eq {e f : D.rootDatum.Equiv D'.rootDatum}
    (he : D.IsConjugation D' e) (hf : D.IsConjugation D' f) :
    ∃ w ∈ D'.rootDatum.weylGroup, Equiv.comp w e = f :=
  ⟨Equiv.comp f (RootPairing.Equiv.symm _ _ e), isConjugation_self_iff.mp (hf.comp he.symm), by
    rw [Equiv.comp_assoc, RootPairing.Equiv.symm_comp_self, Equiv.id_comp]⟩

variable (D D') in
/-- **Any two absolute root data of a reductive group are equivalent through a conjugation.** The
tori are conjugate over the algebraic closure. A conjugation matches the roots, and it matches the
coroots because it matches the Weyl groups. -/
theorem exists_isConjugation : ∃ e, D.IsConjugation D' e := by
  have := D'.torus.finite_absoluteWeylGroup D'.isTorus
  obtain ⟨u, hu⟩ := HopfIdeal.exists_isCharacterConjugation (hT := D.isTorus) (hT' := D'.isTorus)
    D.isMaximalTorus_baseChange D'.isMaximalTorus_baseChange
  let g : X ≃ₗ[ℤ] X' := D.characterEquiv.trans
    ((MulEquiv.toAdditive u).toIntLinearEquiv.trans D'.characterEquiv.symm)
  have hg : D.characterMulEquiv D' g = u :=
    (D.characterMulEquiv_eq_iff D').mpr fun x ↦ by simp [g]
  have hroot : g '' Set.range D.rootDatum.root = Set.range D'.rootDatum.root := by
    ext x
    obtain ⟨x, rfl⟩ := g.surjective x
    have h := hu.apply_mem_absoluteRoots_iff (χ := (D.characterEquiv x).toMul)
    rw [← hg, characterMulEquiv_apply, D.mem_absoluteRoots_iff, D'.mem_absoluteRoots_iff] at h
    rw [g.injective.mem_set_image]
    simpa using h.symm
  have hrefl (i : ι) : D'.characterMulAut
      ((g.symm.trans (D.rootDatum.reflection i)).trans g) ∈
        D'.torus.absoluteWeylGroup D'.isTorus := by
    rw [characterMulAut_apply, D'.characterMulEquiv_trans D D', D'.characterMulEquiv_trans D D,
      D.characterMulEquiv_symm, hg, ← HopfIdeal.isCharacterConjugation_self_iff]
    exact (hu.symm.trans (HopfIdeal.isCharacterConjugation_self_iff.mpr
      (D.characterMulEquiv_reflection_mem_absoluteWeylGroup i))).trans hu
  obtain ⟨e, he⟩ := exists_weightEquiv_eq_of_conj_mem D.rootDatum D'.rootDatum
    D'.characterMulAut_injective _ hrefl
    (fun j ↦ by
      rw [characterMulAut_apply]
      exact D'.characterMulEquiv_reflection_mem_absoluteWeylGroup j) hroot
  exact ⟨e, by rwa [isConjugation_iff, he, hg]⟩

/-- **An equivalence induced by conjugation intertwines the Galois actions on the root data of the
tori up to the Weyl group.** -/
theorem IsConjugation.torusGaloisAction_mul_inv_mem_weylGroup
    {e : D.rootDatum.Equiv D'.rootDatum} (he : D.IsConjugation D' e)
    (σ : Field.absoluteGaloisGroup k) :
    D'.torusGaloisAction σ * (e.autCongr (D.torusGaloisAction σ))⁻¹ ∈ D'.rootDatum.weylGroup := by
  -- `σ ∘ e ∘ σ⁻¹` is again induced by conjugation, so it differs from `e` by the Weyl group.
  have h : D.IsConjugation D' (Equiv.comp (D'.torusGaloisAction σ)
      (Equiv.comp e (RootPairing.Equiv.symm _ _ (D.torusGaloisAction σ)))) := by
    rw [isConjugation_iff, Equiv.weightEquiv_comp, Equiv.weightEquiv_comp, Equiv.weightEquiv_symm,
      D.characterMulEquiv_trans D' D', D.characterMulEquiv_trans D D', characterMulEquiv_symm,
      characterMulEquiv_torusGaloisAction, characterMulEquiv_torusGaloisAction]
    exact (isConjugation_iff.mp he).conj_galois σ
  have h' := isConjugation_self_iff.mp (h.comp he.symm)
  rwa [Equiv.comp_assoc, Equiv.comp_assoc, ← Equiv.inv_eq_symm, ← Equiv.autCongr_apply, map_inv,
    ← Equiv.mul_eq_comp] at h'

/-! ### The canonical comparison -/

variable (D D') in
/-- Exactly one equivalence between two absolute root data of `G` is induced by conjugation and
matches the bases. -/
theorem existsUnique_isConjugation_map_base_eq :
    ∃! e : D.rootDatum.Equiv D'.rootDatum, D.IsConjugation D' e ∧ D.base.map e = D'.base := by
  have := D'.finite_index
  obtain ⟨e, he⟩ := D.exists_isConjugation D'
  obtain ⟨⟨w, hw⟩, hwb, huniq⟩ := (D.base.map e).existsUnique_map_eq D'.base
  refine ⟨Equiv.comp w e, ⟨(isConjugation_self_iff.mpr hw).comp he, ?_⟩, fun f hf ↦ ?_⟩
  · rw [Base.map_comp]
    exact hwb
  · obtain ⟨v, hv, rfl⟩ := he.exists_weylGroup_comp_eq hf.1
    have hb := hf.2
    rw [Base.map_comp] at hb
    have hvw : v = w := congrArg Subtype.val (huniq ⟨v, hv⟩ hb)
    rw [hvw]

variable (D D') in
/-- **The canonical equivalence of the based root data of a reductive group** given by two absolute
root data: the only equivalence which is induced by conjugation and matches the bases. -/
noncomputable def comparison : D.rootDatum.Equiv D'.rootDatum :=
  (D.existsUnique_isConjugation_map_base_eq D').choose

variable (D D') in
/-- The canonical equivalence is induced by conjugation. -/
theorem isConjugation_comparison : D.IsConjugation D' (D.comparison D') :=
  (D.existsUnique_isConjugation_map_base_eq D').choose_spec.1.1

variable (D D') in
/-- The canonical equivalence matches the bases. -/
@[simp]
theorem map_base_comparison : D.base.map (D.comparison D') = D'.base :=
  (D.existsUnique_isConjugation_map_base_eq D').choose_spec.1.2

/-- An equivalence is the canonical one exactly when it is induced by conjugation and matches the
bases. -/
theorem comparison_eq_iff {e : D.rootDatum.Equiv D'.rootDatum} :
    D.comparison D' = e ↔ D.IsConjugation D' e ∧ D.base.map e = D'.base :=
  ⟨fun h ↦ h ▸ ⟨D.isConjugation_comparison D', D.map_base_comparison D'⟩,
    fun h ↦ ((D.existsUnique_isConjugation_map_base_eq D').choose_spec.2 e h).symm⟩

variable (D) in
/-- The canonical equivalence of an absolute root datum with itself is the identity. -/
@[simp]
theorem comparison_self : D.comparison D = Equiv.id D.rootDatum :=
  comparison_eq_iff.mpr ⟨D.isConjugation_id, D.base.map_id⟩

variable (D D' D'') in
/-- **The canonical equivalences are compatible with composition.** -/
@[simp]
theorem comp_comparison :
    Equiv.comp (D'.comparison D'') (D.comparison D') = D.comparison D'' :=
  (comparison_eq_iff.mpr ⟨(D'.isConjugation_comparison D'').comp (D.isConjugation_comparison D'),
    by rw [Base.map_comp, map_base_comparison, map_base_comparison]⟩).symm

variable (D D') in
/-- The inverse of the canonical equivalence is the canonical equivalence in the other direction. -/
@[simp]
theorem symm_comparison : RootPairing.Equiv.symm _ _ (D.comparison D') = D'.comparison D := by
  have h := congrArg (fun e ↦ Equiv.comp e (RootPairing.Equiv.symm _ _ (D.comparison D')))
    (D.comp_comparison D' D)
  rwa [Equiv.comp_assoc, RootPairing.Equiv.self_comp_symm, Equiv.id_comp, comparison_self,
    Equiv.comp_id, eq_comm] at h

variable (D D') in
/-- **The canonical equivalence intertwines the Galois actions on the based root data.** So the
based root datum of a reductive group with its Galois action does not depend on the torus, the base,
or the presentation of the root datum. -/
@[simp]
theorem autCongr_comparison_galoisAction (σ : Field.absoluteGaloisGroup k) :
    (D.comparison D').autCongr (D.galoisAction σ) = D'.galoisAction σ := by
  have hbased : (D.comparison D').autCongr (D.galoisAction σ) ∈ D'.base.basedAut := by
    rw [← D.map_base_comparison D', Base.autCongr_mem_basedAut_map_iff]
    exact D.galoisAction_mem_basedAut σ
  refine ((D'.galoisAction_eq_iff hbased).mpr ?_).symm
  obtain ⟨w, hw, h⟩ := D.exists_weylGroup_mul_eq_galoisAction σ
  have hw' : (D.comparison D').autCongr w ∈ D'.rootDatum.weylGroup :=
    (D.comparison D').map_weylGroup ▸ Subgroup.mem_map_of_mem
      ((D.comparison D').autCongr : D.rootDatum.Aut →* D'.rootDatum.Aut) hw
  refine ⟨_, mul_mem hw' (inv_mem
    ((D.isConjugation_comparison D').torusGaloisAction_mul_inv_mem_weylGroup σ)), ?_⟩
  rw [← h, map_mul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_right]

variable (D D') in
/-- **The canonical equivalence of the dual root data intertwines the dual Galois actions.** So the
dual based root datum with its Galois action, which determines the L-group, does not depend on the
choices either. -/
theorem coe_dualGaloisAction_basedGaloisAction (σ : Field.absoluteGaloisGroup k) :
    (D'.base.dualGaloisAction D'.basedGaloisAction σ : D'.rootDatum.flip.Aut) =
      (RootPairing.Equiv.symm _ _ (D.comparison D').flip).autCongr
        (D.base.dualGaloisAction D.basedGaloisAction σ : D.rootDatum.flip.Aut) :=
  D.base.coe_dualGaloisAction_of_autCongr _ (D.comparison D') (fun σ ↦ by
    rw [coe_basedGaloisAction_apply, coe_basedGaloisAction_apply,
      autCongr_comparison_galoisAction]) σ

variable (D D') in
/-- Whether an absolute Galois automorphism acts trivially on the based root datum depends only on
the group. For instance, if `G` has a split maximal torus, then the action is trivial for the
absolute root data of all other maximal tori too. -/
theorem galoisAction_eq_one_congr (σ : Field.absoluteGaloisGroup k) :
    D.galoisAction σ = 1 ↔ D'.galoisAction σ = 1 := by
  rw [← D.autCongr_comparison_galoisAction D', map_eq_one_iff _ (MulEquiv.injective _)]

end TauCeti.AbsoluteRootData
