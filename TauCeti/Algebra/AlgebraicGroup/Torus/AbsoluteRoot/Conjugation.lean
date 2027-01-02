/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus

/-!
# Comparing the characters of two maximal tori

Let `G` and `G'` be affine groups of finite type over a field `k`, and `T` and `T'` tori in `G` and
`G'`, not necessarily split. Let `ψ : G ≃ G'` be an isomorphism over the algebraic closure. The main
case is `G' = G` with `ψ` the identity. A point `g` of `G'` over the algebraic closure with
`ψ(T) = g T' g⁻¹` induces an isomorphism `X^*(T) ≃ X^*(T')` between the characters over the
algebraic closure. This file studies the isomorphisms `u` arising in this way
(`TauCeti.HopfIdeal.IsCharacterConjugation`).

* They exist if `T` and `T'` are maximal over the algebraic closure, because `ψ(T)` and `T'` are
  then conjugate.
* They match the absolute roots. For `G' = G`, `T' = T` and `ψ` the identity, they are the absolute
  Weyl group.
* They do not change if `ψ` is composed with an inner automorphism of `G`.
* If `u` is one of them and `σ` is in the absolute Galois group, then `σ ∘ u ∘ σ⁻¹` is one of them
  for the conjugate `σ(ψ)`. So if `σ(ψ)` and `ψ` differ by an inner automorphism, for instance if
  `ψ` is the identity, then `u` commutes with the actions of `σ` up to the absolute Weyl group. It
  need not commute with them, and the Galois actions on `X^*(T)` and `X^*(T')` need not be
  isomorphic: `GL₂` over `ℝ` has both a split maximal torus and a maximal torus that does not split.

Here `ψ` is given by its coordinate map `e`, from the coordinate algebra of `G'` to that of `G`.

## Main definitions

* `TauCeti.HopfIdeal.IsCharacterConjugation`: an isomorphism between the characters of two tori is
  induced by `ψ` and a point of `G'` over the algebraic closure.
* `TauCeti.HopfIdeal.characterEquivOfComapEq`: the isomorphism between the characters of closed
  subgroups which correspond under `ψ`.

## Main results

* `TauCeti.HopfIdeal.exists_isCharacterConjugation`: such isomorphisms exist for maximal tori.
* `TauCeti.HopfIdeal.isCharacterConjugation_characterEquivOfComapEq`: if `ψ` carries `T` to `T'`,
  then the isomorphism along `ψ` is one of them. It is computed by restriction of functions
  (`TauCeti.HopfIdeal.baseChangeMap_mkQuotient_eq_val_characterEquivOfComapEq`).
* `TauCeti.HopfIdeal.isCharacterConjugation_self_iff`: for one torus and the identity `ψ` they are
  the absolute Weyl group.
* `TauCeti.HopfIdeal.isCharacterConjugation_trans_conjIso_iff`: they only depend on `ψ` up to inner
  automorphisms.
* `TauCeti.HopfIdeal.IsCharacterConjugation.apply_mem_absoluteRoots_iff`: they match the absolute
  roots.
* `TauCeti.HopfIdeal.IsCharacterConjugation.conj_galois`: they are stable under the Galois
  automorphisms which change `ψ` by an inner automorphism.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.10 and §21.1.
* T. A. Springer, *Reductive groups*, §3.2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H H' H'' : FiniteTypeCommHopfAlgCat.{u, u} k}
  {T : HopfIdeal k H.obj} {T' : HopfIdeal k H'.obj} {T'' : HopfIdeal k H''.obj}
  {hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T)}
  {hT' : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H' T')}
  {hT'' : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H'' T'')}

/-- Let `e` be the coordinate map of an isomorphism `ψ : G ≃ G'` over the algebraic closure, and let
`T` and `T'` be tori in `G` and `G'`. An isomorphism `u : X^*(T) ≃ X^*(T')` between the characters
over the algebraic closure is **induced by conjugation** through `ψ` if some point `g` of `G'` over
the algebraic closure satisfies `ψ(T) = g T' g⁻¹` and `u` is the pullback of characters along
`T' → T`, `t ↦ ψ⁻¹(g t g⁻¹)`. For two tori in the same group, `ψ` is usually the identity. -/
def IsCharacterConjugation
    (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T))
    (hT' : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H' T'))
    (u : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T) ≃*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H'.obj T')) : Prop :=
  (((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
    (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top).comp
      e.hom.hom).IsConjugationEquiv
    ((CommHopfAlgCat.mkQuotient H'.obj T').hom.characterRestriction
      (hT'.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top) u

variable {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj}
  {u : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T) ≃*
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H'.obj T')}

/-- An isomorphism between the characters of two tori is induced by conjugation exactly when it is
so for the coordinate maps of the tori over the algebraic closure. -/
theorem isCharacterConjugation_iff :
    IsCharacterConjugation e hT hT' u ↔
      (((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
        (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top).comp
          e.hom.hom).IsConjugationEquiv
        ((CommHopfAlgCat.mkQuotient H'.obj T').hom.characterRestriction
          (hT'.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top) u :=
  Iff.rfl

/-- **The automorphisms of the characters of a torus induced by conjugation through the identity of
`G` are the absolute Weyl group.** -/
theorem isCharacterConjugation_self_iff
    {w : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T))} :
    IsCharacterConjugation (.refl _) hT hT w ↔ w ∈ T.absoluteWeylGroup hT := by
  rw [isCharacterConjugation_iff, absoluteWeylGroup_def, ← BialgHom.isConjugationEquiv_self_iff,
    Iso.refl_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.comp_id]

variable (hT) in
/-- The identity of the characters of a torus is induced by conjugation through the identity of
`G`. -/
theorem isCharacterConjugation_refl : IsCharacterConjugation (.refl _) hT hT (.refl _) :=
  isCharacterConjugation_self_iff.mpr (one_mem _)

/-- The inverse of an isomorphism induced by conjugation through `ψ` is induced by conjugation
through `ψ⁻¹`. -/
theorem IsCharacterConjugation.symm (h : IsCharacterConjugation e hT hT' u) :
    IsCharacterConjugation e.symm hT' hT u.symm := by
  have h' := (isCharacterConjugation_iff.mp h).symm.comp_right e.inv.hom
  rw [BialgHom.comp_assoc, ← CommHopfAlgCat.hom_comp, e.inv_hom_id,
    CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.comp_id] at h'
  exact isCharacterConjugation_iff.mpr h'

/-- Isomorphisms induced by conjugation compose: if `u` is induced through `ψ : G ≃ G'` and `v`
through `ψ' : G' ≃ G''`, then the composite is induced through `ψ' ∘ ψ`. -/
theorem IsCharacterConjugation.trans
    {e' : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H''.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj}
    {v : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H'.obj T') ≃*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H''.obj T'')}
    (h : IsCharacterConjugation e hT hT' u) (h' : IsCharacterConjugation e' hT' hT'' v) :
    IsCharacterConjugation (e' ≪≫ e) hT hT'' (u.trans v) := by
  rw [isCharacterConjugation_iff, Iso.trans_hom, CommHopfAlgCat.hom_comp, ← BialgHom.comp_assoc]
  exact ((isCharacterConjugation_iff.mp h).comp_right _).trans (isCharacterConjugation_iff.mp h')

variable (hT) in
/-- The identity of the characters of a torus is induced by conjugation through every inner
automorphism `Ad(g)` of `G`, for a point `g` of `G` over the algebraic closure. -/
theorem isCharacterConjugation_conjIso (g : GaloisPoints k H.obj (AlgebraicClosure k)) :
    IsCharacterConjugation (GaloisPoints.conjIso g) hT hT (.refl _) :=
  isCharacterConjugation_iff.mpr <| BialgHom.isConjugationEquiv_comp_of_toAlgHom_eq _ <| by
    rw [GaloisPoints.conjIso_def, CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]

/-- **Changing `ψ` by an inner automorphism of `G` does not change the isomorphisms induced by
conjugation**: `ψ` and `ψ ∘ Ad(g)` induce the same ones. -/
@[simp]
theorem isCharacterConjugation_trans_conjIso_iff
    (g : GaloisPoints k H.obj (AlgebraicClosure k)) :
    IsCharacterConjugation (e ≪≫ GaloisPoints.conjIso g) hT hT' u ↔
      IsCharacterConjugation e hT hT' u := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isCharacterConjugation_conjIso hT g).trans h⟩
  have h' := (isCharacterConjugation_conjIso hT g⁻¹).trans h
  rw [Iso.trans_assoc, ← GaloisPoints.conjIso_mul, mul_inv_cancel, GaloisPoints.conjIso_one,
    Iso.trans_refl] at h'
  have hu : (MulEquiv.refl _).trans u = u := by ext; simp
  rwa [hu] at h'

/-- **Isomorphisms induced by conjugation match the absolute roots.** -/
theorem IsCharacterConjugation.apply_mem_absoluteRoots_iff (h : IsCharacterConjugation e hT hT' u)
    {χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)} :
    Additive.ofMul (u χ) ∈ T'.absoluteRoots hT' ↔ Additive.ofMul χ ∈ T.absoluteRoots hT := by
  rw [HopfIdeal.mem_absoluteRoots_iff, HopfIdeal.mem_absoluteRoots_iff, toMul_ofMul, toMul_ofMul,
    (isCharacterConjugation_iff.mp h).apply_mem_nontrivialAdjointWeights_iff,
    ← Derivation.nontrivialAdjointWeights_comp_bialgEquiv (_root_.CommHopfAlgCat.ofIso e),
    CommHopfAlgCat.coe_ofIso]

/-- **The absolute Galois group acts on the isomorphisms induced by conjugation**: if `u` is induced
by conjugation through `ψ`, and `σ(ψ) = ψ ∘ Ad(g)` for a point `g` of `G` over the algebraic
closure, then `σ ∘ u ∘ σ⁻¹` is induced by conjugation through `ψ` too. The assumption on `ψ` holds
with `g = 1` if `ψ` is defined over `k`. -/
theorem IsCharacterConjugation.conj_galois (h : IsCharacterConjugation e hT hT' u)
    {σ : Field.absoluteGaloisGroup k} {g : GaloisPoints k H.obj (AlgebraicClosure k)}
    (hσ : e.hom.hom.scalarConj σ = (e.hom ≫ (GaloisPoints.conjIso g).hom).hom) :
    IsCharacterConjugation e hT hT' (((MulDistribMulAction.toMulAut _ _ σ).symm.trans u).trans
      (MulDistribMulAction.toMulAut _ _ σ)) := by
  rw [CommHopfAlgCat.toMulAut_absoluteGaloisGroup, CommHopfAlgCat.toMulAut_absoluteGaloisGroup,
    ← isCharacterConjugation_trans_conjIso_iff g, isCharacterConjugation_iff, Iso.trans_hom, ← hσ]
  exact (isCharacterConjugation_iff.mp h).conj_toMulAut _

/-- **The characters of maximal tori of isomorphic groups are isomorphic through a conjugation.**
The closed subgroups `T` and `T'` are maximal tori over the algebraic closure, where `ψ(T)` and `T'`
are conjugate. -/
theorem exists_isCharacterConjugation
    (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)
    (h : IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T))
    (h' : IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H').obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T')) :
    ∃ u, IsCharacterConjugation e h.of_baseChange_of_isAlgebraic.torus
      h'.of_baseChange_of_isAlgebraic.torus u := by
  have hT := h.of_baseChange_of_isAlgebraic.torus
  have hT' := h'.of_baseChange_of_isAlgebraic.torus
  have hsurj {G : FiniteTypeCommHopfAlgCat.{u, u} k} {S : HopfIdeal k G.obj}
      (hS : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G S)) :
      Function.Surjective ((CommHopfAlgCat.mkQuotient G.obj S).hom.characterRestriction
        (hS.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top) :=
    BialgHom.characterRestriction_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)
  let ε : FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H' ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H := ObjectProperty.isoMk _ e
  have hε : FiniteTypeCommHopfAlgCat.toBialgHom ε.hom = e.hom.hom := by
    simp only [ε, ObjectProperty.isoMk_hom, FiniteTypeCommHopfAlgCat.toBialgHom,
      ObjectProperty.homMk_hom]
  have he : Function.Surjective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).2
  obtain ⟨g, hg⟩ := h'.exists_conjugate_eq (h.comapOfIso ε)
  simp only [isCharacterConjugation_iff]
  refine BialgHom.exists_isConjugationEquiv
    (by rw [BialgHom.coe_comp]; exact (hsurj hT).comp he) (hsurj hT')
    (Eq.trans ?_ (hg.symm.trans (congrArg (conjugate · g) ?_)))
  · ext x
    rw [mem_comapOfSurjective, mem_kerOfSurjective, BialgHom.comp_apply, hε,
      BialgHom.characterRestriction_mkQuotient_eq_zero_iff]
  · ext x
    exact ((mem_kerOfSurjective ..).trans
      (BialgHom.characterRestriction_mkQuotient_eq_zero_iff _)).symm

section ComapEq

variable (e) (h : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T' =
  (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T).comapOfSurjective
    e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2)

/-- The isomorphism between the coordinate algebras of corresponding closed subgroups. -/
private noncomputable def quotientIsoOfComapEq :
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) (CommHopfAlgCat.quotient H.obj T) ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) (CommHopfAlgCat.quotient H'.obj T') :=
  (CommHopfAlgCat.quotientBaseChangeIso T).symm ≪≫
    (CommHopfAlgCat.quotientIsoOfComapEq e _ h.symm).symm ≪≫ CommHopfAlgCat.quotientBaseChangeIso T'

private theorem ofIso_quotientIsoOfComapEq_apply
    (f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj) :
    CommHopfAlgCat.ofIso (quotientIsoOfComapEq e h)
      ((CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj T)).hom (e.hom.hom f)) =
        (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H'.obj T')).hom f := by
  have hi : e.hom ≫ CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj T) ≫
      (quotientIsoOfComapEq e h).hom =
        CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H'.obj T') := by
    simp [quotientIsoOfComapEq, ← CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIso_hom]
  rw [← hi, CommHopfAlgCat.ofIso_apply, CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, BialgHom.comp_apply]

/-- **The isomorphism of characters for closed subgroups which correspond under `ψ`.** If `ψ`
carries `T` to `T'` over the algebraic closure, this is the isomorphism between their characters
along `ψ`. -/
noncomputable def characterEquivOfComapEq :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T) ≃*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H'.obj T') :=
  (CommHopfAlgCat.ofIso (quotientIsoOfComapEq e h)).mapGroupLike

/-- If a function `f` on `G'` corresponds to a function on `G` which restricts to the character `χ`
of `T`, then `f` restricts to the character of `T'` which corresponds to `χ`. -/
theorem baseChangeMap_mkQuotient_eq_val_characterEquivOfComapEq
    {χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)}
    {f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj}
    (hf : (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj T)).hom (e.hom.hom f) =
      χ.val) :
    (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H'.obj T')).hom f =
      (characterEquivOfComapEq e h χ).val := by
  rw [characterEquivOfComapEq, BialgEquiv.val_mapGroupLike, ← hf,
    ofIso_quotientIsoOfComapEq_apply]

/-- The isomorphism between the characters of corresponding tori is induced by conjugation, by the
point `1`. -/
theorem isCharacterConjugation_characterEquivOfComapEq
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T))
    (hT' : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H' T')) :
    IsCharacterConjugation e hT hT' (characterEquivOfComapEq e h) := by
  refine isCharacterConjugation_iff.mpr <|
    (BialgHom.isConjugationEquiv_characterRestriction_iff _ _).mpr
      ⟨1, (CommHopfAlgCat.ofIso (quotientIsoOfComapEq e h)).toBialgHom, fun χ ↦ ?_, fun f ↦ ?_⟩
  · simp [characterEquivOfComapEq]
  · rw [HopfAlgebra.pointConjugationAlgHom_one, AlgHom.id_apply]
    exact (ofIso_quotientIsoOfComapEq_apply e h f).symm

end ComapEq

end TauCeti.HopfIdeal
