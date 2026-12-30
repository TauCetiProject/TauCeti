/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus

/-!
# Comparing the characters of two maximal tori

Let `G = Spec H` be an affine group of finite type over a field `k`, and `T`, `T'` two tori in `G`,
not necessarily split. A point `g` of `G` over the algebraic closure with `T = g T' g⁻¹` induces an
isomorphism `X^*(T) ≃ X^*(T')` between the characters over the algebraic closure. This file studies
the isomorphisms `u` arising in this way (`TauCeti.HopfIdeal.IsCharacterConjugation`).

* They exist if `T` and `T'` are maximal over the algebraic closure, because the two are then
  conjugate.
* They match the absolute roots, and any two of them differ by an element of the absolute Weyl
  group.
* If `u` is one of them and `σ` is in the absolute Galois group, then so is `σ ∘ u ∘ σ⁻¹`. So `u`
  commutes with the Galois actions up to the absolute Weyl group. It need not commute with them, and
  the Galois actions on `X^*(T)` and `X^*(T')` need not be isomorphic: `GL₂` over `ℝ` has both a
  split maximal torus and a maximal torus that does not split.

## Main definitions

* `TauCeti.HopfIdeal.IsCharacterConjugation`: an isomorphism between the characters of two tori is
  induced by a point of `G` over the algebraic closure.

## Main results

* `TauCeti.HopfIdeal.exists_isCharacterConjugation`: such isomorphisms exist for maximal tori.
* `TauCeti.HopfIdeal.isCharacterConjugation_self_iff`: for one torus they are the absolute Weyl
  group.
* `TauCeti.HopfIdeal.IsCharacterConjugation.apply_mem_absoluteRoots_iff`: they match the absolute
  roots.
* `TauCeti.HopfIdeal.IsCharacterConjugation.conj_galois`: they are stable under the Galois action.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.10 and §21.1.
* T. A. Springer, *Reductive groups*, §3.2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {T T' T'' : HopfIdeal k H.obj}
  {hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T)}
  {hT' : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T')}
  {hT'' : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T'')}

/-- An isomorphism `u : X^*(T) ≃ X^*(T')` between the characters of two tori over the algebraic
closure is **induced by conjugation** if some point `g` of `G` over the algebraic closure satisfies
`T = g T' g⁻¹` and `u` is the pullback of characters along `T' → T`, `t ↦ g t g⁻¹`. -/
def IsCharacterConjugation (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T))
    (hT' : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T'))
    (u : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T) ≃*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T')) : Prop :=
  ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
    (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top).IsConjugationEquiv
      ((CommHopfAlgCat.mkQuotient H.obj T').hom.characterRestriction
        (hT'.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top) u

variable {u : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T) ≃*
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T')}

/-- An isomorphism between the characters of two tori is induced by conjugation exactly when it is
so for the coordinate maps of the tori over the algebraic closure. -/
theorem isCharacterConjugation_iff :
    IsCharacterConjugation hT hT' u ↔
      ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
        (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top).IsConjugationEquiv
          ((CommHopfAlgCat.mkQuotient H.obj T').hom.characterRestriction
            (hT'.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top) u :=
  Iff.rfl

/-- **The automorphisms of the characters of a torus induced by conjugation are the absolute Weyl
group.** -/
theorem isCharacterConjugation_self_iff
    {w : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T))} :
    IsCharacterConjugation hT hT w ↔ w ∈ T.absoluteWeylGroup hT := by
  rw [isCharacterConjugation_iff, absoluteWeylGroup_def, BialgHom.isConjugationEquiv_self_iff]

variable (hT) in
/-- The identity of the characters of a torus is induced by conjugation. -/
theorem isCharacterConjugation_refl : IsCharacterConjugation hT hT (.refl _) :=
  isCharacterConjugation_iff.mpr (BialgHom.isConjugationEquiv_refl _)

/-- The inverse of an isomorphism induced by conjugation is induced by conjugation. -/
theorem IsCharacterConjugation.symm (h : IsCharacterConjugation hT hT' u) :
    IsCharacterConjugation hT' hT u.symm :=
  isCharacterConjugation_iff.mpr (isCharacterConjugation_iff.mp h).symm

/-- Isomorphisms induced by conjugation compose. -/
theorem IsCharacterConjugation.trans
    {v : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T') ≃*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T'')}
    (h : IsCharacterConjugation hT hT' u) (h' : IsCharacterConjugation hT' hT'' v) :
    IsCharacterConjugation hT hT'' (u.trans v) :=
  isCharacterConjugation_iff.mpr <|
    (isCharacterConjugation_iff.mp h).trans (isCharacterConjugation_iff.mp h')

/-- **Isomorphisms induced by conjugation match the absolute roots.** -/
theorem IsCharacterConjugation.apply_mem_absoluteRoots_iff (h : IsCharacterConjugation hT hT' u)
    {χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)} :
    Additive.ofMul (u χ) ∈ T'.absoluteRoots hT' ↔ Additive.ofMul χ ∈ T.absoluteRoots hT := by
  rw [HopfIdeal.mem_absoluteRoots_iff, HopfIdeal.mem_absoluteRoots_iff, toMul_ofMul, toMul_ofMul,
    (isCharacterConjugation_iff.mp h).apply_mem_nontrivialAdjointWeights_iff]

/-- **The absolute Galois group preserves the isomorphisms induced by conjugation**: if `u` is
induced by conjugation, then so is `σ ∘ u ∘ σ⁻¹`. -/
theorem IsCharacterConjugation.conj_galois (h : IsCharacterConjugation hT hT' u)
    (σ : Field.absoluteGaloisGroup k) :
    IsCharacterConjugation hT hT' (((MulDistribMulAction.toMulAut _ _ σ).symm.trans u).trans
      (MulDistribMulAction.toMulAut _ _ σ)) := by
  rw [CommHopfAlgCat.toMulAut_absoluteGaloisGroup, CommHopfAlgCat.toMulAut_absoluteGaloisGroup]
  exact isCharacterConjugation_iff.mpr ((isCharacterConjugation_iff.mp h).conj_toMulAut _)

/-- **The characters of two maximal tori are isomorphic through a conjugation.** The tori are
maximal over the algebraic closure, where they are conjugate. -/
theorem exists_isCharacterConjugation
    (h : IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T))
    (h' : IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T')) :
    ∃ u, IsCharacterConjugation hT hT' u := by
  obtain ⟨g, hg⟩ := h'.exists_conjugate_eq h
  have hsurj (S : HopfIdeal k H.obj) : Function.Surjective (Bialgebra.TensorProduct.map
      (BialgHom.id (AlgebraicClosure k) (AlgebraicClosure k))
      (CommHopfAlgCat.mkQuotient H.obj S).hom) := by
    rw [← CommHopfAlgCat.hom_baseChangeMap]
    exact CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)
  -- The base change of the ideal of a torus is the kernel of restriction to it.
  have hker (S : HopfIdeal k H.obj) : kerOfSurjective _ (hsurj S) =
      CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) S :=
    HopfIdeal.ext fun x ↦ by
      rw [mem_kerOfSurjective, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff,
        CommHopfAlgCat.hom_baseChangeMap]
  simp only [isCharacterConjugation_iff]
  exact BialgHom.exists_isConjugationEquiv_characterRestriction _ _ (hsurj T) (hsurj T')
    (by rw [hker, hker]; exact hg.symm)

end TauCeti.HopfIdeal
