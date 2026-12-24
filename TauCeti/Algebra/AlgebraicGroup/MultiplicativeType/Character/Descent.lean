/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Faithful
import TauCeti.Algebra.Bialgebra.GroupLike.Descent
import Mathlib.FieldTheory.Perfect

/-!
# Descent of geometric character maps over perfect fields

Over a perfect field, every Galois-equivariant homomorphism of geometric character groups
out of a multiplicative-type coordinate algebra comes from a unique coordinate Hopf morphism.
The target coordinate algebra need not be of multiplicative type or finite type. In group-scheme
language this classifies homomorphisms from an arbitrary affine group to a group of multiplicative
type by their pullbacks on geometric characters, including non-smooth groups.

Perfectness ensures that the algebraic closure is Galois, so this is a case of Galois descent of
homomorphisms of group-like elements (`BialgHom.exists_mapGroupLike_tensorProductMap_eq`).

Over an arbitrary field, morphisms between two groups of multiplicative type, and hence between
tori, descend instead through the separable closure; see
`TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.SeparableDescent`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Appendix A.64.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.multiplicativeTypeCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] [PerfectField k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k} {K : _root_.CommHopfAlgCat.{u} k}

/-- Over a perfect field, equivariant geometric character maps out of a multiplicative-type
coordinate algebra descend uniquely to coordinate Hopf morphisms. -/
theorem existsUnique_geometricCharacterMap_eq
    (hH : multiplicativeTypeCommHopfAlgProperty k H)
    (f : CommHopfAlgCat.geometricCharacterGroup H.obj →*
      CommHopfAlgCat.geometricCharacterGroup K)
    (hf : ∀ (σ : Field.absoluteGaloisGroup k) x, f (σ • x) = σ • f x) :
    ∃! g : H.obj ⟶ K, CommHopfAlgCat.geometricCharacterMap g = f := by
  let : IsGalois k (AlgebraicClosure k) := ⟨⟩
  obtain ⟨F, hF⟩ := BialgHom.exists_mapGroupLike_tensorProductMap_eq
    hH.span_groupLike_algebraicClosure_eq_top f fun σ x ↦ by
      simpa only [AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike] using
        hf (Field.absoluteGaloisGroup.toAlgEquiv.symm σ) x
  let g : H.obj ⟶ K := _root_.CommHopfAlgCat.ofHom F
  have hg : CommHopfAlgCat.geometricCharacterMap g = f := by
    rw [CommHopfAlgCat.geometricCharacterMap_eq_mapGroupLike, CommHopfAlgCat.hom_baseChangeMap]
    exact hF
  exact ⟨g, hg, fun g' hg' ↦ hH.geometricCharacterMap_injective (hg'.trans hg.symm)⟩

/-- Every morphism of geometric-character representations out of a multiplicative-type
coordinate algebra over a perfect field is induced by a coordinate Hopf morphism. -/
theorem geometricCharacterRepresentationMap_surjective
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    Function.Surjective
      (CommHopfAlgCat.geometricCharacterRepresentationMap (H := H.obj) (K := K)) :=
  CommHopfAlgCat.geometricCharacterRepresentationMap_surjective_of_exists_geometricCharacterMap_eq
    fun q hq ↦ (hH.existsUnique_geometricCharacterMap_eq q hq).exists

end TauCeti.multiplicativeTypeCommHopfAlgProperty
