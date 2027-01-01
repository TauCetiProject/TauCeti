/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation

/-!
# Descent of homomorphisms along one automorphism

Let `L/k` be an injective extension of commutative rings and let `σ` be an automorphism of `L` whose
fixed elements come from `k`, for instance an extension of fields with an automorphism whose fixed
field is `k`. A homomorphism `G_L → G'_L` between affine groups over `k`, with flat coordinate
rings, is defined over `k` if and only if it is equal to its conjugate by `σ`. In contrast to
Galois descent, only the automorphism `σ` is considered, and flat coordinate rings suffice. The
extension `L/k` need not be algebraic. For example, `L` is the completed maximal unramified
extension of a nonarchimedean local field `k` and `σ` is its Frobenius.

## Main results

* `TauCeti.CommHopfAlgCat.exists_baseChangeMap_eq_iff_scalarConj_eq`: descent of homomorphisms.
* `TauCeti.CommHopfAlgCat.exists_iso_baseChangeMap_eq`: descent of isomorphisms.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {k : Type u} {L : Type w} [CommRing k] [CommRing L] [Algebra k L]
  {H G : _root_.CommHopfAlgCat.{v} k} [Module.Flat k G] {σ : L ≃ₐ[k] L}

variable [FaithfulSMul k L]

/-- **Descent of homomorphisms along one automorphism.** If the scalars fixed by the automorphism
`σ` of `L` come from `k`, for instance if `k` is the fixed field of `σ`, a homomorphism between
scalar extensions to `L` is defined over `k` exactly when it is fixed by scalar conjugation by `σ`.
By `baseChangeMap_injective_hom` the homomorphism over `k` is unique. -/
theorem exists_baseChangeMap_eq_iff_scalarConj_eq
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    {F : baseChange (K := L) H ⟶ baseChange (K := L) G} :
    (∃ f : H ⟶ G, baseChangeMap (K := L) f = F) ↔ F.hom.scalarConj σ = F.hom := by
  rw [← BialgHom.exists_map_eq_iff_scalarConj_eq hσ]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f.hom, by rw [← hf, hom_baseChangeMap]⟩, fun ⟨f, hf⟩ ↦
    ⟨_root_.CommHopfAlgCat.ofHom f, _root_.CommHopfAlgCat.hom_ext ?_⟩⟩
  rw [hom_baseChangeMap, _root_.CommHopfAlgCat.hom_ofHom, hf]

/-- **Descent of isomorphisms along one automorphism.** If the scalars fixed by the automorphism `σ`
of `L` come from `k`, for instance if `k` is the fixed field of `σ`, an isomorphism between scalar
extensions to `L` that is fixed by scalar conjugation by `σ` is defined over `k`. -/
theorem exists_iso_baseChangeMap_eq [Module.Flat k H]
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    (e : baseChange (K := L) H ≅ baseChange (K := L) G)
    (he : e.hom.hom.scalarConj σ = e.hom.hom) :
    ∃ f : H ≅ G, baseChangeMap (K := L) f.hom = e.hom := by
  have he' : e.inv.hom.scalarConj σ = e.inv.hom := by
    rw [BialgHom.scalarConj_eq_self_iff] at he ⊢
    exact Function.Semiconj.inverse_left he e.hom_inv_id_apply e.inv_hom_id_apply
  obtain ⟨f, hf⟩ := (exists_baseChangeMap_eq_iff_scalarConj_eq hσ).mpr he
  obtain ⟨g, hg⟩ := (exists_baseChangeMap_eq_iff_scalarConj_eq hσ).mpr he'
  have hinj := FaithfulSMul.algebraMap_injective k L
  refine ⟨⟨f, g, baseChangeMap_injective_hom hinj ?_, baseChangeMap_injective_hom hinj ?_⟩, hf⟩
  · rw [baseChangeMap_comp, hf, hg, e.hom_inv_id, baseChangeMap_id]
  · rw [baseChangeMap_comp, hf, hg, e.inv_hom_id, baseChangeMap_id]

end TauCeti.CommHopfAlgCat
