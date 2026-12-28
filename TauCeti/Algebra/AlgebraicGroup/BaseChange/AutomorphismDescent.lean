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

universe u

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {H G : _root_.CommHopfAlgCat.{u} k}
  [Module.Flat k G] {σ : L ≃ₐ[k] L}

variable [FaithfulSMul k L]

/-- **Descent of homomorphisms along one automorphism.** If the scalars fixed by the automorphism
`σ` of `L` come from `k`, for instance if `k` is the fixed field of `σ`, a homomorphism between
scalar extensions to `L` is defined over `k` exactly when it is fixed by scalar conjugation by `σ`.
By `baseChangeMap_injective_hom` the homomorphism over `k` is unique. -/
theorem exists_baseChangeMap_eq_iff_scalarConj_eq
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    {F : baseChange (K := L) H ⟶ baseChange (K := L) G} :
    (∃ f : H ⟶ G, baseChangeMap (K := L) f = F) ↔ F.hom.scalarConj σ = F.hom := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [hom_baseChangeMap, BialgHom.scalarConj_baseChange]
  intro hF
  -- The element `F (1 ⊗ a)` is fixed by `σ`, hence of the form `1 ⊗ b`.
  obtain ⟨f, hf⟩ := AlgHom.exists_forall_one_tmul_eq
    ((F.hom.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight) fun a ↦
      (GaloisDescent.tensorProduct_smul_eq_self_iff_exists_one_tmul_eq hσ _).mp <| by
        have h := DFunLike.congr_fun hF (1 ⊗ₜ a)
        rwa [BialgHom.scalarConj_one_tmul] at h
  have hf' (a : H) : F.hom (1 ⊗ₜ a) = 1 ⊗ₜ f a := (hf a).symm
  refine ⟨_root_.CommHopfAlgCat.ofHom
    (.ofBaseChange (FaithfulSMul.algebraMap_injective k L) f F.hom hf'),
    baseChange_hom_ext fun a ↦ ?_⟩
  rw [baseChangeMap_apply_tmul, _root_.CommHopfAlgCat.hom_ofHom, BialgHom.ofBaseChange_apply, hf']

/-- **Descent of isomorphisms along one automorphism.** If the scalars fixed by the automorphism `σ`
of `L` come from `k`, for instance if `k` is the fixed field of `σ`, an isomorphism between scalar
extensions to `L` that is fixed by scalar conjugation by `σ` is defined over `k`. -/
theorem exists_iso_baseChangeMap_eq [Module.Flat k H]
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    (e : baseChange (K := L) H ≅ baseChange (K := L) G)
    (he : e.hom.hom.scalarConj σ = e.hom.hom) :
    ∃ f : H ≅ G, baseChangeMap (K := L) f.hom = e.hom := by
  have he' : e.inv.hom.scalarConj σ = e.inv.hom := by
    -- Conjugate `e.inv ≫ e.hom = 𝟙` by `σ` and cancel `e.hom`.
    have h := congrArg (fun f ↦ BialgHom.scalarConj σ (_root_.CommHopfAlgCat.Hom.hom f))
      e.inv_hom_id
    simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.scalarConj_comp, he,
      hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id] at h
    have h' : _root_.CommHopfAlgCat.ofHom (e.inv.hom.scalarConj σ) ≫ e.hom = e.inv ≫ e.hom := by
      rw [e.inv_hom_id]
      exact _root_.CommHopfAlgCat.hom_ext h
    rw [← _root_.CommHopfAlgCat.hom_ofHom (e.inv.hom.scalarConj σ), (cancel_mono _).mp h']
  obtain ⟨f, hf⟩ := (exists_baseChangeMap_eq_iff_scalarConj_eq hσ).mpr he
  obtain ⟨g, hg⟩ := (exists_baseChangeMap_eq_iff_scalarConj_eq hσ).mpr he'
  have hinj := FaithfulSMul.algebraMap_injective k L
  have hcomp {A B C : _root_.CommHopfAlgCat.{u} k} (a : A ⟶ B) (b : B ⟶ C) :
      baseChangeMap (K := L) (a ≫ b) = baseChangeMap (K := L) a ≫ baseChangeMap (K := L) b :=
    (baseChangeFunctor (K := L)).map_comp a b
  have hid (A : _root_.CommHopfAlgCat.{u} k) : baseChangeMap (K := L) (𝟙 A) = 𝟙 _ :=
    (baseChangeFunctor (K := L)).map_id A
  exact ⟨⟨f, g, baseChangeMap_injective_hom hinj (by rw [hcomp, hf, hg, e.hom_inv_id, hid]),
    baseChangeMap_injective_hom hinj (by rw [hcomp, hf, hg, e.inv_hom_id, hid])⟩, hf⟩

end TauCeti.CommHopfAlgCat
