/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation

import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.TensorProduct.Galois

/-!
# Descent of homomorphisms along one automorphism

Let `L/k` be an extension of fields and let `σ` be an automorphism of `L` whose fixed field is `k`.
A homomorphism `G_L → G'_L` between affine groups over `k` is defined over `k` if and only if it is
equal to its conjugate by `σ`. In contrast to Galois descent, `L/k` need not be algebraic, and only
the automorphism `σ` is considered. For example, `L` is the completed maximal unramified extension
of a nonarchimedean local field `k` and `σ` is its Frobenius.

## Main results

* `TauCeti.CommHopfAlgCat.exists_baseChangeMap_eq_iff_scalarConj_eq`: descent of homomorphisms.
* `TauCeti.CommHopfAlgCat.exists_iso_baseChangeMap_eq`: descent of isomorphisms.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {H G : _root_.CommHopfAlgCat.{u} k}
  {σ : L ≃ₐ[k] L}

/-- If `k` is the fixed field of `σ`, the tensors fixed by `σ` are the tensors `1 ⊗ a`. -/
private theorem exists_one_tmul_eq (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    {A : Type*} [AddCommGroup A] [Module k A] {x : L ⊗[k] A} (hx : σ • x = x) :
    ∃ a : A, 1 ⊗ₜ[k] a = x := by
  have : Algebra.IsInvariant k L (Subgroup.zpowers σ) :=
    ⟨fun y hy ↦ hσ.subset (hy ⟨σ, Subgroup.mem_zpowers σ⟩)⟩
  refine (GaloisDescent.tensorProduct_forall_smul_eq_self_iff_exists_one_tmul_eq
    (Subgroup.zpowers σ) x).mp fun g ↦ ?_
  exact (Subgroup.zpowers_le (H := MulAction.stabilizer (L ≃ₐ[k] L) x)).mpr hx g.property

/-- **Descent of homomorphisms along one automorphism.** If `k` is the fixed field of the
automorphism `σ` of `L`, a homomorphism between scalar extensions to `L` is defined over `k` exactly
when it is fixed by scalar conjugation by `σ`. By `baseChangeMap_injective_hom` the homomorphism
over `k` is unique. -/
theorem exists_baseChangeMap_eq_iff_scalarConj_eq
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    {F : baseChange (K := L) H ⟶ baseChange (K := L) G} :
    (∃ f : H ⟶ G, baseChangeMap (K := L) f = F) ↔ F.hom.scalarConj σ = F.hom := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [hom_baseChangeMap, BialgHom.scalarConj_baseChange]
  intro hF
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : G →ₐ[k] L ⊗[k] G) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective
  -- The elements `F (1 ⊗ a)` are fixed by `σ`, hence of the form `1 ⊗ f a`.
  let F₀ : H →ₐ[k] (Algebra.TensorProduct.includeRight : G →ₐ[k] L ⊗[k] G).range :=
    ((F.hom.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight).codRestrict _
      fun a ↦ exists_one_tmul_eq hσ (by
        have h := DFunLike.congr_fun hF (1 ⊗ₜ a)
        rwa [BialgHom.scalarConj_one_tmul] at h)
  let f : H →ₐ[k] G := (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.comp F₀
  have hf (a : H) : F.hom (1 ⊗ₜ a) = 1 ⊗ₜ f a :=
    (congrArg Subtype.val ((AlgEquiv.ofInjective _ hinj).apply_symm_apply (F₀ a))).symm
  refine ⟨_root_.CommHopfAlgCat.ofHom
    (.ofBaseChange (algebraMap k L).injective f F.hom hf), ?_⟩
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply (AlgHom.liftEquiv k L H _).symm.injective
  ext a
  simp [hf]

/-- **Descent of isomorphisms along one automorphism.** If `k` is the fixed field of the
automorphism `σ` of `L`, an isomorphism between scalar extensions to `L` that is fixed by scalar
conjugation by `σ` is defined over `k`. -/
theorem exists_iso_baseChangeMap_eq (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    (e : baseChange (K := L) H ≅ baseChange (K := L) G)
    (he : e.hom.hom.scalarConj σ = e.hom.hom) :
    ∃ f : H ≅ G, baseChangeMap (K := L) f.hom = e.hom := by
  have he' : e.inv.hom.scalarConj σ = e.inv.hom := by
    rw [BialgHom.scalarConj_eq_self_iff] at he ⊢
    exact fun y ↦ Function.Semiconj.inverse_left he
      (fun x ↦ by rw [← BialgHom.comp_apply, ← _root_.CommHopfAlgCat.hom_comp, e.hom_inv_id]; rfl)
      (fun x ↦ by rw [← BialgHom.comp_apply, ← _root_.CommHopfAlgCat.hom_comp, e.inv_hom_id]; rfl) y
  obtain ⟨f, hf⟩ := (exists_baseChangeMap_eq_iff_scalarConj_eq hσ).mpr he
  obtain ⟨g, hg⟩ := (exists_baseChangeMap_eq_iff_scalarConj_eq hσ).mpr he'
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩ <;>
    apply baseChangeMap_injective_hom (K := L) (algebraMap k L).injective <;>
    rw [← baseChangeFunctor_map, ← baseChangeFunctor_map, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_id, baseChangeFunctor_map, baseChangeFunctor_map, hf, hg]
  · exact e.hom_inv_id
  · exact e.inv_hom_id

end TauCeti.CommHopfAlgCat
