/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InnerTwist.Basic

/-!
# Composition and inverses of inner twists

Let `(G', ψ)` be an inner twist of `G` and let `(G'', η)` be an inner twist of `G'`, both split by
`L`. Then `(G'', η ∘ ψ)` is an inner twist of `G`, with cocycle

`c_{ηψ}(σ) = ψ_ad⁻¹(c_η(σ)) c_ψ(σ)`,

and `(G, ψ⁻¹)` is an inner twist of `G'`, with cocycle `σ ↦ ψ_ad(c_ψ(σ))⁻¹`. Here
`ψ_ad : G_ad(L) ≅ G'_ad(L)` is the isomorphism induced by `ψ`. In terms of the coordinate map `e` of
`ψ`, its inverse is `TauCeti.GaloisPoints.adjointEquiv e`. So being inner forms of each other is an
equivalence relation on affine groups of finite type. Composition with `(G', ψ)` identifies the
equivalence classes of inner twists of `G'` with those of `G`, and sends the trivial inner twist to
`(G', ψ)`.

## Main definitions

* `TauCeti.InnerTwist.trans`, `TauCeti.InnerTwist.symm`: composition and inversion.
* `TauCeti.InnerTwist.transClassEquiv`: the bijection between the equivalence classes of inner
  twists of `G'` and of `G`.

## Main results

* `TauCeti.InnerTwist.trans_cocycle_apply`, `TauCeti.InnerTwist.symm_cocycle_apply`: the cocycles of
  the composite and of the inverse.
* `TauCeti.InnerTwist.trans_assoc`, `TauCeti.InnerTwist.self_trans_symm`,
  `TauCeti.InnerTwist.symm_trans_self`: the groupoid laws.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.1.
* J.-P. Serre, *Galois Cohomology*, Chapter I, §5.3.
-/

public section

open CategoryTheory

namespace TauCeti.InnerTwist

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {L : Type u} [Field L] [Algebra k L] [Algebra.IsIntegral k L] (P : InnerTwist H L)

/-- **The composite** of an inner twist `(G', ψ)` of `G` and an inner twist `(G'', η)` of `G'`: the
inner twist `(G'', η ∘ ψ)` of `G`. -/
-- Exposed because the type of the component `iso` depends on the component `form`.
@[expose, simps]
noncomputable def trans (Q : InnerTwist P.form L) : InnerTwist H L where
  form := Q.form
  iso := Q.iso ≪≫ P.iso
  formCocycle_mem σ := ⟨adjointEquiv P.iso (Q.cocycle σ) * P.cocycle σ, by
    rw [map_mul, adjointAut_adjointEquiv, adjointAut_cocycle, adjointAut_cocycle,
      Iso.formCocycle_trans]⟩

/-- The cocycle of the composite is `σ ↦ ψ_ad⁻¹(c_η(σ)) c_ψ(σ)`. -/
@[simp]
theorem trans_cocycle_apply (Q : InnerTwist P.form L) (σ : Gal(L/k)) :
    (P.trans Q).cocycle σ = adjointEquiv P.iso (Q.cocycle σ) * P.cocycle σ :=
  (cocycle_apply_eq_iff _).2 <| (Iso.formCocycle_trans Q.iso P.iso σ).trans <| by
    rw [map_mul, adjointAut_adjointEquiv, adjointAut_cocycle, adjointAut_cocycle]

/-- **The inverse** of an inner twist `(G', ψ)` of `G`: the inner twist `(G, ψ⁻¹)` of `G'`. -/
-- Exposed because the type of the component `iso` depends on the component `form`.
@[expose, simps]
noncomputable def symm : InnerTwist P.form L where
  form := H
  iso := P.iso.symm
  formCocycle_mem σ := ⟨adjointEquiv P.iso.symm (P.cocycle σ)⁻¹, by
    rw [adjointAut_adjointEquiv, map_inv, adjointAut_cocycle, Iso.formCocycle_symm]⟩

/-- The cocycle of the inverse is `σ ↦ ψ_ad(c_ψ(σ))⁻¹`. -/
@[simp]
theorem symm_cocycle_apply (σ : Gal(L/k)) :
    P.symm.cocycle σ = (adjointEquiv P.iso.symm (P.cocycle σ))⁻¹ :=
  (cocycle_apply_eq_iff _).2 <| (Iso.formCocycle_symm P.iso σ).trans <| by
    rw [map_inv (adjointAut L P.form), adjointAut_adjointEquiv, adjointAut_cocycle,
      map_inv P.iso.symm.conjAut]

/-- Composition of inner twists is associative. -/
theorem trans_assoc (Q : InnerTwist P.form L) (R : InnerTwist Q.form L) :
    (P.trans Q).trans R = P.trans (Q.trans R) :=
  ext (P := (P.trans Q).trans R) (Q := P.trans (Q.trans R)) rfl
    (heq_of_eq (Iso.trans_assoc R.iso Q.iso P.iso).symm)

/-- Composition after the trivial inner twist changes nothing. -/
@[simp]
theorem trivial_trans (P : InnerTwist H L) : (trivial H L).trans P = P :=
  ext (P := (trivial H L).trans P) rfl (heq_of_eq P.iso.trans_refl)

/-- Composition with the trivial inner twist changes nothing. -/
@[simp]
theorem trans_trivial : P.trans (trivial P.form L) = P :=
  ext (P := P.trans (trivial P.form L)) rfl (heq_of_eq P.iso.refl_trans)

/-- An inner twist followed by its inverse is trivial. -/
@[simp]
theorem self_trans_symm : P.trans P.symm = trivial H L :=
  ext (P := P.trans P.symm) (Q := trivial H L) rfl (heq_of_eq P.iso.symm_self_id)

/-- The inverse of an inner twist followed by the inner twist is trivial. -/
@[simp]
theorem symm_trans_self : P.symm.trans P = trivial P.form L :=
  ext (P := P.symm.trans P) (Q := trivial P.form L) rfl (heq_of_eq P.iso.self_symm_id)

/-- Composition with an inner twist and then with its inverse changes nothing. -/
@[simp]
theorem symm_trans_trans (Q : InnerTwist P.form L) : P.symm.trans (P.trans Q) = Q :=
  ext (P := P.symm.trans (P.trans Q)) rfl
    (heq_of_eq ((Iso.trans_assoc Q.iso P.iso P.iso.symm).trans
      (by rw [Iso.self_symm_id, Iso.trans_refl])))

/-- Composition with the inverse of an inner twist and then with the inner twist changes nothing. -/
@[simp]
theorem trans_symm_trans (Q : InnerTwist H L) : P.trans (P.symm.trans Q) = Q :=
  ext (P := P.trans (P.symm.trans Q)) rfl
    (heq_of_eq ((Iso.trans_assoc Q.iso P.iso.symm P.iso).trans
      (by rw [Iso.symm_self_id, Iso.trans_refl])))

/-- The inverse of the inverse is the original inner twist. -/
@[simp]
theorem symm_symm : P.symm.symm = P :=
  ext (P := P.symm.symm) rfl (heq_of_eq P.iso.symm_symm_eq)

/-- Inversion reverses the order of composition. -/
theorem trans_symm (Q : InnerTwist P.form L) : (P.trans Q).symm = Q.symm.trans P.symm :=
  ext (P := (P.trans Q).symm) (Q := Q.symm.trans P.symm) rfl
    (heq_of_eq (Iso.trans_symm Q.iso P.iso))

variable {P} in
/-- Composition respects equivalence in the second variable: equivalent inner twists of `G'` give
equivalent inner twists of `G`. -/
theorem IsEquivalent.trans_left {Q R : InnerTwist P.form L} (h : Q.IsEquivalent R) :
    (P.trans Q).IsEquivalent (P.trans R) := by
  obtain ⟨i, x, h⟩ := isEquivalent_iff.1 h
  refine isEquivalent_iff.2 ⟨i, adjointEquiv P.iso x, ?_⟩
  rw [adjointAut_adjointEquiv, Iso.conjAut_apply]
  calc (baseChangeFunctor (K := L)).mapIso i ≪≫ R.iso ≪≫ P.iso
      = ((baseChangeFunctor (K := L)).mapIso i ≪≫ R.iso) ≪≫ P.iso := (Iso.trans_assoc ..).symm
    _ = (Q.iso ≪≫ P.iso) ≪≫ P.iso.symm ≪≫ (adjointAut L P.form x).asIso ≪≫ P.iso := by
        rw [h, Iso.trans_assoc, Iso.trans_assoc, Iso.self_symm_id_assoc]

/-- **Equivalence classes of inner twists of an inner form.** Composition with an inner twist
`(G', ψ)` of `G` identifies the equivalence classes of inner twists of `G'` with those of `G`. -/
noncomputable def transClassEquiv : Quotient (setoid P.form L) ≃ Quotient (setoid H L) where
  toFun := Quotient.map P.trans fun _ _ ↦ IsEquivalent.trans_left
  invFun := Quotient.map P.symm.trans fun _ _ ↦ IsEquivalent.trans_left (P := P.symm)
  left_inv := by
    rintro ⟨Q⟩
    exact congrArg (Quotient.mk _) (P.symm_trans_trans Q)
  right_inv := by
    rintro ⟨Q⟩
    exact congrArg (Quotient.mk _) (P.trans_symm_trans Q)

/-- The bijection sends the class of an inner twist of `G'` to the class of the composite. -/
@[simp]
theorem transClassEquiv_mk (Q : InnerTwist P.form L) : P.transClassEquiv ⟦Q⟧ = ⟦P.trans Q⟧ :=
  (rfl)

/-- The inverse bijection is composition with the inverse inner twist. -/
@[simp]
theorem transClassEquiv_symm_mk (Q : InnerTwist H L) :
    P.transClassEquiv.symm ⟦Q⟧ = ⟦P.symm.trans Q⟧ :=
  (rfl)

end TauCeti.InnerTwist
