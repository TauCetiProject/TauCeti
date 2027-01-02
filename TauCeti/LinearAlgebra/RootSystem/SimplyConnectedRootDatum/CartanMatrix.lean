/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Cover
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.BaseEquiv
import TauCeti.LinearAlgebra.RootSystem.Base.CartanMatrix
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.CorootSplitting

/-!
# Root data with the same Cartan matrix

A root datum is not determined by its Cartan matrix and the rank of its lattices: `SL₂ × 𝔾ₘ` and
`GL₂` have the same Cartan matrix and the same rank. It is determined if the coweights are generated
by the coroots and by the coweights killed by every root
(`RootPairing.Base.exists_equiv_of_cartanMatrix_eq`), which holds for the simply connected cover
times a torus (`RootPairing.Base.simplyConnectedProdTorus`).

So two finite reduced root data `P` and `Q` with bases which have the same Cartan matrix and the
same rank have isomorphic simply connected covers times tori. Hence both have a morphism to that of
`Q`, which matches the simple roots, and is injective on weights and on coweights. In terms of split
reductive groups, groups with the same Cartan matrix and the same rank have a common central cover.

## Main results

* `RootPairing.Base.exists_hom_simplyConnectedProdTorus_of_cartanMatrix_eq`: the morphism to the
  simply connected cover times a torus of a root datum with the same Cartan matrix and the same
  rank.
* `Matrix.IsFiniteCartan.exists_base_cartanMatrix_eq`: every Cartan matrix of finite type with `n`
  nodes is the Cartan matrix of a based root datum of rank `n + s`, for every `s`.

## References

* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXI, §6.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), Appendix C.
-/

public section

open Function Module

namespace RootPairing.Base

variable {ι X Y ι' X' Y' : Type*} [Finite ι] [Finite ι'] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] {P : RootDatum ι X Y} {Q : RootDatum ι' X' Y'}
  [Module.Finite ℤ Y] [Module.Finite ℤ Y'] (b : P.Base) (c : Q.Base)

/-- **Every based root datum maps to the simply connected cover times a torus of any other with the
same Cartan matrix and the same rank.** The morphism matches the simple roots as the Cartan matrices
do, and it is injective on weights and on coweights. -/
theorem exists_hom_simplyConnectedProdTorus_of_cartanMatrix_eq [Q.IsReduced]
    [Fintype Q.Component] [DecidableEq Q.Component] (hr : finrank ℤ Y = finrank ℤ Y')
    (σ : b.support ≃ c.support)
    (hσ : ∀ i j, c.cartanMatrix (σ i) (σ j) = b.cartanMatrix i j) :
    ∃ f : P.Hom c.simplyConnectedProdTorus,
      (∀ i : b.support, f.indexEquiv i = c.sigmaComponentIndexEquiv (σ i)) ∧
        Injective f.weightMap ∧ Injective f.coweightMap := by
  classical
  have := b.isReduced
  let := Fintype.ofFinite P.Component
  let f := b.simplyConnectedProdTorusHom
  let g := c.simplyConnectedProdTorusHom
  have hf : ∀ i ∈ b.support, f.indexEquiv i ∈ b.simplyConnectedProdTorusBase.support := by
    simp [f]
  have hg : ∀ i ∈ c.support, g.indexEquiv i ∈ c.simplyConnectedProdTorusBase.support := by
    simp [g]
  obtain ⟨e, he⟩ := b.simplyConnectedProdTorusBase.exists_equiv_of_cartanMatrix_eq
    c.simplyConnectedProdTorusBase b.corootSpan_sup_corootKer_flip_simplyConnectedProdTorus_eq_top
    c.corootSpan_sup_corootKer_flip_simplyConnectedProdTorus_eq_top
    (by rw [finrank_simplyConnectedProdTorus, finrank_simplyConnectedProdTorus, hr])
    ((f.supportEquiv hf).symm.trans (σ.trans (g.supportEquiv hg))) fun i j ↦ by
      obtain ⟨i, rfl⟩ := (f.supportEquiv hf).surjective i
      obtain ⟨j, rfl⟩ := (f.supportEquiv hf).surjective j
      have h := hσ i j
      simp only [cartanMatrix_apply_int] at h ⊢
      simp only [_root_.Equiv.trans_apply, _root_.Equiv.symm_apply_apply,
        Hom.coe_supportEquiv_apply, Hom.pairing, h]
  refine ⟨e.toHom.comp f, fun i ↦ ?_, ?_, ?_⟩
  · simpa [f, g] using he (f.supportEquiv hf i)
  · have h : ⇑(e.toHom.comp f).weightMap = e.weightMap ∘ f.weightMap := funext fun x ↦ by simp
    exact h ▸ e.bijective_weightMap.injective.comp b.simplyConnectedProdTorusHom_weightMap_injective
  · have h : ⇑(e.toHom.comp f).coweightMap = f.coweightMap ∘ e.coweightMap :=
      funext fun y ↦ by simp
    exact h ▸ b.simplyConnectedProdTorusHom_coweightMap_injective.comp
      e.bijective_coweightMap.injective

end RootPairing.Base

/-- **Every Cartan matrix of finite type is the Cartan matrix of a based root datum**, on lattices
of any rank which is at least the number of nodes. -/
theorem Matrix.IsFiniteCartan.exists_base_cartanMatrix_eq.{u} {n : Type u} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℤ} (hA : A.IsFiniteCartan) (s : ℕ) :
    ∃ (ι : Type u) (_ : Finite ι)
      (P : RootDatum ι (Dual ℤ (n → ℤ) × Dual ℤ (Fin s → ℤ)) ((n → ℤ) × (Fin s → ℤ)))
      (b : P.Base) (σ : n ≃ b.support), ∀ i j, b.cartanMatrix (σ i) (σ j) = A i j := by
  -- Take the simply connected root datum times a torus of rank `s`.
  obtain ⟨D, hcartan, hD⟩ := hA.transpose.exists_cartanDatum_cartan_eq
  let p : Dual ℤ (Fin s → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] ℤ := .id
  refine ⟨_, inferInstance, hD.toRootPairing.prodTorus p, hD.base.prodTorus p,
    hD.baseEquiv.toEquiv.trans ((hD.toRootPairing.prodTorusInl p).supportEquiv
      (b := hD.base) (b₂ := hD.base.prodTorus p) (by simp)), fun i j ↦ ?_⟩
  have h := hD.baseEquiv.cartanMatrix_apply_apply i j
  rw [hcartan, transpose_apply] at h
  simpa [RootPairing.Base.cartanMatrix_apply_int, RootPairing.Hom.pairing] using h
