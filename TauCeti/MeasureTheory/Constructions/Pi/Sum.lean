/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Product measures and splittings of the coordinates

A bijection `e : ι ⊕ ι' ≃ κ` splits the coordinates of `A^κ` into two groups. Joining a vector
indexed by `ι` and one indexed by `ι'` along `e` is the map
`(x, y) ↦ Sum.elim x y ∘ e.symm`. It is the composite of the measurable equivalences
`(MeasurableEquiv.sumPiEquivProdPi _).symm`, the case of `κ = ι ⊕ ι'`, and
`MeasurableEquiv.arrowCongr' e (.refl A)`, the reindexing along `e`
(`MeasurableEquiv.coe_sumPiEquivProdPi_symm_trans_arrowCongr'`). It carries the product of the
product measures of the two groups to the product measure of `A^κ`
(`MeasureTheory.measurePreserving_sumElim_comp_symm`, in
`TauCeti.MeasureTheory.Constructions.Pi`).

For finite `ι` and `κ`, a bijection `e : ι ⊕ ι ≃ κ` groups the coordinates of a product `∏ₖ Aₖ` into
the pairs `(x (e (inl i)), x (e (inr i)))`. This regrouping carries the product of σ-finite measures
on the `Aₖ` to the product of the product measures of the pairs
(`MeasureTheory.measurePreserving_pi_pair`).
-/

public section

/-- The composite of the measurable equivalences that join two groups of coordinates and reindex
them along `e : ι ⊕ ι' ≃ κ` is the map `(x, y) ↦ Sum.elim x y ∘ e.symm`. -/
theorem MeasurableEquiv.coe_sumPiEquivProdPi_symm_trans_arrowCongr' {ι ι' κ A : Type*}
    [MeasurableSpace A] (e : ι ⊕ ι' ≃ κ) :
    ⇑((sumPiEquivProdPi fun _ : ι ⊕ ι' ↦ A).symm.trans (arrowCongr' e (.refl A))) =
      fun p ↦ Sum.elim p.1 p.2 ∘ e.symm := by
  have h := coe_arrowCongr'_symm_refl (β := A) e.symm
  rw [Equiv.symm_symm] at h
  ext p k
  obtain ⟨i | i, rfl⟩ := e.surjective k <;> simp [h, coe_sumPiEquivProdPi_symm]

/-- **Grouping the coordinates of a product measure into pairs.** For `e : ι ⊕ ι ≃ κ` the map
`x ↦ fun i ↦ (x (e (inl i)), x (e (inr i)))` carries the product of the σ-finite measures `μ k` to
the product of the measures `μ (e (inl i)) ⊗ μ (e (inr i))`. -/
theorem MeasureTheory.measurePreserving_pi_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : κ → Type*} [∀ k, MeasurableSpace (A k)] (e : ι ⊕ ι ≃ κ) (μ : ∀ k, Measure (A k))
    [∀ k, SigmaFinite (μ k)] :
    MeasurePreserving (fun (x : ∀ k, A k) (i : ι) ↦ (x (e (.inl i)), x (e (.inr i))))
      (Measure.pi μ) (Measure.pi fun i ↦ (μ (e (.inl i))).prod (μ (e (.inr i)))) := by
  have h : MeasurePreserving
      (fun (p : (∀ i, A (e (.inl i))) × ∀ i, A (e (.inr i))) (i : ι) ↦ (p.1 i, p.2 i))
      ((Measure.pi fun i ↦ μ (e (.inl i))).prod (Measure.pi fun i ↦ μ (e (.inr i))))
      (Measure.pi fun i ↦ (μ (e (.inl i))).prod (μ (e (.inr i)))) := by
    refine ⟨by fun_prop, (Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_prod)
      (fun _ ↦ isPiSystem_prod) (fun i ↦ (μ (e (.inl i))).toFiniteSpanningSetsIn.prod
        (μ (e (.inr i))).toFiniteSpanningSetsIn) fun s hs ↦ ?_).symm⟩
    choose a ha b hb hab using hs
    obtain rfl : (fun i ↦ a i ×ˢ b i) = s := funext hab
    have hpre : (fun (p : (∀ i, A (e (.inl i))) × ∀ i, A (e (.inr i))) (i : ι) ↦ (p.1 i, p.2 i)) ⁻¹'
        Set.univ.pi (fun i ↦ a i ×ˢ b i) = Set.univ.pi a ×ˢ Set.univ.pi b := by
      ext
      simp [forall_and]
    rw [Measure.map_apply (by fun_prop) (.univ_pi fun i ↦ (ha i).prod (hb i)), hpre,
      Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    simp only [Measure.prod_prod]
  exact (h.comp (measurePreserving_sumPiEquivProdPi fun i ↦ μ (e i))).comp
    (measurePreserving_piCongrLeft μ e).symm
