/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Comparison
public import TauCeti.Algebra.Homology.SpectralObject.ConvergenceBounds

/-!
# The comparison theorem under convergence bounds

Let `φ : X ⟶ Y` be a morphism of spectral objects indexed by `EInt`, where `X` and `Y` have
convergence bounds `a, b` in degree `n`
(`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds`). If `φ` induces an isomorphism
on every object of some page `r ≥ 2` of the spectral sequences
`spectralSequence coreE₂Cohomological`, then `φ` is an isomorphism on the abutments `H^n(⊥ ≤ ⊤)`.

The proof follows `CategoryTheory.Abelian.SpectralObject.isIso_hom_app_abutment_of_isIso_page`,
whose condition at the top is the vanishing of `H^m(j ≤ ⊤)` for `m ∈ {n - 1, n}` and `j ≥ b`; here
it is only that `H^n(⊥ ≤ j) ⟶ H^n(⊥ ≤ ⊤)` is an isomorphism for `j ≥ b`. By
`CategoryTheory.SpectralSequence.Hom.isIso_hom_f_of_le`, the page maps are isomorphisms on every
later page; on the page `max r (b - a + 1)`, the objects at the positions `(n - q, q)` with
`a ≤ q < b` map isomorphically onto `EInfty q n`
(`HasConvergenceBounds.isIso_spectralSequencePageXToEInfty`), naturally in `φ`, so `φ` is an
isomorphism on these graded pieces of the abutment. Induction on `q` from the vanishing
`F_a H^n = 0` to `F_b H^n = H^n`, with the three-lemma on the extensions
`0 ⟶ F_q H^n ⟶ F_{q+1} H^n ⟶ E∞ ⟶ 0`, concludes.

## Main results

* `CategoryTheory.Abelian.SpectralObject.isIso_hom_app_abutment_of_hasConvergenceBounds`: the
  comparison theorem on a page under convergence bounds; its form on `E∞` is
  `isIso_hom_app_abutment_of_hasConvergenceBounds_of_isIso_EMap`.
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows Limits

variable {C : Type*} [Category* C] [Abelian C] {X Y : SpectralObject C EInt} (φ : X ⟶ Y)

/-- **The comparison theorem on `E∞` under convergence bounds.** Let `φ : X ⟶ Y` be a morphism
of spectral objects indexed by `EInt` such that `X` and `Y` have convergence bounds `a, b` in
degree `n`. If `φ` is an isomorphism on `EInfty q n` for `a ≤ q < b`, then it is an isomorphism on
the abutment `H^n(⊥ ≤ ⊤)`. -/
theorem isIso_hom_app_abutment_of_hasConvergenceBounds_of_isIso_EMap {a b n : ℤ}
    (hX : X.HasConvergenceBounds n a b) (hY : Y.HasConvergenceBounds n a b)
    (hE : ∀ q : ℤ, a ≤ q → q < b → IsIso (EMap φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
      (homOfLE (coe_le_coe_add_one q)) (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
      (n - 1) n (n + 1) (sub_add_cancel n 1) rfl)) :
    IsIso ((φ.hom n).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) := by
  by_cases hab : a ≤ b
  swap
  · -- If `b < a`, the abutments vanish.
    exact ⟨⟨0, (hX.isZero_abutment (not_le.1 hab).le).eq_of_src _ _,
      (hY.isZero_abutment (not_le.1 hab).le).eq_of_src _ _⟩⟩
  have key : ∀ q, a ≤ q → q ≤ b → IsIso (opcyclesMapOfHom φ
      (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) n) := by
    intro q hq
    induction q, hq using Int.leInduction with
    | base =>
      intro _
      exact ⟨0, (hX.isZero_abutmentFiltration le_rfl).eq_of_src _ _,
        (hY.isZero_abutmentFiltration le_rfl).eq_of_src _ _⟩
    | succ q hq ih =>
      intro hqb
      have := ih (by lia)
      have := hE q hq (by lia)
      exact isIso_opcyclesMapOfHom_of_isIso φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
        (homOfLE (coe_le_coe_add_one q)) (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE bot_le) (Subsingleton.elim _ _) (n - 1) n (n + 1) (sub_add_cancel n 1) rfl
        (homOfLE le_top) (Subsingleton.elim _ _)
  have := key b hab le_rfl
  have hX' := hX.isIso_abutmentFiltrationι (le_refl b)
  have hY' := hY.isIso_abutmentFiltrationι (le_refl b)
  rw [abutmentFiltrationι_eq] at hX' hY'
  rw [(IsIso.eq_inv_comp _).mpr
    (opcyclesMapOfHom_fromOpcycles φ (homOfLE (bot_le : (⊥ : EInt) ≤ b))
      (homOfLE (le_top : (b : EInt) ≤ ⊤)) n (homOfLE bot_le) (Subsingleton.elim _ _)).symm]
  infer_instance

/-- **The comparison theorem under convergence bounds.** Let `φ : X ⟶ Y` be a morphism of
spectral objects indexed by `EInt` such that `X` and `Y` have convergence bounds `a, b` in degree
`n`. If the induced morphism of spectral sequences is an isomorphism on every object of some page
`r ≥ 2`, then `φ` is an isomorphism on the abutments `H^n(⊥ ≤ ⊤)`.

This contains `isIso_hom_app_abutment_of_isIso_page` (`HasConvergenceBounds.of_isZero`), whose
condition at the top is the vanishing of `H^m(j ≤ ⊤)` for `m ∈ {n - 1, n}` and `j ≥ b`. -/
theorem isIso_hom_app_abutment_of_hasConvergenceBounds {a b n : ℤ}
    (hX : X.HasConvergenceBounds n a b) (hY : Y.HasConvergenceBounds n a b)
    (r : ℤ) (hr : 2 ≤ r)
    (h : ∀ pq, IsIso (((spectralSequenceMap coreE₂Cohomological φ).hom r hr).f pq)) :
    IsIso ((φ.hom n).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) := by
  refine isIso_hom_app_abutment_of_hasConvergenceBounds_of_isIso_EMap φ hX hY
    (fun q haq hqb => ?_)
  have hr' : r ≤ max r (b - a + 1) := le_max_left _ _
  have hr'' : 2 ≤ max r (b - a + 1) := hr.trans hr'
  have h' := SpectralSequence.Hom.isIso_hom_f_of_le _ r hr h _ hr' (n - q, q)
  simp only [spectralSequenceMap_hom, spectralSequencePageMap_f] at h'
  have hn : n = (n - q, q).1 + (n - q, q).2 := by simp
  have hXi := hX.isIso_spectralSequencePageXToEInfty _ hr'' (n - q, q) hn
    (by simp only; lia) (by simp only; lia)
  have hYi := hY.isIso_spectralSequencePageXToEInfty _ hr'' (n - q, q) hn
    (by simp only; lia) (by simp only; lia)
  have e := spectralSequencePageXToEInfty_naturality φ _ hr'' (n - q, q) n hn
    (hX.isZero_H_add_one _ (by simp only; lia)) (hY.isZero_H_add_one _ (by simp only; lia))
  rw [← IsIso.inv_comp_eq] at e
  rw [← e]
  infer_instance

end CategoryTheory.Abelian.SpectralObject
