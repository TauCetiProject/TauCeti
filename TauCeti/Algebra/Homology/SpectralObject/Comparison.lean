/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.ConvergenceBounds
public import TauCeti.Algebra.Homology.SpectralObject.Naturality
public import TauCeti.Algebra.Homology.SpectralSequence.Comparison

/-!
# The comparison theorem for spectral objects indexed by `EInt`

A morphism `φ : X ⟶ Y` of spectral objects induces maps on the objects `opZ^n(f, g)`
(`CategoryTheory.Abelian.SpectralObject.opcyclesMapOfHom`), compatible with Mathlib's short exact
sequences `0 ⟶ opZ^n(f₁, f₂ ≫ f₃) ⟶ opZ^n(f₁ ≫ f₂, f₃) ⟶ E^n(f₁, f₂, f₃) ⟶ 0`
(`isIso_opcyclesMapOfHom_of_isIso`). For `EInt`, these are the extensions
`0 ⟶ F_q H^n ⟶ F_{q+1} H^n ⟶ E∞ ⟶ 0` of the filtration of the abutment `H^n(⊥ ≤ ⊤)`; by induction on
`q` and the three-lemma, an isomorphism on `E∞` gives one on the abutment when the filtration
vanishes at `a` and is the whole abutment at `b`. Under convergence bounds `a, b` in degree `n`
(`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds`), the objects of total degree `n` of
the late pages are the graded pieces `E∞`
(`HasConvergenceBounds.isIso_spectralSequencePageXToEInfty`), naturally in `φ`; by
`CategoryTheory.SpectralSequence.Hom.isIso_hom_f_of_le`, an isomorphism on some page `r ≥ 2` is
one on every later page, so it gives an isomorphism on the abutment.

## Main results

* `CategoryTheory.Abelian.SpectralObject.isIso_hom_app_abutment`: the comparison theorem on `E∞`.
* `CategoryTheory.Abelian.SpectralObject.isIso_hom_app_abutment_of_hasConvergenceBounds`: the
  comparison theorem on a page, under convergence bounds.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Theorem 5.2.12 (comparison theorem).
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows Limits

variable {C : Type*} [Category* C] [Abelian C] {X Y : SpectralObject C EInt} (φ : X ⟶ Y)

/-- **The comparison theorem on `E∞`.** Let `φ : X ⟶ Y` be a morphism of spectral objects
indexed by `EInt` and integers `a`, `b` such that, for `X` and `Y`, the filtration `F_a H^n` of
the abutment in degree `n` vanishes and `F_b H^n ⟶ H^n` is an isomorphism (if `b < a` the
abutments vanish). If `φ` is an isomorphism on `EInfty q n` for `a ≤ q < b`, then it is an
isomorphism on the abutment `H^n(⊥ ≤ ⊤)`. -/
theorem isIso_hom_app_abutment {a b n : ℤ}
    (hXa : IsZero (X.abutmentFiltration a n)) (hYa : IsZero (Y.abutmentFiltration a n))
    (hXb : IsIso (X.abutmentFiltrationι b n)) (hYb : IsIso (Y.abutmentFiltrationι b n))
    (hE : ∀ q : ℤ, a ≤ q → q < b → IsIso (EMap φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
      (homOfLE (coe_le_coe_add_one q)) (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
      (n - 1) n (n + 1) (sub_add_cancel n 1) rfl)) :
    IsIso ((φ.hom n).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) := by
  by_cases hab : a ≤ b
  swap
  · -- If `b < a`, the abutments vanish: `F_b H^n` is a subobject of `F_a H^n = 0`.
    have hba := (not_le.1 hab).le
    exact ⟨⟨0, ((hXa.of_mono (X.abutmentFiltrationMapOfLE b a n hba)).of_iso
        (asIso (X.abutmentFiltrationι b n)).symm).eq_of_src _ _,
      ((hYa.of_mono (Y.abutmentFiltrationMapOfLE b a n hba)).of_iso
        (asIso (Y.abutmentFiltrationι b n)).symm).eq_of_src _ _⟩⟩
  have key : ∀ q, a ≤ q → q ≤ b → IsIso (opcyclesMapOfHom φ
      (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) n) := by
    intro q hq
    induction q, hq using Int.leInduction with
    | base =>
      intro _
      exact ⟨0, hXa.eq_of_src _ _, hYa.eq_of_src _ _⟩
    | succ q hq ih =>
      intro hqb
      have := ih (by lia)
      have := hE q hq (by lia)
      exact isIso_opcyclesMapOfHom_of_isIso φ (homOfLE (bot_le : (⊥ : EInt) ≤ q))
        (homOfLE (coe_le_coe_add_one q)) (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE bot_le) (Subsingleton.elim _ _) (n - 1) n (n + 1) (sub_add_cancel n 1) rfl
        (homOfLE le_top) (Subsingleton.elim _ _)
  have := key b hab le_rfl
  rw [abutmentFiltrationι_eq] at hXb hYb
  rw [(IsIso.eq_inv_comp _).mpr
    (opcyclesMapOfHom_fromOpcycles φ (homOfLE (bot_le : (⊥ : EInt) ≤ b))
      (homOfLE (le_top : (b : EInt) ≤ ⊤)) n (homOfLE bot_le) (Subsingleton.elim _ _)).symm]
  infer_instance

/-- **The comparison theorem.** Let `φ : X ⟶ Y` be a morphism of spectral objects indexed by
`EInt` such that `X` and `Y` have convergence bounds `a, b` in degree `n` (no inequality between
`a` and `b` is needed; endpoint vanishing gives such bounds by `HasConvergenceBounds.of_isZero`).
If the induced morphism of spectral sequences is an isomorphism on every object of some page
`r ≥ 2`, then `φ` is an isomorphism on the abutments `H^n(⊥ ≤ ⊤)`. -/
theorem isIso_hom_app_abutment_of_hasConvergenceBounds {a b n : ℤ}
    (hX : X.HasConvergenceBounds n a b) (hY : Y.HasConvergenceBounds n a b)
    (r : ℤ) (hr : 2 ≤ r)
    (h : ∀ pq, IsIso (((spectralSequenceMap coreE₂Cohomological φ).hom r hr).f pq)) :
    IsIso ((φ.hom n).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) := by
  refine isIso_hom_app_abutment φ (hX.isZero_abutmentFiltration le_rfl)
    (hY.isZero_abutmentFiltration le_rfl) (hX.isIso_abutmentFiltrationι le_rfl)
    (hY.isIso_abutmentFiltrationι le_rfl) (fun q haq hqb => ?_)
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
