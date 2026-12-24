/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Unit
public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Binary
public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Canonical
public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Unimodular
import TauCeti.NumberTheory.Padics.SerreSigns

/-!
# Checks: Conway–Sloane `2`-adic symbols

Worked values of the Conway–Sloane `2`-adic symbols of Jordan splittings over `ℤ_[2]`
(`LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol`), and of the two rules relating the symbols
of one form, sign walking and oddity fusion (`TauCeti.TwoAdicSymbol.Move`).

* **Unimodular lattices.** The hyperbolic plane `U` has the symbol `1_{II}^{+2}`, since
  `det U = -1 ≡ 7 (mod 8)` has `χ₈(-1) = 1`; the root lattice `E₈` has `1_{II}^{+8}`; and the
  standard lattice `I₈` has `1_0^{+8}`, its characteristic vector `(1, …, 1)` having norm
  `8 ≡ 0`. These lattices have odd determinant, so every Jordan splitting of their dyadic
  localizations has this symbol
  (`TauCeti.IntegralLattice.twoAdicSymbol_hyperbolicPlane`,
  `TauCeti.IntegralLattice.twoAdicSymbol_typeE₈RootLattice`,
  `TauCeti.IntegralLattice.twoAdicSymbol_unitLattice_fin_eight`).
* **Sign walking.** The diagonal splittings of `⟨1⟩ ⊕ ⟨4⟩` and `⟨5⟩ ⊕ ⟨20⟩` have the symbols
  `1_1^{+1} 4_1^{+1}` and `1_5^{-1} 4_5^{-1}`, which differ in both signs, and by `4` in both
  oddities, the total oddity being `2` in each (`TauCeti.twoAdicSymbol_one_four`,
  `TauCeti.twoAdicSymbol_five_twenty`). One sign walk relates them
  (`TauCeti.move_twoAdicSymbol_one_four_five_twenty`), and the classification by symbols then
  shows that the two forms are isometric (`TauCeti.equivalent_one_four_five_twenty`). Symbols
  compared constituent by constituent would separate them.
* **Oddity fusion.** The diagonal splittings of `⟨7⟩ ⊕ ⟨2⟩` and `⟨1⟩ ⊕ ⟨14⟩` have the symbols
  `1_7^{+1} 2_1^{+1}` and `1_1^{+1} 2_7^{+1}`, which differ termwise
  (`TauCeti.twoAdicSymbol_seven_two`, `TauCeti.twoAdicSymbol_one_fourteen`). The scales `1` and
  `2` form one compartment, of oddity `7 + 1 = 1 + 7 = 0` in both, and both symbols are canonical,
  so they are the same canonical symbol `[1^{+1} 2^{+1}]_0`
  (`TauCeti.isCompartment_twoAdicSymbol_seven_two_one_fourteen`,
  `TauCeti.compartmentOddity_twoAdicSymbol_seven_two_one_fourteen`,
  `TauCeti.isCanonical_twoAdicSymbol_seven_two_one_fourteen`). One oddity fusion relates them
  (`TauCeti.move_twoAdicSymbol_seven_two_one_fourteen`), and the forms are isometric
  (`TauCeti.equivalent_seven_two_one_fourteen`).

The symbols of the unimodular lattices come from
`TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Unimodular`, and those of the binary forms
`⟨c⟩ ⊕ ⟨d⟩` from `TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Binary`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
* D. Allcock, I. Gal and A. Mark, *The Conway–Sloane calculus for 2-adic lattices*,
  L'Enseignement Math. 66 (2020), Lemma 5.2 and Theorem 6.3.
-/

public section

open Module ZMod
open LinearMap.BilinForm (isJordanSplitting_prod_toBilin' isSymm_prod_toBilin')

namespace TauCeti

namespace IntegralLattice

/-! ### Unimodular lattices -/

/-- The three unimodular checks share their shape: a lattice of odd determinant `d` with
`χ₈(d) = 1` and a characteristic vector of norm divisible by `8` has the symbol `1_{II}^{+n}` or
`1_0^{+n}`, with no minus sign and oddity `0`. -/
private theorem twoAdicSymbol_of_isUnit_determinant {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : IntegralLattice V} {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)}
    (hdet : IsUnit (L.determinant : ℤ_[2])) (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N)
    {w : L} (hw : L.IsCharacteristicVector w) {n : ℕ} (hn : finrank ℤ L = n) {T : Finset ℕ}
    (hT : ∀ i, i ∈ T ↔ i = 0 ∧ ¬L.IsEven) (hχ : χ₈ (L.determinant : ZMod (2 ^ 3)) = 1)
    (hnorm : (L.integralNorm w : ZMod (2 ^ 3)) = 0) :
    (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).ranks = Finsupp.single 0 n ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).typeI = T ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).sign = (fun _ ↦ false) ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).oddity = 0 := by
  refine ⟨by rw [twoAdicSymbol_ranks_of_isUnit_determinant hdet hN, hn], ?_, ?_, ?_⟩ <;> ext i
  · rw [mem_twoAdicSymbol_typeI_iff_of_isUnit_determinant hdet hN, hT]
  · simp [twoAdicSymbol_sign_of_isUnit_determinant hdet hN, hχ]
  · simp [twoAdicSymbol_oddity_of_isUnit_determinant hdet hN hw, hnorm]

/-- **`U` at `2` is `1_{II}^{+2}`.** Every Jordan splitting of the dyadic localization of the
hyperbolic plane has one constituent, of scale `1`, rank `2`, type II, sign `+1` and oddity `0`. -/
theorem twoAdicSymbol_hyperbolicPlane {N : ℕ → Submodule ℤ_[2] (hyperbolicPlane.LocalCarrier 2)}
    (hN : (hyperbolicPlane.localIntegralForm 2).IsJordanSplitting 2 N) :
    (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).ranks = Finsupp.single 0 2 ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).typeI = ∅ ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).sign = (fun _ ↦ false) ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).oddity = 0 :=
  twoAdicSymbol_of_isUnit_determinant (by simp [hyperbolicPlane_determinant]) hN
    ((isEven_iff_isCharacteristicVector_zero _).mp isEven_hyperbolicPlane)
    (by rw [hyperbolicPlane.finrank_carrier, Module.finrank_fin_fun])
    (by simp [isEven_hyperbolicPlane]) (by rw [hyperbolicPlane_determinant]; decide) (by simp)

/-- **`E₈` at `2` is `1_{II}^{+8}`.** Every Jordan splitting of the dyadic localization of `E₈`
has one constituent, of scale `1`, rank `8`, type II, sign `+1` and oddity `0`. -/
theorem twoAdicSymbol_typeE₈RootLattice
    {N : ℕ → Submodule ℤ_[2] (typeE₈RootLattice.LocalCarrier 2)}
    (hN : (typeE₈RootLattice.localIntegralForm 2).IsJordanSplitting 2 N) :
    (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).ranks = Finsupp.single 0 8 ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).typeI = ∅ ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).sign = (fun _ ↦ false) ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).oddity = 0 :=
  twoAdicSymbol_of_isUnit_determinant (by simp [determinant_typeE₈RootLattice]) hN
    ((isEven_iff_isCharacteristicVector_zero _).mp isEven_typeE₈RootLattice)
    (by rw [typeE₈RootLattice.finrank_carrier, Module.finrank_fin_fun])
    (by simp [isEven_typeE₈RootLattice]) (by rw [determinant_typeE₈RootLattice]; decide) (by simp)

/-- **`I₈` at `2` is `1_0^{+8}`.** Every Jordan splitting of the dyadic localization of the
standard lattice `I₈` has one constituent, of scale `1`, rank `8`, type I, sign `+1` and oddity
`8 ≡ 0`, the norm of its characteristic vector `(1, …, 1)`. -/
theorem twoAdicSymbol_unitLattice_fin_eight
    {N : ℕ → Submodule ℤ_[2] ((unitLattice (Fin 8)).LocalCarrier 2)}
    (hN : ((unitLattice (Fin 8)).localIntegralForm 2).IsJordanSplitting 2 N) :
    (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).ranks = Finsupp.single 0 8 ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).typeI = {0} ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).sign = (fun _ ↦ false) ∧
      (hN.twoAdicSymbol (isSymm_localIntegralForm _ 2)).oddity = 0 :=
  twoAdicSymbol_of_isUnit_determinant (by simp) hN
    (isCharacteristicVector_sum_unitLatticeBasis (Fin 8))
    (by rw [finrank_unitLattice, Fintype.card_fin]) (by simp) (by simp)
    (by rw [integralNorm_sum_unitLatticeBasis, Fintype.card_fin]; decide)

end IntegralLattice

/-! ### Sign walking: `⟨1⟩ ⊕ ⟨4⟩ ≅ ⟨5⟩ ⊕ ⟨20⟩` -/

section SignWalking

variable
  (h₁ : ((Matrix.toBilin' !![(1 : ℤ_[2])]).prod (Matrix.toBilin' !![4])).IsJordanSplitting 2
    fun i ↦ Submodule.prod (if i = 0 then ⊤ else ⊥) (if i = 2 then ⊤ else ⊥))
  (hB₁ : ((Matrix.toBilin' !![(1 : ℤ_[2])]).prod (Matrix.toBilin' !![4])).IsSymm)
  (h₂ : ((Matrix.toBilin' !![(5 : ℤ_[2])]).prod (Matrix.toBilin' !![20])).IsJordanSplitting 2
    fun i ↦ Submodule.prod (if i = 0 then ⊤ else ⊥) (if i = 2 then ⊤ else ⊥))
  (hB₂ : ((Matrix.toBilin' !![(5 : ℤ_[2])]).prod (Matrix.toBilin' !![20])).IsSymm)

/-- **The symbol `1_1^{+1} 4_1^{+1}`.** The diagonal splitting of `⟨1⟩ ⊕ ⟨4⟩` has constituents of
rank one and type I at the scales `1` and `4`, both of sign `+1` and oddity `1`. -/
theorem twoAdicSymbol_one_four :
    (h₁.twoAdicSymbol hB₁).ranks = Finsupp.single 0 1 + Finsupp.single 2 1 ∧
      (h₁.twoAdicSymbol hB₁).typeI = {0, 2} ∧ (h₁.twoAdicSymbol hB₁).sign = (fun _ ↦ false) ∧
      ∀ i, (h₁.twoAdicSymbol hB₁).oddity i = if i = 0 ∨ i = 2 then 1 else 0 := by
  have hc : (1 : ℤ_[2]) = 2 ^ 0 * 1 := by norm_num
  have hd : (4 : ℤ_[2]) = 2 ^ 2 * 1 := by norm_num
  refine ⟨h₁.twoAdicSymbol_ranks_prod_toBilin' hB₁,
    h₁.twoAdicSymbol_typeI_prod_toBilin' hB₁ isUnit_one isUnit_one hc hd,
    funext fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [h₁.twoAdicSymbol_sign_prod_toBilin' hB₁ (by decide) isUnit_one isUnit_one hc hd]
    simp
  · rw [h₁.twoAdicSymbol_oddity_prod_toBilin' hB₁ (by decide) isUnit_one isUnit_one hc hd, map_one]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **The symbol `1_5^{-1} 4_5^{-1}`.** The diagonal splitting of `⟨5⟩ ⊕ ⟨20⟩` has constituents of
rank one and type I at the scales `1` and `4`, both of sign `-1`, since `χ₈(5) = -1`, and of
oddity `5`. -/
theorem twoAdicSymbol_five_twenty :
    (h₂.twoAdicSymbol hB₂).ranks = Finsupp.single 0 1 + Finsupp.single 2 1 ∧
      (h₂.twoAdicSymbol hB₂).typeI = {0, 2} ∧
      (∀ i, (h₂.twoAdicSymbol hB₂).sign i = decide (i = 0 ∨ i = 2)) ∧
      ∀ i, (h₂.twoAdicSymbol hB₂).oddity i = if i = 0 ∨ i = 2 then 5 else 0 := by
  have hc : (5 : ℤ_[2]) = 2 ^ 0 * 5 := by norm_num
  have hd : (20 : ℤ_[2]) = 2 ^ 2 * 5 := by norm_num
  have h5 : χ₈ (PadicInt.toZModPow 3 (5 : ℤ_[2])) = -1 := by rw [map_ofNat]; decide
  refine ⟨h₂.twoAdicSymbol_ranks_prod_toBilin' hB₂,
    h₂.twoAdicSymbol_typeI_prod_toBilin' hB₂ isUnit_five_padicInt isUnit_five_padicInt hc hd,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [h₂.twoAdicSymbol_sign_prod_toBilin' hB₂ (by decide) isUnit_five_padicInt
      isUnit_five_padicInt hc hd]
    simp [h5]
  · rw [h₂.twoAdicSymbol_oddity_prod_toBilin' hB₂ (by decide) isUnit_five_padicInt
      isUnit_five_padicInt hc hd, map_ofNat]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **Sign walking.** The symbols `1_1^{+1} 4_1^{+1}` and `1_5^{-1} 4_5^{-1}` are related by one
sign walk between the constituents of scales `1` and `4`, both of type I: both signs change, and
both oddities change by `4`. -/
theorem move_twoAdicSymbol_one_four_five_twenty :
    TwoAdicSymbol.Move (h₁.twoAdicSymbol hB₁) (h₂.twoAdicSymbol hB₂) := by
  obtain ⟨hr₁, ht₁, hs₁, ho₁⟩ := twoAdicSymbol_one_four h₁ hB₁
  obtain ⟨hr₂, ht₂, hs₂, ho₂⟩ := twoAdicSymbol_five_twenty h₂ hB₂
  refine .signWalkAddTwo 0 (by rw [ht₁]; decide) (by rw [ht₁]; decide)
    (DyadicJordanProfile.ext (hr₂.trans hr₁.symm) (ht₂.trans ht₁.symm)) (fun i ↦ ?_) fun i ↦ ?_
  · rw [hs₁, hs₂]
    split_ifs <;> simp_all
  · rw [ho₁, ho₂]
    split_ifs <;> decide

/-- The symbols `1_1^{+1} 4_1^{+1}` and `1_5^{-1} 4_5^{-1}` of the two isometric forms differ:
compared constituent by constituent, they would separate isometric forms. -/
theorem twoAdicSymbol_one_four_ne_five_twenty :
    h₁.twoAdicSymbol hB₁ ≠ h₂.twoAdicSymbol hB₂ := fun h ↦ by
  have := congrFun (congrArg TwoAdicSymbol.sign h) 0
  rw [(twoAdicSymbol_one_four h₁ hB₁).2.2.1, (twoAdicSymbol_five_twenty h₂ hB₂).2.2.1 0] at this
  simp at this

/-- The symbol `1_1^{+1} 4_1^{+1}`, without minus signs, is canonical, and so it is the canonical
symbol of `⟨5⟩ ⊕ ⟨20⟩` as well: walking both minus signs of `1_5^{-1} 4_5^{-1}` to the start of
their signway cancels them. -/
theorem isCanonical_twoAdicSymbol_one_four : (h₁.twoAdicSymbol hB₁).IsCanonical :=
  TwoAdicSymbol.isCanonical_iff.mpr fun i hi ↦ by
    rw [(twoAdicSymbol_one_four h₁ hB₁).2.2.1] at hi
    simp at hi

end SignWalking

/-- **`⟨1⟩ ⊕ ⟨4⟩ ≅ ⟨5⟩ ⊕ ⟨20⟩` over `ℤ_[2]`, by sign walking.** The two forms are isometric,
because the symbols of their diagonal Jordan splittings are related by a sign walk. -/
theorem equivalent_one_four_five_twenty :
    ((Matrix.toBilin' !![(1 : ℤ_[2])]).prod (Matrix.toBilin' !![4])).Equivalent
      ((Matrix.toBilin' !![(5 : ℤ_[2])]).prod (Matrix.toBilin' !![20])) := by
  have h₁ := isJordanSplitting_prod_toBilin' (k := 0) (l := 2) isUnit_one isUnit_one
    (by norm_num : (1 : ℤ_[2]) = 2 ^ 0 * 1) (by norm_num : (4 : ℤ_[2]) = 2 ^ 2 * 1)
  have h₂ := isJordanSplitting_prod_toBilin' (k := 0) (l := 2) isUnit_five_padicInt
    isUnit_five_padicInt (by norm_num : (5 : ℤ_[2]) = 2 ^ 0 * 5)
    (by norm_num : (20 : ℤ_[2]) = 2 ^ 2 * 5)
  exact (h₁.equivalent_iff_eqvGen_move (isSymm_prod_toBilin' _ _) h₂
    (isSymm_prod_toBilin' _ _)).mpr (.rel _ _ (move_twoAdicSymbol_one_four_five_twenty ..))

/-! ### Oddity fusion: `⟨7⟩ ⊕ ⟨2⟩ ≅ ⟨1⟩ ⊕ ⟨14⟩` -/

section OddityFusion

variable
  (h₁ : ((Matrix.toBilin' !![(7 : ℤ_[2])]).prod (Matrix.toBilin' !![2])).IsJordanSplitting 2
    fun i ↦ Submodule.prod (if i = 0 then ⊤ else ⊥) (if i = 1 then ⊤ else ⊥))
  (hB₁ : ((Matrix.toBilin' !![(7 : ℤ_[2])]).prod (Matrix.toBilin' !![2])).IsSymm)
  (h₂ : ((Matrix.toBilin' !![(1 : ℤ_[2])]).prod (Matrix.toBilin' !![14])).IsJordanSplitting 2
    fun i ↦ Submodule.prod (if i = 0 then ⊤ else ⊥) (if i = 1 then ⊤ else ⊥))
  (hB₂ : ((Matrix.toBilin' !![(1 : ℤ_[2])]).prod (Matrix.toBilin' !![14])).IsSymm)

/-- **The symbol `1_7^{+1} 2_1^{+1}`.** The diagonal splitting of `⟨7⟩ ⊕ ⟨2⟩` has constituents of
rank one and type I at the scales `1` and `2`, both of sign `+1`, since `χ₈(7) = 1`, with
oddities `7` and `1`. -/
theorem twoAdicSymbol_seven_two :
    (h₁.twoAdicSymbol hB₁).ranks = Finsupp.single 0 1 + Finsupp.single 1 1 ∧
      (h₁.twoAdicSymbol hB₁).typeI = {0, 1} ∧ (h₁.twoAdicSymbol hB₁).sign = (fun _ ↦ false) ∧
      ∀ i, (h₁.twoAdicSymbol hB₁).oddity i = if i = 0 then 7 else if i = 1 then 1 else 0 := by
  have hc : (7 : ℤ_[2]) = 2 ^ 0 * 7 := by norm_num
  have hd : (2 : ℤ_[2]) = 2 ^ 1 * 1 := by norm_num
  have h7u : IsUnit (7 : ℤ_[2]) := by exact_mod_cast PadicInt.isUnit_natCast_iff.mpr (by decide)
  have h7 : χ₈ (PadicInt.toZModPow 3 (7 : ℤ_[2])) = 1 := by rw [map_ofNat]; decide
  refine ⟨h₁.twoAdicSymbol_ranks_prod_toBilin' hB₁,
    h₁.twoAdicSymbol_typeI_prod_toBilin' hB₁ h7u isUnit_one hc hd,
    funext fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [h₁.twoAdicSymbol_sign_prod_toBilin' hB₁ (by decide) h7u isUnit_one hc hd]
    simp [h7]
  · rw [h₁.twoAdicSymbol_oddity_prod_toBilin' hB₁ (by decide) h7u isUnit_one hc hd,
      map_ofNat, map_one]

/-- **The symbol `1_1^{+1} 2_7^{+1}`.** The diagonal splitting of `⟨1⟩ ⊕ ⟨14⟩` has constituents of
rank one and type I at the scales `1` and `2`, both of sign `+1`, with oddities `1` and `7`. -/
theorem twoAdicSymbol_one_fourteen :
    (h₂.twoAdicSymbol hB₂).ranks = Finsupp.single 0 1 + Finsupp.single 1 1 ∧
      (h₂.twoAdicSymbol hB₂).typeI = {0, 1} ∧ (h₂.twoAdicSymbol hB₂).sign = (fun _ ↦ false) ∧
      ∀ i, (h₂.twoAdicSymbol hB₂).oddity i = if i = 0 then 1 else if i = 1 then 7 else 0 := by
  have hc : (1 : ℤ_[2]) = 2 ^ 0 * 1 := by norm_num
  have hd : (14 : ℤ_[2]) = 2 ^ 1 * 7 := by norm_num
  have h7u : IsUnit (7 : ℤ_[2]) := by exact_mod_cast PadicInt.isUnit_natCast_iff.mpr (by decide)
  have h7 : χ₈ (PadicInt.toZModPow 3 (7 : ℤ_[2])) = 1 := by rw [map_ofNat]; decide
  refine ⟨h₂.twoAdicSymbol_ranks_prod_toBilin' hB₂,
    h₂.twoAdicSymbol_typeI_prod_toBilin' hB₂ isUnit_one h7u hc hd,
    funext fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [h₂.twoAdicSymbol_sign_prod_toBilin' hB₂ (by decide) isUnit_one h7u hc hd]
    simp [h7]
  · rw [h₂.twoAdicSymbol_oddity_prod_toBilin' hB₂ (by decide) isUnit_one h7u hc hd,
      map_ofNat, map_one]

/-- **Oddity fusion.** The symbols `1_7^{+1} 2_1^{+1}` and `1_1^{+1} 2_7^{+1}` are related by one
oddity fusion between the adjacent constituents of type I of scales `1` and `2`, which keeps the
sum `7 + 1 = 1 + 7` of their oddities. -/
theorem move_twoAdicSymbol_seven_two_one_fourteen :
    TwoAdicSymbol.Move (h₁.twoAdicSymbol hB₁) (h₂.twoAdicSymbol hB₂) := by
  obtain ⟨hr₁, ht₁, hs₁, ho₁⟩ := twoAdicSymbol_seven_two h₁ hB₁
  obtain ⟨hr₂, ht₂, hs₂, ho₂⟩ := twoAdicSymbol_one_fourteen h₂ hB₂
  refine .oddityFusion 0 (by rw [ht₁]; decide) (by rw [ht₁]; decide)
    (DyadicJordanProfile.ext (hr₂.trans hr₁.symm) (ht₂.trans ht₁.symm)) (hs₂.trans hs₁.symm)
    (fun i hi₀ hi₁ ↦ ?_) ?_
  · rw [ho₁, ho₂, ite_eq_right hi₀, ite_eq_right hi₀, ite_eq_right hi₁, ite_eq_right hi₁]
  · rw [ho₁, ho₂, ho₁, ho₂]
    decide

/-- The symbols `1_7^{+1} 2_1^{+1}` and `1_1^{+1} 2_7^{+1}` of the two isometric forms differ
termwise. -/
theorem twoAdicSymbol_seven_two_ne_one_fourteen :
    h₁.twoAdicSymbol hB₁ ≠ h₂.twoAdicSymbol hB₂ := fun h ↦ by
  have := congrFun (congrArg TwoAdicSymbol.oddity h) 0
  rw [(twoAdicSymbol_seven_two h₁ hB₁).2.2.2, (twoAdicSymbol_one_fourteen h₂ hB₂).2.2.2] at this
  exact absurd this (by decide)

/-- In both symbols `1_7^{+1} 2_1^{+1}` and `1_1^{+1} 2_7^{+1}` the scales `1` and `2` form a
compartment. -/
theorem isCompartment_twoAdicSymbol_seven_two_one_fourteen :
    (h₁.twoAdicSymbol hB₁).IsCompartment 0 1 ∧ (h₂.twoAdicSymbol hB₂).IsCompartment 0 1 := by
  constructor
  · rw [DyadicJordanProfile.isCompartment_iff, (twoAdicSymbol_seven_two h₁ hB₁).2.1]
    decide
  · rw [DyadicJordanProfile.isCompartment_iff, (twoAdicSymbol_one_fourteen h₂ hB₂).2.1]
    decide

/-- **Oddity fusion keeps the compartment oddity.** The compartment of scales `1` and `2` has
oddity `7 + 1 = 1 + 7 ≡ 0` in both symbols. -/
theorem compartmentOddity_twoAdicSymbol_seven_two_one_fourteen :
    (h₁.twoAdicSymbol hB₁).compartmentOddity 0 1 = 0 ∧
      (h₂.twoAdicSymbol hB₂).compartmentOddity 0 1 = 0 := by
  have hIcc : Finset.Icc 0 1 = {0, 1} := by decide
  have ho₁ := (twoAdicSymbol_seven_two h₁ hB₁).2.2.2
  have ho₂ := (twoAdicSymbol_one_fourteen h₂ hB₂).2.2.2
  constructor
  · rw [TwoAdicSymbol.compartmentOddity_def, hIcc, Finset.sum_pair zero_ne_one, ho₁, ho₁]
    decide
  · rw [TwoAdicSymbol.compartmentOddity_def, hIcc, Finset.sum_pair zero_ne_one, ho₂, ho₂]
    decide

/-- **The canonical symbol `[1^{+1} 2^{+1}]_0`.** Without minus signs, both symbols are canonical.
Since they also have the same ranks, types, signs and compartment oddity, the uniqueness of the
canonical form (`TauCeti.TwoAdicSymbol.eqvGen_move_iff_of_isCanonical`) relates them. -/
theorem isCanonical_twoAdicSymbol_seven_two_one_fourteen :
    (h₁.twoAdicSymbol hB₁).IsCanonical ∧ (h₂.twoAdicSymbol hB₂).IsCanonical := by
  refine ⟨TwoAdicSymbol.isCanonical_iff.mpr fun i hi ↦ ?_,
    TwoAdicSymbol.isCanonical_iff.mpr fun i hi ↦ ?_⟩
  · rw [(twoAdicSymbol_seven_two h₁ hB₁).2.2.1] at hi
    simp at hi
  · rw [(twoAdicSymbol_one_fourteen h₂ hB₂).2.2.1] at hi
    simp at hi

end OddityFusion

/-- **`⟨7⟩ ⊕ ⟨2⟩ ≅ ⟨1⟩ ⊕ ⟨14⟩` over `ℤ_[2]`, by oddity fusion.** The two forms are isometric,
because the symbols of their diagonal Jordan splittings are related by an oddity fusion. -/
theorem equivalent_seven_two_one_fourteen :
    ((Matrix.toBilin' !![(7 : ℤ_[2])]).prod (Matrix.toBilin' !![2])).Equivalent
      ((Matrix.toBilin' !![(1 : ℤ_[2])]).prod (Matrix.toBilin' !![14])) := by
  have h7u : IsUnit (7 : ℤ_[2]) := by exact_mod_cast PadicInt.isUnit_natCast_iff.mpr (by decide)
  have h₁ := isJordanSplitting_prod_toBilin' (k := 0) (l := 1) h7u isUnit_one
    (by norm_num : (7 : ℤ_[2]) = 2 ^ 0 * 7) (by norm_num : (2 : ℤ_[2]) = 2 ^ 1 * 1)
  have h₂ := isJordanSplitting_prod_toBilin' (k := 0) (l := 1) isUnit_one h7u
    (by norm_num : (1 : ℤ_[2]) = 2 ^ 0 * 1) (by norm_num : (14 : ℤ_[2]) = 2 ^ 1 * 7)
  exact (h₁.equivalent_iff_eqvGen_move (isSymm_prod_toBilin' _ _) h₂
    (isSymm_prod_toBilin' _ _)).mpr (.rel _ _ (move_twoAdicSymbol_seven_two_one_fourteen ..))

end TauCeti
