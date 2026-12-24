/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Set.Card
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic.Qify
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Homogenize.Irreducible
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.FieldTheory.Finite.Irreducible.Count

/-!
# The number of binary cubic forms over a finite field with a given splitting symbol

Let `K` be a finite field with `q` elements. Of the `q⁴ - 1` nonzero binary cubic forms over `K`,
the numbers with each splitting symbol `Cubic.splittingSymbol` are

| symbol   | number of forms           |
| -------- | ------------------------- |
| `(111)`  | `(q - 1)² q (q + 1) / 6`  |
| `(12)`   | `(q - 1)² q (q + 1) / 2`  |
| `(3)`    | `(q - 1)² q (q + 1) / 3`  |
| `(1²1)`  | `(q - 1) q (q + 1)`       |
| `(1³)`   | `(q - 1) (q + 1)`         |

For `K = 𝔽_p` these are `p⁴` times the `p`-adic densities of the sets `T_p(σ)` of integral binary
cubic forms with splitting symbol `σ` at `p`, as computed by Davenport and Heilbronn.

A nonzero binary cubic form is a nonzero scalar times a product of irreducible binary forms, and
up to scalars these correspond to Frobenius-stable divisors of degree three on `ℙ¹`: the linear
forms to the `q + 1` points of `ℙ¹(K)`, and the irreducible forms of degree `d ≥ 2` to the
homogenizations of the monic irreducible polynomials of degree `d`
(`Polynomial.irreducible_homogenize_natDegree_iff`), of which there are `(q² - q) / 2` for `d = 2`
and `(q³ - q) / 3` for `d = 3` by Gauss's formula
(`Polynomial.sum_divisors_mul_ncard_monicIrreduciblesOfDegree`). The five counts are the numbers
of such products of each shape, times `q - 1`.

The proof only constructs these products: unique factorization in `K[u, v]` shows that each shape
gives distinct forms with the expected symbol, hence at least the expected number of forms with
each symbol. The five lower bounds add up to `q⁴ - 1`, the number of nonzero forms, which all
have one of the five symbols (`Cubic.splittingSymbol_eq_or`), so every lower bound is an equality.

## Main results

* `Cubic.six_mul_ncard_setOf_splittingSymbol_eq_one_one_one`,
  `Cubic.two_mul_ncard_setOf_splittingSymbol_eq_one_two`,
  `Cubic.three_mul_ncard_setOf_splittingSymbol_eq_three`,
  `Cubic.ncard_setOf_splittingSymbol_eq_one_sq_one` and
  `Cubic.ncard_setOf_splittingSymbol_eq_one_cube`: the number of binary cubic forms over a field
  with `q` elements with the splitting symbol `(111)`, `(12)`, `(3)`, `(1²1)` and `(1³)`. They
  hold for infinite fields too, trivially: there `Nat.card K = 0`, and each symbol occurs for no
  form or for infinitely many.
* `Cubic.ncard_setOf_ne_zero_and_splittingSymbol_ne_one_sq_one_and_ne_one_cube`: the number of
  nonzero forms with one of the symbols `(111)`, `(12)` and `(3)` is `(q - 1)² q (q + 1)`.

## References

* H. Davenport and H. Heilbronn, *On the density of discriminants of cubic fields. II*,
  Proc. Roy. Soc. London Ser. A **322** (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, Invent. Math. **193** (2013), 439–499, Lemma 17 and its proof.
-/

public section

open MvPolynomial UniqueFactorizationMonoid

namespace Cubic

variable {K : Type*} [Field K]

/-! ### Linear forms -/

section LinearForm

/-- The linear binary form vanishing at a point of `ℙ¹(K) = K ∪ {∞}`: `X₀ - t X₁` at `t` and `X₁`
at `∞`. -/
private noncomputable def linearForm : Option K → MvPolynomial (Fin 2) K
  | none => X 1
  | some t => X 0 - C t * X 1

/-- Coordinates of a point of `ℙ¹(K) = K ∪ {∞}`: `(t, 1)` for `t` and `(1, 0)` for `∞`. -/
private def zeroPoint : Option K → Fin 2 → K
  | none => ![1, 0]
  | some t => ![t, 1]

/-- The linear form of `y` vanishes at the point `x` exactly when `x = y`. -/
private theorem eval_zeroPoint_linearForm_eq_zero_iff (x y : Option K) :
    eval (zeroPoint x) (linearForm y) = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [linearForm, zeroPoint, sub_eq_zero]

private theorem isHomogeneous_linearForm (x : Option K) : (linearForm x).IsHomogeneous 1 := by
  cases x with
  | none => exact isHomogeneous_X K 1
  | some t => exact (isHomogeneous_X K 0).sub ((isHomogeneous_X K 1).C_mul t)

private theorem linearForm_ne_zero (x : Option K) : linearForm x ≠ 0 := fun h ↦ by
  -- The linear form of `x` does not vanish at a point other than `x`.
  have := (eval_zeroPoint_linearForm_eq_zero_iff (Option.elim x (some 0) fun _ ↦ none) x).mp
    (by rw [h, map_zero])
  cases x <;> simp at this

private theorem totalDegree_linearForm (x : Option K) : (linearForm x).totalDegree = 1 :=
  (isHomogeneous_linearForm x).totalDegree (linearForm_ne_zero x)

private theorem irreducible_linearForm (x : Option K) : Irreducible (linearForm x) := by
  classical
  refine irreducible_of_totalDegree_eq_one (totalDegree_linearForm x) fun r hr ↦
    isUnit_of_dvd_one ?_
  cases x with
  | none => simpa [linearForm] using hr (Finsupp.single 1 1)
  | some t =>
    have h := hr (Finsupp.single 0 1)
    simpa [linearForm, coeff_X, Finsupp.single_eq_single_iff] using h

private theorem not_linearForm_dvd {x y : Option K} (h : x ≠ y) :
    ¬ linearForm x ∣ linearForm y := fun ⟨r, hr⟩ ↦ h <| by
  rw [← eval_zeroPoint_linearForm_eq_zero_iff, hr, map_mul,
    (eval_zeroPoint_linearForm_eq_zero_iff x x).mpr rfl, zero_mul]

private theorem isRelPrime_linearForm {x y : Option K} (h : x ≠ y) :
    IsRelPrime (linearForm x) (linearForm y) :=
  (irreducible_linearForm x).isRelPrime_iff_not_dvd.mpr (not_linearForm_dvd h)

private theorem mk_linearForm_injective :
    Function.Injective fun x : Option K ↦ Associates.mk (linearForm x) := fun x y h ↦ by
  by_contra hxy
  exact not_linearForm_dvd hxy (Associates.mk_eq_mk_iff_associated.mp h).dvd

end LinearForm

/-! ### Unique factorization of products of irreducible forms -/

/-- If `c ∏ Q = c' ∏ Q'` for nonzero scalars `c`, `c'` and multisets `Q`, `Q'` of irreducible
forms, then `Q` and `Q'` agree up to associates. -/
private theorem map_mk_eq_of_C_mul_prod_eq {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0)
    {Q Q' : Multiset (MvPolynomial (Fin 2) K)} (hQ : ∀ q ∈ Q, Irreducible q)
    (hQ' : ∀ q ∈ Q', Irreducible q) (h : C c * Q.prod = C c' * Q'.prod) :
    Q.map Associates.mk = Q'.map Associates.mk := by
  have hu {c : K} (hc : c ≠ 0) : IsUnit (C c : MvPolynomial (Fin 2) K) := (Ne.isUnit hc).map C
  have hassoc : Associated Q.prod Q'.prod :=
    (associated_unit_mul_left _ _ (hu hc)).symm.trans (h ▸ associated_unit_mul_left _ _ (hu hc'))
  exact Multiset.rel_eq.mp <| Multiset.rel_map.mpr <|
    (factors_unique hQ hQ' hassoc).mono fun _ _ _ _ ↦ Associates.mk_eq_mk_iff_associated.mpr

/-- Cancelling a nonzero form from `c F = c' F` gives `c = c'`. -/
private theorem eq_of_C_mul_eq_C_mul {c c' : K} {F : MvPolynomial (Fin 2) K} (hF : F ≠ 0)
    (h : C c * F = C c' * F) : c = c' :=
  C_injective _ _ (mul_right_cancel₀ hF h)

/-- The products `c ∏_{x ∈ m} ℓ_x` of linear forms determine the scalar `c ≠ 0` and the multiset
`m` of points of `ℙ¹(K)`. -/
private theorem eq_of_C_mul_prod_linearForm_eq {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0)
    {m m' : Multiset (Option K)}
    (h : C c * (m.map linearForm).prod = C c' * (m'.map linearForm).prod) : c = c' ∧ m = m' := by
  have hm := map_mk_eq_of_C_mul_prod_eq hc hc' (by simpa using fun x _ ↦ irreducible_linearForm x)
    (by simpa using fun x _ ↦ irreducible_linearForm x) h
  simp only [Multiset.map_map] at hm
  obtain rfl := Multiset.map_injective mk_linearForm_injective hm
  exact ⟨eq_of_C_mul_eq_C_mul (Multiset.prod_ne_zero fun h0 ↦ by
    obtain ⟨x, -, hx⟩ := Multiset.mem_map.mp h0
    exact linearForm_ne_zero x hx) h, rfl⟩

/-! ### Irreducible forms of higher degree -/

section HigherDegree

variable {d : ℕ} {g : Polynomial K}

private theorem irreducible_homogenize (hg : g ∈ Polynomial.monicIrreduciblesOfDegree K d) :
    Irreducible (g.homogenize d) := by
  obtain ⟨-, hirr, rfl⟩ := Polynomial.mem_monicIrreduciblesOfDegree_iff.mp hg
  exact Polynomial.irreducible_homogenize_natDegree_iff.mpr hirr

private theorem totalDegree_homogenize (hg : g ∈ Polynomial.monicIrreduciblesOfDegree K d) :
    (g.homogenize d).totalDegree = d :=
  (Polynomial.isHomogeneous_homogenize g).totalDegree (irreducible_homogenize hg).ne_zero

/-- A monic polynomial is determined by the class up to associates of its homogenization. -/
private theorem eq_of_mk_homogenize_eq {g' : Polynomial K}
    (hg : g ∈ Polynomial.monicIrreduciblesOfDegree K d)
    (hg' : g' ∈ Polynomial.monicIrreduciblesOfDegree K d)
    (h : Associates.mk (g.homogenize d) = Associates.mk (g'.homogenize d)) : g = g' := by
  have h' := (Associates.mk_eq_mk_iff_associated.mp h).map
    (aeval (R := K) ![(Polynomial.X : Polynomial K), 1])
  rw [Polynomial.mem_monicIrreduciblesOfDegree_iff] at hg hg'
  rw [Polynomial.aeval_homogenize_X_one g hg.2.2.le,
    Polynomial.aeval_homogenize_X_one g' hg'.2.2.le] at h'
  exact Polynomial.eq_of_monic_of_associated hg.1 hg'.1 h'

/-- A linear form is not associated to the degree `d` homogenization of a polynomial for
`d ≥ 2`: a nonzero homogenization has total degree `d`. -/
private theorem mk_linearForm_ne_mk_homogenize (hd : 2 ≤ d) (x : Option K) :
    Associates.mk (linearForm x) ≠ Associates.mk (g.homogenize d) := fun h ↦ by
  have ha := Associates.mk_eq_mk_iff_associated.mp h
  have := ha.totalDegree_eq
  rw [totalDegree_linearForm, (Polynomial.isHomogeneous_homogenize g).totalDegree
    (ha.ne_zero_iff.mp (linearForm_ne_zero x))] at this
  omega

end HigherDegree

/-! ### Counting forms with a given symbol -/

section Count

/-- A family of binary cubic forms with factorization type `σ`, injective on `D`, shows that at
least `#D` cubics have the splitting symbol `σ`. -/
private theorem le_ncard_setOf_splittingSymbol_eq [Finite K] {α : Type*} {D : Set α}
    {σ : Multiset (ℕ × ℕ)} (ψ : α → MvPolynomial (Fin 2) K) (hinj : D.InjOn ψ)
    (hhom : ∀ a ∈ D, (ψ a).IsHomogeneous 3) (hσ : ∀ a ∈ D, (ψ a).factorizationType = σ) :
    D.ncard ≤ {P : Cubic K | P.splittingSymbol = σ}.ncard := by
  have hex (a : α) (ha : a ∈ D) : ∃ P : Cubic K, P.toPoly.homogenize 3 = ψ a :=
    isHomogeneous_iff_exists_homogenize_toPoly.mp (hhom a ha)
  choose! f hf using hex
  refine Set.ncard_le_ncard_of_injOn f (fun a ha ↦ ?_) (fun a ha b hb hab ↦ hinj ha hb ?_)
  · rw [Set.mem_ofPred_eq, splittingSymbol_eq_factorizationType, hf a ha, hσ a ha]
  · rw [← hf a ha, ← hf b hb, hab]

/-- The forms `c ℓ_x³`, with symbol `(1³)`. -/
private theorem le_ncard_one_cube [Finite K] :
    (Nat.card K - 1) * (Nat.card K + 1) ≤
      {P : Cubic K | P.splittingSymbol = {(1, 3)}}.ncard := by
  have h := le_ncard_setOf_splittingSymbol_eq (D := Set.univ) (σ := {(1, 3)})
    (fun a : Kˣ × Option K ↦ C (a.1 : K) * (Multiset.replicate 3 a.2 |>.map linearForm).prod)
    (fun a _ b _ hab ↦ by
      obtain ⟨hc, hm⟩ := eq_of_C_mul_prod_linearForm_eq a.1.ne_zero b.1.ne_zero hab
      exact Prod.ext (Units.ext hc) (Multiset.replicate_right_injective three_ne_zero hm))
    (fun a _ ↦ by
      rw [Multiset.map_replicate, Multiset.prod_replicate]
      simpa using ((isHomogeneous_linearForm a.2).pow 3).C_mul (a.1 : K))
    (fun a _ ↦ by
      rw [Multiset.map_replicate, Multiset.prod_replicate, factorizationType_C_mul a.1.ne_zero,
        factorizationType_pow_of_irreducible (irreducible_linearForm a.2) three_ne_zero,
        totalDegree_linearForm])
  rwa [Set.ncard_univ, Nat.card_prod, Nat.card_units, Finite.card_option] at h

/-- The forms `c ℓ_x² ℓ_y` with `x ≠ y`, with symbol `(1²1)`. -/
private theorem le_ncard_one_sq_one [Finite K] :
    (Nat.card K - 1) * ((Nat.card K + 1) * Nat.card K) ≤
      {P : Cubic K | P.splittingSymbol = {(1, 2), (1, 1)}}.ncard := by
  classical
  have h := le_ncard_setOf_splittingSymbol_eq
    (D := (Set.univ : Set Kˣ) ×ˢ (Set.univ : Set (Option K)).offDiag)
    (σ := {(1, 2), (1, 1)})
    (fun a ↦ C (a.1 : K) * (({a.2.1, a.2.1, a.2.2} : Multiset (Option K)).map linearForm).prod)
    (fun a ha b _ hab ↦ by
      obtain ⟨hc, hm⟩ := eq_of_C_mul_prod_linearForm_eq a.1.ne_zero b.1.ne_zero hab
      -- `x` is the point of multiplicity two, and then `y` is the remaining point.
      have hx : a.2.1 = b.2.1 := by
        have hcount := congrArg (Multiset.count a.2.1) hm
        have ha' : a.2.1 ≠ a.2.2 := ha.2.2.2
        by_contra hne
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, ha',
          hne, ↓reduceIte] at hcount
        split_ifs at hcount
        omega
      have hy : a.2.2 = b.2.2 := by
        rw [hx] at hm
        simpa using hm
      exact Prod.ext (Units.ext hc) (Prod.ext hx hy))
    (fun a _ ↦ by
      simpa [mul_assoc] using ((isHomogeneous_linearForm a.2.1).mul
        ((isHomogeneous_linearForm a.2.1).mul (isHomogeneous_linearForm a.2.2))).C_mul (a.1 : K))
    (fun a ha ↦ by
      have hxy : a.2.1 ≠ a.2.2 := ha.2.2.2
      have e : (({a.2.1, a.2.1, a.2.2} : Multiset (Option K)).map linearForm).prod =
          linearForm a.2.1 ^ 2 * linearForm a.2.2 := by
        simp [pow_two, mul_assoc]
      rw [e, factorizationType_C_mul a.1.ne_zero,
        factorizationType_mul (isRelPrime_linearForm hxy).pow_left,
        factorizationType_pow_of_irreducible (irreducible_linearForm _) two_ne_zero,
        factorizationType_of_irreducible (irreducible_linearForm _), totalDegree_linearForm,
        totalDegree_linearForm]
      simp only [Multiset.singleton_add, Multiset.insert_eq_cons])
  have hoff : (Set.univ : Set (Option K)).offDiag.ncard = (Nat.card K + 1) * Nat.card K := by
    have := Fintype.ofFinite K
    rw [← Finset.coe_univ, ← Finset.coe_offDiag, Set.ncard_coe_finset, Finset.offDiag_card,
      Finset.card_univ, Fintype.card_option, ← Nat.card_eq_fintype_card, mul_add_one,
      Nat.add_sub_cancel]
  rwa [Set.ncard_prod, Set.ncard_univ, Nat.card_units, hoff] at h

/-- The forms `c ℓ_x ℓ_y ℓ_z` with `x`, `y`, `z` distinct, with symbol `(111)`. -/
private theorem le_ncard_one_one_one [Finite K] :
    (Nat.card K - 1) * (Nat.card K + 1).choose 3 ≤
      {P : Cubic K | P.splittingSymbol = {(1, 1), (1, 1), (1, 1)}}.ncard := by
  classical
  have := Fintype.ofFinite K
  have h := le_ncard_setOf_splittingSymbol_eq
    (D := (Set.univ : Set Kˣ) ×ˢ {s : Finset (Option K) | s.card = 3})
    (σ := {(1, 1), (1, 1), (1, 1)})
    (fun a ↦ C (a.1 : K) * (a.2.val.map linearForm).prod)
    (fun a _ b _ hab ↦ by
      obtain ⟨hc, hm⟩ := eq_of_C_mul_prod_linearForm_eq a.1.ne_zero b.1.ne_zero hab
      exact Prod.ext (Units.ext hc) (Finset.val_injective hm))
    (fun a ha ↦ by
      rw [← Finset.prod_eq_multiset_prod]
      have := (IsHomogeneous.prod a.2 linearForm (fun _ ↦ 1)
        fun x _ ↦ isHomogeneous_linearForm x).C_mul (a.1 : K)
      rwa [Finset.sum_const, smul_eq_mul, mul_one, ha.2] at this)
    (fun a ha ↦ by
      obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp ha.2
      rw [← Finset.prod_eq_multiset_prod, hs, Finset.prod_insert (by simp [hxy, hxz]),
        Finset.prod_insert (by simp [hyz]), Finset.prod_singleton,
        factorizationType_C_mul a.1.ne_zero, factorizationType_mul
          ((isRelPrime_linearForm hxy).mul_right (isRelPrime_linearForm hxz)),
        factorizationType_mul (isRelPrime_linearForm hyz),
        factorizationType_of_irreducible (irreducible_linearForm _),
        factorizationType_of_irreducible (irreducible_linearForm _),
        factorizationType_of_irreducible (irreducible_linearForm _), totalDegree_linearForm,
        totalDegree_linearForm, totalDegree_linearForm]
      simp only [Multiset.singleton_add, Multiset.insert_eq_cons])
  have hset : {s : Finset (Option K) | s.card = 3} =
      ↑(Finset.univ.powersetCard 3 : Finset (Finset (Option K))) := by
    ext s
    simp [Finset.mem_powersetCard]
  rwa [Set.ncard_prod, Set.ncard_univ, Nat.card_units, hset, Set.ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_option,
    ← Nat.card_eq_fintype_card] at h

/-- The forms `c ℓ_x G` with `G` the form of a monic irreducible quadratic, with symbol `(12)`. -/
private theorem le_ncard_one_two [Finite K] :
    (Nat.card K - 1) * ((Nat.card K + 1) * (Polynomial.monicIrreduciblesOfDegree K 2).ncard) ≤
      {P : Cubic K | P.splittingSymbol = {(1, 1), (2, 1)}}.ncard := by
  have h := le_ncard_setOf_splittingSymbol_eq
    (D := (Set.univ : Set Kˣ) ×ˢ (Set.univ : Set (Option K)) ×ˢ
      Polynomial.monicIrreduciblesOfDegree K 2)
    (σ := {(1, 1), (2, 1)})
    (fun a ↦ C (a.1 : K) * ({linearForm a.2.1, a.2.2.homogenize 2} :
      Multiset (MvPolynomial (Fin 2) K)).prod)
    (fun a ha b hb hab ↦ by
      have hm := map_mk_eq_of_C_mul_prod_eq a.1.ne_zero b.1.ne_zero
        (by simpa using ⟨irreducible_linearForm _, irreducible_homogenize ha.2.2⟩)
        (by simpa using ⟨irreducible_linearForm _, irreducible_homogenize hb.2.2⟩) hab
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hm
      -- The linear factors agree, since a linear form is not associated to a quadratic one.
      have hx : a.2.1 = b.2.1 := by
        have hmem := hm ▸ Multiset.mem_cons_self (Associates.mk (linearForm a.2.1)) _
        rcases Multiset.mem_cons.mp hmem with h | h
        · exact mk_linearForm_injective h
        · exact absurd (Multiset.mem_singleton.mp h)
            (mk_linearForm_ne_mk_homogenize le_rfl _)
      rw [hx, Multiset.cons_inj_right, Multiset.singleton_inj] at hm
      have hg := eq_of_mk_homogenize_eq ha.2.2 hb.2.2 hm
      dsimp only at hab
      rw [hx, hg] at hab
      have hc := eq_of_C_mul_eq_C_mul (Multiset.prod_ne_zero (by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
        exact ⟨(linearForm_ne_zero _).symm, (irreducible_homogenize hb.2.2).ne_zero.symm⟩)) hab
      exact Prod.ext (Units.ext hc) (Prod.ext hx hg))
    (fun a _ ↦ by
      simpa using ((isHomogeneous_linearForm a.2.1).mul
        (Polynomial.isHomogeneous_homogenize (n := 2) a.2.2)).C_mul (a.1 : K))
    (fun a ha ↦ by
      have hrel : IsRelPrime (linearForm a.2.1) (a.2.2.homogenize 2) :=
        (irreducible_linearForm _).isRelPrime_iff_not_dvd.mpr fun hdvd ↦
          mk_linearForm_ne_mk_homogenize le_rfl a.2.1 <|
            Associates.mk_eq_mk_iff_associated.mpr <|
              (irreducible_linearForm _).associated_of_dvd (irreducible_homogenize ha.2.2) hdvd
      simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
      rw [factorizationType_C_mul a.1.ne_zero, factorizationType_mul hrel,
        factorizationType_of_irreducible (irreducible_linearForm _),
        factorizationType_of_irreducible (irreducible_homogenize ha.2.2),
        totalDegree_linearForm, totalDegree_homogenize ha.2.2]
      simp only [Multiset.singleton_add])
  rwa [Set.ncard_prod, Set.ncard_prod, Set.ncard_univ, Set.ncard_univ, Nat.card_units,
    Finite.card_option] at h

/-- The forms `c G` with `G` the form of a monic irreducible cubic, with symbol `(3)`. -/
private theorem le_ncard_three [Finite K] :
    (Nat.card K - 1) * (Polynomial.monicIrreduciblesOfDegree K 3).ncard ≤
      {P : Cubic K | P.splittingSymbol = {(3, 1)}}.ncard := by
  have h := le_ncard_setOf_splittingSymbol_eq
    (D := (Set.univ : Set Kˣ) ×ˢ Polynomial.monicIrreduciblesOfDegree K 3)
    (σ := {(3, 1)})
    (fun a ↦ C (a.1 : K) * ({a.2.homogenize 3} : Multiset (MvPolynomial (Fin 2) K)).prod)
    (fun a ha b hb hab ↦ by
      have hm := map_mk_eq_of_C_mul_prod_eq a.1.ne_zero b.1.ne_zero
        (by simpa using irreducible_homogenize ha.2)
        (by simpa using irreducible_homogenize hb.2)
        hab
      rw [Multiset.map_singleton, Multiset.map_singleton, Multiset.singleton_inj] at hm
      have hg := eq_of_mk_homogenize_eq ha.2 hb.2 hm
      dsimp only at hab
      rw [hg] at hab
      have hc := eq_of_C_mul_eq_C_mul (by simpa using (irreducible_homogenize hb.2).ne_zero) hab
      exact Prod.ext (Units.ext hc) hg)
    (fun a _ ↦ by simpa using (Polynomial.isHomogeneous_homogenize (n := 3) a.2).C_mul (a.1 : K))
    (fun a ha ↦ by
      rw [Multiset.prod_singleton, factorizationType_C_mul a.1.ne_zero,
        factorizationType_of_irreducible (irreducible_homogenize ha.2),
        totalDegree_homogenize ha.2])
  rwa [Set.ncard_prod, Set.ncard_univ, Nat.card_units] at h

/-- Every nonzero form has one of the five symbols, so the five counts add up to `q⁴ - 1`. -/
private theorem sum_ncard_setOf_splittingSymbol_eq [Finite K] :
    {P : Cubic K | P.splittingSymbol = {(1, 1), (1, 1), (1, 1)}}.ncard +
      {P : Cubic K | P.splittingSymbol = {(1, 1), (2, 1)}}.ncard +
      {P : Cubic K | P.splittingSymbol = {(3, 1)}}.ncard +
      {P : Cubic K | P.splittingSymbol = {(1, 2), (1, 1)}}.ncard +
      {P : Cubic K | P.splittingSymbol = {(1, 3)}}.ncard + 1 = Nat.card K ^ 4 := by
  classical
  have := Fintype.ofFinite (Cubic K)
  -- Counting the nonzero forms by their symbol, which is one of the five.
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ
    {{(1, 1), (1, 1), (1, 1)}, {(1, 1), (2, 1)}, {(3, 1)}, {(1, 2), (1, 1)}, {(1, 3)}}
    (splittingSymbol (K := K))
  have hnonzero : (Finset.univ : Finset (Cubic K)).filter (fun P ↦ P.splittingSymbol ∈
      ({{(1, 1), (1, 1), (1, 1)}, {(1, 1), (2, 1)}, {(3, 1)}, {(1, 2), (1, 1)}, {(1, 3)}} :
        Finset (Multiset (ℕ × ℕ)))) = Finset.univ.erase 0 := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hP h0 ↦ ?_, splittingSymbol_eq_or⟩
    rw [h0, splittingSymbol_zero] at hP
    rcases hP with h | h | h | h | h <;> exact absurd h (by decide)
  rw [hnonzero, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_cubic, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  simp only [← Finset.coe_filter_univ, Set.ncard_coe_finset]
  have := Nat.card_pos (α := Cubic K)
  rw [Nat.card_cubic] at this
  omega

/-- The five counts: the lower bounds given by the explicit products are equalities. -/
private theorem ncard_setOf_splittingSymbol_eq_and [Finite K] :
    6 * {P : Cubic K | P.splittingSymbol = {(1, 1), (1, 1), (1, 1)}}.ncard =
        (Nat.card K - 1) ^ 2 * Nat.card K * (Nat.card K + 1) ∧
      2 * {P : Cubic K | P.splittingSymbol = {(1, 1), (2, 1)}}.ncard =
        (Nat.card K - 1) ^ 2 * Nat.card K * (Nat.card K + 1) ∧
      3 * {P : Cubic K | P.splittingSymbol = {(3, 1)}}.ncard =
        (Nat.card K - 1) ^ 2 * Nat.card K * (Nat.card K + 1) ∧
      {P : Cubic K | P.splittingSymbol = {(1, 2), (1, 1)}}.ncard =
        (Nat.card K - 1) * Nat.card K * (Nat.card K + 1) ∧
      {P : Cubic K | P.splittingSymbol = {(1, 3)}}.ncard =
        (Nat.card K - 1) * (Nat.card K + 1) := by
  have h1 := le_ncard_one_one_one (K := K)
  have h2 := le_ncard_one_two (K := K)
  have h3 := le_ncard_three (K := K)
  have h4 := le_ncard_one_sq_one (K := K)
  have h5 := le_ncard_one_cube (K := K)
  have hsum := sum_ncard_setOf_splittingSymbol_eq (K := K)
  -- Gauss's formula in degrees two and three: `q + 2 N₂ = q²` and `q + 3 N₃ = q³`.
  have g2 := Polynomial.card_add_mul_ncard_monicIrreduciblesOfDegree (K := K) Nat.prime_two
  have g3 := Polynomial.card_add_mul_ncard_monicIrreduciblesOfDegree (K := K) Nat.prime_three
  -- Write `q = r + 1`, so that `q - 1 = r`, and `6 (q + 1).choose 3 = (q + 1) q (q - 1)`.
  obtain ⟨r, hr⟩ : ∃ r, Nat.card K = r + 1 := Nat.exists_eq_add_one.mpr Nat.card_pos
  have hc : 6 * (r + 1 + 1).choose 3 = (r + 1 + 1) * (r + 1) * r := by
    -- A field has at least two elements, so `r ≥ 1`.
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 :=
      Nat.exists_eq_add_one.mpr (by have := Finite.one_lt_card (α := K); omega)
    exact Nat.six_mul_choose_three s
  rw [hr] at h1 h2 h3 h4 h5 hsum g2 g3 ⊢
  simp only [Nat.add_sub_cancel] at h1 h2 h3 h4 h5 ⊢
  generalize (r + 1 + 1).choose 3 = c at *
  generalize (Polynomial.monicIrreduciblesOfDegree K 2).ncard = n₂ at *
  generalize (Polynomial.monicIrreduciblesOfDegree K 3).ncard = n₃ at *
  -- The lower bounds add up to `q⁴ - 1`, so each of them is attained.
  have hbound : r * c + r * ((r + 1 + 1) * n₂) + r * n₃ + r * ((r + 1 + 1) * (r + 1)) +
      r * (r + 1 + 1) + 1 = (r + 1) ^ 4 := by
    qify at g2 g3 hc ⊢
    linear_combination (r / 6 : ℚ) * hc + (r * (r + 2) / 2 : ℚ) * g2 + (r / 3 : ℚ) * g3
  generalize {P : Cubic K | P.splittingSymbol = {(1, 1), (1, 1), (1, 1)}}.ncard = a₁ at *
  generalize {P : Cubic K | P.splittingSymbol = {(1, 1), (2, 1)}}.ncard = a₂ at *
  generalize {P : Cubic K | P.splittingSymbol = {(3, 1)}}.ncard = a₃ at *
  generalize {P : Cubic K | P.splittingSymbol = {(1, 2), (1, 1)}}.ncard = a₄ at *
  generalize {P : Cubic K | P.splittingSymbol = {(1, 3)}}.ncard = a₅ at *
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a₁ = r * c ∧ a₂ = r * ((r + 1 + 1) * n₂) ∧ a₃ = r * n₃ ∧
      a₄ = r * ((r + 1 + 1) * (r + 1)) ∧ a₅ = r * (r + 1 + 1) := by
    omega
  refine ⟨?_, ?_, ?_, by ring, rfl⟩
  · qify at hc ⊢
    linear_combination (r : ℚ) * hc
  · qify at g2 ⊢
    linear_combination (r * (r + 2) : ℚ) * g2
  · qify at g3 ⊢
    linear_combination (r : ℚ) * g3

end Count

/-- Over an infinite field there are infinitely many forms with any splitting symbol that occurs
at all, since scaling a form by a nonzero scalar keeps its symbol; so the number of forms with a
nonempty symbol is `0`, as is `Nat.card K`. -/
private theorem ncard_setOf_splittingSymbol_eq_of_infinite [Infinite K] {σ : Multiset (ℕ × ℕ)}
    (hσ : σ ≠ 0) : {P : Cubic K | P.splittingSymbol = σ}.ncard = 0 := by
  rcases Set.eq_empty_or_nonempty {P : Cubic K | P.splittingSymbol = σ} with h | ⟨P, hP⟩
  · rw [h, Set.ncard_empty]
  have hP0 : P ≠ 0 := fun h0 ↦ hσ (by rw [← Set.mem_ofPred_eq.mp hP, h0, splittingSymbol_zero])
  refine Set.Infinite.ncard (Set.infinite_of_injOn_mapsTo (s := {0}ᶜ)
    (f := fun t ↦ ⟨t * P.a, t * P.b, t * P.c, t * P.d⟩) (fun t _ t' _ h ↦ ?_) (fun t ht ↦ ?_)
    (Set.finite_singleton 0).infinite_compl)
  · simp only [Cubic.mk.injEq] at h
    by_contra hne
    refine hP0 (Cubic.ext ?_ ?_ ?_ ?_)
    · exact (mul_eq_mul_right_iff.mp h.1).resolve_left hne
    · exact (mul_eq_mul_right_iff.mp h.2.1).resolve_left hne
    · exact (mul_eq_mul_right_iff.mp h.2.2.1).resolve_left hne
    · exact (mul_eq_mul_right_iff.mp h.2.2.2).resolve_left hne
  · -- Multiplying by `t ≠ 0` is the action of the scalar matrix `t • 1`.
    have ht' : t ≠ 0 := ht
    dsimp only
    rw [Set.mem_ofPred_eq, ← Units.val_mk0 ht', ← scalar_smul, splittingSymbol_smul]
    exact Set.mem_ofPred_eq.mp hP

/-! ### The five counts -/

/-- **Forms with splitting symbol `(111)`.** Over a field with `q` elements,
`(q - 1)² q (q + 1) / 6` binary cubic forms have the splitting symbol `(111)`: three distinct
linear factors. -/
theorem six_mul_ncard_setOf_splittingSymbol_eq_one_one_one :
    6 * {P : Cubic K | P.splittingSymbol = {(1, 1), (1, 1), (1, 1)}}.ncard =
      (Nat.card K - 1) ^ 2 * Nat.card K * (Nat.card K + 1) := by
  rcases finite_or_infinite K with hK | hK
  · exact ncard_setOf_splittingSymbol_eq_and.1
  · simp [ncard_setOf_splittingSymbol_eq_of_infinite, Nat.card_eq_zero_of_infinite]

/-- **Forms with splitting symbol `(12)`.** Over a field with `q` elements,
`(q - 1)² q (q + 1) / 2` binary cubic forms have the splitting symbol `(12)`: a linear factor and an
irreducible quadratic factor. -/
theorem two_mul_ncard_setOf_splittingSymbol_eq_one_two :
    2 * {P : Cubic K | P.splittingSymbol = {(1, 1), (2, 1)}}.ncard =
      (Nat.card K - 1) ^ 2 * Nat.card K * (Nat.card K + 1) := by
  rcases finite_or_infinite K with hK | hK
  · exact ncard_setOf_splittingSymbol_eq_and.2.1
  · simp [ncard_setOf_splittingSymbol_eq_of_infinite, Nat.card_eq_zero_of_infinite]

/-- **Forms with splitting symbol `(3)`.** Over a field with `q` elements,
`(q - 1)² q (q + 1) / 3` binary cubic forms have the splitting symbol `(3)`: they are
irreducible. -/
theorem three_mul_ncard_setOf_splittingSymbol_eq_three :
    3 * {P : Cubic K | P.splittingSymbol = {(3, 1)}}.ncard =
      (Nat.card K - 1) ^ 2 * Nat.card K * (Nat.card K + 1) := by
  rcases finite_or_infinite K with hK | hK
  · exact ncard_setOf_splittingSymbol_eq_and.2.2.1
  · simp [ncard_setOf_splittingSymbol_eq_of_infinite, Nat.card_eq_zero_of_infinite]

/-- **Forms with splitting symbol `(1²1)`.** Over a field with `q` elements,
`(q - 1) q (q + 1)` binary cubic forms have the splitting symbol `(1²1)`: a double linear factor
and a distinct simple linear factor. -/
theorem ncard_setOf_splittingSymbol_eq_one_sq_one :
    {P : Cubic K | P.splittingSymbol = {(1, 2), (1, 1)}}.ncard =
      (Nat.card K - 1) * Nat.card K * (Nat.card K + 1) := by
  rcases finite_or_infinite K with hK | hK
  · exact ncard_setOf_splittingSymbol_eq_and.2.2.2.1
  · simp [ncard_setOf_splittingSymbol_eq_of_infinite, Nat.card_eq_zero_of_infinite]

/-- **Forms with splitting symbol `(1³)`.** Over a field with `q` elements, `(q - 1) (q + 1)`
binary cubic forms have the splitting symbol `(1³)`: a triple linear factor. -/
theorem ncard_setOf_splittingSymbol_eq_one_cube :
    {P : Cubic K | P.splittingSymbol = {(1, 3)}}.ncard = (Nat.card K - 1) * (Nat.card K + 1) := by
  rcases finite_or_infinite K with hK | hK
  · exact ncard_setOf_splittingSymbol_eq_and.2.2.2.2
  · simp [ncard_setOf_splittingSymbol_eq_of_infinite, Nat.card_eq_zero_of_infinite]

/-- **Forms without a repeated factor.** Over a field with `q` elements, `(q - 1)² q (q + 1)`
nonzero binary cubic forms have a splitting symbol other than `(1²1)` and `(1³)`, that is one of
`(111)`, `(12)` and `(3)`. -/
theorem ncard_setOf_ne_zero_and_splittingSymbol_ne_one_sq_one_and_ne_one_cube :
    {P : Cubic K | P ≠ 0 ∧ P.splittingSymbol ≠ {(1, 2), (1, 1)} ∧
      P.splittingSymbol ≠ {(1, 3)}}.ncard =
      (Nat.card K - 1) ^ 2 * Nat.card K * (Nat.card K + 1) := by
  set T : Set (Cubic K) := {P | P ≠ 0 ∧ P.splittingSymbol ≠ {(1, 2), (1, 1)} ∧
    P.splittingSymbol ≠ {(1, 3)}}
  rcases finite_or_infinite K with hK | hK
  · set S₁ : Set (Cubic K) := {P | P.splittingSymbol = {(1, 2), (1, 1)}}
    set S₂ : Set (Cubic K) := {P | P.splittingSymbol = {(1, 3)}}
    -- The nonzero forms split into `T`, `S₁` and `S₂`.
    have hdecomp : T ∪ (S₁ ∪ S₂) = Set.univ \ {0} := by
      ext P
      simp only [T, S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      refine ⟨fun h hP ↦ ?_, fun hP ↦ ?_⟩
      · subst hP
        simp at h
      · tauto
    have hdisj₁ : Disjoint T (S₁ ∪ S₂) := Set.disjoint_left.mpr fun P hT hS ↦
      hS.elim hT.2.1 hT.2.2
    have hdisj₂ : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun P h₁ h₂ ↦
      absurd ((h₁ : _).symm.trans h₂) (by decide)
    have hcard := congrArg Set.ncard hdecomp
    rw [Set.ncard_union_eq hdisj₁, Set.ncard_union_eq hdisj₂,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ, Nat.card_cubic,
      ncard_setOf_splittingSymbol_eq_one_sq_one, ncard_setOf_splittingSymbol_eq_one_cube] at hcard
    have hq : 1 ≤ Nat.card K := Nat.card_pos
    zify [hq, Nat.one_le_pow 4 _ hq] at hcard ⊢
    linear_combination hcard
  · -- A form in `T` would bring along the infinitely many forms with the same symbol.
    rw [Nat.card_eq_zero_of_infinite, mul_zero, zero_mul]
    by_contra h
    obtain ⟨P, hP⟩ := Set.nonempty_of_ncard_ne_zero h
    have hσ : P.splittingSymbol ≠ 0 := fun h0 ↦ by
      rcases splittingSymbol_eq_or hP.1 with h | h | h | h | h <;> simp [h] at h0
    have hsub : {Q : Cubic K | Q.splittingSymbol = P.splittingSymbol} ⊆ T := fun Q hQ ↦ by
      have hQ' : Q.splittingSymbol = P.splittingSymbol := hQ
      exact ⟨fun h0 ↦ hσ (by rw [← hQ', h0, splittingSymbol_zero]), hQ' ▸ hP.2.1, hQ' ▸ hP.2.2⟩
    exact (Set.ncard_pos ((Set.finite_of_ncard_ne_zero h).subset hsub)).mpr ⟨P, rfl⟩ |>.ne'
      (ncard_setOf_splittingSymbol_eq_of_infinite hσ)

end Cubic
