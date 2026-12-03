/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Combinatorics.Additive.Sidon.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-!
# Singer's perfect difference sets

Let `k` be a field of size `q` and let `θ` have order `q³ - 1` in a field extension of `k`.
The multiplicative classes of `1` and `θ + c` for `c ∈ k` give `q + 1` residues modulo
`q² + q + 1`. Every nonzero residue is the difference of exactly one ordered pair of these
residues. The key is that products of two such representatives are values of polynomials
of degree at most two, while the minimal polynomial of `θ` has degree three.

* `TauCeti.singerSet` is the set of residues obtained from `θ`.
* `TauCeti.card_singerSet` and `TauCeti.isSidon_singerSet` give its cardinality and Sidon property.
* `TauCeti.existsUnique_sub_mem_singerSet` gives its unique nonzero differences.
* `TauCeti.singerSet_spec` combines these three properties.
* `TauCeti.exists_perfect_difference_set` gives Singer's theorem for any finite field.

## References

* J. Singer, *A theorem in finite projective geometry and some applications to number theory*,
  Trans. Amer. Math. Soc. 43 (1938), 377–385. <https://doi.org/10.1090/S0002-9947-1938-1501951-4>
* K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*,
  Electron. J. Combin., Dynamic Survey DS11 (2004), §3.4 and the annotation of Singer (1938).
-/

public section

open Finset Polynomial
open scoped IntermediateField

namespace TauCeti

variable (k : Type*) {L : Type*}

local notation "q" => Nat.card k
local notation "m" => q ^ 2 + q + 1
local notation "n" => q ^ 3 - 1

section

variable [CommSemiring k] [Ring L] [Algebra k L]

/-- Singer's set consists of zero and the residues modulo `q² + q + 1` of the exponents
`i < q³ - 1` for which `θ ^ i - θ` belongs to the image of the base field. -/
noncomputable def singerSet (θ : L) : Finset (ZMod m) := by
  classical
  exact insert 0 (((range n).filter fun i => θ ^ i - θ ∈ Set.range (algebraMap k L)).image
    fun i : ℕ => (i : ZMod m))

/-- A residue belongs to Singer's set exactly when it is zero or has a representative in the
specified exponent range whose power of `θ` lies in `θ + k`. -/
@[simp]
theorem mem_singerSet {θ : L} {x : ZMod m} :
    x ∈ singerSet k θ ↔ x = 0 ∨
      ∃ i : ℕ, i < n ∧ θ ^ i - θ ∈ Set.range (algebraMap k L) ∧ (i : ZMod m) = x := by
  classical
  simp only [singerSet, mem_insert, mem_image, mem_filter, mem_range, and_assoc]

end

variable [Field k] [Field L] [Algebra k L]

private theorem singer_order_factor [Finite k] : n = m * (q - 1) := by
  have hq : 1 ≤ q := Finite.one_lt_card.le
  rw [Nat.mul_sub_left_distrib, mul_one, show m * q = q ^ 3 + (m - 1) by
    rw [Nat.add_sub_cancel]
    ring]
  omega

private theorem singer_order_pos [Finite k] : 0 < n :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) Finite.one_lt_card)

variable {k} {θ : L}

omit [Algebra k L] in
private theorem singer_ne_zero [Finite k] (hθ : orderOf θ = n) : θ ≠ 0 := by
  rintro rfl
  rw [orderOf_zero] at hθ
  exact (singer_order_pos k).ne' hθ.symm

private theorem singer_minpoly [Finite k] (hθ : orderOf θ = n) :
    IsIntegral k θ ∧ (minpoly k θ).natDegree = 3 := by
  have hq : 1 < q := Finite.one_lt_card
  have hq3 : 1 < q ^ 3 := Nat.one_lt_pow (by decide) hq
  have hpow : θ ^ (q ^ 3) = θ := by
    rw [← Nat.sub_add_cancel hq3.le, pow_succ, ← hθ, pow_orderOf_eq_one, one_mul]
  have haz : aeval θ (X ^ (q ^ 3) - X : k[X]) = 0 := by
    simp [hpow]
  have hint : IsIntegral k θ := ⟨_, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq3), haz⟩
  have hdvd := (minpoly.irreducible hint).natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    (minpoly.dvd k θ haz)
  refine ⟨hint, (Nat.dvd_prime Nat.prime_three).1 hdvd |>.resolve_left ?_⟩
  intro hdeg
  obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 hdeg
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact singer_ne_zero hθ (by simpa using ha.symm)
  have : Fintype k := Fintype.ofFinite k
  have ha_pow := FiniteField.pow_card_sub_one_eq_one a ha0
  rw [← Nat.card_eq_fintype_card] at ha_pow
  have ht_pow : θ ^ (q - 1) = 1 := by rw [← ha, ← map_pow, ha_pow, map_one]
  have hle := Nat.le_of_dvd (by omega : 0 < q - 1) (orderOf_dvd_of_pow_eq_one ht_pow)
  rw [hθ] at hle
  rw [singer_order_factor k] at hle
  exact (not_lt_of_ge hle) (lt_mul_of_one_lt_left (by omega) (by omega))

/-- The projective line through `1` and `θ` is represented by the polynomials `1` and `X + C a`. -/
private noncomputable def singerFactor : Option k → k[X]
  | none => 1
  | some a => X + C a

private theorem singerFactor_monic (a : Option k) : (singerFactor a).Monic := by
  cases a with
  | none => exact monic_one
  | some a => exact monic_X_add_C a

private theorem singerFactor_natDegree_le (a : Option k) : (singerFactor a).natDegree ≤ 1 := by
  cases a <;> simp [singerFactor]

/-- The unordered pair of linear factors, including factors equal to one, is determined by
its product. -/
private theorem singerFactor_mul_eq_mul {a b c d : Option k}
    (h : singerFactor a * singerFactor b = singerFactor c * singerFactor d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  have hm (i j : Option k) := ((singerFactor_monic i).mul (singerFactor_monic j)).ne_zero
  have hroots := congrArg roots h
  rw [roots_mul (hm a b), roots_mul (hm c d)] at hroots
  have hcard := congrArg Multiset.card hroots
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [singerFactor, roots_X_add_C, Multiset.cons_eq_cons] at hroots hcard ⊢ <;>
    grind

/-- Evaluating products of two representatives at `θ` preserves their unordered factors
even when the evaluated products are compared up to a base-field scalar. -/
private theorem singerFactor_eq_of_aeval_mul [Finite k] (hθ : orderOf θ = n)
    {a b c d : Option k} {t : k}
    (h : aeval θ (singerFactor a) * aeval θ (singerFactor b) =
      algebraMap k L t * (aeval θ (singerFactor c) * aeval θ (singerFactor d))) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  let P := singerFactor a * singerFactor b
  let Q := singerFactor c * singerFactor d
  have hP : P.Monic := (singerFactor_monic a).mul (singerFactor_monic b)
  have hQ : Q.Monic := (singerFactor_monic c).mul (singerFactor_monic d)
  have hdeg (i j : Option k) : (singerFactor i * singerFactor j).natDegree ≤ 2 :=
    natDegree_mul_le.trans (Nat.add_le_add (singerFactor_natDegree_le i)
      (singerFactor_natDegree_le j))
  have hz : aeval θ (P - C t * Q) = 0 := by simp [P, Q, h]
  have hpq : P - C t * Q = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd (minpoly.dvd k θ hz) hne
    have hbound : (P - C t * Q).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (hdeg a b)
        ((natDegree_C_mul_le t Q).trans (hdeg c d)))
    rw [(singer_minpoly hθ).2] at hle
    omega
  have he := sub_eq_zero.mp hpq
  have ht : 1 = t := by
    simpa [hP.leadingCoeff, hQ.leadingCoeff, leadingCoeff_mul] using congrArg leadingCoeff he
  apply singerFactor_mul_eq_mul
  simpa [P, Q, ← ht] using he

/-- Raising the generator to the residue modulus gives an element of the base field. -/
private theorem singer_modulus_pow [Finite k] (hθ : orderOf θ = n) :
    ∃ t : k, θ ^ m = algebraMap k L t := by
  have hq : 1 < q := Finite.one_lt_card
  have : NeZero (q - 1) := ⟨by omega⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := kˣ)
  have horder : orderOf (algebraMap k L (u : k)) = q - 1 := by
    exact (orderOf_injective (algebraMap k L).toMonoidHom (algebraMap k L).injective _).trans
      (orderOf_units.trans ((orderOf_eq_card_of_forall_mem_zpowers hu).trans (Nat.card_units k)))
  have hone : (θ ^ m) ^ (q - 1) = 1 := by
    rw [← pow_mul, ← singer_order_factor k, ← hθ, pow_orderOf_eq_one]
  obtain ⟨i, -, hi⟩ := (IsPrimitiveRoot.iff_orderOf.2 horder).eq_pow_of_pow_eq_one hone
  exact ⟨(u : k) ^ i, hi.symm.trans (map_pow (algebraMap k L) _ _).symm⟩

/-- Two congruent exponents give powers proportional over the base field. -/
private theorem singer_pow_eq_mul [Finite k] (hθ : orderOf θ = n) {i j : ℕ}
    (hij : (i : ZMod m) = j) : ∃ t : k, θ ^ i = algebraMap k L t * θ ^ j := by
  obtain ⟨t, ht⟩ := singer_modulus_pow hθ
  have ht0 : t ≠ 0 := by
    intro hz
    exact pow_ne_zero m (singer_ne_zero hθ) (by simpa [hz] using ht)
  have hpow (a : ℕ) : θ ^ a = algebraMap k L (t ^ (a / m)) * θ ^ (a % m) := by
    calc
      θ ^ a = θ ^ (m * (a / m) + a % m) := by rw [add_comm, Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, ht, map_pow]
  refine ⟨t ^ (i / m) / t ^ (j / m), ?_⟩
  have hmod := (ZMod.natCast_eq_natCast_iff' i j m).1 hij
  rw [hpow i, hpow j, hmod, map_div₀, ← mul_assoc,
    div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap k L)).2 (pow_ne_zero _ ht0))]

/-- Every representative of the line has an exponent in the generator's period. -/
private theorem singerFactor_exists_pow [Finite k] (hθ : orderOf θ = n) (a : Option k) :
    ∃ i < n, θ ^ i = aeval θ (singerFactor a) := by
  have hn := singer_order_pos k
  cases a with
  | none => exact ⟨0, hn, by simp [singerFactor]⟩
  | some a =>
    obtain ⟨hint, hdeg⟩ := singer_minpoly hθ
    let F := k⟮θ⟯
    have : FiniteDimensional k F := IntermediateField.adjoin.finiteDimensional hint
    have : Finite F := Module.finite_of_finite k
    have : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = q ^ 3 := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k),
        IntermediateField.adjoin.finrank hint, hdeg]
    let x : F := IntermediateField.AdjoinSimple.gen k θ
    let y := x + algebraMap k F a
    have hy : F.val y = θ + algebraMap k L a := by
      simp only [y, map_add, AlgHom.commutes]
      simp only [x, IntermediateField.coe_val, IntermediateField.AdjoinSimple.coe_gen]
    have hy0 : y ≠ 0 := by
      intro hz
      have h : θ + algebraMap k L a = 0 := hy.symm.trans (by simp [hz])
      have hmem : θ ∈ (algebraMap k L).range :=
        ⟨-a, by simpa using (eq_neg_of_add_eq_zero_left h).symm⟩
      have := minpoly.natDegree_eq_one_iff.2 hmem
      omega
    have hp : (F.val y) ^ n = 1 := by
      rw [← map_pow, ← hcard, FiniteField.pow_card_sub_one_eq_one y hy0, map_one]
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i, hi, he⟩ := (IsPrimitiveRoot.iff_orderOf.2 hθ).eq_pow_of_pow_eq_one hp
    exact ⟨i, hi, by simpa [hy, singerFactor] using he⟩

/-- The residue of the exponent of the representative indexed by `a`. -/
private noncomputable def singerResidue [Finite k] (hθ : orderOf θ = n) (a : Option k) : ZMod m :=
  ((singerFactor_exists_pow hθ a).choose : ℕ)

private theorem singerResidue_spec [Finite k] (hθ : orderOf θ = n) (a : Option k) :
    ∃ i < n, θ ^ i = aeval θ (singerFactor a) ∧ singerResidue hθ a = (i : ZMod m) := by
  let hi := (singerFactor_exists_pow hθ a).choose_spec
  exact ⟨_, hi.1, hi.2, rfl⟩

/-- Any exponent of this representative determines the same residue. -/
private theorem singerResidue_eq [Finite k] (hθ : orderOf θ = n) {a : Option k} {i : ℕ}
    (hi : θ ^ i = aeval θ (singerFactor a)) : singerResidue hθ a = (i : ZMod m) := by
  obtain ⟨j, -, hj, hres⟩ := singerResidue_spec hθ a
  rw [hres]
  have he := hj.trans hi.symm
  have hn : m ∣ n := ⟨q - 1, singer_order_factor k⟩
  have hfin : IsOfFinOrder θ := orderOf_pos_iff.1 (hθ.symm ▸ singer_order_pos k)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2
    ((hfin.pow_eq_pow_iff_modEq.1 he).of_dvd (hθ.symm ▸ hn))

private theorem singerResidue_injective [Finite k] (hθ : orderOf θ = n) :
    Function.Injective (singerResidue hθ) := by
  intro a b hab
  obtain ⟨i, -, hi, hresA⟩ := singerResidue_spec hθ a
  obtain ⟨j, -, hj, hresB⟩ := singerResidue_spec hθ b
  rw [hresA, hresB] at hab
  obtain ⟨t, ht⟩ := singer_pow_eq_mul hθ hab
  rw [hi, hj] at ht
  have h := singerFactor_eq_of_aeval_mul hθ (b := none) (d := none) (by
    simpa [singerFactor] using ht)
  rcases h with ⟨h, -⟩ | ⟨ha, hb⟩
  · exact h
  · exact ha.trans hb

private theorem singerSet_eq_image [Fintype k] (hθ : orderOf θ = n) :
    singerSet k θ = univ.image (singerResidue hθ) := by
  classical
  have hzero : singerResidue hθ none = 0 := by
    simpa using singerResidue_eq hθ (a := none) (i := 0) (by simp [singerFactor])
  ext x
  simp only [mem_singerSet, mem_image, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i, -, ⟨a, ha⟩, rfl⟩)
    · exact ⟨none, hzero⟩
    · exact ⟨some a, singerResidue_eq hθ (by
        simpa [singerFactor] using (eq_sub_iff_add_eq.mp ha).symm.trans (add_comm _ _))⟩
  · rintro ⟨a, rfl⟩
    cases a with
    | none => exact .inl hzero
    | some a =>
      obtain ⟨i, hi, hp, hres⟩ := singerResidue_spec hθ (some a)
      have he : θ ^ i = θ + algebraMap k L a := by simpa [singerFactor] using hp
      exact .inr ⟨i, hi, ⟨a, by rw [he, add_sub_cancel_left]⟩, hres.symm⟩

/-- Singer's set has `q + 1` elements when `θ` has order `q³ - 1`. -/
theorem card_singerSet [Finite k] (hθ : orderOf θ = n) :
    (singerSet k θ).card = q + 1 := by
  classical
  have : Fintype k := Fintype.ofFinite k
  rw [singerSet_eq_image hθ, card_image_of_injective _ (singerResidue_injective hθ), card_univ,
    Fintype.card_option, Nat.card_eq_fintype_card]

/-- Singer's set is a Sidon set when `θ` has order `q³ - 1`. -/
theorem isSidon_singerSet [Finite k] (hθ : orderOf θ = n) :
    (singerSet k θ).IsSidon := by
  classical
  have : Fintype k := Fintype.ofFinite k
  rw [singerSet_eq_image hθ, isSidon_iff]
  simp only [forall_mem_image, mem_univ, true_implies]
  intro a b c d h
  obtain ⟨i, -, hi, ha⟩ := singerResidue_spec hθ a
  obtain ⟨j, -, hj, hb⟩ := singerResidue_spec hθ b
  obtain ⟨r, -, hr, hc⟩ := singerResidue_spec hθ c
  obtain ⟨s, -, hs, hd⟩ := singerResidue_spec hθ d
  obtain ⟨t, ht⟩ := singer_pow_eq_mul hθ (i := i + j) (j := r + s) (by
    simpa only [Nat.cast_add, ha, hb, hc, hd] using h)
  simp only [pow_add, hi, hj, hr, hs] at ht
  rcases singerFactor_eq_of_aeval_mul hθ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- For a generator of order `q³ - 1`, every nonzero residue modulo `q² + q + 1` is the
difference of a unique ordered pair from Singer's set. -/
theorem existsUnique_sub_mem_singerSet [Finite k] (hθ : orderOf θ = n)
    {g : ZMod m} (hg : g ≠ 0) : ∃! ab : ZMod m × ZMod m,
      ab.1 ∈ singerSet k θ ∧ ab.2 ∈ singerSet k θ ∧ ab.1 - ab.2 = g := by
  have : NeZero m := ⟨by omega⟩
  refine (isSidon_singerSet hθ).existsUnique_sub_of_card_mul_card_sub_one_eq ?_ hg
  rw [card_singerSet hθ, Nat.card_zmod]
  simp only [Nat.add_sub_cancel]
  ring

/-- For a generator of order `q³ - 1`, Singer's set has size `q + 1`, is Sidon and represents
each nonzero residue modulo `q² + q + 1` as a unique ordered difference. -/
theorem singerSet_spec [Finite k] (hθ : orderOf θ = n) :
    (singerSet k θ).card = q + 1 ∧ (singerSet k θ).IsSidon ∧
      ∀ g : ZMod m, g ≠ 0 → ∃! ab : ZMod m × ZMod m,
        ab.1 ∈ singerSet k θ ∧ ab.2 ∈ singerSet k θ ∧ ab.1 - ab.2 = g :=
  ⟨card_singerSet hθ, isSidon_singerSet hθ, fun _ hg => existsUnique_sub_mem_singerSet hθ hg⟩

variable (k) in
/-- **Singer's theorem.** For a finite field with `q` elements there is a Sidon set of size
`q + 1` in the residues modulo `q² + q + 1` that represents every nonzero residue as a unique
ordered difference. -/
theorem exists_perfect_difference_set [Finite k] :
    ∃ A : Finset (ZMod m), A.card = q + 1 ∧ A.IsSidon ∧
      ∀ g : ZMod m, g ≠ 0 → ∃! ab : ZMod m × ZMod m,
        ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 - ab.2 = g := by
  let ⟨p, hp⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let E := FiniteField.Extension k p 3
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hu_order : orderOf (u : E) = n := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units,
      FiniteField.natCard_extension]
  exact ⟨singerSet k (u : E), singerSet_spec hu_order⟩

end TauCeti
