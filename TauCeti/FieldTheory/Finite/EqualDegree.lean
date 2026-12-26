/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.RingTheory.Polynomial.Factors
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.ENat.BigOperators
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.RingTheory.AdjoinRoot.Card
import TauCeti.RingTheory.AdjoinRoot.Factors

/-!
# Equal-degree splitting for odd `q`

Let `K` be a finite field with an odd number `q` of elements. For `g ∈ K[X]` irreducible of degree
`d` and `a` not divisible by `g`, put `e = (q ^ d - 1) / 2`; then `g` divides exactly one of
`a ^ e - 1` and `a ^ e + 1`. This sign dichotomy is the splitting step of the equal-degree
factorization algorithm of Cantor and Zassenhaus: for `f` squarefree with all irreducible factors
of degree `d` and `a` coprime to `f`, the gcd of `a ^ e - 1` and `f` is the product of the factors
`g` with `g ∣ a ^ e - 1`, the sign pattern of `a`.

Residue classes modulo `f` are represented by the polynomials of degree less than `deg f`. By the
Chinese remainder theorem, those coprime to `f` correspond to the families of nonzero elements of
the fields `K[X] ⧸ (g)`, and in each field half of the nonzero elements `y` have `y ^ e = 1`. So
all `2 ^ r` sign patterns are equally frequent, where `r` is the number of irreducible factors of
`f`, and a proportion `1 - 2 ^ (1 - r)` of the coprime residues give a proper factor of `f`.

## Main results

* `Polynomial.Factors.isCoprime_iff_forall_not_dvd`, `Polynomial.Factors.gcd_eq_one_iff`: a
  polynomial is coprime to `f`, or has gcd `1` with `f`, exactly when no monic irreducible factor
  of `f` divides it.
* `Polynomial.Factors.dvd_iff_forall_dvd`, `Polynomial.Factors.gcd_eq_self_iff`: for `f`
  squarefree, `f` divides a polynomial exactly when all monic irreducible factors of `f` do; for
  `f` also monic, this says that the gcd of the polynomial with `f` is `f`.
* `Polynomial.xor_dvd_pow_sub_one_dvd_pow_add_one`: the sign dichotomy.
* `Polynomial.ncard_degree_lt_isCoprime`: for `f` squarefree, the number of residues coprime to
  `f` is `∏ (q ^ deg g - 1)` over the irreducible factors `g` of `f`.
* `Polynomial.ncard_signs_mul_two_pow`: equidistribution of the sign patterns.
* `Polynomial.ncard_proper_mul_two_pow`: the number of coprime residues that split a monic `f`
  properly.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, Lemma 14.7, p. 384, and Theorem 14.9, p. 385.
* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., Cambridge
  University Press, 2009, §20.4.2, pp. 535–536.
* B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
  `POLY/FactorizationAlgorithms/CantorZassenhaus.lean`: a prior Lean formalization of these
  statements, from which the proofs are adapted.
-/

public section

open UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K] {f : K[X]}

/-! ### Divisibility through the monic irreducible factors -/

namespace Factors

/-- A polynomial `x` is coprime to `f` exactly when no monic irreducible factor of `f` divides
`x`. -/
theorem isCoprime_iff_forall_not_dvd (x : K[X]) :
    IsCoprime x f ↔ ∀ p : f.Factors, ¬ (p : K[X]) ∣ x := by
  classical
  refine ⟨fun h p hp ↦ p.irreducible.not_isUnit (h.isUnit_of_dvd' hp p.dvd), fun h ↦ ?_⟩
  -- If `x = f = 0`, then the factor `X` of `f` divides `x`.
  refine isCoprime_of_irreducible_dvd (fun ⟨hx, hf⟩ ↦ h ⟨X, irreducible_X, monic_X, hf ▸ dvd_zero X⟩
    (by rw [hx]; exact dvd_zero X)) fun z hz hzx hzf ↦ ?_
  -- The normalization of an irreducible common divisor is a monic irreducible factor of `f`.
  refine h ⟨normalize z, (normalize_associated z).symm.irreducible hz, monic_normalize hz.ne_zero,
    normalize_dvd_iff.mpr hzf⟩ (normalize_dvd_iff.mpr hzx)

/-- The gcd of a polynomial `x` with `f` is `1` exactly when no monic irreducible factor of `f`
divides `x`. -/
theorem gcd_eq_one_iff [DecidableEq K] (x : K[X]) :
    gcd x f = 1 ↔ ∀ p : f.Factors, ¬ (p : K[X]) ∣ x := by
  rw [← normalize_gcd, normalize_eq_one, gcd_isUnit_iff, isCoprime_iff_forall_not_dvd]

/-- For `f` squarefree, `f` divides a polynomial `x` exactly when every monic irreducible factor of
`f` divides `x`. -/
theorem dvd_iff_forall_dvd (hsq : Squarefree f) (x : K[X]) :
    f ∣ x ↔ ∀ p : f.Factors, (p : K[X]) ∣ x := by
  refine ⟨fun h p ↦ p.dvd.trans h, fun h ↦ ?_⟩
  have := finite hsq.ne_zero
  let := Fintype.ofFinite f.Factors
  exact (associated_prod hsq).symm.dvd_iff_dvd_left.mpr
    (Finset.prod_dvd_of_coprime (fun p _ q _ hpq ↦ isCoprime hpq) fun p _ ↦ h p)

/-- For `f` monic and squarefree, the gcd of a polynomial `x` with `f` is `f` exactly when every
monic irreducible factor of `f` divides `x`. -/
theorem gcd_eq_self_iff [DecidableEq K] (hm : f.Monic) (hsq : Squarefree f) (x : K[X]) :
    gcd x f = f ↔ ∀ p : f.Factors, (p : K[X]) ∣ x := by
  rw [gcd_eq_right_iff _ _ hm.normalize_eq_self, dvd_iff_forall_dvd hsq]

end Factors

/-! ### The sign dichotomy -/

/-- **The sign dichotomy.** Let the number `q` of elements of `K` be odd, `g` irreducible of degree
`d` and `a` not divisible by `g`. Then `g` divides exactly one of `a ^ ((q ^ d - 1) / 2) - 1` and
`a ^ ((q ^ d - 1) / 2) + 1`. -/
theorem xor_dvd_pow_sub_one_dvd_pow_add_one (hq : Odd (Nat.card K)) {g a : K[X]}
    (hg : Irreducible g) (ha : ¬ g ∣ a) :
    Xor (g ∣ a ^ ((Nat.card K ^ g.natDegree - 1) / 2) - 1)
      (g ∣ a ^ ((Nat.card K ^ g.natDegree - 1) / 2) + 1) := by
  have := Nat.finite_of_card_ne_zero hq.pos.ne'
  have := Fact.mk hg
  have : Module.Finite K (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have := Module.finite_of_finite K (M := AdjoinRoot g)
  have hcard : Nat.card (AdjoinRoot g) = Nat.card K ^ g.natDegree := by
    rw [Nat.card_congr (AdjoinRoot.powerBasis hg.ne_zero).basis.equivFun.toEquiv, Nat.card_fun,
      Nat.card_fin, AdjoinRoot.powerBasis_dim]
  have hF : ringChar (AdjoinRoot g) ≠ 2 :=
    TauCeti.FiniteField.ringChar_ne_two_of_odd_card (hcard ▸ hq.pow)
  have hne : (1 : AdjoinRoot g) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hF).symm
  rw [← AdjoinRoot.mk_eq_zero] at ha
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.mk_eq_zero, map_sub, map_add, map_pow, map_one,
    sub_eq_zero, add_eq_zero_iff_eq_neg, ← hcard]
  by_cases h1 : AdjoinRoot.mk g a ^ ((Nat.card (AdjoinRoot g) - 1) / 2) = 1
  · exact Or.inl ⟨h1, fun h ↦ hne (h1.symm.trans h)⟩
  · exact Or.inr ⟨(TauCeti.FiniteField.pow_card_sub_one_div_two_eq_neg_one_iff hF).mpr ⟨ha, h1⟩, h1⟩

/-! ### Counting residues through the Chinese remainder theorem -/

/-- For `f` squarefree, reduction modulo the monic irreducible factors of `f` is a bijection from
the polynomials of degree less than `deg f` onto the product of the fields `K[X] ⧸ (p)`, so the
polynomials whose family of residues lies in a set `T` are as many as the elements of `T`. -/
private theorem ncard_degree_lt_mk_mem (hsq : Squarefree f)
    (T : Set (∀ p : f.Factors, AdjoinRoot (p : K[X]))) :
    {a : K[X] | a.degree < f.natDegree ∧
      (fun p : f.Factors ↦ AdjoinRoot.mk (p : K[X]) a) ∈ T}.ncard = T.ncard := by
  have hf := hsq.ne_zero
  have he (a : K[X]) : AdjoinRoot.equivPiFactors hf hsq (AdjoinRoot.mk f a) =
      fun p : f.Factors ↦ AdjoinRoot.mk (p : K[X]) a :=
    _root_.funext fun p ↦ AdjoinRoot.equivPiFactors_mk hf hsq a p
  have hbij : Set.BijOn (fun (a : K[X]) (p : f.Factors) ↦ AdjoinRoot.mk (p : K[X]) a)
      {a | a.degree < f.natDegree} Set.univ := by
    rw [← degree_eq_natDegree hf]
    refine ⟨Set.mapsTo_univ _ _, fun a ha b hb hab ↦ ?_, fun y _ ↦ ?_⟩
    · beta_reduce at hab
      rw [← he, ← he, (AdjoinRoot.equivPiFactors hf hsq).injective.eq_iff,
        AdjoinRoot.mk_eq_mk] at hab
      exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hab
        ((degree_sub_le a b).trans_lt (max_lt ha hb)))
    · -- The remainder modulo `f` of any preimage is the required representative.
      obtain ⟨c, hc⟩ := AdjoinRoot.mk_surjective ((AdjoinRoot.equivPiFactors hf hsq).symm y)
      refine ⟨c % f, degree_mod_lt c hf, ?_⟩
      beta_reduce
      rw [← he, AdjoinRoot.mk_eq_mk.mpr ⟨-(c / f), ?_⟩, hc, AlgEquiv.apply_symm_apply]
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      ring
  exact (hbij.subset_right (Set.subset_univ T)).ncard_eq

variable [DecidableEq K]

/-- **The number of coprime residues.** For `f` squarefree, the number of polynomials of degree less
than `deg f` that are coprime to `f` is `∏ (q ^ deg g - 1)` over the irreducible factors `g` of `f`,
where `q` is the number of elements of `K`. For infinite `K` both sides are `0` unless `f` is a
constant, when both are `1`. -/
theorem ncard_degree_lt_isCoprime (hsq : Squarefree f) :
    {a : K[X] | a.degree < f.natDegree ∧ IsCoprime a f}.ncard =
      ((normalizedFactors f).map fun g ↦ Nat.card K ^ g.natDegree - 1).prod := by
  have hf := hsq.ne_zero
  have := Factors.finite hf
  let := Fintype.ofFinite f.Factors
  have hset : {a : K[X] | a.degree < f.natDegree ∧ IsCoprime a f} =
      {a : K[X] | a.degree < f.natDegree ∧ (fun p : f.Factors ↦ AdjoinRoot.mk (p : K[X]) a) ∈
        Set.univ.pi fun p ↦ {y | y ≠ 0}} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Factors.isCoprime_iff_forall_not_dvd,
      Ne, AdjoinRoot.mk_eq_zero]
  rw [hset, ncard_degree_lt_mk_mem hsq, Set.ncard_def, Set.encard_pi_eq_prod_encard,
    ENat.toNat_prod, Factors.normalizedFactors_eq_map_univ_val hsq, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← Set.ncard_def, Function.comp_apply, ← AdjoinRoot.natCard_eq_pow_natDegree_of_monic p.monic,
    ← Nat.card_units, ← Nat.card_coe_set_eq]
  exact Nat.card_congr unitsEquivNeZero.symm

/-- **Equidistribution of the sign patterns.** Let the number `q` of elements of `K` be odd, `f`
squarefree with `r` irreducible factors, all of degree `d`, and `S` a set of polynomials. The
number of polynomials `a` of degree less than `deg f`, coprime to `f`, for which the irreducible
factors of `f` dividing `a ^ ((q ^ d - 1) / 2) - 1` are exactly those in `S`, multiplied by
`2 ^ r`, is `(q ^ d - 1) ^ r`. -/
theorem ncard_signs_mul_two_pow (hq : Odd (Nat.card K)) {d : ℕ} (hsq : Squarefree f)
    (hdeg : ∀ g ∈ normalizedFactors f, g.natDegree = d) (S : Set K[X]) :
    {a : K[X] | a.degree < f.natDegree ∧ IsCoprime a f ∧ ∀ g ∈ normalizedFactors f,
        (g ∣ a ^ ((Nat.card K ^ d - 1) / 2) - 1 ↔ g ∈ S)}.ncard *
      2 ^ (normalizedFactors f).card =
      (Nat.card K ^ d - 1) ^ (normalizedFactors f).card := by
  classical
  have hf := hsq.ne_zero
  have := Nat.finite_of_card_ne_zero hq.pos.ne'
  have := Factors.finite hf
  let := Fintype.ofFinite f.Factors
  set e := (Nat.card K ^ d - 1) / 2
  have hcard (p : f.Factors) : Nat.card (AdjoinRoot (p : K[X])) = Nat.card K ^ d := by
    rw [AdjoinRoot.natCard_eq_pow_natDegree_of_monic p.monic,
      hdeg _ ((Polynomial.mem_normalizedFactors_iff hf).mpr p.property)]
  have hfin (p : f.Factors) : Finite (AdjoinRoot (p : K[X])) := Module.finite_of_finite K
  have hodd : Nat.card K ^ d % 2 = 1 := Nat.odd_iff.mp hq.pow
  have hF (p : f.Factors) : ringChar (AdjoinRoot (p : K[X])) ≠ 2 :=
    TauCeti.FiniteField.ringChar_ne_two_of_odd_card ((hcard p).symm ▸ hq.pow)
  have he (p : f.Factors) : e = (Nat.card (AdjoinRoot (p : K[X])) - 1) / 2 := by rw [hcard]
  -- At each factor, the condition on the residue `y` prescribes the value `±1` of `y ^ e`.
  have key (p : f.Factors) (y : AdjoinRoot (p : K[X])) :
      (y ≠ 0 ∧ (y ^ e = 1 ↔ (p : K[X]) ∈ S)) ↔ y ^ e = if (p : K[X]) ∈ S then 1 else -1 := by
    rw [he p]
    by_cases hp : (p : K[X]) ∈ S
    · simp only [hp, iff_true, ite_true, and_iff_right_iff_imp]
      rintro h rfl
      have h1 := Finite.one_lt_card (α := AdjoinRoot (p : K[X]))
      rw [hcard] at h1
      rw [zero_pow (by rw [hcard]; omega)] at h
      exact zero_ne_one h
    · simp only [hp, iff_false, ite_false]
      exact (TauCeti.FiniteField.pow_card_sub_one_div_two_eq_neg_one_iff (hF p)).symm
  have hset : {a : K[X] | a.degree < f.natDegree ∧ IsCoprime a f ∧ ∀ g ∈ normalizedFactors f,
      (g ∣ a ^ e - 1 ↔ g ∈ S)} = {a : K[X] | a.degree < f.natDegree ∧
        (fun p : f.Factors ↦ AdjoinRoot.mk (p : K[X]) a) ∈
          Set.univ.pi fun p : f.Factors ↦ {y | y ^ e = if (p : K[X]) ∈ S then 1 else -1}} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Factors.isCoprime_iff_forall_not_dvd,
      Factors.normalizedFactors_eq_map_univ_val hsq, Multiset.forall_mem_map_iff, Finset.mem_val,
      Finset.mem_univ, true_implies, ← key, ← forall_and, ← AdjoinRoot.mk_eq_zero, map_sub,
      map_pow, map_one, sub_eq_zero, Ne]
  have hcount (p : f.Factors) :
      {y : AdjoinRoot (p : K[X]) | y ^ e = if (p : K[X]) ∈ S then 1 else -1}.ncard = e := by
    rw [he p]
    split_ifs
    · exact TauCeti.FiniteField.ncard_pow_eq_one ⟨2, by rw [hcard]; omega⟩
    · exact TauCeti.FiniteField.ncard_pow_card_sub_one_div_two_eq_neg_one (hF p)
  rw [hset, ncard_degree_lt_mk_mem hsq, Set.ncard_def, Set.encard_pi_eq_prod_encard,
    ENat.toNat_prod, Finset.prod_congr rfl fun p _ ↦ (Set.ncard_def _).symm.trans (hcount p),
    Finset.prod_const, Finset.card_univ, Factors.normalizedFactors_eq_map_univ_val hsq,
    Multiset.card_map, Finset.card_val, Finset.card_univ, ← mul_pow]
  congr 1
  omega

/-- **The number of proper splittings.** Let the number `q` of elements of `K` be odd and `f` monic
and squarefree with `r` irreducible factors, all of degree `d`. The number of polynomials `a` of
degree less than `deg f`, coprime to `f`, for which `gcd (a ^ ((q ^ d - 1) / 2) - 1) f` is neither
`1` nor `f`, multiplied by `2 ^ (r - 1)`, is `(2 ^ (r - 1) - 1) * (q ^ d - 1) ^ r`. So for `r ≥ 1`
these residues are a proportion `1 - 2 ^ (1 - r)` of the coprime residues; for `r ≤ 1` there are
none. -/
theorem ncard_proper_mul_two_pow (hq : Odd (Nat.card K)) {d : ℕ} (hm : f.Monic)
    (hsq : Squarefree f) (hdeg : ∀ g ∈ normalizedFactors f, g.natDegree = d) :
    {a : K[X] | a.degree < f.natDegree ∧ IsCoprime a f ∧
        gcd (a ^ ((Nat.card K ^ d - 1) / 2) - 1) f ≠ 1 ∧
        gcd (a ^ ((Nat.card K ^ d - 1) / 2) - 1) f ≠ f}.ncard *
      2 ^ ((normalizedFactors f).card - 1) =
      (2 ^ ((normalizedFactors f).card - 1) - 1) *
        (Nat.card K ^ d - 1) ^ (normalizedFactors f).card := by
  classical
  have hf := hsq.ne_zero
  have := Factors.finite hf
  let := Fintype.ofFinite f.Factors
  set e := (Nat.card K ^ d - 1) / 2
  set r := (normalizedFactors f).card
  set C := {a : K[X] | a.degree < f.natDegree ∧ IsCoprime a f}
  set A : Set K[X] → Set K[X] := fun S ↦ {a : K[X] | a.degree < f.natDegree ∧ IsCoprime a f ∧
    ∀ g ∈ normalizedFactors f, (g ∣ a ^ e - 1 ↔ g ∈ S)}
  have hset : {a : K[X] | a.degree < f.natDegree ∧ IsCoprime a f ∧ gcd (a ^ e - 1) f ≠ 1 ∧
      gcd (a ^ e - 1) f ≠ f} = C \ (A Set.univ ∪ A ∅) := by
    -- The gcd is `1` or `f` exactly for the sign patterns of no factor and of all factors.
    ext a
    simp only [C, A, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, ne_eq, Factors.gcd_eq_one_iff,
      Factors.gcd_eq_self_iff hm hsq, Factors.normalizedFactors_eq_map_univ_val hsq,
      Multiset.forall_mem_map_iff, Finset.mem_val, Finset.mem_univ, true_implies, Set.mem_univ,
      iff_true, Set.mem_empty_iff_false, iff_false]
    tauto
  have hC : C.ncard = (Nat.card K ^ d - 1) ^ r := by
    rw [ncard_degree_lt_isCoprime hsq, Multiset.map_congr rfl fun g hg ↦ by rw [hdeg g hg],
      Multiset.map_const', Multiset.prod_replicate]
  rcases eq_or_ne r 0 with hr | hr
  · -- Without irreducible factors every coprime residue has the empty sign pattern.
    have hnil : normalizedFactors f = 0 := Multiset.card_eq_zero.mp hr
    have hempty : C \ (A Set.univ ∪ A ∅) = ∅ := Set.sdiff_eq_empty.mpr fun a ha ↦
      Or.inr ⟨ha.1, ha.2, fun g hg ↦ absurd (hnil ▸ hg) (Multiset.notMem_zero g)⟩
    rw [hset, hempty, Set.ncard_empty, zero_mul, hr, Nat.zero_sub, pow_zero, Nat.sub_self, zero_mul]
  have hA (S : Set K[X]) : (A S).ncard * 2 ^ r = (Nat.card K ^ d - 1) ^ r :=
    ncard_signs_mul_two_pow hq hsq hdeg S
  have hCfin : C.Finite := by
    have := Nat.finite_of_card_ne_zero hq.pos.ne'
    have : Finite (degreeLT K f.natDegree) := .of_equiv _ (degreeLTEquiv K _).toEquiv.symm
    exact (degreeLT K f.natDegree : Set K[X]).toFinite.subset fun a ha ↦ mem_degreeLT.mpr ha.1
  have hsub (S : Set K[X]) : A S ⊆ C := fun a ha ↦ ⟨ha.1, ha.2.1⟩
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_one_of_ne_zero hr
  -- With a factor `g₀`, no residue has both the full and the empty sign pattern.
  obtain ⟨g₀, hg₀⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hr)
  have hdisj : Disjoint (A Set.univ) (A ∅) := Set.disjoint_left.mpr fun a h₁ h₀ ↦
    (h₀.2.2 g₀ hg₀).mp ((h₁.2.2 g₀ hg₀).mpr (Set.mem_univ g₀))
  have h0 : (A ∅).ncard = (A Set.univ).ncard :=
    Nat.eq_of_mul_eq_mul_right (by positivity) ((hA ∅).trans (hA _).symm)
  rw [hset, Set.ncard_sdiff (Set.union_subset (hsub _) (hsub _))
      ((hCfin.subset (hsub _)).union (hCfin.subset (hsub _))),
    Set.ncard_union_eq hdisj (hCfin.subset (hsub _)) (hCfin.subset (hsub _)), hC, h0,
    ← hA Set.univ, hs, Nat.add_sub_cancel, pow_succ]
  have hle : (A Set.univ).ncard + (A Set.univ).ncard ≤ (A Set.univ).ncard * (2 ^ s * 2) := by
    nlinarith [Nat.one_le_two_pow (n := s)]
  zify [Nat.one_le_two_pow (n := s), hle]
  ring

end Polynomial
