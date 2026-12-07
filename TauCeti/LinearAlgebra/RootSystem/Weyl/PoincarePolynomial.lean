/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Poincare
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Height
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Identity
import TauCeti.LinearAlgebra.RootSystem.DominantCone

/-!
# Macdonald's formula for the Poincaré polynomial of a Weyl group

Let `P` be a finite reduced crystallographic root system over a linearly ordered ring in which `2`
is invertible, with a base, Weyl group `W` and length function `ℓ`. This file proves
**Macdonald's product formula**

`∑_{w ∈ W} t^{ℓ(w)} = ∏_{α > 0} (1 - t^{ht(α) + 1}) / (1 - t^{ht(α)})`,

in the division-free form
`poincarePolynomial (weylCoxeterSystem P b) * ∏_{α>0} (1 - X^{ht α}) = ∏_{α>0} (1 - X^{ht α + 1})`
of polynomials over `ℤ` (`RootPairing.poincarePolynomial_weylCoxeterSystem_mul_prod_eq_prod`).

Together with the factorization `∑_w t^{ℓ(w)} = ∏ᵢ (1 + t + ⋯ + t^{dᵢ - 1})` through the degrees
`dᵢ` of the basic invariants, a separate theorem not proved here, it determines the number of
positive roots of each height: both sides are products of integer powers of the polynomials
`1 - t^k`, and such an expression is unique.

## The argument

It is Macdonald's. The first step is a lemma on the Weyl numerators
`N(λ) = ∑_w sgn(w) e^{w ⬝ λ}` of the weights `-∑_{α ∈ S} α`, `S` a set of positive roots:

* `N(-∑_{α ∈ S} α) = sgn(w) Δ` if `S` is the inversion set of `w`
  (`RootPairing.weylNumerator_neg_sum_inversionsFinset`), where `Δ = ∏_{α>0}(1 - e^{-α})` is
  the Weyl denominator;
* `N(-∑_{α ∈ S} α) = 0` if `S` is not an inversion set
  (`RootPairing.weylNumerator_neg_sum_eq_zero`).

The first is the Weyl denominator identity, since `-∑_{α ∈ S} α = w⁻¹ ⬝ 0`. For the second, the
vector `2(ρ - ∑_{α ∈ S} α)` is the sum of a set `T` of roots containing exactly one of `±β` for
every root `β`, namely the positive roots outside `S` and the negatives of those in `S`. The Weyl
group permutes such sets, and the sum of any such set `T` is `2ρ - 2 ∑_{β > 0, β ∉ T} β`. So the
whole dot orbit of `-∑_{α ∈ S} α` consists of weights `-∑_{α ∈ A} α`, `A` a set of positive roots.
Such a weight lies in the open chamber of the dot action only if it is `0`, because the only
antidominant member of the positive root cone is `0`; and the translate by `w` is `0` only when
`S` is the inversion set of `w`. The Weyl numerator is alternating, and an alternating element
vanishing on the open dot chamber is zero. (Macdonald reaches the same two facts through the
length of `ρ - ∑_{α ∈ S} α` for an invariant inner product; the half systems avoid the inner
product.)

Expanding the product then gives **Macdonald's identity**
`∑_w sgn(w) e^{w ⬝ 0} ∏_{α>0}(1 - t e^{-w α}) = (∑_w t^{ℓ(w)}) Δ`,
proved here after any ring homomorphism out of `ℤ[M]` and for any value of `t`
(`RootPairing.sum_weylSign_smul_map_mul_prod_eq`). For the product formula specialize `e^{x}` to
`q^{-ht(x)}` and `t` to `q`, where `ht` is the height functional
(`TauCeti.heightLinearMap`). For `w ≠ 1` some positive root `β` has `w β = -αᵢ` for a simple root
`αᵢ`, so the factor `1 - q · q^{-ht(αᵢ)}` of the term of `w` vanishes, and only the term of
`w = 1` survives.

## Main results

* `RootPairing.weylNumerator_neg_sum_inversionsFinset` and
  `RootPairing.weylNumerator_neg_sum_eq_zero`: the Weyl numerator of minus a sum of positive roots.
* `RootPairing.sum_weylSign_smul_map_mul_prod_eq`: Macdonald's identity.
* `RootPairing.poincarePolynomial_weylCoxeterSystem_mul_prod_eq_prod`: Macdonald's product formula
  for the Poincaré polynomial of the Weyl group.

## References

* I. G. Macdonald, *The Poincaré series of a Coxeter group*, Math. Ann. **199** (1972), 161–174,
  Theorem (2.4), Corollary (2.5) and the proof in §2, (2.8)–(2.14).
-/

public section

namespace RootPairing

open TauCeti AddMonoidAlgebra

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] (b : P.Base)

/-! ### Sums of half systems of roots -/

section HalfSystem

variable [CharZero R]

/-- If `p` holds for exactly one of `β`, `-β` for every root `β`, the roots satisfying `p` add up
to `2ρ - 2 ∑_{β > 0, ¬ p β} β`. -/
private lemma sum_root_filter_of_neg_iff [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j, p (P.reflectionPerm j j) ↔ ¬ p j) :
    ∑ j ∈ Finset.univ.filter p, P.root j =
      twoWeylVector P b - (2 : R) • ∑ j ∈ (posRootsFinset P b).filter (fun j ↦ ¬ p j),
        P.root j := by
  classical
  let := P.indexNeg
  have hinv := reflectionPerm_self_involutive P
  -- The negative roots satisfying `p` are the negatives of the positive roots failing it.
  have hneg : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ b.IsPos j), (if p j then P.root j else 0) =
      ∑ j ∈ posRootsFinset P b, (if p (-j) then P.root (-j) else 0) := by
    refine Finset.sum_equiv hinv.toPerm (fun j ↦ ?_) fun j _ ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_posRootsFinset, mem_posRoots,
        Function.Involutive.coe_toPerm, ← indexNeg_neg, RootPairing.Base.IsPos.neg_iff_not]
    · simp only [Function.Involutive.coe_toPerm, ← indexNeg_neg, neg_neg]
  have hpos : Finset.univ.filter (fun j ↦ b.IsPos j) = posRootsFinset P b := by
    ext j
    simp [mem_posRoots]
  calc ∑ j ∈ Finset.univ.filter p, P.root j
      = ∑ j ∈ Finset.univ.filter (fun j ↦ b.IsPos j), (if p j then P.root j else 0) +
          ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ b.IsPos j), (if p j then P.root j else 0) := by
        rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter]
    _ = ∑ j ∈ posRootsFinset P b,
          (P.root j - (2 : R) • if ¬ p j then P.root j else 0) := by
        rw [hpos, hneg, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpj := hp j
        rw [← indexNeg_neg] at hpj
        by_cases h : p j
        · have h' : ¬ p (-j) := fun h'' ↦ hpj.mp h'' h
          simp only [h, h', ↓reduceIte, not_true_eq_false, smul_zero, sub_zero, add_zero]
        · have h' : p (-j) := hpj.mpr h
          simp only [h, h', ↓reduceIte, not_false_eq_true, zero_add, root_neg_index]
          module
    _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_filter, twoWeylVector_def]

omit [Finite ι] [CharZero R] in
/-- A Weyl-group element carries the roots satisfying `p` onto those whose image under its
inverse satisfies `p`. -/
private lemma smul_sum_root_filter [Fintype ι] (w : P.weylGroup) (p : ι → Prop)
    [DecidablePred p] :
    w • ∑ j ∈ Finset.univ.filter p, P.root j =
      ∑ j ∈ Finset.univ.filter (fun j ↦ p (P.weylGroupToPerm w⁻¹ j)), P.root j := by
  rw [Finset.smul_sum]
  simp_rw [weylGroup_apply_root]
  refine Finset.sum_equiv (P.weylGroupToPerm w) (fun j ↦ ?_) fun j _ ↦ rfl
  simp [map_inv, Equiv.Perm.inv_def]

/-- The half system of roots made of the positive roots outside `S` and the negatives of the
positive roots in `S`. -/
private def halfSystem (S : Finset ι) (j : ι) : Prop :=
  (b.IsPos j ∧ j ∉ S) ∨ (¬ b.IsPos j ∧ P.reflectionPerm j j ∈ S)

omit [Finite ι] in
/-- The half system of `S` contains exactly one of `β`, `-β` for every root `β`. -/
private lemma halfSystem_reflectionPerm_self_iff (S : Finset ι) (j : ι) :
    halfSystem P b S (P.reflectionPerm j j) ↔ ¬ halfSystem P b S j := by
  let := P.indexNeg
  simp only [halfSystem, ← indexNeg_neg, neg_neg, RootPairing.Base.IsPos.neg_iff_not, not_not]
  by_cases hj : b.IsPos j <;> simp [hj]

open Classical in
/-- The positive roots outside the half system of `S` are the roots of `S`. -/
private lemma filter_not_halfSystem {S : Finset ι} (hS : S ⊆ posRootsFinset P b) :
    (posRootsFinset P b).filter (fun j ↦ ¬ halfSystem P b S j) = S := by
  ext j
  by_cases hj : b.IsPos j
  · simp [halfSystem, hj, mem_posRoots]
  · simp only [Finset.mem_filter, mem_posRootsFinset, mem_posRoots, hj, false_and, false_iff]
    exact fun hjS ↦ hj ((mem_posRoots P b j).mp ((mem_posRootsFinset P b j).mp (hS hjS)))

/-- If the half system of `S`, moved by `w`, contains every positive root, then `S` is the
inversion set of `w`. -/
private lemma eq_inversionsFinset_of_forall_halfSystem {S : Finset ι}
    (hS : S ⊆ posRootsFinset P b) (w : P.weylGroup)
    (hall : ∀ j, b.IsPos j → halfSystem P b S (P.weylGroupToPerm w⁻¹ j)) :
    S = inversionsFinset P b w := by
  let := P.indexNeg
  have hπ (j : ι) : P.weylGroupToPerm w⁻¹ (P.weylGroupToPerm w j) = j := by
    simp [map_inv, Equiv.Perm.inv_def]
  ext i
  rw [mem_inversionsFinset, mem_inversions]
  constructor
  · intro hi
    have hipos : b.IsPos i := (mem_posRoots P b i).mp ((mem_posRootsFinset P b i).mp (hS hi))
    refine ⟨hipos, fun hneg ↦ ?_⟩
    have := hall _ hneg
    simp only [hπ, halfSystem, hipos, true_and, not_true_eq_false, false_and, or_false] at this
    exact this hi
  · rintro ⟨hipos, hneg⟩
    have := hall _ ((RootPairing.Base.IsPos.neg_iff_not b _).mpr hneg)
    rw [← weylGroupToPerm_neg, hπ, indexNeg_neg, halfSystem_reflectionPerm_self_iff] at this
    simpa [halfSystem, hipos] using this

variable [Invertible (2 : R)]

open Classical in
/-- **A Weyl-group element carries `ρ` minus a sum of positive roots to `ρ` minus a sum of
positive roots**: `w (ρ - ∑_{α ∈ S} α) = ρ - ∑_{α ∈ A} α`, where `A` is the set of positive roots
outside the half system of `S` moved by `w`. -/
private lemma smul_weylVector_sub_sum_root (w : P.weylGroup) {S : Finset ι}
    (hS : S ⊆ posRootsFinset P b) :
    w • (weylVector P b - ∑ i ∈ S, P.root i) = weylVector P b - ∑ j ∈ (posRootsFinset P b).filter
      (fun j ↦ ¬ halfSystem P b S (P.weylGroupToPerm w⁻¹ j)), P.root j := by
  classical
  let := P.indexNeg
  have := Fintype.ofFinite ι
  have hp' (j : ι) : halfSystem P b S (P.weylGroupToPerm w⁻¹ (P.reflectionPerm j j)) ↔
      ¬ halfSystem P b S (P.weylGroupToPerm w⁻¹ j) := by
    rw [← indexNeg_neg, weylGroupToPerm_neg, indexNeg_neg, halfSystem_reflectionPerm_self_iff]
  have h := congrArg (w • ·) (sum_root_filter_of_neg_iff P b (halfSystem P b S)
    (halfSystem_reflectionPerm_self_iff P b S))
  simp only [filter_not_halfSystem P b hS] at h
  rw [smul_sum_root_filter, sum_root_filter_of_neg_iff P b _ hp'] at h
  have h2 : (2 : R) • (w • (weylVector P b - ∑ i ∈ S, P.root i)) =
      (2 : R) • (weylVector P b - ∑ j ∈ (posRootsFinset P b).filter
        (fun j ↦ ¬ halfSystem P b S (P.weylGroupToPerm w⁻¹ j)), P.root j) := by
    rw [← smul_comm w (2 : R), smul_sub (2 : R), two_smul_weylVector, ← h, smul_sub,
      two_smul_weylVector]
  simpa only [smul_smul, invOf_mul_self, one_smul] using congrArg (⅟(2 : R) • ·) h2

/-- Minus the sum of the inversion set of `w` is the dot translate `w⁻¹ ⬝ 0`. -/
private lemma dotAction_inv_zero (w : P.weylGroup) :
    dotAction P b w⁻¹ 0 = -∑ i ∈ inversionsFinset P b w, P.root i := by
  rw [dotAction_def, zero_add, smul_weylVector_sub_weylVector, inv_inv]

end HalfSystem

/-! ### The Weyl numerator of minus a sum of positive roots -/

section Numerator

variable [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
  [P.IsReduced]

/-- **The dot orbit of minus a sum of positive roots meets the open dot chamber only through the
elements inverting exactly that set.** -/
private lemma eq_inversionsFinset_of_dotAction_mem [P.IsRootSystem] (w : P.weylGroup)
    {S : Finset ι} (hS : S ⊆ posRootsFinset P b)
    (h : dotAction P b w (-∑ i ∈ S, P.root i) ∈ openDotDominantChamber P b) :
    S = inversionsFinset P b w := by
  classical
  set A := (posRootsFinset P b).filter
    (fun j ↦ ¬ halfSystem P b S (P.weylGroupToPerm w⁻¹ j))
  have hA : A ⊆ posRootsFinset P b := Finset.filter_subset _ _
  have hposA {i : ι} (hi : i ∈ A) : 0 < b.height i :=
    (mem_posRoots P b i).mp ((mem_posRootsFinset P b i).mp (hA hi))
  have hdot : dotAction P b w (-∑ i ∈ S, P.root i) = -∑ i ∈ A, P.root i := by
    rw [dotAction_def, neg_add_eq_sub, smul_weylVector_sub_sum_root P b w hS]
    abel
  rw [hdot] at h
  refine eq_inversionsFinset_of_forall_halfSystem P b hS w fun j hj ↦ ?_
  by_contra hcon
  have hjA : j ∈ A := Finset.mem_filter.mpr
    ⟨(mem_posRootsFinset P b j).mpr ((mem_posRoots P b j).mpr hj), hcon⟩
  suffices A = ∅ by simp [this] at hjA
  have hcone : ∑ i ∈ A, P.root i ∈ posRootCone P b :=
    AddSubmonoid.sum_mem _ fun i hi ↦
      root_mem_posRootCone_of_mem_posRoots P b ((mem_posRootsFinset P b i).mp (hA hi))
  -- Minus a member of the positive root cone in the open dot chamber is `0`.
  have hzero : ∑ i ∈ A, P.root i = 0 := by
    refine eq_zero_of_mem_posRootCone_of_forall_coroot'_nonpos b hcone fun i hi ↦ ?_
    obtain ⟨m, hm⟩ := exists_intCast_eq_coroot'_of_mem_posRootCone P b hcone i
    have hlt := (mem_openDotDominantChamber_iff_neg_one_lt_coroot' P b _).mp h i hi
    rw [map_neg, hm] at hlt
    rw [hm]
    have hm1 : m < 1 := by
      have : (m : R) < 1 := by linarith
      exact_mod_cast this
    exact_mod_cast (by omega : m ≤ 0)
  -- A set of positive roots with sum `0` is empty, since heights are positive.
  have hheight := sum_mul_height_eq_zero_of_sum_zsmul_root_eq_zero P b (s := A) (e := fun _ ↦ 1)
    (by simpa using hzero)
  simp only [one_mul] at hheight
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ (hposA hi).le] at hheight
  exact Finset.eq_empty_of_forall_notMem fun i hi ↦ (hposA hi).ne' (hheight i hi)

/-- A Weyl-group element is determined by its inversion set. -/
private lemma inversionsFinset_injective :
    Function.Injective fun w : P.weylGroup ↦ inversionsFinset P b w := by
  intro v w h
  have := P.flip_isReduced
  have hdot : dotAction P b v⁻¹ 0 = dotAction P b w⁻¹ 0 := by
    have h' : inversionsFinset P b v = inversionsFinset P b w := h
    rw [dotAction_inv_zero, dotAction_inv_zero, h']
  exact inv_injective ((dotAction_eq_dotAction_iff_of_mem_dominantChamber P b
    (zero_mem_dominantChamber P b) (zero_mem_dominantChamber P b)).mp hdot).2

variable [P.IsRootSystem] [Fintype P.weylGroup]

/-- **The Weyl numerator of minus the sum of an inversion set** is the Weyl denominator times the
sign: `N(-∑_{α > 0, w α < 0} α) = sgn(w) Δ`. -/
theorem weylNumerator_neg_sum_inversionsFinset (w : P.weylGroup) :
    weylNumerator P b (-∑ i ∈ inversionsFinset P b w, P.root i) =
      (weylSign P b w : ℤ) • weylDenominator P b := by
  rw [← dotAction_inv_zero, weylNumerator_dotAction, ← weylDenominator_eq_weylNumerator_zero,
    map_inv, Int.units_inv_eq_self]

/-- **The Weyl numerator of minus the sum of a set of positive roots vanishes unless that set is
an inversion set.** -/
theorem weylNumerator_neg_sum_eq_zero {S : Finset ι} (hS : S ⊆ posRootsFinset P b)
    (h : ∀ w : P.weylGroup, inversionsFinset P b w ≠ S) :
    weylNumerator P b (-∑ i ∈ S, P.root i) = 0 := by
  refine (isDotAlternating_weylNumerator P b _).eq_of_coeff_openDotDominantChamber_eq
    (Submodule.zero_mem _) fun x hx ↦ ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine coeff_weylNumerator_eq_zero P b fun w hw ↦ h w ?_
  exact (eq_inversionsFinset_of_dotAction_mem P b w hS (hw ▸ hx)).symm

end Numerator

/-! ### Macdonald's identity and the product formula -/

/-- The expansion `∏_{α>0}(1 - t e^{-w α}) = ∑_{S} (-t)^{|S|} e^{-w ∑_{α ∈ S} α}` over the sets of
positive roots, after a ring homomorphism. -/
private lemma prod_one_sub_mul_map_single [CharZero R] {A : Type*} [CommRing A]
    (φ : AddMonoidAlgebra ℤ M →+* A) (q : A) (w : P.weylGroup) :
    ∏ i ∈ posRootsFinset P b, (1 - q * φ (single (-(w • P.root i)) 1)) =
      ∑ S ∈ (posRootsFinset P b).powerset,
        (-q) ^ S.card * φ (single (-(w • ∑ i ∈ S, P.root i)) 1) := by
  classical
  simp_rw [sub_eq_neg_add (1 : A), ← neg_mul]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod,
    prod_single, Finset.prod_const_one, Finset.smul_sum, ← Finset.sum_neg_distrib]

section Macdonald

variable [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
  [P.IsReduced] [P.IsRootSystem]

/-- **Macdonald's identity**: for every ring homomorphism `φ` out of `ℤ[M]` and every `t`,

`∑_{w ∈ W} sgn(w) φ(e^{w ⬝ 0}) ∏_{α > 0} (1 - t φ(e^{-w α})) = (∑_{w ∈ W} t^{ℓ(w)}) φ(Δ)`,

where `ℓ` is the length of the Coxeter system of the Weyl group and `Δ` the Weyl denominator.
Dividing by `φ(Δ)` it reads `∑_w w(∏_{α>0} (1 - t e^{-α}) / (1 - e^{-α})) = ∑_w t^{ℓ(w)}`. -/
theorem sum_weylSign_smul_map_mul_prod_eq [Fintype P.weylGroup] {A : Type*} [CommRing A]
    (φ : AddMonoidAlgebra ℤ M →+* A) (q : A) :
    ∑ w : P.weylGroup, (weylSign P b w : ℤ) • (φ (single (dotAction P b w 0) 1) *
        ∏ i ∈ posRootsFinset P b, (1 - q * φ (single (-(w • P.root i)) 1))) =
      (∑ w : P.weylGroup, q ^ (weylCoxeterSystem P b).length w) * φ (weylDenominator P b) := by
  classical
  -- Expand the products and collect the Weyl numerators of the weights `-∑_{α ∈ S} α`.
  have hexpand : ∀ w : P.weylGroup, (weylSign P b w : ℤ) • (φ (single (dotAction P b w 0) 1) *
      ∏ i ∈ posRootsFinset P b, (1 - q * φ (single (-(w • P.root i)) 1))) =
        ∑ S ∈ (posRootsFinset P b).powerset, (-q) ^ S.card *
          φ (single (dotAction P b w (-∑ i ∈ S, P.root i)) (weylSign P b w : ℤ)) := by
    intro w
    rw [prod_one_sub_mul_map_single, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hdot : dotAction P b w 0 + -(w • ∑ i ∈ S, P.root i) =
        dotAction P b w (-∑ i ∈ S, P.root i) := by
      rw [dotAction_def, dotAction_def, zero_add, smul_add, smul_neg]
      abel
    rw [mul_left_comm, ← map_mul, single_mul_single, mul_one, ← mul_smul_comm, ← map_zsmul,
      smul_single, smul_eq_mul, mul_one, hdot]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← map_sum, ← weylNumerator_def]
  -- Only the inversion sets contribute.
  have hsub : Finset.univ.image (fun w ↦ inversionsFinset P b w) ⊆
      (posRootsFinset P b).powerset := by
    intro S hS
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powerset.mpr (inversionsFinset_subset_posRootsFinset P b w)
  have hzero : ∀ S ∈ (posRootsFinset P b).powerset,
      S ∉ Finset.univ.image (fun w ↦ inversionsFinset P b w) →
      (-q) ^ S.card * φ (weylNumerator P b (-∑ i ∈ S, P.root i)) = 0 := by
    intro S hS hS'
    rw [weylNumerator_neg_sum_eq_zero P b (Finset.mem_powerset.mp hS)
      fun w hw ↦ hS' (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩), map_zero, mul_zero]
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (g := fun w ↦ inversionsFinset P b w)
      (inversionsFinset_injective P b).injOn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [weylNumerator_neg_sum_inversionsFinset, map_zsmul, weylSign_apply,
    length_weylCoxeterSystem_eq, card_inversionsFinset, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc,
    ← mul_pow, neg_mul_neg, mul_one]

/-- **Macdonald's product formula** for the Poincaré polynomial of a Weyl group: with `ht` the
height relative to the base,

`(∑_{w ∈ W} X^{ℓ(w)}) ∏_{α > 0} (1 - X^{ht α}) = ∏_{α > 0} (1 - X^{ht α + 1})`,

that is, `∑_w X^{ℓ(w)} = ∏_{α>0} (1 - X^{ht α + 1}) / (1 - X^{ht α})`. The Weyl group is finite
by `RootPairing.finite_weylGroup_of_base`. -/
theorem poincarePolynomial_weylCoxeterSystem_mul_prod_eq_prod :
    letI := P.finite_weylGroup_of_base b
    poincarePolynomial (weylCoxeterSystem P b) *
        ∏ i ∈ posRootsFinset P b, (1 - Polynomial.X ^ (b.height i).toNat) =
      ∏ i ∈ posRootsFinset P b, (1 - Polynomial.X ^ ((b.height i).toNat + 1)) := by
  classical
  have := P.finite_weylGroup_of_base b
  have := Fintype.ofFinite P.weylGroup
  let := P.indexNeg
  -- Specialize `e^x ↦ q^{-ht x}` and `t ↦ q`, with `q = e^1` in `ℤ[R]`. Polynomials over `ℤ` are
  -- `ℤ[ℕ]`, which embeds in `ℤ[R]`.
  let φ : AddMonoidAlgebra ℤ M →+* AddMonoidAlgebra ℤ R :=
    mapDomainRingHom ℤ (-(heightLinearMap P b).toAddMonoidHom)
  let ψ : Polynomial ℤ →+* AddMonoidAlgebra ℤ R := mapDomainRingHom ℤ (Nat.castAddMonoidHom R)
  have hφ (x : M) : φ (single x 1) = single (-heightLinearMap P b x) 1 := by
    simp [φ]
  have hψ (n : ℕ) : ψ (1 - Polynomial.X ^ n) = 1 - single (n : R) 1 := by
    rw [map_sub, map_one, map_pow, Polynomial.X_eq_single]
    simp [ψ, single_pow]
  have hht (i : ι) (hi : i ∈ posRootsFinset P b) :
      heightLinearMap P b (P.root i) = ((b.height i).toNat : R) := by
    have hpos : 0 < b.height i := (mem_posRoots P b i).mp ((mem_posRootsFinset P b i).mp hi)
    rw [heightLinearMap_root, ← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
  have key := sum_weylSign_smul_map_mul_prod_eq P b φ (single (1 : R) 1)
  -- Every term but that of the identity has a vanishing factor.
  rw [Finset.sum_eq_single (1 : P.weylGroup) (fun w _ hw ↦ ?_) (by simp)] at key
  · -- `ψ` is `mapDomain` along the injective cast `ℕ → R`.
    have hψinj : Function.Injective ψ := mapDomain_injective (Nat.cast_injective (R := R))
    refine hψinj ?_
    have hW : ψ (poincarePolynomial (weylCoxeterSystem P b)) =
        ∑ w : P.weylGroup, single (1 : R) 1 ^ (weylCoxeterSystem P b).length w := by
      rw [poincarePolynomial_eq_sum, map_sum]
      simp [ψ, Polynomial.X_eq_single]
    rw [map_mul, map_prod, map_prod, hW]
    simp only [map_one, Units.val_one, one_smul, dotAction_one, hφ, ← one_def, one_mul,
      weylDenominator_def, map_prod, map_sub, map_neg, neg_neg, single_mul_single, mul_one] at key
    rw [Finset.prod_congr rfl fun i hi ↦ by rw [hψ, ← hht i hi]]
    rw [← key]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hψ, Nat.cast_add, Nat.cast_one, hht i hi, add_comm]
  · -- `w⁻¹` inverts a simple root `αᵢ`, and then `β = -w⁻¹ αᵢ` is positive with `w β = -αᵢ`.
    obtain ⟨i, hi, hinv⟩ :=
      exists_mem_support_mem_inversions_of_ne_one (P := P) (b := b) (inv_ne_one.mpr hw)
    rw [mem_inversions] at hinv
    refine smul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.prod_eq_zero
      (i := -P.weylGroupToPerm w⁻¹ i) ?_ ?_))
    · rw [mem_posRootsFinset, mem_posRoots, RootPairing.Base.IsPos.neg_iff_not]
      exact hinv.2
    · rw [root_neg_index, ← weylGroup_apply_root, smul_neg, smul_inv_smul, neg_neg, hφ,
        single_mul_single, mul_one, heightLinearMap_root, b.height_one_of_mem_support hi,
        Int.cast_one, add_neg_cancel, ← one_def, sub_self]

end Macdonald

end RootPairing
