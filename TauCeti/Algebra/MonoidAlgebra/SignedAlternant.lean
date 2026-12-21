/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.GroupTheory.Perm.FiberSubgroup
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Torsion
import TauCeti.Algebra.Order.Rearrangement
import TauCeti.Order.Monotone.Basic

/-!
# Signed Laurent alternants

For a labelling `ε : ι → S` (e.g. a sign vector) and an exponent `κ : ι → A` (typically
`A = ℤ`), the signed alternant is the Laurent polynomial `∑ sgn(w) x ^ (κ ∘ w)` in
`AddMonoidAlgebra R (ι → A)`, summed over the permutations `w ∈ fiberSubgroup ε` preserving `ε`.

This differs from `TauCeti.alternant`, the determinant `det (X_i ^ α_j)` in `MvPolynomial` with
natural exponents and all permutations, and from `TauCeti.weylNumerator`, the alternating sum over
the Weyl group of an abstract root pairing. Here the group is the stabiliser of `ε` in the
symmetric group (the Weyl group of `U(p) × U(q)` inside that of `U(p+q)`).

## Main definitions

* `TauCeti.signedAlternant R ε κ`: the signed alternant `∑_{w ∈ fiberSubgroup ε} sgn(w) x^(κ ∘ w)`.
* `TauCeti.IsWeylAntisymm ε t`: `t (γ ∘ w) = sgn(w) t γ` for all `w ∈ fiberSubgroup ε`.

## Main results

* `TauCeti.coeff_signedAlternant`: the coefficient at `γ` is the sum of `sgn(w)` over the
  `w ∈ fiberSubgroup ε` with `κ ∘ w = γ`; if `i ↦ (ε i, κ i)` is injective, it is `1` at `κ`.
* `TauCeti.coeff_signedAlternant_of_forall_lt_imp_lt`: if `l` is injective on each label and `κ`
  and `κ'` are strictly increasing in `l` on each label, the coefficient of the signed alternant of
  `κ` at `κ'` is `1` if `κ' = κ`, and `0` otherwise.
* `TauCeti.exists_of_coeff_signedAlternant_ne_zero`: the exponents of the signed alternant of
  `κ` are contained in the orbit `{κ ∘ w | w ∈ fiberSubgroup ε}`.
* `TauCeti.signedAlternant_comp_perm`, `TauCeti.isWeylAntisymm_signedAlternant`,
  `TauCeti.signedAlternant_eq_zero`: reindexing by `w ∈ fiberSubgroup ε` multiplies by `sgn(w)`,
  the coefficients are antisymmetric, and it vanishes if two indices share label and exponent.
* `TauCeti.IsWeylAntisymm.apply_eq_zero`: an antisymmetric function vanishes at an exponent with
  the same value at two indices that share their label.
* `TauCeti.eq_smul_of_coeff_eq_on`: antisymmetric Laurent polynomials whose exponents all have
  conjugates in a set `L` and that agree on `L` up to a scalar are proportional.
* `TauCeti.sum_sign_smul_mapDomain_signedAlternant`: antisymmetrising a signed alternant over all
  permutations gives the full alternant scaled by `Nat.card (fiberSubgroup ε)`.
* `TauCeti.coeff_mul_signedAlternant_eq_of_level_le`: for `o` strictly antivariant with `κ` and
  a gap `h` across distinct labels of `ε`, products with the full and signed alternants agree on
  low-level coefficients.

## References

* grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC): `New.Orbital.alternant`,
  `New.Orbital.IsWeylAntisymm`, `alternant_apply`, `isWeylAntisymm_alternant` in
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean and
  `sum_sign_mul_eval_alternant`, `coeff_mul_alternant_of_level_le`, `coeff_alternant_self`,
  `eq_smul_of_coeff_eq_of_level_le` in
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Character/FormalDegree.lean.
* `TauCeti.coeff_signedAlternant_of_forall_lt_imp_lt` is adapted from
  `New.Orbital.alternant_coeff_of_isKDominant` in
  `src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC; descended from grh-lean), where the labels are signs, `l` is
  integral and injective, and the coefficients are complex.
-/

public section

namespace TauCeti

open AddMonoidAlgebra Equiv Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S A : Type*}

/-- A function `t` on `A^ι` is **Weyl antisymmetric** for the labelling `ε` if
`t (γ ∘ w) = sgn(w) t γ` for every permutation `w` in `fiberSubgroup ε`. -/
def IsWeylAntisymm {R : Type*} [Mul R] [IntCast R] (ε : ι → S) (t : (ι → A) → R) : Prop :=
  ∀ w ∈ fiberSubgroup ε, ∀ γ : ι → A, t (γ ∘ w) = (Perm.sign w : ℤ) * t γ

theorem isWeylAntisymm_iff {R : Type*} [Mul R] [IntCast R] {ε : ι → S} {t : (ι → A) → R} :
    IsWeylAntisymm ε t ↔ ∀ w ∈ fiberSubgroup ε, ∀ γ, t (γ ∘ w) = (Perm.sign w : ℤ) * t γ :=
  Iff.rfl

theorem IsWeylAntisymm.apply {R : Type*} [Mul R] [IntCast R] {ε : ι → S} {t : (ι → A) → R}
    (ht : IsWeylAntisymm ε t) {w : Perm ι} (hw : w ∈ fiberSubgroup ε) (γ : ι → A) :
    t (γ ∘ w) = (Perm.sign w : ℤ) * t γ :=
  ht w hw γ

/-- A Weyl antisymmetric function vanishes at an exponent that takes the same value at two indices
with the same label. -/
theorem IsWeylAntisymm.apply_eq_zero {R : Type*} [Ring R] [HasUniqueDiv R] {ε : ι → S}
    {t : (ι → A) → R} (ht : IsWeylAntisymm ε t) {γ : ι → A} {i j : ι} (hij : i ≠ j)
    (hε : ε i = ε j) (hγ : γ i = γ j) : t γ = 0 := by
  have h := ht.apply (swap_mem_fiberSubgroup hε) γ
  rw [show γ ∘ swap i j = γ from funext (apply_swap_eq_self hγ), Perm.sign_swap hij] at h
  exact self_eq_neg.1 (by simpa using h)

section Ring

variable (R : Type*) [Ring R]

open Classical in
/-- The **signed alternant** `∑ sgn(w) x ^ (κ ∘ w)` of `κ : ι → A`, summed over the permutations
`w` in `fiberSubgroup ε`, the stabiliser of the labelling `ε` in `Perm ι`. -/
noncomputable def signedAlternant (ε : ι → S) (κ : ι → A) : AddMonoidAlgebra R (ι → A) :=
  ∑ w ∈ univ.filter (· ∈ fiberSubgroup ε), single (κ ∘ w) ((Perm.sign w : ℤ) : R)

variable {R}

open Classical in
theorem signedAlternant_def (ε : ι → S) (κ : ι → A) :
    signedAlternant R ε κ =
      ∑ w ∈ univ.filter (· ∈ fiberSubgroup ε), single (κ ∘ w) ((Perm.sign w : ℤ) : R) :=
  (rfl)

/-- For a constant labelling the signed alternant is the full alternant. -/
theorem signedAlternant_const (s : S) (κ : ι → A) :
    signedAlternant R (fun _ ↦ s) κ = ∑ w : Perm ι, single (κ ∘ w) ((Perm.sign w : ℤ) : R) := by
  simp [signedAlternant]

open Classical in
/-- The coefficient of `x ^ γ` in the signed alternant of `κ` is the sum of the signs of the
permutations `w ∈ fiberSubgroup ε` with `κ ∘ w = γ`. -/
theorem coeff_signedAlternant (ε : ι → S) (κ γ : ι → A) :
    (signedAlternant R ε κ).coeff γ =
      ∑ w ∈ univ.filter fun w ↦ w ∈ fiberSubgroup ε ∧ κ ∘ w = γ, ((Perm.sign w : ℤ) : R) := by
  rw [signedAlternant, coeff_sum, sum_apply, sum_filter, sum_filter]
  refine sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> simp_all [coeff_single]

/-- If `i ↦ (ε i, κ i)` is injective, the coefficient of `x ^ κ` in the alternant of `κ` is `1`. -/
@[simp]
theorem coeff_signedAlternant_self {ε : ι → S} {κ : ι → A} (hεκ : Injective fun i ↦ (ε i, κ i)) :
    (signedAlternant R ε κ).coeff κ = 1 := by
  classical
  rw [coeff_signedAlternant, sum_eq_single_of_mem 1 (by simp) fun w hw hne ↦ absurd (Perm.ext
    fun a ↦ hεκ (Prod.ext (mem_fiberSubgroup.1 (mem_filter.1 hw).2.1 a)
    (congrFun (mem_filter.1 hw).2.2 a))) hne]
  simp

/-- If the coefficient of `x ^ γ` in the signed alternant of `κ` is nonzero, then `γ = κ ∘ w` for
some `w ∈ fiberSubgroup ε`. -/
theorem exists_of_coeff_signedAlternant_ne_zero {ε : ι → S} {κ γ : ι → A}
    (h : (signedAlternant R ε κ).coeff γ ≠ 0) : ∃ w ∈ fiberSubgroup ε, κ ∘ w = γ := by
  classical
  obtain ⟨w, hw, -⟩ := exists_ne_zero_of_sum_ne_zero (by rwa [coeff_signedAlternant] at h)
  exact ⟨w, (mem_filter.1 hw).2⟩

/-- **Coefficients at strictly dominant exponents.** Let `l` be injective on each label. If `κ` and
`κ'` are strictly increasing in `l` on each label, the coefficient of the signed alternant of `κ` at
`κ'` is `1` if `κ' = κ`, and `0` otherwise. -/
theorem coeff_signedAlternant_of_forall_lt_imp_lt {α : Type*} [LinearOrder α] [Preorder A]
    {ε : ι → S} {l : ι → α} (hl : Injective fun a ↦ (ε a, l a)) {κ κ' : ι → A}
    (hκ : ∀ a b, ε a = ε b → l a < l b → κ a < κ b)
    (hκ' : ∀ a b, ε a = ε b → l a < l b → κ' a < κ' b) [Decidable (κ' = κ)] :
    (signedAlternant R ε κ).coeff κ' = if κ' = κ then 1 else 0 := by
  split_ifs with h
  · rw [h, coeff_signedAlternant_self (hl.prodMk_of_forall_lt_imp_lt hκ)]
  by_contra hne
  obtain ⟨w, hw, rfl⟩ := exists_of_coeff_signedAlternant_ne_zero hne
  have hεw := mem_fiberSubgroup.1 hw
  -- Let `i` be a moved index with the largest `l`, and `w j = i`. Both `w i` and `j` are moved.
  obtain ⟨i, hi, hmax⟩ := w.supportFinset.exists_max_image l
    (nonempty_of_ne_empty fun h1 ↦ h (by rw [Perm.supportFinset_eq_empty_iff.1 h1]; simp))
  obtain ⟨j, rfl⟩ := w.surjective i
  have hj : w j ≠ j := fun hj ↦ Perm.mem_supportFinset_iff.1 hi (congrArg w hj)
  have hlt {a : ι} (ha : a ∈ w.supportFinset) (hε : ε a = ε (w j)) (hne : a ≠ w j) :
      l a < l (w j) :=
    (hmax a ha).lt_of_ne fun h ↦ hne (hl (Prod.ext hε h))
  have h1 : κ (w (w j)) < κ (w j) :=
    hκ _ _ (hεw _)
      (hlt (Perm.apply_mem_supportFinset.2 hi) (hεw _) (Perm.mem_supportFinset_iff.1 hi))
  have h2 : κ (w j) < κ (w (w j)) :=
    hκ' _ _ (hεw j).symm (hlt (Perm.mem_supportFinset_iff.2 hj) (hεw j).symm hj.symm)
  exact h1.asymm h2

/-- Reindexing `κ` by `w ∈ fiberSubgroup ε` multiplies the signed alternant by `sgn(w)`. -/
@[simp]
theorem signedAlternant_comp_perm {ε : ι → S} {w : Perm ι} (hw : w ∈ fiberSubgroup ε)
    (κ : ι → A) :
    signedAlternant R ε (κ ∘ w) = ((Perm.sign w : ℤ) : R) • signedAlternant R ε κ := by
  classical
  rw [signedAlternant_def, signedAlternant_def, smul_sum]
  refine sum_equiv (Equiv.mulLeft w) (fun u ↦ ?_) fun u _ ↦ ?_
  · simp only [mem_filter_univ, Equiv.coe_mulLeft, (fiberSubgroup ε).mul_mem_cancel_left hw]
  · simp [smul_single, Perm.sign_mul, ← mul_assoc, ← Int.cast_mul, Perm.coe_mul, comp_assoc]

/-- If two indices share their label and exponent, the signed alternant vanishes. -/
theorem signedAlternant_eq_zero {ε : ι → S} {κ : ι → A} {i j : ι} (hij : i ≠ j)
    (hε : ε i = ε j) (hκ : κ i = κ j) : signedAlternant R ε κ = 0 := by
  classical
  refine sum_involution (fun u _ ↦ swap i j * u) (fun u _ ↦ ?_) (fun u _ _ h ↦ ?_)
    (fun u hu ↦ by simpa using mul_mem (swap_mem_fiberSubgroup hε) (mem_filter.1 hu).2)
    (fun u _ ↦ swap_mul_self_mul i j u)
  · have hκs : κ ∘ swap i j = κ := funext fun x ↦ by
      simp only [comp_apply, swap_apply_def]; split_ifs <;> simp_all
    rw [Perm.coe_mul, ← comp_assoc, hκs, ← single_add, Perm.sign_mul, Perm.sign_swap hij]
    simp
  · exact hij (by simpa [swap_eq_one_iff] using h)

/-- The product of a Weyl antisymmetric `P` with a `Q` whose coefficients are invariant under
`fiberSubgroup ε` is Weyl antisymmetric. -/
theorem IsWeylAntisymm.mul_left [AddMonoid A] {ε : ι → S} {P Q : AddMonoidAlgebra R (ι → A)}
    (hP : IsWeylAntisymm ε P.coeff)
    (hQ : ∀ w ∈ fiberSubgroup ε, ∀ γ : ι → A, Q.coeff (γ ∘ w) = Q.coeff γ) :
    IsWeylAntisymm ε (Q * P).coeff := by
  intro w hw γ
  let e : (ι → A) ≃+ (ι → A) :=
    { toFun := (· ∘ w.symm), invFun := (· ∘ w), left_inv := fun _ ↦ by simp [comp_assoc],
      right_inv := fun _ ↦ by simp [comp_assoc], map_add' := fun _ _ ↦ rfl }
  have key (F : AddMonoidAlgebra R (ι → A)) (δ : ι → A) :
      (mapDomainRingEquiv R e F).coeff δ = F.coeff (δ ∘ w) := by
    rw [coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]; rfl
  have hQ' : mapDomainRingEquiv R e Q = Q := by ext δ; rw [key, hQ w hw]
  have hP' : mapDomainRingEquiv R e P = (Perm.sign w : ℤ) • P := by
    ext δ; rw [key, hP w hw, coeff_smul_apply, zsmul_eq_mul]
  rw [← key, map_mul, hQ', hP', mul_smul_comm, coeff_smul_apply, zsmul_eq_mul]

/-- The coefficients of a signed alternant are Weyl antisymmetric. -/
@[simp]
theorem isWeylAntisymm_signedAlternant (ε : ι → S) (κ : ι → A) :
    IsWeylAntisymm ε (signedAlternant R ε κ).coeff := by
  classical
  intro w hw γ
  rw [coeff_signedAlternant, coeff_signedAlternant, mul_sum]
  refine (sum_equiv (Equiv.mulRight w) (fun u ↦ ?_) fun u _ ↦ ?_).symm
  · simp only [mem_filter_univ, Equiv.coe_mulRight, Perm.coe_mul, ← comp_assoc,
      w.surjective.injective_comp_right.eq_iff, (fiberSubgroup ε).mul_mem_cancel_right hw]
  · simp [Perm.sign_mul, mul_comm]

end Ring

/-- Let `P` and `Q` be Weyl antisymmetric, and let each of their exponents have a conjugate in
the set `L`. If `P` and `c • Q` agree at every exponent in `L`, they are equal. -/
theorem eq_smul_of_coeff_eq_on {R : Type*} [Ring R] {ε : ι → S} {L : Set (ι → A)} {c : R}
    {P Q : AddMonoidAlgebra R (ι → A)} (hP : IsWeylAntisymm ε P.coeff)
    (hQ : IsWeylAntisymm ε Q.coeff)
    (hP_low : ∀ γ : ι → A, P.coeff γ ≠ 0 → ∃ w ∈ fiberSubgroup ε, γ ∘ w ∈ L)
    (hQ_low : ∀ γ : ι → A, Q.coeff γ ≠ 0 → ∃ w ∈ fiberSubgroup ε, γ ∘ w ∈ L)
    (h_low : ∀ γ ∈ L, P.coeff γ = c * Q.coeff γ) : P = c • Q := by
  ext γ
  by_contra ne
  obtain ⟨w, hw, low_w⟩ := (em (P.coeff γ = 0)).elim
    (fun P_γ ↦ hQ_low γ fun Q_γ ↦ ne (by simp [P_γ, Q_γ])) (hP_low γ)
  have conj_eq : (Perm.sign w : ℤ) * P.coeff γ = c * ((Perm.sign w : ℤ) * Q.coeff γ) := by
    rw [← hP w hw γ, ← hQ w hw γ, h_low _ low_w]
  have hsq : ((Perm.sign w : ℤ) : R) * (Perm.sign w : ℤ) = 1 := by simp [← Int.cast_mul]
  apply ne
  simpa [(Int.cast_commute _ c).left_comm, ← mul_assoc, hsq] using
    congrArg ((Perm.sign w : ℤ) * · : R → R) conj_eq

/-- Antisymmetrising a signed alternant over all permutations yields the full alternant scaled by
the cardinality of `fiberSubgroup ε`.

Adapted from `New.Orbital.sum_sign_mul_eval_alternant` in
`grh/src/Lib/DiscreteSeries/Character/FormalDegree.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem sum_sign_smul_mapDomain_signedAlternant {R : Type*} [Ring R] (ε : ι → S) (κ : ι → A) :
    ∑ τ : Perm ι, (Perm.sign τ : ℤ) • mapDomain (· ∘ τ) (signedAlternant R ε κ) =
      Nat.card (fiberSubgroup ε) • signedAlternant R (fun _ ↦ ()) κ := by
  classical
  rw [signedAlternant_def, signedAlternant_const]
  calc ∑ τ : Perm ι, (Perm.sign τ : ℤ) • mapDomain (· ∘ τ)
        (∑ w ∈ univ.filter (· ∈ fiberSubgroup ε), single (κ ∘ w) ((Perm.sign w : ℤ) : R))
      = ∑ w ∈ univ.filter (· ∈ fiberSubgroup ε),
          ∑ τ : Perm ι, single (κ ∘ (w * τ)) ((Perm.sign (w * τ) : ℤ) : R) := by
          have hsum (τ : Perm ι) :
              mapDomain (· ∘ τ)
                (∑ w ∈ univ.filter (· ∈ fiberSubgroup ε), single (κ ∘ w) ((Perm.sign w : ℤ) : R)) =
                ∑ w ∈ univ.filter (· ∈ fiberSubgroup ε),
                  single (κ ∘ (w * τ)) ((Perm.sign w : ℤ) : R) := by
            let f : AddMonoidAlgebra R (ι → A) →+ AddMonoidAlgebra R (ι → A) :=
              AddMonoidHom.mk' (mapDomain (· ∘ τ)) (mapDomain_add (· ∘ τ))
            simpa only [f, AddMonoidHom.mk'_apply, mapDomain_single, Perm.coe_mul, comp_assoc] using
              map_sum f (fun w : Perm ι ↦ single (κ ∘ w) ((Perm.sign w : ℤ) : R)) _
          have hstep (τ : Perm ι) :
              (Perm.sign τ : ℤ) • mapDomain (· ∘ τ)
                (∑ w ∈ univ.filter (· ∈ fiberSubgroup ε), single (κ ∘ w) ((Perm.sign w : ℤ) : R)) =
                ∑ w ∈ univ.filter (· ∈ fiberSubgroup ε),
                  single (κ ∘ (w * τ)) ((Perm.sign (w * τ) : ℤ) : R) := by
            rw [hsum τ, smul_sum]
            refine sum_congr rfl fun w _ ↦ ?_
            rw [smul_single, zsmul_eq_mul, ← Int.cast_mul, mul_comm (Perm.sign τ : ℤ),
              ← Units.val_mul, ← Perm.sign_mul]
          simp_rw [hstep]
          exact sum_comm
    _ = ∑ _w ∈ univ.filter (· ∈ fiberSubgroup ε),
          ∑ τ : Perm ι, single (κ ∘ τ) ((Perm.sign τ : ℤ) : R) :=
          sum_congr rfl fun w _ ↦
            Equiv.sum_comp (Equiv.mulLeft w) fun τ : Perm ι ↦ single (κ ∘ τ) ((Perm.sign τ : ℤ) : R)
    _ = Nat.card (fiberSubgroup ε) • ∑ τ : Perm ι, single (κ ∘ τ) ((Perm.sign τ : ℤ) : R) := by
          rw [sum_const, Nat.card_eq_fintype_card, Fintype.card_subtype]

open Matrix in
/-- Let `o` strictly antivary with `κ : ι → ℤ`, let entries of `κ` at indices with different
labels `ε` be at least `h` apart, and let `m < o ⬝ᵥ κ + o ⬝ᵥ β + h` for every exponent `β` in the
support of `Q`. Then `Q * signedAlternant R (fun _ ↦ ()) κ` and `Q * signedAlternant R ε κ` have
the same coefficient at every exponent `γ` of level `o ⬝ᵥ γ ≤ m`.

Adapted from `New.Orbital.coeff_mul_alternant_of_level_le` in
`grh/src/Lib/DiscreteSeries/Character/FormalDegree.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem coeff_mul_signedAlternant_eq_of_level_le {R : Type*} [Ring R] {ε : ι → S}
    {o κ : ι → ℤ} {h m : ℤ} {Q : AddMonoidAlgebra R (ι → ℤ)}
    (ho : ∀ i j : ι, κ j < κ i → o i < o j)
    (hgap : ∀ i j : ι, ε i ≠ ε j → h ≤ |κ i - κ j|)
    (hlevel : ∀ β : ι → ℤ, Q.coeff β ≠ 0 → m < o ⬝ᵥ κ + o ⬝ᵥ β + h)
    {γ : ι → ℤ} (hγ : o ⬝ᵥ γ ≤ m) :
    (Q * signedAlternant R (fun _ ↦ ()) κ).coeff γ =
      (Q * signedAlternant R ε κ).coeff γ := by
  classical
  have hterm (w : Perm ι) :
      (Q * single (κ ∘ w) ((Perm.sign w : ℤ) : R)).coeff γ =
        Q.coeff (γ - κ ∘ w) * ((Perm.sign w : ℤ) : R) :=
    coeff_mul_single_eq_coeff_mul (γ - κ ∘ w) fun _ _ ↦ eq_sub_iff_add_eq.symm
  rw [signedAlternant_const, signedAlternant_def, mul_sum, mul_sum, coeff_sum, coeff_sum,
    sum_apply, sum_apply]
  simp_rw [hterm]
  refine (sum_filter_of_ne fun w _ hw ↦ ?_).symm
  have hQ : Q.coeff (γ - κ ∘ w) ≠ 0 := fun h0 ↦ hw (by simp [h0])
  rw [mem_fiberSubgroup]
  intro i
  by_contra hne
  have hgain := dotProduct_add_abs_sub_le_comp_perm o κ ho w i
  have hsub : o ⬝ᵥ (γ - κ ∘ w) = o ⬝ᵥ γ - o ⬝ᵥ (κ ∘ w) := dotProduct_sub o γ (κ ∘ w)
  have hlev := hlevel (γ - κ ∘ w) hQ
  have hgp := hgap i (w i) (Ne.symm hne)
  omega

end TauCeti
