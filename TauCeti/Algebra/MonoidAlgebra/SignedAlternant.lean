/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Order.Rearrangement

/-!
# Signed Laurent alternants

For a labelling `ε : ι → S` (e.g. a sign vector) and an exponent `κ : ι → ℤ`, the signed
alternant is the Laurent polynomial `∑ sgn(w) x ^ (κ ∘ w)` in `AddMonoidAlgebra R (ι → ℤ)`, summed
over the permutations `w` of `ι` that preserve `ε`. For constant `ε` it is the full alternant over
all permutations (`TauCeti.signedAlternant_const`).

This differs from `TauCeti.alternant`, the determinant `det (X_i ^ α_j)` in `MvPolynomial` with
natural exponents and all permutations, and from `TauCeti.weylNumerator`, the alternating sum over
the Weyl group of an abstract root pairing. Here exponents are integers and the group is the
stabiliser of `ε` in the symmetric group (the Weyl group of `U(p) × U(q)` inside that of `U(p+q)`).

## Main definitions

* `TauCeti.signedAlternant R ε κ`: the Laurent polynomial `∑_{ε ∘ w = ε} sgn(w) x ^ (κ ∘ w)`.
* `TauCeti.IsWeylAntisymm ε t`: `t (γ ∘ w) = sgn(w) t γ` for every `w` with `ε ∘ w = ε`.

## Main results

* `TauCeti.coeff_signedAlternant`: the coefficient at `γ` is the sum of `sgn(w)` over the `w`
  with `ε ∘ w = ε` and `κ ∘ w = γ`.
* `TauCeti.coeff_signedAlternant_self`: for injective `κ` the coefficient at `κ` is `1`.
* `TauCeti.isWeylAntisymm_signedAlternant`: the coefficients of a signed alternant are
  antisymmetric.
* `TauCeti.dotProduct_add_abs_sub_le_comp_perm`: rearrangement with a gain; if `o` strictly
  reverses the order of `b`, then `o ⬝ᵥ b + |b i - b (w i)| ≤ o ⬝ᵥ (b ∘ w)`.
* `TauCeti.coeff_mul_signedAlternant_of_level_le`: if `o` reverses `κ`, entries of `κ` at
  indices with different labels `ε` are at least `h` apart, and every exponent `β` of `Q` has
  `m < o ⬝ᵥ κ + o ⬝ᵥ β + h`, then `Q` times the full and the signed alternant agree at every
  level `≤ m`.
* `TauCeti.eq_smul_of_coeff_eq_of_level_le`: antisymmetric Laurent polynomials whose exponents
  all have low-level conjugates and that agree in low level up to a scalar are proportional.

## References

* grh-lean, `Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` (`New.Orbital.alternant`,
  `New.Orbital.IsWeylAntisymm`, `alternant_apply`, `isWeylAntisymm_alternant`) and
  `Lib/DiscreteSeries/Character/FormalDegree.lean` (`dotProduct_add_gain_le_comp_perm`,
  `coeff_mul_alternant_of_level_le`, `coeff_alternant_self`, `eq_smul_of_coeff_eq_of_level_le`),
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean
  and
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Character/FormalDegree.lean
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

open AddMonoidAlgebra Equiv Finset Function Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*}

/-- A function `t` on `ℤ^ι` is **Weyl antisymmetric** for the labelling `ε` if
`t (γ ∘ w) = sgn(w) t γ` for every permutation `w` that preserves `ε`. -/
def IsWeylAntisymm {R : Type*} [Mul R] [IntCast R] (ε : ι → S) (t : (ι → ℤ) → R) : Prop :=
  ∀ w : Perm ι, ε ∘ w = ε → ∀ γ : ι → ℤ, t (γ ∘ w) = (Perm.sign w : ℤ) * t γ

theorem isWeylAntisymm_iff {R : Type*} [Mul R] [IntCast R] {ε : ι → S} {t : (ι → ℤ) → R} :
    IsWeylAntisymm ε t ↔
      ∀ w : Perm ι, ε ∘ w = ε → ∀ γ : ι → ℤ, t (γ ∘ w) = (Perm.sign w : ℤ) * t γ :=
  Iff.rfl

theorem IsWeylAntisymm.apply {R : Type*} [Mul R] [IntCast R] {ε : ι → S} {t : (ι → ℤ) → R}
    (ht : IsWeylAntisymm ε t) {w : Perm ι} (hw : ε ∘ w = ε) (γ : ι → ℤ) :
    t (γ ∘ w) = (Perm.sign w : ℤ) * t γ :=
  ht w hw γ

section Ring

variable (R : Type*) [Ring R] [DecidableEq S]

/-- The **signed alternant** `∑ sgn(w) x ^ (κ ∘ w)` of `κ : ι → ℤ`, summed over the permutations
`w` that preserve the labelling `ε`, that is, over the stabiliser of `ε` in `Perm ι`. -/
noncomputable def signedAlternant (ε : ι → S) (κ : ι → ℤ) : AddMonoidAlgebra R (ι → ℤ) :=
  ∑ w ∈ univ.filter fun w : Perm ι ↦ ε ∘ w = ε, single (κ ∘ w) ((Perm.sign w : ℤ) : R)

variable {R}

theorem signedAlternant_def (ε : ι → S) (κ : ι → ℤ) :
    signedAlternant R ε κ =
      ∑ w ∈ univ.filter (fun w : Perm ι ↦ ε ∘ w = ε), single (κ ∘ w) ((Perm.sign w : ℤ) : R) :=
  (rfl)

/-- For a constant labelling the signed alternant is the full alternant. -/
theorem signedAlternant_const (s : S) (κ : ι → ℤ) :
    signedAlternant R (fun _ ↦ s) κ = ∑ w : Perm ι, single (κ ∘ w) ((Perm.sign w : ℤ) : R) := by
  simp [signedAlternant, comp_def]

/-- The coefficient of `x ^ γ` in the signed alternant of `κ` is the sum of the signs of the
permutations `w` with `ε ∘ w = ε` and `κ ∘ w = γ`. -/
theorem coeff_signedAlternant (ε : ι → S) (κ γ : ι → ℤ) :
    (signedAlternant R ε κ).coeff γ =
      ∑ w ∈ univ.filter fun w : Perm ι ↦ ε ∘ w = ε ∧ κ ∘ w = γ, ((Perm.sign w : ℤ) : R) := by
  rw [signedAlternant, coeff_sum, Finsupp.finsetSum_apply, sum_filter, sum_filter]
  refine sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> simp_all [coeff_single]

/-- For injective `κ`, the coefficient of `x ^ κ` in the signed alternant of `κ` is `1`. -/
@[simp]
theorem coeff_signedAlternant_self (ε : ι → S) {κ : ι → ℤ} (hκ : Injective κ) :
    (signedAlternant R ε κ).coeff κ = 1 := by
  rw [coeff_signedAlternant, sum_eq_single_of_mem 1 (by simp) fun w hw hne ↦
    absurd (Perm.ext fun a ↦ hκ (congrFun (mem_filter.1 hw).2.2 a)) hne]
  simp

/-- The coefficients of a signed alternant are Weyl antisymmetric. -/
theorem isWeylAntisymm_signedAlternant (ε : ι → S) (κ : ι → ℤ) :
    IsWeylAntisymm ε (signedAlternant R ε κ).coeff := by
  intro w hw γ
  have hcancel (f g : ι → ℤ) : f ∘ w = g ∘ w ↔ f = g := w.surjective.injective_comp_right.eq_iff
  rw [coeff_signedAlternant, coeff_signedAlternant, mul_sum]
  refine (sum_equiv (Equiv.mulRight w) (fun u ↦ ?_) fun u _ ↦ ?_).symm
  · have key : (ε ∘ u) ∘ w = ε ∘ w ↔ ε ∘ u = ε := w.surjective.injective_comp_right.eq_iff
    rw [hw] at key
    simp only [mem_filter_univ, Equiv.coe_mulRight, Perm.coe_mul, ← comp_assoc, hcancel, key]
  · simp [Perm.sign_mul, mul_comm]

omit [DecidableEq ι] in
/-- **Rearrangement with a gain**: if `o` strictly reverses the order of `b`, then permuting `b`
by `w` raises `o ⬝ᵥ b` by at least `|b i - b (w i)|`, for every `i`. The hypothesis `ho` says
that `o` is strictly antivariant against `b`. -/
theorem dotProduct_add_abs_sub_le_comp_perm (o b : ι → ℤ)
    (ho : ∀ i j : ι, b j < b i → o i < o j) (w : Perm ι) (i : ι) :
    o ⬝ᵥ b + |b i - b (w i)| ≤ o ⬝ᵥ (b ∘ w) := by
  classical
  -- Moving `o i` by `± 1` keeps `o` antivarying with `b`, so the rearrangement inequality applies
  -- to the moved vector; the extra terms give `± (b i - b (w i))`.
  have rearr (c : ℤ) (hc : c = 1 ∨ c = -1) :
      (o + Pi.single i c) ⬝ᵥ b ≤ (o + Pi.single i c) ⬝ᵥ (b ∘ w) :=
    Antivary.sum_mul_le_sum_mul_comp_perm fun x y hxy ↦ by grind [ho y x hxy, Pi.add_apply]
  have up : o ⬝ᵥ b + b i ≤ o ⬝ᵥ (b ∘ w) + b (w i) := by simpa using rearr 1 (.inl rfl)
  have down : o ⬝ᵥ b + -b i ≤ o ⬝ᵥ (b ∘ w) + -b (w i) := by simpa using rearr (-1) (.inr rfl)
  grind

/-- Let `o` strictly reverse the order of `κ`, let entries of `κ` at indices of different label
`ε` be at least `h` apart, and let `m < o ⬝ᵥ κ + o ⬝ᵥ β + h` for every exponent `β` of `Q`. Then
`Q` times the full alternant of `κ` and `Q` times the signed alternant of `κ` have the same
coefficients at every `γ` of level `o ⬝ᵥ γ ≤ m`. -/
theorem coeff_mul_signedAlternant_of_level_le {ε : ι → S} {o κ : ι → ℤ} {h m : ℤ}
    {Q : AddMonoidAlgebra R (ι → ℤ)} (ho : ∀ i j : ι, κ j < κ i → o i < o j)
    (gap : ∀ i j : ι, ε i ≠ ε j → h ≤ |κ i - κ j|)
    (level : ∀ β : ι → ℤ, Q.coeff β ≠ 0 → m < o ⬝ᵥ κ + o ⬝ᵥ β + h) {γ : ι → ℤ}
    (hγ : o ⬝ᵥ γ ≤ m) :
    (Q * signedAlternant R (fun _ ↦ ()) κ).coeff γ = (Q * signedAlternant R ε κ).coeff γ := by
  -- A permutation `v` that moves a label raises the level of `κ` by at least `h`, which `level`
  -- excludes.
  have fixes (β : ι → ℤ) (hβ : Q.coeff β ≠ 0) (v : Perm ι) (hv : κ ∘ v = -β + γ) :
      ε ∘ v = ε := by
    funext i
    by_contra ne
    have gain := dotProduct_add_abs_sub_le_comp_perm o κ ho v i
    rw [hv, dotProduct_add, dotProduct_neg] at gain
    grind [level β hβ, gap i (v i) (Ne.symm ne)]
  simp only [coeff_mul_apply_left, coeff_signedAlternant, Finsupp.sum]
  refine sum_congr rfl fun β hβ ↦ congrArg _ (sum_congr ?_ fun _ _ ↦ rfl)
  ext v
  simp only [mem_filter_univ]
  exact ⟨fun hv ↦ ⟨fixes β (Finsupp.mem_support_iff.1 hβ) v hv.2, hv.2⟩,
    fun hv ↦ ⟨trivial, hv.2⟩⟩

end Ring

/-- Let `P` and `Q` be Weyl antisymmetric, and let each of their exponents have a conjugate of
level at most `m`. If `P` and `c • Q` agree at every exponent of level at most `m`, they are
equal. -/
theorem eq_smul_of_coeff_eq_of_level_le {R : Type*} [Ring R] {ε : ι → S} {o : ι → ℤ} {m : ℤ}
    {c : R} {P Q : AddMonoidAlgebra R (ι → ℤ)} (hP : IsWeylAntisymm ε P.coeff)
    (hQ : IsWeylAntisymm ε Q.coeff)
    (hP_low : ∀ γ : ι → ℤ, P.coeff γ ≠ 0 → ∃ w : Perm ι, ε ∘ w = ε ∧ o ⬝ᵥ (γ ∘ w) ≤ m)
    (hQ_low : ∀ γ : ι → ℤ, Q.coeff γ ≠ 0 → ∃ w : Perm ι, ε ∘ w = ε ∧ o ⬝ᵥ (γ ∘ w) ≤ m)
    (h_low : ∀ γ : ι → ℤ, o ⬝ᵥ γ ≤ m → P.coeff γ = c * Q.coeff γ) : P = c • Q := by
  ext γ
  by_contra ne
  obtain ⟨w, hw, low_w⟩ : ∃ w : Perm ι, ε ∘ w = ε ∧ o ⬝ᵥ (γ ∘ w) ≤ m := by
    by_cases P_γ : P.coeff γ = 0
    · exact hQ_low γ fun Q_γ ↦ ne (by simp [P_γ, Q_γ])
    · exact hP_low γ P_γ
  have conj_eq : (Perm.sign w : ℤ) * P.coeff γ = c * ((Perm.sign w : ℤ) * Q.coeff γ) := by
    rw [← hP w hw γ, ← hQ w hw γ, h_low _ low_w]
  have hsq : ((Perm.sign w : ℤ) : R) * (Perm.sign w : ℤ) = 1 := by
    simp [← Int.cast_mul]
  apply ne
  simpa [(Int.cast_commute _ c).left_comm, ← mul_assoc, hsq] using
    congrArg ((Perm.sign w : ℤ) * · : R → R) conj_eq

end TauCeti
