/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.MonoidAlgebra.Grading
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Braid
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Integral
public import TauCeti.LinearAlgebra.RootSystem.Weyl.WeightOrbitSum

/-!
# Demazure's character formula for the longest element

Let `P` be a root datum with a base, weight lattice `M` and Weyl group `W`, and let `Dᵢ` be the
integral Demazure operator of the simple root `αᵢ` on `ℤ[M]` (`RootPairing.demazureOperator`). For
a reduced word `ω = (i₁, …, iᵣ)` of the longest element `w₀` of `W` write
`D_{w₀} = D_{i₁} ⋯ D_{iᵣ}`; by word independence
(`RootPairing.prod_map_demazureOperator_eq_of_wordProd_eq`) it does not depend on `ω`. This file
proves **Demazure's formula**

`Δ · D_{w₀}(f) = ∑_{w ∈ W} sgn(w) e^{-(ρ - w ρ)} w(f)`,

where `Δ = ∏_{α > 0} (1 - e^{-α})` is the Weyl denominator and the right-hand side is the dot
alternatization `J(f)` of `TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Integral`. For
`f = e^λ` the right-hand side is `∑_w sgn(w) e^{w ⬝ λ}`, so `D_{w₀}(e^λ)` is Weyl's quotient
`∑_w sgn(w) e^{w ⬝ λ} / Δ`. This is the combinatorial side of the Weyl character formula and of
the longest-word case of the Demazure character formula; identifying `D_{w₀}(e^λ)` with a formal
character (of a module, or of the sections of a line bundle on the flag variety) is not done
here.

## The argument

Three facts combine.

* `J ∘ Dᵢ = J`. Put `u = Dᵢ f`. The localization identity
  `(1 - e^{-αᵢ}) u = f - e^{-αᵢ} sᵢ(f)` and the invariance `sᵢ(u) = u` give
  `u - e^{-αᵢ} sᵢ(u) = f - e^{-αᵢ} sᵢ(f)`. Since `J(e^{-αᵢ} sᵢ(g)) = -J(g)`, applying `J` gives
  `2 J(u) = 2 J(f)`.
* `D_{w₀}(f)` is Weyl-invariant. Each simple reflection `sᵢ` is a left descent of `w₀`, so `w₀` has
  a reduced word beginning with `i`, and `D_{w₀} = Dᵢ D_{w'}` has image fixed by `sᵢ`.
* `J` is linear over the Weyl-invariant elements and `J(1) = Δ`
  (`RootPairing.dotAlternatization_one`).

Hence `J(f) = J(D_{w₀} f) = D_{w₀}(f) · J(1) = Δ · D_{w₀}(f)`.

The longest element is described by the property used, that every simple reflection is a left
descent; a reduced word with this property exists
(`RootPairing.exists_isReduced_forall_isLeftDescent`).

Since `Δ` is not a zero divisor, `D_{w₀}(e^λ)` is the unique element of `ℤ[M]` whose product with
`Δ` is `∑_w sgn(w) e^{w ⬝ λ}`. This element is the **Weyl character** `χ(λ)` of the weight `λ`
(`RootPairing.weylCharacter`), defined for every weight of the root datum, dominant or not.

## Main definitions

* `RootPairing.weylCharacter`: the Weyl character `χ(λ) = D_{w₀}(e^λ)`.

## Main results

* `RootPairing.dotAlternatization_demazureOperator`: `J(Dᵢ f) = J(f)`.
* `RootPairing.dotAlternatization_prod_map_demazureOperator`: `J(D_{i₁} ⋯ D_{iᵣ} f) = J(f)` for
  every word.
* `RootPairing.dotAlternatization_single_eq_zero_of_coroot'_eq_neg_one`: `J(e^x) = 0` for a weight
  `x` that pairs to `-1` with a simple coroot, and
  `RootPairing.weylCharacter_eq_zero_of_coroot'_eq_neg_one`: `χ(x) = 0` for the same weights.
* `RootPairing.isWeylInvariant_prod_map_demazureOperator`: `D_{w₀}(f)` is Weyl-invariant.
* `RootPairing.weylDenominator_mul_prod_map_demazureOperator`: **Demazure's formula**
  `Δ · D_{w₀}(f) = J(f)`, and `RootPairing.weylDenominator_mul_prod_map_demazureOperator_single`,
  its value on `e^λ`.
* `RootPairing.weylDenominator_mul_weylCharacter` and `RootPairing.eq_weylCharacter_iff`: **Weyl's
  character formula** `Δ · χ(λ) = ∑_w sgn(w) e^{w ⬝ λ}`, which characterizes `χ(λ)`.
* `RootPairing.eq_weylCharacter_of_coeff_eq_sum`: a criterion for `f = χ(λ)` from formulas
  `∑_{w ∈ W} sgn(w) p(w ⬝ λ - μ)` for the coefficients of `f`, where `p : M → ℤ` is any function for
  which the same formula at `λ = 0` gives the coefficients of `1`.
* `RootPairing.weylCharacter_eq_prod_map_demazureOperator`: `χ(λ) = D_{w₀}(e^λ)` along every
  reduced word of `w₀`.
* `RootPairing.sub_mem_rootSpan_of_coeff_weylCharacter_ne_zero`: the weights of `χ(λ)` lie in
  `λ + ℤΦ`, and `RootPairing.coeff_dotAlternatization_weylCharacter_mul_eq_zero`: the coefficient of
  `J(χ(λ) χ(μ))` at `ν` vanishes unless `λ + μ - ν ∈ ℤΦ`.
* `RootPairing.isWeylInvariant_weylCharacter`: `χ(λ)` is Weyl invariant.
* `RootPairing.weylCharacter_latticeDotAction`: `χ(w ⬝ λ) = sgn(w) χ(λ)`.
* `RootPairing.weylCharacter_add_of_mem_corootKer`: `χ(λ + z) = e^z χ(λ)` for a weight `z` killed by
  every coroot.
* `TauCeti.IsWeylInvariant.weylCharacter_mul_eq_sum`: **the Brauer–Klimyk formula**
  `χ(λ) f = ∑_ν [e^ν] f · χ(λ + ν)` for Weyl-invariant `f`, and its case
  `RootPairing.weylCharacter_mul_weightOrbitSum`: `χ(λ) m_x = ∑_{ν ∈ W x} χ(λ + ν)`, where
  `m_x = ∑_{ν ∈ W x} e^ν` is the orbit sum of a weight `x` (`RootPairing.weightOrbitSum`).

## References

* M. Demazure, *Désingularisation des variétés de Schubert généralisées*, Ann. Sci. École
  Norm. Sup. (4) 7 (1974), §2.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part II, §14.
* S. Kumar, *Kac–Moody Groups, their Flag Varieties and Representation Theory*, §8.2.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, Ch. VIII, §9, Exercise 2 (the
  Brauer–Klimyk formula).
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base) [P.IsReduced]

/-- **The longest-element Demazure operator has Weyl-invariant image**: the product of the Demazure
operators along a reduced word of the longest element `w₀` (an element of which every simple
reflection is a left descent) sends every element of `ℤ[M]` to a Weyl-invariant one. -/
theorem isWeylInvariant_prod_map_demazureOperator {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i)
    (f : AddMonoidAlgebra ℤ M) :
    IsWeylInvariant P ((ω.map fun m : b.support ↦ P.demazureOperator m).prod f) := by
  set cs := weylCoxeterSystem P b
  refine isWeylInvariant_of_forall_coeff_reflection P b fun i hi x ↦ ?_
  -- Some reduced word for `π ω` starts with `sᵢ`, so `D_ω = Dᵢ D_{ω'}` has image fixed by `sᵢ`.
  obtain ⟨ω', hω', hw'⟩ := cs.exists_isReduced (cs.simple ⟨i, hi⟩ * cs.wordProd ω)
  have hred := cs.isReduced_cons_of_isLeftDescent (hdesc ⟨i, hi⟩) hω' hw'.symm
  have heq := prod_map_demazureOperator_eq_of_wordProd_eq P b hω hred
    (by rw [cs.wordProd_cons, ← hw', cs.simple_mul_simple_cancel_left])
  rw [heq, List.map_cons, List.prod_cons, mul_apply_eq_comp]
  exact P.coeff_reflection_demazureOperator i _ x

variable [Fintype P.weylGroup]

/-- **The dot alternatization absorbs the Demazure operators**: `J(Dᵢ f) = J(f)` for a simple root
`αᵢ`. -/
@[simp]
theorem dotAlternatization_demazureOperator {i : ι} (hi : i ∈ b.support)
    (f : AddMonoidAlgebra ℤ M) :
    dotAlternatization P b (P.demazureOperator i f) = dotAlternatization P b f := by
  set u := P.demazureOperator i f
  have hu : u - single (-P.root i) 1 * mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv u =
      f - single (-P.root i) 1 * mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv f := by
    rw [mapDomainRingEquiv_reflection_demazureOperator, ← one_sub_mul,
      one_sub_single_neg_root_mul_demazureOperator]
  have h2 := congrArg (dotAlternatization P b) hu
  simp only [map_sub, dotAlternatization_single_neg_root_mul P b hi, sub_neg_eq_add,
    ← two_smul ℤ] at h2
  exact smul_right_injective _ two_ne_zero h2

/-- **The dot alternatization of `e^x` vanishes when `x` pairs to `-1` with a simple coroot**, since
the Demazure operator of the simple root sends `e^x` to zero. -/
theorem dotAlternatization_single_eq_zero_of_coroot'_eq_neg_one {i : ι} (hi : i ∈ b.support)
    {x : M} (hx : P.coroot' i x = -1) : dotAlternatization P b (single x 1) = 0 := by
  rw [← dotAlternatization_demazureOperator P b hi,
    P.demazureOperator_single_of_coroot'_eq_neg_one i hx, map_zero]

/-- The dot alternatization absorbs every product of Demazure operators of simple roots,
`J(D_{i₁} ⋯ D_{iᵣ} f) = J(f)`, whether or not the word is reduced. -/
theorem dotAlternatization_prod_map_demazureOperator (ω : List b.support)
    (f : AddMonoidAlgebra ℤ M) :
    dotAlternatization P b ((ω.map fun m : b.support ↦ P.demazureOperator m).prod f) =
      dotAlternatization P b f := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      dotAlternatization_demazureOperator P b i.property, ih]

/-- **Demazure's formula for the longest element**: for a reduced word `ω` of the longest element
`w₀` (an element of which every simple reflection is a left descent),

`Δ · D_{w₀}(f) = ∑_{w ∈ W} sgn(w) e^{-(ρ - w ρ)} w(f)`,

where `D_{w₀}` is the product of the Demazure operators along `ω`, `Δ` is the Weyl denominator and
the right-hand side is the dot alternatization (`RootPairing.dotAlternatization_apply`). Since `Δ`
is not a zero divisor, this determines `D_{w₀}(f)`. -/
theorem weylDenominator_mul_prod_map_demazureOperator {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i)
    (f : AddMonoidAlgebra ℤ M) :
    weylDenominator P b * (ω.map fun m : b.support ↦ P.demazureOperator m).prod f =
      dotAlternatization P b f := by
  rw [← dotAlternatization_prod_map_demazureOperator P b ω f,
    IsWeylInvariant.dotAlternatization_eq_weylDenominator_mul
      (isWeylInvariant_prod_map_demazureOperator P b hω hdesc f)]

/-- **Demazure's formula on a basis element**: `D_{w₀}(e^λ)` is Weyl's quotient. For a reduced word
`ω` of the longest element `w₀` and a weight `λ`,

`Δ · D_{w₀}(e^λ) = ∑_{w ∈ W} sgn(w) e^{w λ - (ρ - w ρ)}`,

the alternating sum over the dot orbit `w ⬝ λ = w(λ + ρ) - ρ`. -/
theorem weylDenominator_mul_prod_map_demazureOperator_single {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i)
    (lam : M) :
    weylDenominator P b * (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single lam 1) =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) •
        single (w • lam - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i) 1 := by
  rw [weylDenominator_mul_prod_map_demazureOperator P b hω hdesc, dotAlternatization_single]

/-! ### The Weyl character -/

/-- **The Weyl character** `χ(λ) = D_{w₀}(e^λ)` of a weight `λ`: the product of the Demazure
operators along a reduced word of the longest element `w₀`, applied to `e^λ`. It is the unique
element of `ℤ[M]` whose product with the Weyl denominator is the alternating sum
`∑_{w ∈ W} sgn(w) e^{w ⬝ λ}` over the dot orbit of `λ`
(`RootPairing.weylDenominator_mul_weylCharacter`, `RootPairing.eq_weylCharacter_iff`), so it does
not depend on the reduced word (`RootPairing.weylCharacter_eq_prod_map_demazureOperator`). It is
defined for every weight, dominant or not. -/
def weylCharacter (lam : M) : AddMonoidAlgebra ℤ M :=
  ((P.exists_isReduced_forall_isLeftDescent b).choose.map
    fun m : b.support ↦ P.demazureOperator m).prod (single lam 1)

/-- **Weyl's character formula for a root datum**: `Δ · χ(λ) = ∑_{w ∈ W} sgn(w) e^{w ⬝ λ}`, the dot
alternatization of `e^λ`. -/
theorem weylDenominator_mul_weylCharacter (lam : M) :
    weylDenominator P b * weylCharacter P b lam = dotAlternatization P b (single lam 1) :=
  weylDenominator_mul_prod_map_demazureOperator P b
    (P.exists_isReduced_forall_isLeftDescent b).choose_spec.1
    (P.exists_isReduced_forall_isLeftDescent b).choose_spec.2 _

omit [Fintype P.weylGroup] in
/-- **The Weyl character is Weyl invariant.** -/
theorem isWeylInvariant_weylCharacter (lam : M) : IsWeylInvariant P (weylCharacter P b lam) :=
  isWeylInvariant_prod_map_demazureOperator P b
    (P.exists_isReduced_forall_isLeftDescent b).choose_spec.1
    (P.exists_isReduced_forall_isLeftDescent b).choose_spec.2 _

/-- **The Weyl character is characterized by the character formula**: an element `f` of `ℤ[M]` is
`χ(λ)` exactly when `Δ · f = ∑_{w ∈ W} sgn(w) e^{w ⬝ λ}`, because `Δ` is not a zero divisor. -/
theorem eq_weylCharacter_iff {f : AddMonoidAlgebra ℤ M} {lam : M} :
    f = weylCharacter P b lam ↔ weylDenominator P b * f = dotAlternatization P b (single lam 1) :=
  ⟨fun h ↦ h ▸ weylDenominator_mul_weylCharacter P b lam, fun h ↦
    (isRegular_weylDenominator P b).left (h.trans (weylDenominator_mul_weylCharacter P b lam).symm)⟩

variable {P b} in
open Classical in
/-- **A criterion for the Weyl character.** Let `p : M → ℤ` satisfy
`∑_{w ∈ W} sgn(w) p(w ⬝ 0 + ξ) = 0` for `ξ ≠ 0`, and `= 1` for `ξ = 0`. If the coefficient of
`f ∈ ℤ[M]` at every `μ` is `∑_{w ∈ W} sgn(w) p(w ⬝ λ - μ)`, then `f` is the Weyl character
`χ(λ)`.

So a module whose weight multiplicities are given by such a formula has character `χ(λ)`, and the
function `p` need not be computed. For a category of highest-weight modules, `p (ν - μ)` is the
multiplicity of `μ` in the Verma module `M(ν)`, and the condition on `p` is the formula for the
trivial module. -/
theorem eq_weylCharacter_of_coeff_eq_sum {p : M → ℤ}
    (hp : ∀ ξ, ∑ w : P.weylGroup, (weylSign P b w : ℤ) *
      p (ξ - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i) = if ξ = 0 then 1 else 0)
    {f : AddMonoidAlgebra ℤ M} {lam : M}
    (hf : ∀ mu, f.coeff mu = ∑ w : P.weylGroup, (weylSign P b w : ℤ) *
      p (w • lam - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i - mu)) :
    f = weylCharacter P b lam := by
  -- The coefficient of `Δ f = J(1) f` at `μ` is a double sum over `W`; sum first over the factor
  -- `J(1)`.
  refine (eq_weylCharacter_iff P b).mpr (AddMonoidAlgebra.ext (Finsupp.ext fun mu ↦ ?_))
  rw [← dotAlternatization_one, one_def, dotAlternatization_single, dotAlternatization_single,
    Finset.sum_mul]
  simp only [smul_zero, zero_sub, smul_mul_assoc, coeff_sum, coeff_smul, sum_apply,
    smul_apply, coeff_single_mul_apply, one_mul, neg_neg, hf, coeff_single,
    Finsupp.single_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  -- The inner sum is the one in `hp`, at `ξ = w ⬝ λ - μ`.
  have h : ∑ v : P.weylGroup, (weylSign P b v : ℤ) * p (w • lam -
      ∑ i ∈ inversionsFinset P b w⁻¹, P.root i - mu - ∑ i ∈ inversionsFinset P b v⁻¹, P.root i) =
      if mu = w • lam - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i then 1 else 0 :=
    (hp _).trans (if_congr (sub_eq_zero.trans eq_comm) rfl rfl)
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mul_left_comm]
  congr 3
  abel

omit [Fintype P.weylGroup] in
/-- **The Weyl character along any reduced word**: for every reduced word `ω` of the longest
element, `χ(λ) = D_{w₀}(e^λ)` with `D_{w₀}` the product of the Demazure operators along `ω`. -/
theorem weylCharacter_eq_prod_map_demazureOperator {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i)
    (lam : M) :
    weylCharacter P b lam =
      (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single lam 1) :=
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  ((eq_weylCharacter_iff P b).mpr
    (weylDenominator_mul_prod_map_demazureOperator P b hω hdesc _)).symm

omit [Fintype P.weylGroup] in
/-- The Weyl character of the zero weight is `1`: `Δ · 1 = J(1)` is the Weyl denominator
identity. -/
@[simp]
theorem weylCharacter_zero : weylCharacter P b 0 = 1 := by
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  refine ((eq_weylCharacter_iff P b).mpr ?_).symm
  rw [mul_one, ← one_def, dotAlternatization_one]

omit [Fintype P.weylGroup] in
/-- **The Weyl character of a weight that pairs to `-1` with a simple coroot is zero.** -/
theorem weylCharacter_eq_zero_of_coroot'_eq_neg_one {i : ι} (hi : i ∈ b.support) {x : M}
    (hx : P.coroot' i x = -1) : weylCharacter P b x = 0 := by
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  refine ((eq_weylCharacter_iff P b).mpr ?_).symm
  rw [mul_zero, dotAlternatization_single_eq_zero_of_coroot'_eq_neg_one P b hi hx]

omit [Fintype P.weylGroup] in
/-- **The Weyl character is alternating for the dot action**: `χ(w ⬝ λ) = sgn(w) χ(λ)`. -/
@[simp]
theorem weylCharacter_latticeDotAction (w : P.weylGroup) (lam : M) :
    weylCharacter P b (latticeDotAction P b w lam) =
      (weylSign P b w : ℤ) • weylCharacter P b lam := by
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  refine ((eq_weylCharacter_iff P b).mpr ?_).symm
  rw [mul_smul_comm, weylDenominator_mul_weylCharacter, dotAlternatization_single_latticeDotAction]

omit [Fintype P.weylGroup] in
/-- **Translating by a central weight multiplies the Weyl character by it**:
`χ(λ + z) = e^z χ(λ)` for a weight `z` killed by every coroot, which the Weyl group fixes. -/
theorem weylCharacter_add_of_mem_corootKer {z : M} (hz : z ∈ P.corootKer) (lam : M) :
    weylCharacter P b (lam + z) = single z 1 * weylCharacter P b lam := by
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  have hinv : IsWeylInvariant P (single z (1 : ℤ)) := by
    classical
    refine (isWeylInvariant_iff P _).mpr fun w x ↦ ?_
    have hw : w • x = z ↔ x = z := by
      conv_lhs => rw [← weylGroup_smul_eq_self_of_mem_corootKer hz w]
      exact (MulAction.injective w).eq_iff
    simp only [coeff_single, Finsupp.single_apply, hw]
  refine ((eq_weylCharacter_iff P b).mpr ?_).symm
  rw [mul_left_comm, weylDenominator_mul_weylCharacter,
    ← dotAlternatization_mul_of_isWeylInvariant P b hinv, single_mul_single, one_mul, add_comm]

variable {P b} in
omit [Fintype P.weylGroup] in
/-- **The Brauer–Klimyk formula**: if `f` is Weyl invariant, then `χ(λ) f = ∑_ν [e^ν] f · χ(λ + ν)`,
the sum over the weights `ν` in the support of `f`. Neither `λ` nor the weights `λ + ν` need be
dominant. -/
theorem _root_.TauCeti.IsWeylInvariant.weylCharacter_mul_eq_sum {f : AddMonoidAlgebra ℤ M}
    (hf : IsWeylInvariant P f) (lam : M) :
    weylCharacter P b lam * f = ∑ ν ∈ f.coeff.support, f.coeff ν • weylCharacter P b (lam + ν) := by
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  have hsum : f * single lam 1 = ∑ ν ∈ f.coeff.support, f.coeff ν • single (lam + ν) 1 := by
    conv_lhs => rw [← sum_coeff_single f, Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ ↦ by simp [single_mul_single, add_comm]
  refine (isRegular_weylDenominator P b).left ?_
  simp only
  rw [← mul_assoc, weylDenominator_mul_weylCharacter, mul_comm,
    ← dotAlternatization_mul_of_isWeylInvariant P b hf, hsum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [map_zsmul, mul_smul_comm, weylDenominator_mul_weylCharacter]

omit [Fintype P.weylGroup] in
/-- The product of a Weyl character and an orbit sum: `χ(λ) m_x = ∑_{ν ∈ W x} χ(λ + ν)`, for
arbitrary weights `λ` and `x`. -/
theorem weylCharacter_mul_weightOrbitSum [Finite P.weylGroup] (lam x : M) :
    weylCharacter P b lam * P.weightOrbitSum x =
      ∑ ν ∈ P.weylWeightOrbit x, weylCharacter P b (lam + ν) := by
  classical
  have hsupp : (P.weightOrbitSum x).coeff.support = P.weylWeightOrbit x := by
    ext ν
    rw [Finsupp.mem_support_iff, coeff_weightOrbitSum, ite_ne_right_iff, and_iff_left one_ne_zero]
  rw [(isWeylInvariant_weightOrbitSum x).weylCharacter_mul_eq_sum, hsupp]
  exact Finset.sum_congr rfl fun ν hν ↦ by rw [coeff_weightOrbitSum_of_mem hν, one_smul]

end RootPairing

/-! ### The weights of the Weyl character lie in a coset of the root lattice -/

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base)

/-- The elements of `ℤ[M]` supported in the coset `q` of the root lattice. -/
private abbrev cosetPart (q : M ⧸ P.rootSpan ℤ) : Submodule ℤ (AddMonoidAlgebra ℤ M) :=
  gradeBy ℤ (P.rootSpan ℤ).mkQ.toAddMonoidHom q

omit [Finite ι] in
private lemma mem_cosetPart_iff {q : M ⧸ P.rootSpan ℤ} {g : AddMonoidAlgebra ℤ M} :
    g ∈ cosetPart P q ↔ ∀ x, g.coeff x ≠ 0 → (P.rootSpan ℤ).mkQ x = q := by
  simp

variable [P.IsReduced] [Fintype P.weylGroup]

private lemma dotAlternatization_mem_cosetPart {q : M ⧸ P.rootSpan ℤ} {g : AddMonoidAlgebra ℤ M}
    (hg : g ∈ cosetPart P q) : dotAlternatization P b g ∈ cosetPart P q := by
  rw [mem_cosetPart_iff] at hg ⊢
  intro ν hν
  obtain ⟨x, hx, hxν⟩ := exists_sub_mem_rootSpan_of_coeff_dotAlternatization_ne_zero P b hν
  rw [← hg x hx, eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact hxν

omit [Fintype P.weylGroup] in
/-- The Weyl character lies in the coset of its highest weight: the component of `χ(λ)` in the coset
`λ + ℤΦ` satisfies the character formula, because `Δ` is supported in `ℤΦ`. -/
private lemma weylCharacter_mem_cosetPart (lam : M) :
    weylCharacter P b lam ∈ cosetPart P ((P.rootSpan ℤ).mkQ lam) := by
  classical
  let _ := Fintype.ofFinite ι
  have := P.finite_weylGroup_of_isAnisotropic
  let _ := Fintype.ofFinite P.weylGroup
  have hdenom : weylDenominator P b ∈ cosetPart P 0 :=
    dotAlternatization_one P b ▸ dotAlternatization_mem_cosetPart P b (SetLike.one_mem_graded _)
  suffices h : (DirectSum.decompose (cosetPart P) (weylCharacter P b lam)
      ((P.rootSpan ℤ).mkQ lam) : AddMonoidAlgebra ℤ M) = weylCharacter P b lam from
    h ▸ SetLike.coe_mem _
  rw [eq_weylCharacter_iff, ← DirectSum.coe_decompose_mul_of_left_mem_zero (cosetPart P) hdenom,
    weylDenominator_mul_weylCharacter]
  refine DirectSum.decompose_of_mem_same _ (dotAlternatization_mem_cosetPart P b ?_)
  rw [mem_cosetPart_iff]
  intro x hx
  rw [coeff_single, Finsupp.single_apply_ne_zero] at hx
  rw [hx.1]

omit [Fintype P.weylGroup] in
/-- **The weights of the Weyl character `χ(λ)` lie in `λ + ℤΦ`**, for every weight `λ` of a finite
reduced root datum, dominant or not. -/
theorem sub_mem_rootSpan_of_coeff_weylCharacter_ne_zero {lam x : M}
    (h : (weylCharacter P b lam).coeff x ≠ 0) : lam - x ∈ P.rootSpan ℤ := by
  have hx := (mem_cosetPart_iff P).mp (weylCharacter_mem_cosetPart P b lam) x h
  rwa [eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hx

/-- **The coefficient of `J(χ(λ) χ(μ))` at `ν` vanishes unless `λ + μ - ν` lies in the
root lattice `ℤΦ`**, for weights `λ`, `μ` and `ν` of a finite reduced root datum. -/
theorem coeff_dotAlternatization_weylCharacter_mul_eq_zero {lam mu nu : M}
    (h : lam + mu - nu ∉ P.rootSpan ℤ) :
    (dotAlternatization P b (weylCharacter P b lam * weylCharacter P b mu)).coeff nu = 0 := by
  by_contra hne
  have hmem := dotAlternatization_mem_cosetPart P b (SetLike.mul_mem_graded
    (weylCharacter_mem_cosetPart P b lam) (weylCharacter_mem_cosetPart P b mu))
  have hnu := (mem_cosetPart_iff P).mp hmem nu hne
  rw [← map_add, eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hnu
  exact h hnu

end RootPairing
