/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.LinearAlgebra.Finsupp.WeightedPullback

/-!
# The conorm of a divisor along an extension of function fields

Let `F' / F` be an algebraic extension with compatible constant fields `k ⊆ k'`, and suppose
that each place of `F / k` has only finitely many places of `F' / k'` above it. This includes
finite extensions and algebraic constant field extensions, even infinite ones. The **conorm**

`Con(P) = ∑_{P' ∣ P} e(P' ∣ P) · P'`

therefore extends by additivity to a homomorphism `Con : Divisor k F →+ Divisor k' F'` of divisor
groups.  Equivalently, the coefficient of `Con D` at `P'` is `e(P' ∣ P) · D(P)` for the place
`P = P'.restrict k F` below `P'`.

The conorm carries the divisor of a function `z` to the divisor of its image in `F'`, because on
`F` the order function at `P'` is `e(P' ∣ P)` times the order function at `P`.  Hence it descends
to a homomorphism of divisor class groups.

For finite `F' / F` and algebraic `k' / k`, the degree identity
`[k' : k] · deg (Con D) = [F' : F] · deg D` is proved here from the fundamental identity
`∑_{P' ∣ P} e(P' ∣ P) f(P' ∣ P) = [F' : F]`.  It therefore holds without a separability hypothesis
when `F / k` is an algebraic function field; a second form assumes separability of `F' / F` and does
not require the function-field hypothesis.  The identity is stated cross-multiplied, since the
divisibility `[k' : k] ∣ [F' : F]` that turns it into `deg (Con D) = n(F'/F) · deg D` needs `F` and
`k'` to be linearly disjoint over `k`; under that hypothesis the divided form is `degree_conorm`,
with `n(F'/F)` the geometric degree of the extension.  Stichtenoth's Corollary 3.6.4 is the divided
form for every algebraic extension of function fields over perfect exact constant fields, also if
`[F' : F]` is infinite; only the case of finite `[F' : F]` is proved here.

## Main definitions

* `TauCeti.Divisor.conorm`: the conorm homomorphism `Con : Divisor k F →+ Divisor k' F'`
  (Stichtenoth, Definition 3.1.8).
* `TauCeti.Divisor.conormClassGroup`: the induced homomorphism `Cl(F) →+ Cl(F')` of divisor class
  groups (Stichtenoth, Proposition 3.1.9).

## Main results

* `TauCeti.Divisor.coeff_conorm`: the defining coefficient formula.
* `TauCeti.Divisor.conorm_ofPoint`: the conorm of a place is `∑_{P' ∣ P} e(P' ∣ P) · P'`, the form
  in which Stichtenoth defines it.
* `TauCeti.Divisor.domCongr_equivOfRingEquiv_conorm`: an isomorphism of upper fields over `F`
  carries conorms to conorms.
* `TauCeti.Divisor.conorm_conorm`: the conorm is transitive in a tower of extensions
  (Stichtenoth, Definition 3.1.8).
* `TauCeti.Divisor.conorm_principal`: the conorm of `div z` is the divisor of the image of `z`
  (Stichtenoth, Proposition 3.1.9).
* `TauCeti.Divisor.conorm_zeros` and `TauCeti.Divisor.conorm_poles`: the conorm of the zero and
  pole divisors of `z` are those of the image of `z`.
* `TauCeti.Divisor.conorm_injective`: the conorm is injective, if `F' / k'` is a function field and
  `k' / k` is algebraic.
* `TauCeti.Divisor.exists_le_conorm`: every divisor of `F' / k'` is bounded above by a conorm.
* `TauCeti.Divisor.finrank_mul_degree_conorm`: **the degree of a conorm**,
  `[k' : k] · deg (Con D) = [F' : F] · deg D` for a finite extension `F' / F` of an algebraic
  function field with `k' / k` algebraic, without a separability hypothesis (Stichtenoth,
  Corollary 3.1.14).
* `TauCeti.Divisor.finrank_mul_degree_conorm_of_isSeparable`: the same identity for an arbitrary
  lower field when `F' / F` is finite separable and `k' / k` is algebraic.
* `TauCeti.Divisor.degree_conorm`: the same identity divided through by `[k' : k]`, for `F` and
  `k'` linearly disjoint over `k`: `deg (Con D) = n(F'/F) · deg D` (Stichtenoth,
  Corollary 3.6.4, for finite `F' / F`).
* `TauCeti.Divisor.degree_conorm_of_finrank_eq_finrank`: `deg (Con D) = deg D` when `F' / F` is
  finite, `F' = F · k'` and `[F' : F] = [k' : k]`.
* `TauCeti.Divisor.degree_conorm_of_finrank_eq_one`: `deg (Con D) = [F' : F] · deg D` when `F' / F`
  is finite and the constant field does not grow, read straight off the cross-multiplied identity.

## Implementation notes

The upper field `F' / k'` is an explicit argument of `conorm`, and the lower field `F / k` is
implicit, because a divisor of `F / k` determines the latter but not the former.  This is the
opposite convention to `TauCeti.Place.restrict`, and for the same reason: there the argument
determines the upper field and the lower one has to be supplied.

Finiteness is expressed by `Finite` instances on the restriction fibres. For finite extensions
these are supplied by `TauCeti.Place.finite_restrict_eq`. For an algebraic constant extension,
`TauCeti.Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top` supplies them locally.
The degree identities below assume finite field extensions.

The conorm uses `Filter.TendstoCofinite.weightedPullback` along restriction of places,
with ramification indices as weights. Its evaluation lemma gives the coefficient formula.
`TauCeti.Divisor.conorm_ofPoint` recovers the sum over a fibre.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections III.1 and III.6.  The conorm and its cross-multiplied degree identity are III.1
  (Definition 3.1.8, Proposition 3.1.9, Corollary 3.1.14); the quotient-valued degree identity
  `deg (Con A) = [F' : F·k'] · deg A` is Corollary 3.6.4, which also covers infinite `F' / F`.
-/

public section

namespace TauCeti

open AlgebraicGeometry

namespace Divisor

section Extension

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

variable (k' F')

section FiniteFibres

variable [Algebra.IsIntegral F F']
  [hfinite : ∀ P : Place k F, Finite {P' : Place k' F' // P'.restrict k F = P}]

include hfinite in
private theorem tendstoCofinite_restrict :
    Filter.TendstoCofinite (fun P' : Place k' F' ↦ P'.restrict k F) :=
  (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr fun P ↦
    @Set.toFinite _ {P' : Place k' F' | P'.restrict k F = P} (hfinite P)

/-- **The conorm of a divisor** along an algebraic extension with finite restriction fibres
(Stichtenoth, Definition 3.1.8): the divisor whose coefficient at a place `P'` is `e(P' ∣ P)` times
the coefficient of `D` at the place `P` that `P'` lies over.  On a single place it is the formal
sum `∑_{P' ∣ P} e(P' ∣ P) · P'`; see `TauCeti.Divisor.conorm_ofPoint`. -/
noncomputable def conorm : Divisor k F →+ Divisor k' F' :=
  letI := tendstoCofinite_restrict (k := k) (F := F) k' F'
  (Filter.TendstoCofinite.weightedPullback ℤ (fun P' : Place k' F' ↦ P'.restrict k F)
    (Place.ramificationIdx F)).toAddMonoidHom

/-- **The defining coefficient formula of the conorm**: the coefficient of `Con D` at a place `P'`
of `F' / k'` is `e(P' ∣ P)` times the coefficient of `D` at the place `P` below it. -/
@[simp]
theorem coeff_conorm (D : Divisor k F) (P' : Place k' F') :
    (conorm k' F' D).coeff P' = Place.ramificationIdx F P' * D.coeff (P'.restrict k F) := by
  have := tendstoCofinite_restrict (k := k) (F := F) k' F'
  simpa only [WeilDivisor.coeff_eq_apply, conorm, LinearMap.toAddMonoidHom_coe] using
    Filter.TendstoCofinite.weightedPullback_apply ℤ
      (fun Q : Place k' F' ↦ Q.restrict k F) (Place.ramificationIdx F) D P'

/-- A place of `F' / k'` lies in the support of `Con D` exactly when the place below it lies in
the support of `D`: the ramification indices are positive, so nothing cancels. -/
theorem mem_support_conorm_iff {D : Divisor k F} {P' : Place k' F'} :
    P' ∈ (conorm k' F' D).support ↔ P'.restrict k F ∈ D.support := by
  have he : Place.ramificationIdx F P' ≠ 0 := (Place.ramificationIdx_pos F P').ne'
  rw [WeilDivisor.mem_support_iff, WeilDivisor.mem_support_iff, coeff_conorm, ne_eq,
    mul_eq_zero, not_or]
  simp [he]

/-- **The conorm of a place** (Stichtenoth, Definition 3.1.8): `Con P = ∑_{P' ∣ P} e(P' ∣ P) · P'`,
the divisor supported on the finitely many places of `F' / k'` lying over `P` with the
ramification indices as multiplicities.  Its expansion as a sum of point divisors is
`TauCeti.AlgebraicGeometry.WeilDivisor.ofFinsetWithMultiplicity_eq_sum`. -/
theorem conorm_ofPoint (P : Place k F) :
    conorm k' F' (WeilDivisor.ofPoint P) =
      WeilDivisor.ofFinsetWithMultiplicity
        (@Set.toFinite _ {P' : Place k' F' | P'.restrict k F = P} (hfinite P)).toFinset
        (Place.ramificationIdx F) := by
  classical
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [coeff_conorm, WeilDivisor.coeff_ofFinsetWithMultiplicity]
  rcases eq_or_ne (Q.restrict k F) P with h | h
  · simp [h]
  · simp [h, WeilDivisor.coeff_ofPoint_of_ne h]

/-- **The conorm along the identity extension is the identity.** Every place restricts to itself
and the ramification index is `1`, so no coefficient moves. -/
@[simp]
theorem conorm_self {k F : Type*} [Field k] [Field F] [Algebra k F] (D : Divisor k F) :
    conorm k F D = D := by
  refine WeilDivisor.ext fun P ↦ ?_
  rw [coeff_conorm, Place.ramificationIdx_self, Place.restrict_self, Nat.cast_one, one_mul]

/-- **The conorm does not depend on the presentation of the upper field**: a ring isomorphism
`τ : F' ≃+* F''` over `F` that carries the constants `k'` onto `k''` carries `Con D` for `F' / k'`
to `Con D` for `F'' / k''`. -/
theorem domCongr_equivOfRingEquiv_conorm {k'' F'' : Type*} [Field k''] [Field F''] [Algebra k k'']
    [Algebra k F''] [Algebra k'' F''] [Algebra F F''] [IsScalarTower k k'' F'']
    [IsScalarTower k F F''] [Algebra.IsIntegral F F'']
    [∀ P : Place k F, Finite {P' : Place k'' F'' // P'.restrict k F = P}]
    (σ : k' ≃+* k'') (τ : F' ≃+* F'')
    (h : ∀ c, τ (algebraMap k' F' c) = algebraMap k'' F'' (σ c))
    (hτ : ∀ x, τ (algebraMap F F' x) = algebraMap F F'' x) (D : Divisor k F) :
    Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) (conorm k' F' D) = conorm k'' F'' D := by
  refine WeilDivisor.ext fun Q ↦ ?_
  obtain ⟨P, rfl⟩ := (Place.equivOfRingEquiv σ τ h).surjective Q
  have hP : (Place.equivOfRingEquiv σ τ h P).restrict k F = P.restrict k F := by
    have hk (c : k) :
        RingEquiv.refl F (algebraMap k F c) = algebraMap k F (RingEquiv.refl k c) := by
      rw [RingEquiv.refl_apply, RingEquiv.refl_apply]
    rw [Place.restrict_equivOfRingEquiv σ τ h (RingEquiv.refl F) hτ hk]
    exact Place.ext (Valuation.ext fun x ↦ by simp)
  rw [coeff_conorm, Place.ramificationIdx_equivOfRingEquiv_of_comm σ τ h (RingEquiv.refl F) hτ, hP,
    ← coeff_conorm k' F' D P]
  simp only [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]

/-- The conorm is monotone: it multiplies coefficients by positive ramification indices. -/
theorem conorm_mono : Monotone (conorm k' F' : Divisor k F → Divisor k' F') := by
  intro D E h
  refine WeilDivisor.le_iff.mpr fun P' ↦ ?_
  rw [coeff_conorm, coeff_conorm]
  exact mul_le_mul_of_nonneg_left (WeilDivisor.coeff_le_coeff h _) (by positivity)

/-- The conorm of an effective divisor is effective. -/
theorem conorm_nonneg {D : Divisor k F} (hD : 0 ≤ D) : 0 ≤ conorm k' F' D := by
  simpa using conorm_mono k' F' hD

/-- A place `P'` of `F' / k'` is contained in the conorm of the place below it. -/
theorem ofPoint_le_conorm_ofPoint_restrict (P' : Place k' F') :
    WeilDivisor.ofPoint P' ≤ conorm k' F' (WeilDivisor.ofPoint (P'.restrict k F)) := by
  rw [← zero_add (WeilDivisor.ofPoint P')]
  refine WeilDivisor.add_ofPoint_le_of_coeff_lt
    (conorm_nonneg k' F' (WeilDivisor.ofPoint_nonneg _)) ?_
  simpa using Place.ramificationIdx_pos F P'

/-- **Every divisor of `F' / k'` is bounded above by a conorm**: for every divisor `D'` of
`F' / k'` there is a divisor `D` of `F / k` with `D' ≤ Con D`.  This transports estimates on the
divisors of `F / k` to all divisors of `F' / k'`. -/
theorem exists_le_conorm (D' : Divisor k' F') : ∃ D : Divisor k F, D' ≤ conorm k' F' D := by
  classical
  induction D' using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add D₁ D₂ h₁ h₂ =>
    obtain ⟨A₁, hA₁⟩ := h₁
    obtain ⟨A₂, hA₂⟩ := h₂
    exact ⟨A₁ + A₂, by rw [map_add]; exact add_le_add hA₁ hA₂⟩
  | single P' n =>
    refine ⟨(n ⊔ 0) • WeilDivisor.ofPoint (P'.restrict k F), ?_⟩
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul]
    exact (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg P') le_sup_left).trans
      (zsmul_le_zsmul_right le_sup_right (ofPoint_le_conorm_ofPoint_restrict k' F' P'))

/-- **The conorm is injective**, if `F' / k'` is a function field and `k' / k` is algebraic: every
place of `F / k` is the restriction of a place of `F' / k'`, and the ramification indices are
nonzero. -/
theorem conorm_injective [Algebra.IsIntegral k k'] (hF' : IsFunctionField k' F') :
    Function.Injective (conorm k' F' : Divisor k F → Divisor k' F') := by
  intro D E h
  refine WeilDivisor.ext fun P ↦ ?_
  obtain ⟨P', rfl⟩ := Place.restrict_surjective (k := k) (F := F) hF' P
  have hP' := congrArg (fun C ↦ C.coeff P') h
  simp only [coeff_conorm] at hP'
  have he : (Place.ramificationIdx F P' : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Place.ramificationIdx_pos F P').ne'
  exact mul_left_cancel₀ he hP'

end FiniteFibres

/-! ### The degree of a conorm -/

section Degree

variable [FiniteDimensional F F']

/-- The degree of the conorm of a place: `[k' : k] · deg (Con P) = [F' : F] · deg P`.  The
fundamental identity sums the products `e(P' ∣ P) · f(P' ∣ P)` over the fibre, and
`TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict` turns each residue degree
`f(P' ∣ P)` into the ratio of the degrees of `P'` and `P`.  This is the case from which the
general identity follows by additivity. -/
private theorem finrank_mul_degree_conorm_ofPoint (P : Place k F)
    (hfund : ∑ P' ∈
      (Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset,
        Place.ramificationIdx F P' * Place.relativeDegree k F P' = Module.finrank F F') :
    (Module.finrank k k' : ℤ) * degree (conorm k' F' (WeilDivisor.ofPoint P)) =
      (Module.finrank F F' : ℤ) * P.degree := by
  classical
  set s := (Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset with hsdef
  have hs : ∀ P' : Place k' F', P' ∈ s ↔ P'.restrict k F = P := fun _ ↦ Set.Finite.mem_toFinset _
  have hdeg : degree (conorm k' F' (WeilDivisor.ofPoint P)) =
      ∑ P' ∈ s, (Place.ramificationIdx F P' : ℤ) * P'.degree := by
    rw [conorm_ofPoint, ← hsdef, WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun P' _ ↦ by rw [degree_zsmul, degree_ofPoint]
  have hterm : ∀ P' ∈ s,
      (Module.finrank k k' : ℤ) * ((Place.ramificationIdx F P' : ℤ) * P'.degree) =
        ((Place.ramificationIdx F P' * Place.relativeDegree k F P' : ℕ) : ℤ) * P.degree := by
    intro P' hP'
    have hrel := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k F P'
    rw [(hs P').mp hP'] at hrel
    have hrel' : (Module.finrank k k' : ℤ) * (P'.degree : ℤ) =
        (Place.relativeDegree k F P' : ℤ) * (P.degree : ℤ) := by exact_mod_cast hrel
    push_cast
    linear_combination (Place.ramificationIdx F P' : ℤ) * hrel'
  rw [hdeg, Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, hfund]

private theorem finrank_mul_degree_conorm_of_fundamental_identity
    (hfund : ∀ P : Place k F, ∑ P' ∈
      (Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset,
        Place.ramificationIdx F P' * Place.relativeDegree k F P' = Module.finrank F F')
    (D : Divisor k F) :
    (Module.finrank k k' : ℤ) * degree (conorm k' F' D) = (Module.finrank F F' : ℤ) * degree D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, mul_add, hD, hE]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, degree_zsmul, degree_zsmul,
      degree_ofPoint]
    linear_combination (n : ℤ) * finrank_mul_degree_conorm_ofPoint k' F' P (hfund P)

variable [Algebra.IsIntegral k k']

/-- **The degree of a conorm for a finite separable extension, cross-multiplied** (Stichtenoth,
Corollary 3.1.14):
`[k' : k] · deg (Con D) = [F' : F] · deg D`, for `k' / k` algebraic.  Nothing here is divided, so no
divisibility is presupposed; dividing through by `[k' : k]` needs
`TauCeti.finrank_dvd_finrank_of_finrank_constantCompositum_eq`, and the divided identity is
`TauCeti.Divisor.degree_conorm_of_isSeparable`.

This form requires no function-field hypothesis on `F / k`.  For an algebraic function field the
identity holds for every finite extension, without separability; that is
`TauCeti.Divisor.finrank_mul_degree_conorm`. -/
theorem finrank_mul_degree_conorm_of_isSeparable [Algebra.IsSeparable F F'] (D : Divisor k F) :
    (Module.finrank k k' : ℤ) * degree (conorm k' F' D) = (Module.finrank F F' : ℤ) * degree D := by
  apply finrank_mul_degree_conorm_of_fundamental_identity k' F'
  exact fun P ↦ Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable k F P
    fun _ ↦ Set.Finite.mem_toFinset _

/-- **The degree of a conorm, cross-multiplied** (Stichtenoth, Corollary 3.1.14): for an
algebraic function field `F / k`, any finite extension `F' / F` and `k' / k` algebraic,
`[k' : k] · deg (Con D) = [F' : F] · deg D`.  No separability or perfectness hypothesis is
required.

Nothing here is divided, so no divisibility is presupposed; dividing through by `[k' : k]` needs
`TauCeti.finrank_dvd_finrank_of_finrank_constantCompositum_eq`, and the divided identity is
`TauCeti.Divisor.degree_conorm`.  If `F' / F` is separable, the identity holds without assuming
that `F / k` is a function field; see
`TauCeti.Divisor.finrank_mul_degree_conorm_of_isSeparable`. -/
theorem finrank_mul_degree_conorm (hF : IsFunctionField k F) (D : Divisor k F) :
    (Module.finrank k k' : ℤ) * degree (conorm k' F' D) = (Module.finrank F F' : ℤ) * degree D := by
  apply finrank_mul_degree_conorm_of_fundamental_identity k' F'
  exact fun P ↦ Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    k F hF P fun _ ↦ Set.Finite.mem_toFinset _

omit [Algebra.IsIntegral k k'] in
private theorem degree_conorm_of_cross_mul
    (h : Module.finrank F (constantCompositum F k' F') = Module.finrank k k')
    (D : Divisor k F)
    (hmul : (Module.finrank k k' : ℤ) * degree (conorm k' F' D) =
      (Module.finrank F F' : ℤ) * degree D) :
    degree (conorm k' F' D) = geometricDegree F k' F' * degree D := by
  have hne : (Module.finrank k k' : ℤ) ≠ 0 := by
    have : 0 < Module.finrank k k' := h ▸ Module.finrank_pos
    exact_mod_cast this.ne'
  refine mul_left_cancel₀ hne ?_
  rw [hmul, finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq F k' F' h]
  push_cast
  ring

omit [Algebra.IsIntegral k k'] in
/-- **The degree of a conorm, divided through**, for a finite extension `F' / F` of an algebraic
function field: when adjoining the constant field `k'` to `F`
costs exactly `[k' : k]` — the degree form of linear disjointness of `F` and `k'` over `k` — so
that `[k' : k]` divides `[F' : F]` with quotient the geometric degree `n(F'/F)`, the conorm
multiplies degrees by `n(F'/F)`.

This is Stichtenoth's Corollary 3.6.4 for finite `[F' : F]`.  His statement assumes perfect exact
constant fields and also covers infinite algebraic `F' / F`, which the hypotheses here exclude.  The
cross-multiplied `TauCeti.Divisor.finrank_mul_degree_conorm` (Corollary 3.1.14) is the form that
holds without linear disjointness, for `k' / k` algebraic, and this is that identity divided through
by `[k' : k]`.  No separability or perfectness hypothesis is required.

The hypothesis `h` is supplied by
`TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable` whenever `k' / k` is finite
separable and `k` is the exact constant field of `F`, and by
`TauCeti.finrank_constantCompositum_eq_finrank_of_linearDisjoint` from Mathlib's
`IntermediateField.LinearDisjoint`.  Together with the section's `[FiniteDimensional F F']` it
forces `[k' : k]` to be finite and positive, which is what licenses the division; no separate
finiteness assumption on `k' / k` is needed. -/
theorem degree_conorm (hF : IsFunctionField k F)
    (h : Module.finrank F (constantCompositum F k' F') = Module.finrank k k') (D : Divisor k F) :
    degree (conorm k' F' D) = geometricDegree F k' F' * degree D :=
  haveI := Algebra.IsIntegral.of_finrank_pos (h ▸ Module.finrank_pos)
  degree_conorm_of_cross_mul k' F' h D (finrank_mul_degree_conorm k' F' hF D)

omit [Algebra.IsIntegral k k'] in
/-- **The conorm preserves degrees when `F' = F · k'` and `[F' : F] = [k' : k]`**, for a finite
extension `F' / F` of an algebraic function field: the geometric degree is then one, so
`deg (Con D) = deg D`. No separability of `k' / k` is assumed. -/
theorem degree_conorm_of_finrank_eq_finrank (hF : IsFunctionField k F)
    (h : constantCompositum F k' F' = ⊤) (hn : Module.finrank F F' = Module.finrank k k')
    (D : Divisor k F) : degree (conorm k' F' D) = degree D := by
  rw [degree_conorm k' F' hF (by rw [h, IntermediateField.finrank_top', hn]) D,
    (geometricDegree_eq_one_iff F k' F').2 h, Nat.cast_one, one_mul]

omit [Algebra.IsIntegral k k'] in
/-- **The degree of a conorm for a finite separable extension, divided through**: the version of
`TauCeti.Divisor.degree_conorm` which requires no function-field hypothesis on `F / k`, but
instead assumes that `F' / F` is separable. -/
theorem degree_conorm_of_isSeparable [Algebra.IsSeparable F F']
    (h : Module.finrank F (constantCompositum F k' F') = Module.finrank k k') (D : Divisor k F) :
    degree (conorm k' F' D) = geometricDegree F k' F' * degree D :=
  haveI := Algebra.IsIntegral.of_finrank_pos (h ▸ Module.finrank_pos)
  degree_conorm_of_cross_mul k' F' h D (finrank_mul_degree_conorm_of_isSeparable k' F' D)

omit [Algebra.IsIntegral k k'] in
private theorem degree_conorm_of_finrank_eq_one_of_cross_mul
    (h : Module.finrank k k' = 1) (D : Divisor k F)
    (hmul : (Module.finrank k k' : ℤ) * degree (conorm k' F' D) =
      (Module.finrank F F' : ℤ) * degree D) :
    degree (conorm k' F' D) = Module.finrank F F' * degree D := by
  rw [h] at hmul
  simpa using hmul

omit [Algebra.IsIntegral k k'] in
/-- **The conorm multiplies degrees by `[F' : F]` when the constant field does not grow**, i.e.
when `[k' : k] = 1`, for a finite extension `F' / F` of an algebraic function field. No hypothesis
on where the constants sit is needed: the cross-multiplied identity `finrank_mul_degree_conorm`
already has `[k' : k]` as its left factor, so setting it to one reads the degree off directly. This
is the shape a curve over its own base field presents, where `k' = k` is that base field. -/
@[simp]
theorem degree_conorm_of_finrank_eq_one (hF : IsFunctionField k F)
    (h : Module.finrank k k' = 1) (D : Divisor k F) :
    degree (conorm k' F' D) = Module.finrank F F' * degree D :=
  haveI := Algebra.IsIntegral.of_finrank_pos (h ▸ Nat.one_pos)
  degree_conorm_of_finrank_eq_one_of_cross_mul k' F' h D
    (finrank_mul_degree_conorm k' F' hF D)

omit [Algebra.IsIntegral k k'] in
/-- **The conorm multiplies degrees by `[F' : F]` for a finite separable extension with unchanged
constants**, without requiring a function-field hypothesis on `F / k`. -/
@[simp]
theorem degree_conorm_of_isSeparable_of_finrank_eq_one [Algebra.IsSeparable F F']
    (h : Module.finrank k k' = 1) (D : Divisor k F) :
    degree (conorm k' F' D) = Module.finrank F F' * degree D :=
  haveI := Algebra.IsIntegral.of_finrank_pos (h ▸ Nat.one_pos)
  degree_conorm_of_finrank_eq_one_of_cross_mul k' F' h D
    (finrank_mul_degree_conorm_of_isSeparable k' F' D)

end Degree

section FiniteFibres

variable [Algebra.IsIntegral F F']
  [hfinite : ∀ P : Place k F, Finite {P' : Place k' F' // P'.restrict k F = P}]

/-! ### Principal divisors and divisor classes -/

/-- **The conorm of a principal divisor is principal** (Stichtenoth, Proposition 3.1.9): the conorm
of `div z` is the divisor of the image of `z` in `F'`. -/
theorem conorm_principal (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ) :
    conorm k' F' (principal hF z) =
      principal hF' (Units.map (algebraMap F F' : F →* F') z) := by
  refine WeilDivisor.ext fun P' ↦ ?_
  have hz : ((Units.map (algebraMap F F' : F →* F') z : F'ˣ) : F') = algebraMap F F' (z : F) := by
    simp
  rw [coeff_conorm, coeff_principal, coeff_principal, hz,
    Place.ord_algebraMap_restrict k F P' (z : F)]

/-- The conorm of the zero divisor `(z)₀` is the zero divisor of the image of `z` in `F'`. -/
@[simp]
theorem conorm_zeros (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ) :
    conorm k' F' (zeros hF z) = zeros hF' (Units.map (algebraMap F F' : F →* F') z) := by
  refine WeilDivisor.ext fun P' ↦ ?_
  rw [coeff_conorm, coeff_zeros, coeff_zeros, Units.coe_map, MonoidHom.coe_ofClass,
    Place.ord_algebraMap_restrict k F P' (z : F), mul_max_of_nonneg _ _ (Int.natCast_nonneg _),
    mul_zero]

/-- The conorm of the pole divisor `(z)_∞` is the pole divisor of the image of `z` in `F'`. -/
@[simp]
theorem conorm_poles (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ) :
    conorm k' F' (poles hF z) = poles hF' (Units.map (algebraMap F F' : F →* F') z) := by
  rw [poles_eq_zeros_inv, poles_eq_zeros_inv, conorm_zeros k' F' hF hF', map_inv]

/-- The conorm carries principal divisors to principal divisors. -/
theorem conorm_mem_principalSubgroup (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    {D : Divisor k F} (hD : D ∈ (Place.orderSystem hF).principalSubgroup) :
    conorm k' F' D ∈ (Place.orderSystem hF').principalSubgroup := by
  obtain ⟨z, rfl⟩ := (mem_principalSubgroup_iff hF).mp hD
  exact (mem_principalSubgroup_iff hF').mpr
    ⟨Units.map (algebraMap F F' : F →* F') z, (conorm_principal k' F' hF hF' z).symm⟩

/-- **The conorm respects linear equivalence** (Stichtenoth, Proposition 3.1.9). -/
theorem linearlyEquivalent_conorm (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    {A B : Divisor k F} (h : (Place.orderSystem hF).LinearlyEquivalent A B) :
    (Place.orderSystem hF').LinearlyEquivalent (conorm k' F' A) (conorm k' F' B) := by
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff] at h ⊢
  rw [← map_sub]
  exact conorm_mem_principalSubgroup k' F' hF hF' h

/-- **The conorm on divisor classes** (Stichtenoth, Proposition 3.1.9): the conorm descends to a
homomorphism `Cl(F) →+ Cl(F')` of divisor class groups. -/
noncomputable def conormClassGroup (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') :
    (Place.orderSystem hF).ClassGroup →+ (Place.orderSystem hF').ClassGroup :=
  WeilDivisor.OrderSystem.ClassGroup.lift (Place.orderSystem hF)
    ((Place.orderSystem hF').divisorClass.comp (conorm k' F')) fun z ↦ by
      rw [AddMonoidHom.coe_comp, Function.comp_apply,
        WeilDivisor.OrderSystem.divisorClass_eq_zero_iff]
      exact conorm_mem_principalSubgroup k' F' hF hF'
        ((Place.orderSystem hF).principalDivisor_mem_principalSubgroup z)

@[simp]
theorem conormClassGroup_divisorClass (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (D : Divisor k F) :
    conormClassGroup k' F' hF hF' ((Place.orderSystem hF).divisorClass D) =
      (Place.orderSystem hF').divisorClass (conorm k' F' D) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D

end FiniteFibres

end Extension

section Tower

universe u₀ u₁ u₂ v₀ v₁ v₂

variable {k₀ : Type u₀} {k₁ : Type u₁} {k₂ : Type u₂}
variable {F₀ : Type v₀} {F₁ : Type v₁} {F₂ : Type v₂}
variable [Field k₀] [Field k₁] [Field k₂] [Field F₀] [Field F₁] [Field F₂]
variable [Algebra k₀ k₁] [Algebra k₁ k₂] [Algebra k₀ k₂]
variable [Algebra F₀ F₁] [Algebra F₁ F₂] [Algebra F₀ F₂] [IsScalarTower F₀ F₁ F₂]
variable [Algebra k₀ F₀] [Algebra k₁ F₁] [Algebra k₂ F₂]
variable [Algebra k₀ F₁] [Algebra k₁ F₂] [Algebra k₀ F₂]
variable [IsScalarTower k₀ k₁ F₁] [IsScalarTower k₁ k₂ F₂]
variable [IsScalarTower k₀ F₀ F₁] [IsScalarTower k₁ F₁ F₂]
variable [IsScalarTower k₀ k₂ F₂] [IsScalarTower k₀ F₀ F₂]
variable [Algebra.IsIntegral F₀ F₁] [Algebra.IsIntegral F₁ F₂]
variable [hfinite₀ : ∀ P : Place k₀ F₀, Finite {P' : Place k₁ F₁ // P'.restrict k₀ F₀ = P}]
variable [hfinite₁ : ∀ P : Place k₁ F₁, Finite {P' : Place k₂ F₂ // P'.restrict k₁ F₁ = P}]

variable (k₁ F₁ k₂ F₂)

/-- **The conorm is transitive in a tower** (Stichtenoth, Definition 3.1.8): the conorm from
`F₀ / k₀` to `F₂ / k₂` factors through `F₁ / k₁`.  This is the divisor form of the
multiplicativity of the ramification indices in a tower.

Only integrality and finite restriction fibres are assumed for the adjacent extensions.
For the direct conorm, integrality follows by transitivity, and each restriction fibre is a
finite union of the fibres over the intermediate places. These instances are supplied in the
statement. -/
@[simp]
theorem conorm_conorm (D : Divisor k₀ F₀) :
    haveI : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
    haveI (P : Place k₀ F₀) : Finite {P' : Place k₂ F₂ // P'.restrict k₀ F₀ = P} := by
      have hfinite := (@Set.toFinite _ {Q : Place k₁ F₁ | Q.restrict k₀ F₀ = P}
        (hfinite₀ P)).preimage' (f := fun Q : Place k₂ F₂ ↦ Q.restrict k₁ F₁)
          (fun Q _ ↦ @Set.toFinite _ {Q' : Place k₂ F₂ | Q'.restrict k₁ F₁ = Q} (hfinite₁ Q))
      simp only [Set.preimage_ofPred_eq, Place.restrict_restrict] at hfinite
      exact hfinite.to_subtype
    conorm k₂ F₂ (conorm k₁ F₁ D) = conorm k₂ F₂ D := by
  have : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
  refine WeilDivisor.ext fun P ↦ ?_
  have hres : (P.restrict k₁ F₁).restrict k₀ F₀ = P.restrict k₀ F₀ := Place.restrict_restrict P
  rw [coeff_conorm, coeff_conorm, coeff_conorm, hres,
    Place.ramificationIdx_restrict_mul (k₁ := k₁) (F₀ := F₀) (F₁ := F₁) P]
  push_cast
  ring

end Tower

end Divisor

end TauCeti

end
