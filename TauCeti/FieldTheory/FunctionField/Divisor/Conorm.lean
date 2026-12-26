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

/-!
# The conorm of a divisor along an extension of function fields

Let `F' / F` be an algebraic extension with compatible constant fields `k ⊆ k'`, and suppose
that each place of `F / k` has only finitely many places of `F' / k'` above it. This includes
finite extensions and algebraic constant field extensions, even infinite ones. The **conorm**

`Con(P) = ∑_{P' ∣ P} e(P' ∣ P) · P'`

therefore extends by additivity to a homomorphism `Con : Divisor k F →+ Divisor k' F'` of divisor
groups.  Equivalently — and this is the definition used here, because it makes the coefficient
formula definitional — the coefficient of `Con D` at `P'` is `e(P' ∣ P) · D(P)` for the place
`P = P'.restrict k F` below `P'`.

The conorm carries the divisor of a function `z` to the divisor of its image in `F'`, because on
`F` the order function at `P'` is `e(P' ∣ P)` times the order function at `P`.  Hence it descends
to a homomorphism of divisor class groups.

The degree identity `[k' : k] · deg (Con D) = [F' : F] · deg D` is proved here from the
fundamental identity `∑_{P' ∣ P} e(P' ∣ P) f(P' ∣ P) = [F' : F]`.  It therefore holds without a
separability hypothesis when `F / k` is an algebraic function field; a second form assumes
separability of `F' / F` and does not require the function-field hypothesis.  The identity is
stated cross-multiplied, since the divisibility `[k' : k] ∣ [F' : F]` that turns it into
`deg (Con D) = n(F'/F) · deg D` needs `F` and `k'` to be linearly disjoint over `k`; under that
hypothesis the divided form is `degree_conorm`, with `n(F'/F)` the geometric degree of the
extension.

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
* `TauCeti.Divisor.conorm_injective`: the conorm is injective.
* `TauCeti.Divisor.exists_le_conorm`: every divisor of `F' / k'` is bounded above by a conorm.
* `TauCeti.Divisor.finrank_mul_degree_conorm`: **the degree of a conorm**,
  `[k' : k] · deg (Con D) = [F' : F] · deg D` for an algebraic function field, without a
  separability hypothesis (Stichtenoth, Corollary 3.1.14).
* `TauCeti.Divisor.finrank_mul_degree_conorm_of_isSeparable`: the same identity for an arbitrary
  lower field when `F' / F` is separable.
* `TauCeti.Divisor.degree_conorm`: the same identity divided through by `[k' : k]`, for `F` and
  `k'` linearly disjoint over `k`: `deg (Con D) = n(F'/F) · deg D` (Stichtenoth,
  Corollary 3.6.4).
* `TauCeti.Divisor.degree_conorm_of_finrank_eq_finrank`: `deg (Con D) = deg D` when `F' = F · k'`
  and `[F' : F] = [k' : k]`.
* `TauCeti.Divisor.degree_conorm_of_finrank_eq_one`: `deg (Con D) = [F' : F] · deg D` when the
  constant field does not grow, read straight off the cross-multiplied identity.

## Implementation notes

The upper field `F' / k'` is an explicit argument of `conorm`, and the lower field `F / k` is
implicit, because a divisor of `F / k` determines the latter but not the former.  This is the
opposite convention to `TauCeti.Place.restrict`, and for the same reason: there the argument
determines the upper field and the lower one has to be supplied.

Finiteness is expressed by `Finite` instances on the restriction fibres. For finite extensions
these are supplied by `TauCeti.Place.finite_restrict_eq`. For an algebraic constant extension,
`TauCeti.Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top` supplies them locally.
The degree identities below assume finite field extensions.

The conorm is built from its coefficients through `Finsupp.ofSupportFinite` rather than as the
formal sum `∑_P D(P) · Con(P)`.  The coefficient formula is then definitional and additivity is
immediate, whereas the sum form needs the fibres to be disjoint before either can be read off;
`TauCeti.Divisor.conorm_ofPoint` recovers the sum form at a single place.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections III.1 and III.6.  The conorm and its cross-multiplied degree identity are III.1
  (Definition 3.1.8, Proposition 3.1.9, Corollary 3.1.14); the quotient-valued degree identity
  `deg (Con A) = [F' : F·k'] · deg A` is Corollary 3.6.4.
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

/-- The candidate coefficient family of the conorm is finitely supported: a place contributing to
it lies over a place in the support of `D`, and each of those has only finitely many places above
it. -/
private theorem finite_support_conormCoeff (D : Divisor k F) :
    (Function.support fun P' : Place k' F' ↦
      (Place.ramificationIdx F P' : ℤ) * D.coeff (P'.restrict k F)).Finite := by
  refine Set.Finite.subset (D.support.finite_toSet.biUnion
    fun P _ ↦ @Set.toFinite _ {P' : Place k' F' | P'.restrict k F = P} (hfinite P)) fun P' hP' ↦ ?_
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hP'
  exact Set.mem_biUnion (Finset.mem_coe.mpr (WeilDivisor.mem_support_iff.mpr hP'.2)) rfl

/-- **The conorm of a divisor** along an algebraic extension with finite restriction fibres
(Stichtenoth, Definition 3.1.8): the divisor whose coefficient at a place `P'` is `e(P' ∣ P)` times
the coefficient of `D` at the place `P` that `P'` lies over.  On a single place it is the formal
sum `∑_{P' ∣ P} e(P' ∣ P) · P'`; see `TauCeti.Divisor.conorm_ofPoint`. -/
noncomputable def conorm : Divisor k F →+ Divisor k' F' where
  toFun D := Finsupp.ofSupportFinite
    (fun P' : Place k' F' ↦ (Place.ramificationIdx F P' : ℤ) * D.coeff (P'.restrict k F))
    (finite_support_conormCoeff k' F' D)
  map_zero' := by
    refine Finsupp.ext fun P' ↦ ?_
    rw [Finsupp.ofSupportFinite_coe]
    simp
  map_add' D E := by
    refine Finsupp.ext fun P' ↦ ?_
    rw [add_apply, Finsupp.ofSupportFinite_coe, Finsupp.ofSupportFinite_coe,
      Finsupp.ofSupportFinite_coe]
    simp [mul_add]

/-- **The defining coefficient formula of the conorm**: the coefficient of `Con D` at a place `P'`
of `F' / k'` is `e(P' ∣ P)` times the coefficient of `D` at the place `P` below it. -/
@[simp]
theorem coeff_conorm (D : Divisor k F) (P' : Place k' F') :
    (conorm k' F' D).coeff P' = Place.ramificationIdx F P' * D.coeff (P'.restrict k F) := (rfl)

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
    refine ⟨(n ⊔ 0) • WeilDivisor.ofPoint (P'.restrict k F), WeilDivisor.le_iff.mpr fun Q' ↦ ?_⟩
    have he : (1 : ℤ) ≤ Place.ramificationIdx F Q' := by
      exact_mod_cast Place.ramificationIdx_pos F Q'
    rw [coeff_conorm, WeilDivisor.single_eq_zsmul_ofPoint, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_zsmul]
    rcases eq_or_ne Q' P' with rfl | hne
    · rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self, mul_one, mul_one]
      calc n ≤ n ⊔ 0 := le_sup_left
        _ ≤ Place.ramificationIdx F Q' * (n ⊔ 0) := le_mul_of_one_le_left le_sup_right he
    · rw [WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
      rcases eq_or_ne (Q'.restrict k F) (P'.restrict k F) with hQ | hQ
      · rw [hQ, WeilDivisor.coeff_ofPoint_self, mul_one]
        exact mul_nonneg (by positivity) le_sup_right
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, mul_zero]

/-- **The conorm is injective**: every place of `F / k` is the restriction of a place of `F' / k'`,
and the ramification indices are nonzero. -/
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

/-- **The degree of a conorm for a separable extension, cross-multiplied** (Stichtenoth,
Corollary 3.1.14):
`[k' : k] · deg (Con D) = [F' : F] · deg D`.  Nothing here is divided, so no divisibility is
presupposed; dividing through by `[k' : k]` needs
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
algebraic function field `F / k` and any finite extension `F' / F`,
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
/-- **The degree of a conorm, divided through**: when adjoining the constant field `k'` to `F`
costs exactly `[k' : k]` — the degree form of linear disjointness of `F` and `k'` over `k` — so
that `[k' : k]` divides `[F' : F]` with quotient the geometric degree `n(F'/F)`, the conorm
multiplies degrees by `n(F'/F)`.

This is Stichtenoth's Corollary 3.6.4.  The cross-multiplied
`TauCeti.Divisor.finrank_mul_degree_conorm` (Corollary 3.1.14) is the form that holds without
linear disjointness, and this is that identity divided through by `[k' : k]`.  No separability or
perfectness hypothesis is required.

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
/-- **The conorm preserves degrees when `F' = F · k'` and `[F' : F] = [k' : k]`**: the geometric
degree is then one, so `deg (Con D) = deg D`. No separability of `k' / k` is assumed. -/
theorem degree_conorm_of_finrank_eq_finrank (hF : IsFunctionField k F)
    (h : constantCompositum F k' F' = ⊤) (hn : Module.finrank F F' = Module.finrank k k')
    (D : Divisor k F) : degree (conorm k' F' D) = degree D := by
  rw [degree_conorm k' F' hF (by rw [h, IntermediateField.finrank_top', hn]) D,
    (geometricDegree_eq_one_iff F k' F').2 h, Nat.cast_one, one_mul]

omit [Algebra.IsIntegral k k'] in
/-- **The degree of a conorm for a separable extension, divided through**: the version of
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
when `[k' : k] = 1`. No hypothesis on where the constants sit is needed: the cross-multiplied
identity `finrank_mul_degree_conorm` already has `[k' : k]` as its left factor, so setting it to
one reads the degree off directly. This is the shape a curve over its own base field presents,
where `k' = k` is that base field. -/
@[simp]
theorem degree_conorm_of_finrank_eq_one (hF : IsFunctionField k F)
    (h : Module.finrank k k' = 1) (D : Divisor k F) :
    degree (conorm k' F' D) = Module.finrank F F' * degree D :=
  haveI := Algebra.IsIntegral.of_finrank_pos (h ▸ Nat.one_pos)
  degree_conorm_of_finrank_eq_one_of_cross_mul k' F' h D
    (finrank_mul_degree_conorm k' F' hF D)

omit [Algebra.IsIntegral k k'] in
/-- **The conorm multiplies degrees by `[F' : F]` for a separable extension with unchanged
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
