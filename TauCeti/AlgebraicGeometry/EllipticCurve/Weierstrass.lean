/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

import Mathlib.Algebra.Group.Pi.Units

/-!
# Complements on Weierstrass curves

Facts about the invariants of an elliptic curve, complementing
`Mathlib/AlgebraicGeometry/EllipticCurve/Weierstrass.lean`:

* `WeierstrassCurve.a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero`: where `2 = 0`, a curve
  with `Δ ≠ 0`
  has `a₁ ≠ 0` or `a₃ ≠ 0`;
* `WeierstrassCurve.twoTorsionPolynomial_a` (with `_b`, `_c`, `_d`): the coefficients of the
  two-division cubic `4x³ + b₂x² + 2b₄x + b₆`, and
  `WeierstrassCurve.twoTorsionPolynomial_a_ne_zero`: its leading coefficient is nonzero away from
  characteristic `2`;
* `WeierstrassCurve.twoTorsionPolynomial_toPoly_ne_zero_of_Δ_ne_zero`: a curve with `Δ ≠ 0` has
  a nonzero two-division cubic, in every characteristic, so that
  `WeierstrassCurve.mem_roots_twoTorsionPolynomial_iff` identifies its roots with its zeros;
* `WeierstrassCurve.Δ_eq_of_c₄_eq_of_c₆_eq`: two equations with the same `c`-invariants have the
  same discriminant, wherever `1728` is a regular element, by `WeierstrassCurve.c_relation`;
* `WeierstrassCurve.Δ_eq_invOf_mul` and `WeierstrassCurve.adjoin_c₄_c₆_Δ_eq`: when `1728` is
  invertible in the scalar ring, the discriminant is a polynomial in the two `c`-invariants,
  so adjoining it does not enlarge their algebra;
* `WeierstrassCurve.Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero`: an equation with `a₃ = a₄ = 0` has
  `Δ = -a₆ (b₂³ + 432 a₆)`, the form in which a node at the origin is studied;
* `WeierstrassCurve.c₄_pow_three_eq_j_mul_Δ`: the relation `c₄³ = jΔ` for an elliptic curve;
* `WeierstrassCurve.j_eq_1728_iff`: `j = 1728 ↔ c₆ = 0`, the analogue for `j = 1728` of Mathlib's
  `WeierstrassCurve.j_eq_zero_iff` (`j = 0 ↔ c₄ = 0`), together with its unreduced companion
  `WeierstrassCurve.j_eq_1728_iff'` mirroring `WeierstrassCurve.j_eq_zero_iff'`;
* `WeierstrassCurve.baseChange_j`: the `j`-invariant of a base change is the image of the
  `j`-invariant;
* `WeierstrassCurve.baseChange_j_eq_div`: over a field, the `j`-invariant of an elliptic base change
  is `c₄³ / Δ`, whether or not the original equation is elliptic;
* `WeierstrassCurve.baseChange_c₄_ne_zero` and `WeierstrassCurve.baseChange_c₆_ne_zero`: the two
  corollaries of those criteria that say `j ≠ 0` and `j ≠ 1728` survive base change along an
  injection, in the `c₄`/`c₆` form the automorphism criterion consumes.
* `WeierstrassCurve.isElliptic_map_iff`: ellipticity is reflected by local homomorphisms of
  coefficient rings, and `WeierstrassCurve.isElliptic_iff_forall_map_evalRingHom`: a Weierstrass
  curve over a product of rings is elliptic if and only if all its components are.
* `WeierstrassCurve.exists_forall_map_evalRingHom_eq`: a family of Weierstrass curves over the
  factors of a product of rings is given by a Weierstrass curve over the product.
* `WeierstrassCurve.baseChange_baseChange`: base change along a scalar tower `R → A → B` is
  transitive.
* `WeierstrassCurve.algebraMap_Δ_of_baseChange_eq`,
  `WeierstrassCurve.algebraMap_c₄_of_baseChange_eq` and
  `WeierstrassCurve.algebraMap_c₆_of_baseChange_eq`: the invariants of an equation known to be a
  base change are the images of the original invariants.
* `WeierstrassCurve.map_map_symm` and `WeierstrassCurve.map_symm_map`: mapping along a ring
  isomorphism and then along its inverse gives back the original equation.
* `WeierstrassCurve.cusp`: the cusp curve `Y² = X³`, its coefficient projections, and the point
  `(1, 1)` on it (`WeierstrassCurve.equation_cusp_one_one`). It depends on nothing beyond a
  Weierstrass equation, and is the specialization target used to retract the universal ring onto
  `ℤ`.

The results on invariants are stated over a commutative ring, matching the generality of the
Mathlib results they complement; the cusp curve itself needs only a `0` in its coefficient type.

Adapted from the FLT project (`ImperialCollegeLondon/FLT`,
`FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Weierstrass.lean` at commit `bc2fe8ff7396`
(FLT PR #1088), Apache 2.0, by Kevin Buzzard and Claude). Every result here except the cusp curve,
`WeierstrassCurve.isElliptic_map_iff`, `WeierstrassCurve.isElliptic_iff_forall_map_evalRingHom`,
`WeierstrassCurve.exists_forall_map_evalRingHom_eq`,
`WeierstrassCurve.baseChange_j`, `WeierstrassCurve.baseChange_j_eq_div`,
`WeierstrassCurve.baseChange_baseChange`, `WeierstrassCurve.Δ_eq_invOf_mul`,
`WeierstrassCurve.adjoin_c₄_c₆_Δ_eq`, `WeierstrassCurve.Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero`,
`WeierstrassCurve.c₄_pow_three_eq_j_mul_Δ`, `WeierstrassCurve.map_map_symm` and
`WeierstrassCurve.map_symm_map` is adapted from that file.
All adapted results are generalised from FLT's field-level statements to a commutative ring: the
two `j`-criteria, and the base-change pair `baseChange_c₄_ne_zero` / `baseChange_c₆_ne_zero`, which
FLT states only for a field extension.
-/

public section

namespace WeierstrassCurve

section Invariants

variable {R : Type*} [CommRing R]

/-- The discriminant is determined by the `c`-invariants, wherever `1728` can be cancelled:
`WeierstrassCurve.c_relation` pins `1728 * Δ` down to `c₄³ - c₆²`. -/
theorem Δ_eq_of_c₄_eq_of_c₆_eq (h1728 : IsRegular (1728 : R)) {W W' : WeierstrassCurve R}
    (h₄ : W.c₄ = W'.c₄) (h₆ : W.c₆ = W'.c₆) : W.Δ = W'.Δ := by
  have h : (1728 : R) * W.Δ = 1728 * W'.Δ := by rw [c_relation, c_relation, h₄, h₆]
  exact h1728.left h

/-- If `1728` is invertible in the scalar ring, the discriminant is the polynomial
`(c₄³ - c₆²)/1728` in the two `c`-invariants, including for singular equations. -/
theorem Δ_eq_invOf_mul {A : Type*} [CommRing A] [Algebra R A] [Invertible (1728 : R)]
    (W : WeierstrassCurve A) :
    W.Δ = algebraMap R A (⅟(1728 : R)) * (W.c₄ ^ 3 - W.c₆ ^ 2) := by
  have h := congrArg (algebraMap R A) (invOf_mul_self (1728 : R))
  simp only [map_mul, map_ofNat, map_one] at h
  linear_combination algebraMap R A (⅟(1728 : R)) * W.c_relation - W.Δ * h

/-- If `1728` is invertible in the scalar ring, adjoining the discriminant adds nothing to
the algebra generated by the two `c`-invariants. This holds for singular equations as well. -/
theorem adjoin_c₄_c₆_Δ_eq {A : Type*} [CommRing A] [Algebra R A]
    (W : WeierstrassCurve A) (h : IsUnit (1728 : R)) :
    Algebra.adjoin R {W.c₄, W.c₆, W.Δ} = Algebra.adjoin R {W.c₄, W.c₆} := by
  let := h.invertible
  have h₄ : W.c₄ ∈ Algebra.adjoin R {W.c₄, W.c₆} := Algebra.subset_adjoin (by simp)
  have h₆ : W.c₆ ∈ Algebra.adjoin R {W.c₄, W.c₆} := Algebra.subset_adjoin (by simp)
  have hΔ : W.Δ ∈ Algebra.adjoin R {W.c₄, W.c₆} := by
    rw [W.Δ_eq_invOf_mul (R := R)]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem (pow_mem h₄ _) (pow_mem h₆ _))
  exact le_antisymm (Algebra.adjoin_le (by simp [Set.insert_subset_iff, h₄, h₆, hΔ]))
    (Algebra.adjoin_mono (by simp [Set.insert_subset_iff]))

/-- **The discriminant of an equation with `a₃ = a₄ = 0`** is `-a₆ (b₂³ + 432 a₆)`: here `b₄ = 0`,
`b₆ = 4 a₆` and `b₈ = b₂ a₆`. When the reduction is singular at the origin and `b₂` is a unit, the
second factor is a unit, so `a₆` and `Δ` have the same valuation. -/
theorem Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero {W : WeierstrassCurve R} (h₃ : W.a₃ = 0)
    (h₄ : W.a₄ = 0) : W.Δ = -W.a₆ * (W.b₂ ^ 3 + 432 * W.a₆) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h₃, h₄]
  ring

variable (E : WeierstrassCurve R)

/-- Where `2 = 0`, a curve with nonzero discriminant has `a₁ ≠ 0` or `a₃ ≠ 0`: otherwise
`a₁ = a₃ = 0` makes the partial derivative `∂/∂y = 2y + a₁x + a₃` vanish identically, so
`Δ = 0`. -/
theorem a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero (hΔ : E.Δ ≠ 0) (h2 : (2 : R) = 0) :
    E.a₁ ≠ 0 ∨ E.a₃ ≠ 0 := by
  by_contra! h
  exact hΔ (by simp only [Δ, b₂, b₄, b₆, b₈, h]; grobner)

/-- The leading coefficient of the two-division cubic `4x³ + b₂x² + 2b₄x + b₆` is `4`. -/
@[simp]
theorem twoTorsionPolynomial_a : E.twoTorsionPolynomial.a = 4 :=
  rfl

/-- The `x²`-coefficient of the two-division cubic `4x³ + b₂x² + 2b₄x + b₆` is `b₂`. -/
@[simp]
theorem twoTorsionPolynomial_b : E.twoTorsionPolynomial.b = E.b₂ :=
  rfl

/-- The `x`-coefficient of the two-division cubic `4x³ + b₂x² + 2b₄x + b₆` is `2b₄`. -/
@[simp]
theorem twoTorsionPolynomial_c : E.twoTorsionPolynomial.c = 2 * E.b₄ :=
  rfl

/-- The constant coefficient of the two-division cubic `4x³ + b₂x² + 2b₄x + b₆` is `b₆`. -/
@[simp]
theorem twoTorsionPolynomial_d : E.twoTorsionPolynomial.d = E.b₆ :=
  rfl

/-- Away from characteristic `2`, over a ring without zero divisors, the leading coefficient `4`
of the two-division cubic is nonzero. -/
theorem twoTorsionPolynomial_a_ne_zero [NoZeroDivisors R] [NeZero (2 : R)] :
    E.twoTorsionPolynomial.a ≠ 0 := by
  rw [twoTorsionPolynomial_a, show (4 : R) = 2 * 2 by norm_num]
  exact mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)

/-- A curve with nonzero discriminant has a nonzero two-division cubic
`4x³ + b₂x² + 2b₄x + b₆`, in every characteristic: if `4`, `b₂`, `2b₄` and `b₆` all vanished, the
discriminant `-b₂²b₈ - 8b₄³ - 27b₆² + 9b₂b₄b₆` would vanish too. -/
theorem twoTorsionPolynomial_toPoly_ne_zero_of_Δ_ne_zero (hΔ : E.Δ ≠ 0) :
    E.twoTorsionPolynomial.toPoly ≠ 0 := by
  intro h
  -- Read off the coefficients of `x²`, `x` and `1` from the vanishing polynomial.
  have hb₂ : E.b₂ = 0 := by simpa using congrArg (fun p ↦ p.coeff 2) h
  have hb₄ : 2 * E.b₄ = 0 := by simpa using congrArg (fun p ↦ p.coeff 1) h
  have hb₆ : E.b₆ = 0 := by simpa using congrArg (fun p ↦ p.coeff 0) h
  refine hΔ ?_
  rw [Δ]
  linear_combination (-E.b₂ * E.b₈) * hb₂ + (-4 * E.b₄ ^ 2) * hb₄ +
    (-27 * E.b₆ + 9 * E.b₂ * E.b₄) * hb₆

/-- **The roots of the two-division cubic are its zeros**, for a curve with nonzero discriminant
over a domain: the cubic is then a nonzero polynomial, so its multiset of roots contains exactly
the `x` with `4x³ + b₂x² + 2b₄x + b₆ = 0`. -/
theorem mem_roots_twoTorsionPolynomial_iff [IsDomain R] (hΔ : E.Δ ≠ 0) {x : R} :
    x ∈ E.twoTorsionPolynomial.roots ↔ E.twoTorsionPolynomial.toPoly.IsRoot x := by
  rw [Cubic.roots, Polynomial.mem_roots (E.twoTorsionPolynomial_toPoly_ne_zero_of_Δ_ne_zero hΔ)]

section

variable [E.IsElliptic]

/-- The relation `c₄³ = jΔ` defining the `j`-invariant of an elliptic Weierstrass curve. -/
theorem c₄_pow_three_eq_j_mul_Δ : E.c₄ ^ 3 = E.j * E.Δ := by
  rw [j, ← coe_Δ', mul_right_comm, Units.inv_mul, one_mul]

/-- `j(E) = 1728` if and only if `c₆(E)² = 0`, by the relation `1728·Δ = c₄³ - c₆²`. This is the
analogue for `j = 1728` of `WeierstrassCurve.j_eq_zero_iff'` (`j = 0 ↔ c₄³ = 0`). -/
theorem j_eq_1728_iff' : E.j = 1728 ↔ E.c₆ ^ 2 = 0 := by
  have h : E.c₄ ^ 3 - E.Δ * 1728 = E.c₆ ^ 2 := by linear_combination -E.c_relation
  rw [j, Units.inv_mul_eq_iff_eq_mul, coe_Δ', ← sub_eq_zero, h]

/-- `j(E) = 1728` if and only if `c₆(E) = 0`, by the relation `1728·Δ = c₄³ - c₆²`. This is the
analogue for `j = 1728` of `WeierstrassCurve.j_eq_zero_iff` (`j = 0 ↔ c₄ = 0`). -/
theorem j_eq_1728_iff [IsReduced R] : E.j = 1728 ↔ E.c₆ = 0 := by
  rw [j_eq_1728_iff', pow_eq_zero_iff two_ne_zero]

end

section BaseChange

variable {A : Type*} [CommRing A] [Algebra R A]

/-- Base change preserves ellipticity. Mathlib's instance is stated for
`WeierstrassCurve.map`, which instance search does not see through the plain `def`
`WeierstrassCurve.baseChange`. -/
instance isElliptic_baseChange [E.IsElliptic] : (E.baseChange A).IsElliptic :=
  inferInstanceAs (E.map _).IsElliptic

/-- The `j`-invariant of a base change is the image of the `j`-invariant. This is Mathlib's
`WeierstrassCurve.map_j` in the `baseChange` spelling. -/
@[simp]
theorem baseChange_j [E.IsElliptic] : (E.baseChange A).j = algebraMap R A E.j :=
  -- `baseChange` is by definition `map` along `algebraMap R A`
  E.map_j (algebraMap R A)

/-- When the base change of a Weierstrass equation to a field is elliptic, its `j`-invariant is the
fraction `c₄³ / Δ` of the images of `c₄` and `Δ`. The original equation need not be elliptic: its
discriminant may be a nonunit, as for an equation over a domain read over the fraction field. -/
theorem baseChange_j_eq_div {F : Type*} [Field F] [Algebra R F] [(E.baseChange F).IsElliptic] :
    (E.baseChange F).j = algebraMap R F E.c₄ ^ 3 / algebraMap R F E.Δ := by
  rw [j_eq, baseChange, map_c₄, map_Δ, div_eq_inv_mul]

variable {E} in
/-- Ellipticity is reflected by local homomorphisms of coefficient rings, for instance by
faithfully flat extensions. -/
theorem isElliptic_map_iff {A : Type*} [CommRing A] (φ : R →+* A) [IsLocalHom φ] :
    (E.map φ).IsElliptic ↔ E.IsElliptic := by
  rw [isElliptic_iff, isElliptic_iff, map_Δ, isUnit_map_iff]

/-- A Weierstrass curve over a product of rings is elliptic if and only if all its components
are. -/
theorem isElliptic_iff_forall_map_evalRingHom {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    {W : WeierstrassCurve (Π i, R i)} :
    W.IsElliptic ↔ ∀ i, (W.map (Pi.evalRingHom R i)).IsElliptic := by
  simp only [isElliptic_iff, map_Δ, Pi.isUnit_iff, Pi.evalRingHom_apply]

/-- Weierstrass curves over the factors of a product of rings are the components of a Weierstrass
curve over the product. -/
theorem exists_forall_map_evalRingHom_eq {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    (W : ∀ i, WeierstrassCurve (R i)) :
    ∃ W' : WeierstrassCurve (Π i, R i), ∀ i, W'.map (Pi.evalRingHom R i) = W i :=
  ⟨⟨fun i ↦ (W i).a₁, fun i ↦ (W i).a₂, fun i ↦ (W i).a₃, fun i ↦ (W i).a₄, fun i ↦ (W i).a₆⟩,
    fun i ↦ by ext <;> simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, Pi.evalRingHom_apply]⟩

/-- `c₄ ≠ 0` survives base change along an injection, since `c₄` of the base change is the
image of `c₄`. Stated on `c₄` rather than on `j`: nothing here needs `[IsReduced R]` or the
`j`-criterion — nor even that `E` be elliptic — and a caller with `j ≠ 0` gets the hypothesis from
`j_eq_zero_iff`. -/
theorem baseChange_c₄_ne_zero (hRA : Function.Injective (algebraMap R A)) (hc₄ : E.c₄ ≠ 0) :
    (E.baseChange A).c₄ ≠ 0 := by
  rwa [baseChange, map_c₄, map_ne_zero_iff _ hRA]

/-- `c₆ ≠ 0` survives base change along an injection. The companion of
`baseChange_c₄_ne_zero`; a caller with `j ≠ 1728` gets the hypothesis from `j_eq_1728_iff`. -/
theorem baseChange_c₆_ne_zero (hRA : Function.Injective (algebraMap R A)) (hc₆ : E.c₆ ≠ 0) :
    (E.baseChange A).c₆ ≠ 0 := by
  rwa [baseChange, map_c₆, map_ne_zero_iff _ hRA]

/-- **Base change is transitive**: base changing along `R → A` and then along `A → B` is base
changing along `R → B`, for a scalar tower `R → A → B`. Stated in the `baseChange` spelling, so
it rewrites directly in goals phrased that way. -/
@[simp]
theorem baseChange_baseChange (B : Type*) [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] : (E.baseChange A).baseChange B = E.baseChange B :=
  E.map_baseChange (Algebra.ofId A B)

/-- The discriminant of a base change is the image of the discriminant, stated against an
equation `W` known to be the base change of `W₀`. -/
theorem algebraMap_Δ_of_baseChange_eq {W₀ : WeierstrassCurve R} {W : WeierstrassCurve A}
    (h : W₀.baseChange A = W) : algebraMap R A W₀.Δ = W.Δ := by
  rw [← h, baseChange, map_Δ]

/-- The invariant `c₄` of a base change is the image of `c₄`, stated against an equation `W`
known to be the base change of `W₀`. -/
theorem algebraMap_c₄_of_baseChange_eq {W₀ : WeierstrassCurve R} {W : WeierstrassCurve A}
    (h : W₀.baseChange A = W) : algebraMap R A W₀.c₄ = W.c₄ := by
  rw [← h, baseChange, map_c₄]

/-- The invariant `c₆` of a base change is the image of `c₆`, stated against an equation `W`
known to be the base change of `W₀`. -/
theorem algebraMap_c₆_of_baseChange_eq {W₀ : WeierstrassCurve R} {W : WeierstrassCurve A}
    (h : W₀.baseChange A = W) : algebraMap R A W₀.c₆ = W.c₆ := by
  rw [← h, baseChange, map_c₆]

end BaseChange

section RingEquiv

variable {S : Type*} [CommRing S]

/-- Mapping along a ring isomorphism `σ` and then along `σ.symm` gives back the original
equation. -/
@[simp]
theorem map_map_symm (σ : R ≃+* S) (W : WeierstrassCurve R) :
    (W.map (σ : R →+* S)).map (σ.symm : S →+* R) = W := by
  rw [map_map, RingEquiv.symm_comp, map_id]

/-- Mapping along `σ.symm` and then along a ring isomorphism `σ` gives back the original
equation. -/
@[simp]
theorem map_symm_map (σ : R ≃+* S) (W : WeierstrassCurve S) :
    (W.map (σ.symm : S →+* R)).map (σ : R →+* S) = W := by
  rw [map_map, RingEquiv.comp_symm, map_id]

end RingEquiv

end Invariants

/-! ## The cusp curve -/

variable (R : Type*)

section Zero

variable [Zero R]

/-- The cusp curve `Y² = X³`, all of whose coefficients are `0`; it needs only a `0` in `R`. -/
def cusp : Affine R := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 0 }

/-- Every coefficient of the cusp curve vanishes, and likewise for `cusp_a₂` through `cusp_a₆`.
The definition body is unexposed, so these are how a consumer projects out of `cusp` — for instance
when specialising the universal curve along it. -/
@[simp] theorem cusp_a₁ : (cusp R).a₁ = 0 := by rfl
/-- The `a₂` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₂ : (cusp R).a₂ = 0 := by rfl
/-- The `a₃` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₃ : (cusp R).a₃ = 0 := by rfl
/-- The `a₄` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₄ : (cusp R).a₄ = 0 := by rfl
/-- The `a₆` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₆ : (cusp R).a₆ = 0 := by rfl

end Zero

/-- `(1, 1)` lies on the cusp curve `Y² = X³`, over any commutative ring.

The case `R = ℤ` is the one the universal curve uses: specializing along that point is the cheap
route to nonvanishing statements, since `ψₙ(1,1) = n`, so a universal quantity that vanished would
have to vanish in `ℤ`. -/
theorem equation_cusp_one_one [CommRing R] : (cusp R).Equation 1 1 := by
  simp [Affine.equation_iff]

end WeierstrassCurve

end
