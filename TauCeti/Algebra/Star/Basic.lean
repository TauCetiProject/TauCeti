/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Center
public import Mathlib.Algebra.Star.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

/-!
# Involution-closed absorption, proper-star annihilators, scalar commutation, and star-linearity

In any magma `A` with an antimultiplicative involution (`StarMul A`), a subset closed under `star`
(`StarMemClass S A`) that absorbs multiplication by ambient elements on the left also absorbs
multiplication on the right via `x * a = star (star a * star x)`, and the double commutant of
such a subset is again closed under `star`. Similarly, in a star module over `R` with `StarMul A`
and `IsScalarTower R A A`, applying `star` shows that scalars commute with left multiplication
(`x * (c • y) = c • (x * y)`), so `SMulCommClass R A A` is automatic.

In a star ring whose star is proper (`IsProperStar`: `star x * x = 0` forces `x = 0`), such as a
C⋆-algebra, an element killed by every two-sided multiplication `star d * X * c` vanishes. This is
how entrywise identities are read off from sesquilinear forms with coefficients in the ring, for
instance for matrices over a C⋆-algebra. Properness itself follows from a positive functional:
an involution with `t (x x*) > 0` for every `x ≠ 0`, for an additive `t`, is proper.

In particular, a ring with proper star has zero left and right annihilators. These are recorded
as the instances `FaithfulSMul Rᵐᵒᵖ R` and `FaithfulSMul R R` for the actions of `R` on itself by
right and left multiplication, which is how nondegeneracy enters the theory of double
centralizers.

A star-linear (conjugate-linear) equivalence `V ≃ₗ⋆[S] W` is linear over any scalars `R` acting on
`S` with trivial star (`LinearEquiv.restrictScalarsₛₗ`). For example, a conjugate-linear
equivalence of complex vector spaces is real-linear. When `2` is invertible in such scalars, the
skew-adjoint part `skewAdjointPart R x` of a skew-adjoint element `x` is `x` itself.

## Main results

* `StarMemClass.mul_mem_right_of_mul_mem_left`: left absorption implies right absorption on
  star-closed subsets.
* `TauCeti.image_star_range_mul_left`, `TauCeti.image_star_range_mul_right`,
  `IsSelfAdjoint.image_star_range_mul_left`, `IsSelfAdjoint.image_star_range_mul_right`: `star`
  maps the left-multiplication range `h * A` onto `A * star h` (and vice versa), swapping `h * A`
  and `A * h` when `h` is self-adjoint.
* `StarMemClass.star_mem_centralizer_centralizer`: the double commutant of a star-closed subset
  is star-closed.
* `TauCeti.star_zero_of_starMul`: a multiplicative involution fixes the absorbing zero, by
  `map_zero` for `starMulEquiv`.
* `TauCeti.exists_left_identity_iff` and `TauCeti.exists_right_identity_iff`: in a magma with an
  antimultiplicative involution, a left (respectively, right) identity exists if and only if a
  two-sided identity exists.
* `TauCeti.isProperStar_of_forall_pos_mul_star`: an involution with a positive functional
  `t (x x*) > 0` is proper.
* `TauCeti.eq_zero_of_forall_star_mul_mul_eq_zero`: if `star d * X * c = 0` for all `c` and
  `d`, then `X = 0`.
* `TauCeti.faithfulSMul_mulOpposite_of_isProperStar`: if `c * x = c * y` for all `c`, then
  `x = y`.
* `TauCeti.faithfulSMul_of_isProperStar`: if `x * c = y * c` for all `c`, then `x = y`.
* `TauCeti.star_algebraMap`: the involution of a star module over a ring with trivial involution
  fixes the image of `algebraMap`.
* `TauCeti.mul_smul_comm_of_starModule`: in a star module with a multiplicative star and a scalar
  tower, scalars commute with left multiplication, so no `SMulCommClass` assumption is needed
  there; `TauCeti.smulCommClass_of_starModule` is the class itself.
* `TauCeti.ringInverse_add_star_ringInverse_add_mul_eq_zero_of_add_star_add_eq_zero`: in a
  commutative ring with involution, `b + star b + c = 0` implies
  `b⁻¹ + star b⁻¹ + b⁻¹ star b⁻¹ c = 0` for `b⁻¹ = Ring.inverse b`, also when `b` is not a unit.
* `TauCeti.star_eq_div_of_star_mul_self_eq`: in a division ring with involution,
  `star z * z = a` implies `star z = a / z`, also at `z = 0`.
* `TauCeti.map_star_comm_of_algebraMap_injective`: if an injective `algebraMap R A` carries `τ`
  to `σ` and `σ` commutes with `star`, then so does `τ`.
* `skewAdjoint.coe_skewAdjointPart_apply`: the skew-adjoint part of a skew-adjoint element is the
  element itself.
* `LinearEquiv.restrictScalarsₛₗ`: a star-linear equivalence over `S` is `R`-linear when `R` acts
  on `S` with trivial star.
* `Units.star_inv_mul_eq_of_star_mul_mul_eq`: for a unit `x` of a monoid with an
  antimultiplicative involution, `x* A x = B` implies `(x⁻¹)* B = A x`.
* `Units.star_mul_inv_mul_eq_of_star_mul_mul_eq`: if `x* A x = D` and `y* B y = D` for units `x`
  and `y`, then `(x y⁻¹)* A (x y⁻¹) = B`.
* `Units.star_neg`: in a star ring, `star (-u) = -star u` for a unit `u`; in particular `star`
  fixes the unit `-1`.
* `Units.star_neg_mul_neg`: in a star ring, `star (-u) * -u = star u * u` for a unit `u`.
* `RingEquiv.toRingHom_starRingAut`: the ring map underlying `starRingAut` is `starRingEnd R`.
* `RingHom.star_comp_right`: conjugating a ring homomorphism into a star ring commutes with
  precomposition.
-/

public section

/-- A subset closed under the involution and under left multiplication by ambient elements is also
closed under right multiplication, via `x * a = star (star a * star x)`. -/
theorem StarMemClass.mul_mem_right_of_mul_mem_left {S A : Type*} [Mul A] [StarMul A]
    [SetLike S A] [StarMemClass S A] {s : S}
    (hmul : ∀ a : A, ∀ x ∈ s, a * x ∈ s) (a : A) {x : A} (hx : x ∈ s) : x * a ∈ s := by
  simpa only [star_mul, star_star] using star_mem (hmul (star a) (star x) (star_mem hx))

/-- In a magma with an antimultiplicative involution, `star` maps `h * A` onto `A * star h`. -/
theorem TauCeti.image_star_range_mul_left {A : Type*} [Mul A] [StarMul A] (h : A) :
    star '' Set.range (fun a : A => h * a) = Set.range (fun a : A => a * star h) := by
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨star a, (star_mul h a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨h * star a, ⟨star a, rfl⟩, by rw [star_mul, star_star]⟩

/-- In a magma with an antimultiplicative involution, `star` maps `A * h` onto `star h * A`. -/
theorem TauCeti.image_star_range_mul_right {A : Type*} [Mul A] [StarMul A] (h : A) :
    star '' Set.range (fun a : A => a * h) = Set.range (fun a : A => star h * a) := by
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨star a, (star_mul a h).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨star a * h, ⟨star a, rfl⟩, by rw [star_mul, star_star]⟩

/-- For a self-adjoint element `h`, `star` maps `h * A` onto `A * h`. -/
theorem IsSelfAdjoint.image_star_range_mul_left {A : Type*} [Mul A] [StarMul A] {h : A}
    (hh : IsSelfAdjoint h) :
    star '' Set.range (fun a : A => h * a) = Set.range (fun a : A => a * h) := by
  simpa only [hh.star_eq] using TauCeti.image_star_range_mul_left h

/-- For a self-adjoint element `h`, `star` maps `A * h` onto `h * A`. -/
theorem IsSelfAdjoint.image_star_range_mul_right {A : Type*} [Mul A] [StarMul A] {h : A}
    (hh : IsSelfAdjoint h) :
    star '' Set.range (fun a : A => a * h) = Set.range (fun a : A => h * a) := by
  simpa only [hh.star_eq] using TauCeti.image_star_range_mul_right h

/-- The double commutant `s''` of a subset closed under the involution is closed under the
involution. -/
theorem StarMemClass.star_mem_centralizer_centralizer {S A : Type*} [Mul A] [StarMul A]
    [SetLike S A] [StarMemClass S A] (s : S) {x : A}
    (hx : x ∈ (s : Set A).centralizer.centralizer) :
    star x ∈ (s : Set A).centralizer.centralizer :=
  Set.star_mem_centralizer' (fun _ ha => Set.star_mem_centralizer' (fun _ => star_mem) ha) hx

namespace TauCeti

/-- A multiplicative involution fixes the absorbing zero without an additive star assumption. -/
@[simp]
theorem star_zero_of_starMul {A : Type*} [MulZeroClass A] [StarMul A] : star (0 : A) = 0 := by
  apply MulOpposite.op_injective
  simpa only [starMulEquiv_apply, MulOpposite.op_zero] using
    map_zero (starMulEquiv : A ≃* Aᵐᵒᵖ)

/-- In a magma with an antimultiplicative involution, a left identity exists if and only if a
two-sided identity exists. -/
theorem exists_left_identity_iff {A : Type*} [Mul A] [StarMul A] :
    (∃ e : A, ∀ b : A, e * b = b) ↔ ∃ e : A, ∀ b : A, e * b = b ∧ b * e = b := by
  refine ⟨?_, fun ⟨e, he⟩ ↦ ⟨e, fun b ↦ (he b).1⟩⟩
  rintro ⟨e, hleft⟩
  have hright (b : A) : b * star e = b := by
    simpa only [star_mul, star_star] using congrArg star (hleft (star b))
  have heStar : e = star e := (hright e).symm.trans (hleft (star e))
  exact ⟨e, fun b ↦ ⟨hleft b, heStar ▸ hright b⟩⟩

/-- In a magma with an antimultiplicative involution, a right identity exists if and only if a
two-sided identity exists. -/
theorem exists_right_identity_iff {A : Type*} [Mul A] [StarMul A] :
    (∃ e : A, ∀ b : A, b * e = b) ↔ ∃ e : A, ∀ b : A, e * b = b ∧ b * e = b := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨e, fun b ↦ (he b).2⟩⟩
  obtain ⟨e', he'⟩ := (exists_left_identity_iff (A := Aᵐᵒᵖ)).mp
    ⟨MulOpposite.op e, fun b ↦ MulOpposite.unop_injective (by simpa using he b.unop)⟩
  exact ⟨e'.unop, fun b ↦
    ⟨by simpa using congrArg MulOpposite.unop (he' (MulOpposite.op b)).2,
      by simpa using congrArg MulOpposite.unop (he' (MulOpposite.op b)).1⟩⟩

/-- An involution with `t (x x*) > 0` for every `x ≠ 0`, for some additive map `t` to a preorder,
is proper. -/
theorem isProperStar_of_forall_pos_mul_star {R M : Type*} [NonUnitalSemiring R] [StarRing R]
    [AddMonoid M] [Preorder M] (t : R →+ M) (h : ∀ x : R, x ≠ 0 → 0 < t (x * star x)) :
    IsProperStar R where
  eq_zero_of_star_mul_self_eq_zero {x} hx := by
    by_contra hx0
    have := h (star x) (star_ne_zero.mpr hx0)
    rw [star_star, hx, map_zero] at this
    exact lt_irrefl _ this

variable {R : Type*} [NonUnitalSemiring R] [StarRing R] [IsProperStar R]

/-- In a star ring with proper star, an element annihilated by every two-sided multiplication
vanishes. -/
theorem eq_zero_of_forall_star_mul_mul_eq_zero {X : R} (h : ∀ c d : R, star d * X * c = 0) :
    X = 0 := by
  have h' : star (X * star X) * (X * star X) = 0 := by
    simpa [star_mul, mul_assoc] using h (star X) (X * star X)
  exact mul_star_self_eq_zero.mp (star_mul_self_eq_zero.mp h')

section Ring

variable {R : Type*} [NonUnitalRing R]

/-- In a ring with proper star, an element `x` with `c * x = 0` for every `c` vanishes:
the action of `Rᵐᵒᵖ` on `R` by right multiplication is faithful. -/
instance faithfulSMul_mulOpposite_of_isProperStar [Star R] [IsProperStar R] :
    FaithfulSMul Rᵐᵒᵖ R where
  eq_of_smul_eq_smul {x y} h := MulOpposite.unop_injective <| sub_eq_zero.mp <|
    star_mul_self_eq_zero.mp <| by
      simpa [mul_sub, sub_eq_zero, MulOpposite.smul_eq_mul_unop] using h (star (x.unop - y.unop))

/-- In a ring with proper involutive star, an element `x` with `x * c = 0` for every `c`
vanishes: the action of `R` on itself by left multiplication is faithful. -/
instance faithfulSMul_of_isProperStar [InvolutiveStar R] [IsProperStar R] :
    FaithfulSMul R R where
  eq_of_smul_eq_smul {x y} h := by
    have h' : star (star (x - y)) * star (x - y) = 0 := by
      simpa [sub_mul, sub_eq_zero] using h (star (x - y))
    have hs : star (x - y) = 0 := star_mul_self_eq_zero.mp h'
    exact sub_eq_zero.mp (star_mul_self_eq_zero.mp (by rw [hs, zero_mul]))

end Ring

end TauCeti

namespace TauCeti

variable {R A : Type*} [Star R] [Mul A] [StarMul A] [SMul R A] [StarModule R A]
  [IsScalarTower R A A]

/-- **Scalars commute with left multiplication in a star module.** If `A` has a multiplicative
star (`StarMul A`) and is a star module over `R` with `IsScalarTower R A A`, then
`x * (c • y) = c • (x * y)`. In particular `SMulCommClass R A A` is automatic. -/
theorem mul_smul_comm_of_starModule (c : R) (x y : A) : x * (c • y) = c • (x * y) := by
  -- apply `star`, which turns the goal into the identity `(star c • star y) * star x =
  -- star c • (star y * star x)`, an instance of `IsScalarTower R A A`
  apply star_injective
  rw [star_mul, star_smul, smul_mul_assoc, star_smul, star_mul]

variable (R A) in
/-- In a star module with a multiplicative star, `(c • x) * y = c • (x * y)` implies
`SMulCommClass R A A`. This is not an instance, since `SMulCommClass R A A` is usually found from
other structure. -/
theorem smulCommClass_of_starModule : SMulCommClass R A A where
  smul_comm c x y := (mul_smul_comm_of_starModule c x y).symm

end TauCeti

namespace TauCeti

/-- The involution fixes the image of a ring with trivial involution. -/
@[simp]
theorem star_algebraMap {F E : Type*} [CommSemiring F] [StarMul F] [TrivialStar F] [Semiring E]
    [StarMul E] [Algebra F E] [StarModule F E] (r : F) :
    star (algebraMap F E r) = algebraMap F E r := by
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_trivial, star_one]

/-- Admissibility for the scalar equation `a + star a + a * star a * d = 0` is preserved by
conjugating the parameter. -/
theorem add_star_add_mul_eq_zero_star {R : Type*} [CommSemiring R] [StarRing R]
    {a d : R} (ha : a + star a + a * star a * d = 0) :
    star a + star (star a) + star a * star (star a) * d = 0 := by
  rw [star_star, add_comm (star a), mul_comm (star a), ha]

/-- Two parameters admissible for a star-fixed scalar `d` compose to the admissible parameter
`a + b + a * b * d`. -/
theorem add_star_add_mul_eq_zero_add_add_mul {R : Type*} [CommSemiring R] [StarRing R]
    {a b d : R} (hd : star d = d) (ha : a + star a + a * star a * d = 0)
    (hb : b + star b + b * star b * d = 0) :
    let c := a + b + a * b * d
    c + star c + c * star c * d = 0 := by
  dsimp only
  simp only [star_add, star_mul, hd]
  calc
    _ = (1 + (b + star b) * d + b * star b * d ^ 2) *
        (a + star a + a * star a * d) + (b + star b + b * star b * d) := by ring
    _ = 0 := by rw [ha, hb, mul_zero, add_zero]

/-- The reflection parameter `-(2 / d)` is admissible for every star-fixed scalar `d`, including
`d = 0` and characteristic two. -/
theorem neg_two_div_add_star_add_mul_eq_zero {K : Type*} [Field K] [StarRing K]
    {d : K} (hd : star d = d) :
    let a := -(2 / d)
    a + star a + a * star a * d = 0 := by
  dsimp only
  simp only [star_neg, star_div₀, star_ofNat, hd]
  by_cases h : d = 0
  · simp [h]
  · simp only [div_eq_mul_inv]
    calc
      _ = (4 * (d⁻¹ * d) - 4) * d⁻¹ := by ring
      _ = 0 := by rw [inv_mul_cancel₀ h]; ring

/-- **Inverting a solution of `b + star b + c = 0`.** In a commutative ring with involution, if
`b + star b + c = 0`, then `b⁻¹ + star b⁻¹ + b⁻¹ * star b⁻¹ * c = 0` for the inverse
`b⁻¹ = Ring.inverse b`; this also holds when `b` is not a unit, where `Ring.inverse b = 0`. For
`c = ⟨v, v⟩` the value of a Hermitian form, it says that `b⁻¹` is an admissible parameter for a
unitary transvection along `v`. -/
theorem ringInverse_add_star_ringInverse_add_mul_eq_zero_of_add_star_add_eq_zero {R : Type*}
    [CommRing R] [StarRing R] {b c : R} (h : b + star b + c = 0) :
    Ring.inverse b + star (Ring.inverse b) + Ring.inverse b * star (Ring.inverse b) * c = 0 := by
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    rw [Ring.inverse_unit, ← Units.coe_star_inv]
    rw [← Units.coe_star] at h
    linear_combination (↑u⁻¹ * ↑(star u)⁻¹ : R) * h - (↑(star u)⁻¹ : R) * u.inv_mul -
      (↑u⁻¹ : R) * (star u).inv_mul
  · simp [Ring.inverse_non_unit b hb]

/-- In a division ring with involution, if `star z * z = a`, then `star z = a / z`; this also holds
at `z = 0`, where `a / z = 0`. -/
theorem star_eq_div_of_star_mul_self_eq {K : Type*} [DivisionRing K] [StarRing K] {z a : K}
    (h : star z * z = a) : star z = a / z := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [star_zero, div_zero]
  · rw [eq_div_iff h0, h]

/-- If the injective `algebraMap R A` of a star module carries `τ` to `σ`, and `σ` commutes with
`star`, then `τ` commutes with `star`. -/
theorem map_star_comm_of_algebraMap_injective {R A : Type*} [CommSemiring R] [StarRing R]
    [Semiring A] [StarMul A] [Algebra R A] [StarModule R A] {τ : R → R} {σ : A → A}
    (h_inj : Function.Injective (algebraMap R A)) (hσ : ∀ x, σ (star x) = star (σ x))
    (hιτ : ∀ x, algebraMap R A (τ x) = σ (algebraMap R A x)) (x : R) :
    τ (star x) = star (τ x) :=
  h_inj (by rw [hιτ, algebraMap_star_comm, hσ, ← hιτ, algebraMap_star_comm])

end TauCeti

/-- If `2` is invertible in a ring of scalars, the skew-adjoint part of a skew-adjoint element is
the element itself: the skew-adjoint analogue of `IsSelfAdjoint.coe_selfAdjointPart_apply`. -/
theorem skewAdjoint.coe_skewAdjointPart_apply (R : Type*) {A : Type*} [Semiring R] [StarMul R]
    [TrivialStar R] [Invertible (2 : R)] [AddCommGroup A] [Module R A] [StarAddMonoid A]
    [StarModule R A] {x : A} (hx : x ∈ skewAdjoint A) : (skewAdjointPart R x : A) = x :=
  congrArg Subtype.val (LinearMap.congr_fun (skewAdjointPart_comp_subtype_skewAdjoint R) ⟨x, hx⟩)

namespace LinearEquiv

variable (R : Type*) {S V W : Type*} [Semiring R] [Star R] [TrivialStar R] [CommSemiring S]
  [StarRing S] [SMul R S] [StarModule R S] [AddCommMonoid V] [Module R V] [Module S V]
  [IsScalarTower R S V] [AddCommMonoid W] [Module R W] [Module S W] [IsScalarTower R S W]

/-- A star-linear (conjugate-linear) equivalence over `S` is linear over any scalars `R` with
trivial star that act on `S`, `V` and `W` through scalar towers `R → S`: the star of `S` fixes the
images `r • 1` of these scalars. For example, a conjugate-linear equivalence of complex vector
spaces is real-linear. -/
def restrictScalarsₛₗ (f : V ≃ₗ⋆[S] W) : V ≃ₗ[R] W where
  toFun := f
  invFun := f.symm
  map_add' := map_add f
  -- `r • x = (r • 1 : S) • x`, and the star of `S` fixes `r • 1`.
  map_smul' r x := by simpa [starRingEnd_apply] using f.map_smulₛₗ (r • (1 : S)) x
  left_inv := f.left_inv
  right_inv := f.right_inv

@[simp]
theorem coe_restrictScalarsₛₗ (f : V ≃ₗ⋆[S] W) : ⇑(f.restrictScalarsₛₗ R) = f :=
  (rfl)

@[simp]
theorem restrictScalarsₛₗ_symm (f : V ≃ₗ⋆[S] W) :
    (f.restrictScalarsₛₗ R).symm = f.symm.restrictScalarsₛₗ R :=
  (rfl)

end LinearEquiv

namespace Units

/-- An equation `x* A x = B` for a unit `x` of a monoid with an antimultiplicative involution
gives `(x⁻¹)* B = A x`, by multiplying by `(x⁻¹)*` on the left. For matrices this turns a frame
equation `x* J x = B` into `(x⁻¹)* B = J x`. -/
theorem star_inv_mul_eq_of_star_mul_mul_eq {R : Type*} [Monoid R] [StarMul R] {x : Rˣ}
    {A B : R} (h : star (x : R) * A * x = B) : star (↑x⁻¹ : R) * B = A * x := by
  simp [← h, ← mul_assoc, ← star_mul]

/-- If `x* A x = D` and `y* B y = D` for units `x` and `y` of a monoid with an antimultiplicative
involution, then `(x y⁻¹)* A (x y⁻¹) = B`. For matrices, two frames carrying `A` and `B` to the
same `D` give a congruence from `A` to `B`. -/
theorem star_mul_inv_mul_eq_of_star_mul_mul_eq {R : Type*} [Monoid R] [StarMul R] {x y : Rˣ}
    {A B D : R} (hx : star (x : R) * A * x = D) (hy : star (y : R) * B * y = D) :
    star (↑(x * y⁻¹) : R) * A * ↑(x * y⁻¹) = B := by
  calc _ = star (↑y⁻¹ : R) * (star ↑x * A * ↑x) * ↑y⁻¹ := by
        simp only [Units.val_mul, star_mul, mul_assoc]
    _ = B := by rw [hx, star_inv_mul_eq_of_star_mul_mul_eq hy, Units.mul_inv_cancel_right]

variable {R : Type*} [Ring R] [StarRing R]

/-- The star of the negation of a unit of a star ring is the negation of its star. -/
@[simp]
theorem star_neg (u : Rˣ) : star (-u) = -star u :=
  Units.ext (_root_.star_neg (u : R))

/-- Negating a unit `u` of a star ring keeps its norm `star u * u`. -/
theorem star_neg_mul_neg (u : Rˣ) : star (-u) * -u = star u * u := by
  rw [Units.star_neg, neg_mul_neg]

end Units

namespace RingEquiv

variable {R : Type*} [CommSemiring R] [StarRing R]

/-- The ring map underlying the star ring automorphism `starRingAut` is `starRingEnd R`. -/
@[simp]
theorem toRingHom_starRingAut : ((starRingAut : R ≃+* R) : R →+* R) = starRingEnd R :=
  rfl

end RingEquiv

namespace RingHom

variable {R S T : Type*} [CommSemiring R] [StarRing R] [NonAssocSemiring S] [NonAssocSemiring T]

/-- Conjugating a ring homomorphism precomposed with `f` is precomposing its conjugate with `f`:
`conj ∘ (ψ ∘ f) = (conj ∘ ψ) ∘ f`. -/
theorem star_comp_right (ψ : S →+* R) (f : T →+* S) : star (ψ.comp f) = (star ψ).comp f :=
  (rfl)

end RingHom
