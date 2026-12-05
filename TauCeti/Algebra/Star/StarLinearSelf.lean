/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Algebra.Star.StarRingHom
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Conjugate-linear self-maps of a commutative star ring

Let `E` be a commutative ring with an involution `a ↦ conj a` (a `StarRing`), for instance a CM
field or a finite product of CM fields with complex conjugation. The conjugate-linear self-maps of
`E`, the additive maps `f : E → E` with `f (a x) = conj a f (x)`, form the type `E →ₗ⋆[E] E`. It is
an `E`-module through the values of the maps, and evaluation at `1` identifies it with `E`
(`TauCeti.StarLinearSelf.equivSelf`): the map with value `a` at `1` is `f_a (x) = a · conj x`. The
composite of two conjugate-linear maps is linear, and `f_a ∘ f_b` is multiplication by `a · conj b`
(`TauCeti.StarLinearSelf.comp_eq_smul_id`); in particular `f_a ∘ f_a` is multiplication by
`a · conj a`.

For a commutative star ring that is a `ℚ`-algebra, the space carries the rational bilinear form
`[f, g] = Tr_{E/ℚ}(f(1) · conj (g(1)))`, `TauCeti.StarLinearSelf.traceForm`, and the quadratic
form `Q(f) = Tr_{E/ℚ}(f(1) · conj (f(1))) / 2`, `TauCeti.StarLinearSelf.normForm`, whose polar
form is `[·, ·]`. For a CM field `E` with maximal real subfield `F`,
`Q(f_a) = Tr_{F/ℚ}(a · conj a)`. With the integral lattice coming from the ring of integers and
the positive metric on its complexification, this is the standard quadratic CM line of Andreatta,
Goren, Howard and Madapusi Pera; the CM-field statements are in
`TauCeti.NumberTheory.NumberField.CMField.StandardQuadraticLine`. A star ring isomorphism
transports the conjugate-linear self-maps and is an isometry of the norm forms
(`TauCeti.StarLinearSelf.normFormIsometryEquiv`).

## Main definitions

* `TauCeti.StarLinearSelf.equivSelf E`: evaluation at `1`, an `E`-linear isomorphism
  `(E →ₗ⋆[E] E) ≃ₗ[E] E`, with inverse `a ↦ (x ↦ a · conj x)`.
* `TauCeti.StarLinearSelf.traceForm E`: the rational bilinear form `Tr_{E/ℚ}(f(1) · conj (g(1)))`.
* `TauCeti.StarLinearSelf.normForm E`: the rational quadratic form
  `Tr_{E/ℚ}(f(1) · conj (f(1))) / 2`.
* `TauCeti.StarLinearSelf.congr e`: transport of conjugate-linear self-maps along a star ring
  isomorphism `e`, `f ↦ e ∘ f ∘ e⁻¹`.
* `TauCeti.StarLinearSelf.normFormIsometryEquiv e`: this transport as an isometry of norm forms.

## Main results

* `TauCeti.StarLinearSelf.apply_eq_mul_star`: every conjugate-linear self-map is
  `x ↦ f(1) · conj x`.
* `TauCeti.StarLinearSelf.comp_eq_smul_id`: `f ∘ g` is multiplication by `f(1) · conj (g(1))`.
* `TauCeti.StarLinearSelf.traceForm_isSymm`: the trace form is symmetric.
* `TauCeti.StarLinearSelf.polar_normForm`: the polar form of the norm form is the trace form.

## References

* F. Andreatta, E. Z. Goren, B. Howard, K. Madapusi Pera, *Faltings heights of abelian varieties
  with complex multiplication*, Ann. of Math. 187 (2018), §3.6 and §9.4.
-/

public section

noncomputable section

namespace TauCeti

namespace StarLinearSelf

section CommSemiring

variable (E : Type*) [CommSemiring E] [StarRing E]

/-- **Evaluation at `1`** identifies the conjugate-linear self-maps of a commutative star ring
`E` with `E`, `E`-linearly for the action of `E` through the values of the maps. The inverse sends
`a` to the map `x ↦ a · conj x` (`TauCeti.StarLinearSelf.equivSelf_symm_apply`). -/
def equivSelf : (E →ₗ⋆[E] E) ≃ₗ[E] E :=
  ((Module.Basis.singleton Unit E).semilinearMapEquivFun E (starRingEnd E)).trans
    (LinearEquiv.funUnique Unit E E)

variable {E}

@[simp]
theorem equivSelf_apply (f : E →ₗ⋆[E] E) : equivSelf E f = f 1 := by
  simp [equivSelf]

/-- A conjugate-linear self-map is multiplication of the conjugate by its value at `1`. -/
theorem apply_eq_mul_star (f : E →ₗ⋆[E] E) (x : E) : f x = f 1 * star x := by
  simpa [mul_comm, starRingEnd_apply] using f.map_smulₛₗ x 1

@[simp]
theorem equivSelf_symm_apply (a x : E) : (equivSelf E).symm a x = a * star x := by
  rw [apply_eq_mul_star, ← equivSelf_apply, LinearEquiv.apply_symm_apply]

/-- **The composite of two conjugate-linear self-maps** is the linear map of multiplication by
`f(1) · conj (g(1))`, the value of the Hermitian form `⟨f, g⟩`. In particular `f_a ∘ f_a` is
multiplication by `a · conj a` (`TauCeti.StarLinearSelf.equivSelf_symm_comp_equivSelf_symm`). -/
theorem comp_eq_smul_id (f g : E →ₗ⋆[E] E) :
    (f.comp g : E →ₗ[E] E) = (f 1 * star (g 1)) • LinearMap.id :=
  LinearMap.ext_ring <| by simp [apply_eq_mul_star f (g 1)]

/-- The composite of `x ↦ a · conj x` and `x ↦ b · conj x` is multiplication by `a · conj b`. -/
theorem equivSelf_symm_comp_equivSelf_symm (a b : E) :
    (((equivSelf E).symm a).comp ((equivSelf E).symm b) : E →ₗ[E] E) =
      (a * star b) • LinearMap.id := by
  rw [comp_eq_smul_id, ← equivSelf_apply, ← equivSelf_apply (E := E) ((equivSelf E).symm b),
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable (E) in
/-- The conjugate-linear self-maps of a commutative star ring that is finite over a ring `R` form
a finite `R`-module, through evaluation at `1`. -/
instance {R : Type*} [CommSemiring R] [Algebra R E] [Module.Finite R E] :
    Module.Finite R (E →ₗ⋆[E] E) :=
  Module.Finite.equiv ((equivSelf E).restrictScalars R).symm

end CommSemiring

section CommRing

variable (E : Type*) [CommRing E] [StarRing E] [Algebra ℚ E]

/-- Evaluation at `1`, as a rational linear map. -/
private abbrev evalOne : (E →ₗ⋆[E] E) →ₗ[ℚ] E := (equivSelf E).toLinearMap.restrictScalars ℚ

/-- **The trace form** `[f, g] = Tr_{E/ℚ}(f(1) · conj (g(1)))` on the conjugate-linear
self-maps of a commutative star ring `E` that is a `ℚ`-algebra. Under evaluation at `1` it is the
form `Tr_{E/ℚ}(a · conj b)` on `E`; it is the polar form of `TauCeti.StarLinearSelf.normForm`. -/
def traceForm : LinearMap.BilinForm ℚ (E →ₗ⋆[E] E) :=
  (Algebra.traceForm ℚ E).compl₁₂ (evalOne E)
    ((starRingAut (R := E)).toRatAlgEquiv.toLinearMap ∘ₗ evalOne E)

variable {E}

@[simp]
theorem traceForm_apply (f g : E →ₗ⋆[E] E) :
    traceForm E f g = Algebra.trace ℚ E (f 1 * star (g 1)) := by
  simp [traceForm, starRingAut_apply]

/-- The trace form is symmetric. -/
theorem traceForm_isSymm : (traceForm E).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr fun f g ↦ by
    rw [traceForm_apply, traceForm_apply,
      ← Algebra.trace_eq_of_algEquiv (starRingAut (R := E)).toRatAlgEquiv,
      RingEquiv.coe_toRatAlgEquiv, starRingAut_apply, star_mul, star_star, mul_comm]

variable (E) in
/-- **The norm form** `Q(f) = Tr_{E/ℚ}(f(1) · conj (f(1))) / 2` on the conjugate-linear
self-maps of a commutative star ring `E` that is a `ℚ`-algebra. Its polar form
`Q(f + g) - Q(f) - Q(g)` is `TauCeti.StarLinearSelf.traceForm` and, for a CM field `E` with
maximal real subfield `F`, its value at `x ↦ a · conj x` is `Tr_{F/ℚ}(a · conj a)`. -/
def normForm : QuadraticForm ℚ (E →ₗ⋆[E] E) :=
  (2⁻¹ : ℚ) • (traceForm E).toQuadraticMap

@[simp]
theorem normForm_apply (f : E →ₗ⋆[E] E) :
    normForm E f = Algebra.trace ℚ E (f 1 * star (f 1)) / 2 := by
  simp [normForm, div_eq_inv_mul]

/-- **The polar form of the norm form is the trace form**:
`Q(f + g) - Q(f) - Q(g) = Tr_{E/ℚ}(f(1) · conj (g(1)))`. -/
@[simp]
theorem polar_normForm (f g : E →ₗ⋆[E] E) :
    QuadraticMap.polar (normForm E) f g = traceForm E f g := by
  have h := traceForm_isSymm.eq g f
  simp only [traceForm_apply] at h
  simp only [QuadraticMap.polar, normForm_apply, traceForm_apply, LinearMap.add_apply, star_add,
    add_mul, mul_add, map_add, h]
  ring

/-! ### Transport along star ring isomorphisms -/

variable {E' : Type*} [CommRing E'] [StarRing E'] [Algebra ℚ E']

/-- **Transport of conjugate-linear self-maps** along a star ring isomorphism `e : E ≃ E'`: the
map `f ↦ e ∘ f ∘ e⁻¹` (`TauCeti.StarLinearSelf.congr_apply`), which sends `x ↦ a · conj x` to
`x ↦ e(a) · conj x`. It is rational linear, and it is an isometry of the norm forms
(`TauCeti.StarLinearSelf.normFormIsometryEquiv`). -/
def congr (e : E ≃⋆+* E') : (E →ₗ⋆[E] E) ≃ₗ[ℚ] (E' →ₗ⋆[E'] E') :=
  ((equivSelf E).restrictScalars ℚ).trans
    (e.toRingEquiv.toRatAlgEquiv.toLinearEquiv.trans ((equivSelf E').restrictScalars ℚ).symm)

@[simp]
theorem congr_apply_one (e : E ≃⋆+* E') (f : E →ₗ⋆[E] E) : congr e f 1 = e (f 1) := by
  simp [congr]

/-- Transport along the identity is the identity. -/
@[simp]
theorem congr_refl : congr (StarRingEquiv.refl : E ≃⋆+* E) = LinearEquiv.refl ℚ _ :=
  LinearEquiv.ext fun f ↦ LinearMap.ext_ring (by simp)

/-- Transport along a composite of star ring isomorphisms is the composite of the transports. -/
theorem congr_trans {E'' : Type*} [CommRing E''] [StarRing E''] [Algebra ℚ E'']
    (e : E ≃⋆+* E') (e' : E' ≃⋆+* E'') : congr (e.trans e') = (congr e).trans (congr e') :=
  LinearEquiv.ext fun f ↦ LinearMap.ext_ring (by simp)

/-- The inverse of transport along `e` is transport along `e⁻¹`. -/
@[simp]
theorem congr_symm (e : E ≃⋆+* E') : (congr e).symm = congr e.symm :=
  LinearEquiv.ext fun f ↦ (congr e).symm_apply_eq.mpr <| LinearMap.ext_ring (by simp)

theorem congr_apply (e : E ≃⋆+* E') (f : E →ₗ⋆[E] E) (x : E') :
    congr e f x = e (f (e.symm x)) := by
  rw [apply_eq_mul_star, congr_apply_one, apply_eq_mul_star f (e.symm x), map_mul, map_star,
    StarRingEquiv.apply_symm_apply]

/-- Transport preserves composition: the composite of two transported maps is the transport
`e ∘ (f ∘ g) ∘ e⁻¹` of the composite. -/
theorem congr_comp_congr_apply (e : E ≃⋆+* E') (f g : E →ₗ⋆[E] E) (x : E') :
    ((congr e f).comp (congr e g) : E' →ₗ[E'] E') x = e ((f.comp g : E →ₗ[E] E) (e.symm x)) := by
  simp [congr_apply]

/-- Transport along a star ring isomorphism preserves the trace form. -/
theorem traceForm_congr (e : E ≃⋆+* E') (f g : E →ₗ⋆[E] E) :
    traceForm E' (congr e f) (congr e g) = traceForm E f g := by
  rw [traceForm_apply, traceForm_apply, congr_apply_one, congr_apply_one, ← map_star, ← map_mul]
  exact Algebra.trace_eq_of_algEquiv e.toRingEquiv.toRatAlgEquiv _

/-- **Transport along a star ring isomorphism is an isometry of the norm forms.** -/
def normFormIsometryEquiv (e : E ≃⋆+* E') : (normForm E).IsometryEquiv (normForm E') where
  __ := congr e
  map_app' f := by
    simp only [normForm_apply]
    rw [← traceForm_apply, ← traceForm_apply]
    exact congrArg (· / 2) (traceForm_congr e f f)

@[simp]
theorem normFormIsometryEquiv_apply (e : E ≃⋆+* E') (f : E →ₗ⋆[E] E) :
    normFormIsometryEquiv e f = congr e f :=
  (rfl)

end CommRing

end StarLinearSelf

end TauCeti
