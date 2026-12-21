/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Connected
public import TauCeti.Algebra.Homology.DG.Algebra.TrivSqZeroExt
public import TauCeti.Algebra.Polynomial.Derivative

/-!
# The polynomial interval

The polynomial interval `Λ(t, dt)` over a field `K` is the commutative differential graded algebra
of polynomial differential forms on the unit interval: `K[t]` in degree `0`, `K[t] dt` in degree
`1`, and `d p = p' dt`.  It is the interval object of the homotopy theory of commutative
differential graded algebras in characteristic zero: a polynomial homotopy between two maps
`M → A` is a map `M → A ⊗ Λ(t, dt)`, and its two ends are obtained by evaluating at `t = 0` and
`t = 1`.  It is also the algebra `A_PL(Δ¹)` of polynomial forms on the `1`-simplex.

Here `Λ(t, dt)` is realised as the differential graded algebra of the derivation
`Polynomial.derivative' : K[X] → K[X]` on the trivial square-zero extension `K[X] ⊕ K[X]`
(`TauCeti.Algebra.Homology.DG.Algebra.TrivSqZeroExt`), the second summand standing for `K[X] dt`.

## Main definitions

* `TauCeti.PolynomialInterval`: the underlying algebra `K[t] ⊕ K[t] dt` of `Λ(t, dt)`.
* `TauCeti.PolynomialInterval.t` and `TauCeti.PolynomialInterval.dt`: its generators, of degrees
  `0` and `1`, with `d t = dt`.
* `TauCeti.PolynomialInterval.eval`: the evaluation `t ↦ a`, `dt ↦ 0` at a point `a : K`, an
  augmentation of `Λ(t, dt)`; `eval 0` and `eval 1` are the two ends of the interval.
* `TauCeti.PolynomialInterval.pullback`: the pullback of polynomial forms along a polynomial map
  `s`, the differential graded algebra endomorphism `t ↦ s`, `dt ↦ s' dt`.
* `TauCeti.PolynomialInterval.integral`: the integral `∫ₐᵇ` of polynomial forms from `a` to `b`,
  a linear map `Λ(t, dt) → K` vanishing in degree `0`.
* `TauCeti.PolynomialInterval.integralFrom`: the integral `∫ₐᵗ` of polynomial forms from `a` to a
  variable end point `t`, a linear map `Λ(t, dt) → Λ(t, dt)` with values in degree `0`.
* `TauCeti.PolynomialInterval.linearContraction`: in characteristic zero the unit, the evaluation
  at `a` and `∫ₐᵗ` form a contraction of `Λ(t, dt)` onto `K`.

## Main results

* `TauCeti.PolynomialInterval.isDGAlgebra`: `Λ(t, dt)` is a differential graded algebra.
* `TauCeti.PolynomialInterval.unitHom_cohomologyMap_bijective`: in characteristic zero the unit
  `K → Λ(t, dt)` is a quasi-isomorphism, so `H(Λ(t, dt)) = K`.
* `TauCeti.PolynomialInterval.eval_cohomologyMap_bijective`: in characteristic zero every
  evaluation, in particular each end of the interval, is a quasi-isomorphism.
* `TauCeti.PolynomialInterval.unitHom_cohomologyMap_not_bijective_of_charP`: in characteristic
  `p > 0` the unit is not a quasi-isomorphism, since the form `t ^ (p - 1) dt` is not exact.
* `TauCeti.PolynomialInterval.isCohomologicallyConnected_iff`: `Λ(t, dt)` is cohomologically
  connected exactly in characteristic zero. In characteristic `p > 0`, the degree-zero cycle
  `t ^ p` is not a scalar.
* `TauCeti.PolynomialInterval.eval_comp_pullback` and
  `TauCeti.PolynomialInterval.pullback_comp_pullback`: pullback is compatible with evaluation and
  with composition; for `s = 1 - t` it is the reflection of the interval, an involution
  exchanging its two ends.
* `TauCeti.PolynomialInterval.integral_trivSqZeroExtDifferential`: Stokes' theorem
  `∫ₐᵇ d x = x (b) - x (a)` in characteristic zero.
* `trivSqZeroExtDifferential_integralFrom_add_integralFrom_trivSqZeroExtDifferential`: in
  characteristic zero `∫ₐᵗ` contracts `Λ(t, dt)` onto the point `a`,
  `d ∫ₐᵗ x + ∫ₐᵗ d x = x - x (a)`.

## References

* K. Hess, *Rational homotopy theory: a brief introduction*, §1, before Proposition 1.14.
* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, §5.
-/

public section

open Polynomial TrivSqZeroExt

namespace TauCeti

variable (K : Type*) [Field K]

/-- The underlying algebra `K[t] ⊕ K[t] dt` of the polynomial interval `Λ(t, dt)`: the trivial
square-zero extension of `K[t]` by itself, the second summand standing for the forms `q dt`. -/
abbrev PolynomialInterval : Type _ :=
  TrivSqZeroExt K[X] K[X]

namespace PolynomialInterval

/-- The polynomial interval `Λ(t, dt)`, with `K[t]` in degree `0`, `K[t] dt` in degree `1` and
differential `d p = p' dt`, is a differential graded algebra. -/
theorem isDGAlgebra :
    IsDGAlgebra (trivSqZeroExtGrading K K[X] K[X])
      (derivative' (R := K)).trivSqZeroExtDifferential :=
  derivative'.isDGAlgebra_trivSqZeroExtDifferential

variable {K}

/-- The generator `t` of the polynomial interval `Λ(t, dt)`, in degree `0`. -/
noncomputable def t : PolynomialInterval K :=
  inl X

/-- The generator `dt` of the polynomial interval `Λ(t, dt)`, in degree `1`. -/
noncomputable def dt : PolynomialInterval K :=
  inr 1

@[simp]
theorem fst_t : (t : PolynomialInterval K).fst = X :=
  (rfl)

@[simp]
theorem snd_t : (t : PolynomialInterval K).snd = 0 :=
  (rfl)

@[simp]
theorem fst_dt : (dt : PolynomialInterval K).fst = 0 :=
  (rfl)

@[simp]
theorem snd_dt : (dt : PolynomialInterval K).snd = 1 :=
  (rfl)

theorem t_mem_trivSqZeroExtGrading_zero :
    (t : PolynomialInterval K) ∈ trivSqZeroExtGrading K K[X] K[X] 0 :=
  inl_mem_trivSqZeroExtGrading_zero _

theorem dt_mem_trivSqZeroExtGrading_one :
    (dt : PolynomialInterval K) ∈ trivSqZeroExtGrading K K[X] K[X] 1 :=
  inr_mem_trivSqZeroExtGrading_one _

/-- The form `q dt` is the product of the function `q` with `dt`. -/
@[simp]
theorem inl_mul_dt (q : K[X]) : inl q * (dt : PolynomialInterval K) = inr q := by
  ext <;> simp [dt]

/-- The defining relation `d t = dt` of the polynomial interval. -/
theorem trivSqZeroExtDifferential_t :
    (derivative' (R := K)).trivSqZeroExtDifferential t = dt := by
  ext <;> simp

theorem trivSqZeroExtDifferential_dt :
    (derivative' (R := K)).trivSqZeroExtDifferential dt = 0 := by
  ext <;> simp

/-- The evaluation `t ↦ a`, `dt ↦ 0` of the polynomial interval at a point `a : K`, as an
augmentation; `eval 0` and `eval 1` are the two ends of the interval. -/
noncomputable def eval (a : K) : DGAlgAugmentation (isDGAlgebra K) :=
  derivative'.trivSqZeroExtAugmentation (aeval a)

@[simp]
theorem eval_apply (a : K) (x : PolynomialInterval K) : eval a x = x.fst.eval a := by
  simp [eval, aeval_def, eval₂_id]

theorem eval_t (a : K) : eval a t = a := by
  simp

theorem eval_dt (a : K) : eval a dt = 0 := by
  simp

/-- **The polynomial interval is acyclic** in characteristic zero: the unit `K → Λ(t, dt)` is a
quasi-isomorphism, since a polynomial with zero derivative is constant and every polynomial has an
antiderivative. -/
theorem unitHom_cohomologyMap_bijective [CharZero K] :
    Function.Bijective (isDGAlgebra K).unitHom.cohomologyMap :=
  derivative'.trivSqZeroExtUnitHom_cohomologyMap_bijective_iff.mpr
    ⟨C_injective, fun p hp ↦ ⟨p.coeff 0, (eq_C_of_derivative_eq_zero hp).symm⟩,
      derivative_surjective⟩

/-- In characteristic zero every evaluation of the polynomial interval, in particular each of its
two ends `eval 0` and `eval 1`, is a quasi-isomorphism `Λ(t, dt) → K`. -/
theorem eval_cohomologyMap_bijective [CharZero K] (a : K) :
    Function.Bijective (eval a).cohomologyMap :=
  (DGAlgAugmentation.cohomologyMap_bijective_iff _).mpr unitHom_cohomologyMap_bijective

/-- In characteristic `p > 0` the polynomial interval is not acyclic: the form `t ^ (p - 1) dt`
is a cycle that is not exact, so the unit `K → Λ(t, dt)` is not a quasi-isomorphism. -/
theorem unitHom_cohomologyMap_not_bijective_of_charP (p : ℕ) [CharP K p] [NeZero p] :
    ¬Function.Bijective (isDGAlgebra K).unitHom.cohomologyMap := fun h ↦
  derivative_not_surjective_of_charP p
    (derivative'.trivSqZeroExtUnitHom_cohomologyMap_bijective_iff.mp h).2.2

/-- The polynomial interval is cohomologically connected exactly in characteristic zero. -/
@[simp]
theorem isCohomologicallyConnected_iff (K : Type*) [Field K] :
    (isDGAlgebra K).IsCohomologicallyConnected ↔ CharZero K := by
  constructor
  · intro hc
    refine charZero_of_inj_zero fun n hn ↦ ?_
    have hneg : trivSqZeroExtGrading K K[X] K[X] (-1) = ⊥ :=
      trivSqZeroExtGrading_eq_bot_of_neg (by decide)
    have h := ((isDGAlgebra K).isCohomologicallyConnected_iff_of_le_ker
      (hneg.trans_le bot_le)).mp hc
    have hn' : (n : K[X]) = 0 := by rw [← C_eq_natCast, hn, map_zero]
    obtain ⟨r, hr, -⟩ := h _ (inl_mem_trivSqZeroExtGrading_zero (X ^ n)) (by simp [hn'])
    simpa [algebraMap_eq_inl', Polynomial.algebraMap_eq] using
      congrArg (fun x : PolynomialInterval K ↦ x.fst.natDegree) hr.symm
  · intro hK
    exact ((isDGAlgebra K).unitHom.isCohomologicallyConnected_iff_of_bijective_cohomologyMap
      unitHom_cohomologyMap_bijective).mp (IsDGAlgebra.isCohomologicallyConnected_trivialGrading K)

/-- The algebra map underlying `TauCeti.PolynomialInterval.pullback`. -/
private noncomputable def pullbackAlgHom (s : K[X]) :
    PolynomialInterval K →ₐ[K] PolynomialInterval K :=
  lift ((inlAlgHom K K[X] K[X]).comp (aeval s))
    { toFun q := inr (q.comp s * derivative s)
      map_add' q q' := by simp [add_mul]
      map_smul' c q := by simp [smul_comp] }
    (fun _ _ ↦ inr_mul_inr _ _ _)
    (fun r q ↦ by simp [mul_comp, mul_assoc, inl_mul_inr, ← comp_eq_aeval])
    (fun r q ↦ by simp [mul_comp, inr_mul_inl, mul_right_comm, ← comp_eq_aeval])

private theorem pullbackAlgHom_apply (s : K[X]) (x : PolynomialInterval K) :
    pullbackAlgHom s x = inl (x.fst.comp s) + inr (x.snd.comp s * derivative s) := by
  simp [pullbackAlgHom, lift_def, comp_eq_aeval]

/-- The pullback of polynomial forms along a polynomial map `s : K → K`: the differential graded
algebra endomorphism of `Λ(t, dt)` sending `p` to `p ∘ s` and `q dt` to `(q ∘ s) s' dt`. For
`s = 1 - t` it is the reflection of the interval. -/
noncomputable def pullback (s : K[X]) : DGAlgHom (isDGAlgebra K) (isDGAlgebra K) where
  toGradedAlgHom :=
    { toAlgHom := pullbackAlgHom s
      map_mem := fun {n} {x} hx ↦ by
        rw [mem_trivSqZeroExtGrading_iff] at hx ⊢
        exact ⟨fun hn ↦ by simp [pullbackAlgHom_apply, hx.1 hn],
          fun hn ↦ by simp [pullbackAlgHom_apply, hx.2 hn]⟩ }
  map_d' x := by
    ext <;> simp [pullbackAlgHom_apply, derivative_comp, mul_comm]

@[simp]
theorem fst_pullback (s : K[X]) (x : PolynomialInterval K) :
    (pullback s x).fst = x.fst.comp s := by
  simp [pullback, pullbackAlgHom_apply]

@[simp]
theorem snd_pullback (s : K[X]) (x : PolynomialInterval K) :
    (pullback s x).snd = x.snd.comp s * derivative s := by
  simp [pullback, pullbackAlgHom_apply]

@[simp]
theorem pullback_t (s : K[X]) : pullback s t = inl s := by
  ext <;> simp

@[simp]
theorem pullback_dt (s : K[X]) : pullback s dt = inr (derivative s) := by
  ext <;> simp

/-- Evaluating a pulled-back form at `a` is evaluating it at `s a`; for the reflection `s = 1 - t`
this exchanges the two ends `eval 0` and `eval 1` of the interval. -/
@[simp]
theorem eval_comp_pullback (a : K) (s : K[X]) :
    (eval a).comp (pullback s) = eval (s.eval a) := by
  ext x
  simp

/-- Pulling back along `s'` and then along `s` is pulling back along `s' ∘ s`. -/
@[simp]
theorem pullback_comp_pullback (s s' : K[X]) :
    (pullback s).comp (pullback s') = pullback (s'.comp s) := by
  refine DGAlgHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_
  · simp [comp_assoc]
  · simp only [DGAlgHom.comp_apply, snd_pullback, mul_comp, derivative_comp, comp_assoc]
    ring

/-- Pulling back along the identity `t ↦ t` is the identity. -/
@[simp]
theorem pullback_X : pullback (X : K[X]) = DGAlgHom.id (isDGAlgebra K) := by
  ext x <;> simp

/-- The integral `∫ₐᵇ` of polynomial forms over the interval from `a` to `b`: the form `p + q dt`
integrates to `∫ₐᵇ q(t) dt`, the function part `p` having degree `0`. The integral of the monomial
`tⁿ dt` is `(bⁿ⁺¹ - aⁿ⁺¹) / (n + 1)`; for `a = 0` and `b = 1` this is the integration `∫₀¹` over
the `1`-simplex. -/
noncomputable def integral (a b : K) : PolynomialInterval K →ₗ[K] K where
  toFun x := lsum (fun n ↦ ((b ^ (n + 1) - a ^ (n + 1)) / (n + 1)) • LinearMap.id) x.snd
  map_add' x y := by rw [snd_add, map_add]
  map_smul' c x := by rw [snd_smul, map_smul, RingHom.id_apply]

theorem integral_apply (a b : K) (x : PolynomialInterval K) :
    integral a b x = x.snd.sum fun n c ↦ (b ^ (n + 1) - a ^ (n + 1)) / (n + 1) * c := by
  simp [integral]

/-- The integral of a function, a form of degree `0`, vanishes. -/
@[simp]
theorem integral_inl (a b : K) (p : K[X]) : integral a b (inl p) = 0 := by
  simp [integral_apply]

/-- The integral of `c tⁿ dt` from `a` to `b` is `c (bⁿ⁺¹ - aⁿ⁺¹) / (n + 1)`. -/
theorem integral_inr_monomial (a b : K) (n : ℕ) (c : K) :
    integral a b (inr (monomial n c)) = (b ^ (n + 1) - a ^ (n + 1)) / (n + 1) * c := by
  simp [integral_apply]

/-- The integral of `dt` from `a` to `b` is `b - a`. -/
@[simp]
theorem integral_dt (a b : K) : integral a b dt = b - a := by
  rw [dt, ← monomial_zero_one, integral_inr_monomial]
  simp

/-- The integral `∫ₐᵗ x` of a polynomial form from `a` to a variable end point `t`, as a form of
degree `0` in `t`: the form `p + q dt` integrates to the function `t ↦ ∫ₐᵗ q(s) ds`, and the
monomial `c tⁿ dt` to `c (tⁿ⁺¹ - aⁿ⁺¹) / (n + 1)`. Its value at `b` is the integral `∫ₐᵇ x`
(`TauCeti.PolynomialInterval.eval_integralFrom`). In characteristic zero it contracts `Λ(t, dt)`
onto the point `a`: `d ∫ₐᵗ x + ∫ₐᵗ d x = x - x (a)`. -/
noncomputable def integralFrom (a : K) : PolynomialInterval K →ₗ[K] PolynomialInterval K where
  toFun x := inl (lsum (fun n ↦ LinearMap.toSpanSingleton K K[X]
    (C ((n + 1 : K)⁻¹) * (X ^ (n + 1) - C (a ^ (n + 1))))) x.snd)
  map_add' x y := by rw [snd_add, map_add, inl_add]
  map_smul' c x := by rw [snd_smul, map_smul, RingHom.id_apply, inl_smul]

/-- The integral `∫ₐᵗ` of a function, a form of degree `0`, vanishes. -/
@[simp]
theorem integralFrom_inl (a : K) (p : K[X]) : integralFrom a (inl p) = 0 := by
  simp [integralFrom]

/-- The integral `∫ₐᵗ` of `c sⁿ ds` is the function `c (tⁿ⁺¹ - aⁿ⁺¹) / (n + 1)`. -/
theorem integralFrom_inr_monomial (a : K) (n : ℕ) (c : K) :
    integralFrom a (inr (monomial n c)) =
      inl (C (c / (n + 1)) * (X ^ (n + 1) - C (a ^ (n + 1)))) := by
  simp only [integralFrom, LinearMap.coe_mk, AddHom.coe_mk, snd_inr, lsum_apply]
  rw [sum_monomial_index _ _ (by simp), LinearMap.toSpanSingleton_apply, smul_eq_C_mul,
    div_eq_mul_inv, C_mul]
  ring_nf

/-- The integral `∫ₐᵗ x` is a function: its component in degree `1` vanishes. -/
@[simp]
theorem snd_integralFrom (a : K) (x : PolynomialInterval K) : (integralFrom a x).snd = 0 :=
  (rfl)

/-- The integral `∫ₐᵗ x` is a form of degree `0`. -/
theorem integralFrom_mem_trivSqZeroExtGrading_zero (a : K) (x : PolynomialInterval K) :
    integralFrom a x ∈ trivSqZeroExtGrading K K[X] K[X] 0 :=
  mem_trivSqZeroExtGrading_zero_iff.mpr (snd_integralFrom a x)

/-- The value at `b` of the integral `∫ₐᵗ x` is the integral `∫ₐᵇ x`. -/
theorem eval_integralFrom (a b : K) (x : PolynomialInterval K) :
    eval b (integralFrom a x) = integral a b x := by
  rw [← inl_fst_add_inr_snd_eq x]
  simp only [map_add, integralFrom_inl, integral_inl, zero_add]
  induction x.snd using Polynomial.induction_on' with
  | add p q hp hq => simp only [inr_add, map_add, hp, hq]
  | monomial n c =>
    rw [integralFrom_inr_monomial, integral_inr_monomial, eval_apply]
    simp only [fst_inl, eval_mul, eval_C, eval_sub, eval_pow, eval_X]
    ring

/-- In characteristic zero the integral `∫ₐᵗ x` is an antiderivative of `x`: its derivative is
the coefficient `x.snd` of `dt` in `x`. -/
@[simp]
theorem derivative_fst_integralFrom [CharZero K] (a : K) (x : PolynomialInterval K) :
    derivative (integralFrom a x).fst = x.snd := by
  rw [← inl_fst_add_inr_snd_eq x]
  simp only [map_add, integralFrom_inl, zero_add, snd_add, snd_inl, snd_inr]
  induction x.snd using Polynomial.induction_on' with
  | add p q hp hq => simp only [inr_add, map_add, fst_add, hp, hq]
  | monomial n c =>
    have hc : C (c / (n + 1)) * ((n : K[X]) + 1) = C c := by
      simpa using congrArg C (div_mul_cancel₀ c (Nat.cast_add_one_ne_zero (R := K) n))
    simp [integralFrom_inr_monomial, derivative_pow, ← mul_assoc, hc, C_mul_X_pow_eq_monomial]

/-- In characteristic zero the differential of the integral `∫ₐᵗ x` is the component `x.snd dt`
of `x` in degree `1`. -/
theorem trivSqZeroExtDifferential_integralFrom [CharZero K] (a : K) (x : PolynomialInterval K) :
    (derivative' (R := K)).trivSqZeroExtDifferential (integralFrom a x) = inr x.snd := by
  simp

/-- **The fundamental theorem of calculus** with a variable end point: in characteristic zero the
integral `∫ₐᵗ p' ds` is the function `p - p (a)`. -/
theorem integralFrom_inr_derivative [CharZero K] (a : K) (p : K[X]) :
    integralFrom a (inr (derivative p)) = inl (p - C (p.eval a)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, inr_add, map_add, hp, hq, ← inl_add, eval_add, C_add, sub_add_sub_comm]
  | monomial n c =>
    cases n with
    | zero => simp
    | succ n =>
      rw [derivative_monomial, Nat.add_sub_cancel, integralFrom_inr_monomial, eval_monomial,
        ← C_mul_X_pow_eq_monomial]
      have : (c * ↑(n + 1) / (↑n + 1) : K) = c := by push_cast; field_simp
      rw [this, mul_sub, ← C_mul]

/-- **The fundamental theorem of calculus** for polynomials: in characteristic zero the integral
of `p' dt` from `a` to `b` is `p (b) - p (a)`. -/
theorem integral_inr_derivative [CharZero K] (a b : K) (p : K[X]) :
    integral a b (inr (derivative p)) = p.eval b - p.eval a := by
  rw [← eval_integralFrom, integralFrom_inr_derivative]
  simp

/-- **Stokes' theorem for the interval**: in characteristic zero the integral of an exact form
`d x` from `a` to `b` is the difference `x (b) - x (a)` of the values of `x` at the two ends. -/
theorem integral_trivSqZeroExtDifferential [CharZero K] (a b : K) (x : PolynomialInterval K) :
    integral a b ((derivative' (R := K)).trivSqZeroExtDifferential x) = eval b x - eval a x := by
  simp [integral_inr_derivative]

/-- **The polynomial interval contracts onto each of its points**: in characteristic zero,
`d ∫ₐᵗ x + ∫ₐᵗ d x = x - x (a)` for every form `x`, so `∫ₐᵗ` is a chain homotopy between the
identity of `Λ(t, dt)` and the composite of the evaluation at `a` with the unit. -/
theorem trivSqZeroExtDifferential_integralFrom_add_integralFrom_trivSqZeroExtDifferential
    [CharZero K] (a : K) (x : PolynomialInterval K) :
    (derivative' (R := K)).trivSqZeroExtDifferential (integralFrom a x) +
        integralFrom a ((derivative' (R := K)).trivSqZeroExtDifferential x) =
      x - algebraMap K _ (eval a x) := by
  ext <;> simp [Derivation.trivSqZeroExtDifferential_apply, algebraMap_eq_inl',
    integralFrom_inr_derivative]

/-- **The contraction of the polynomial interval onto the point `a`**: in characteristic zero the
unit `K → Λ(t, dt)`, the evaluation `Λ(t, dt) → K` at `a` and the integral `∫ₐᵗ` form a
contraction of `(Λ(t, dt), d)` onto `(K, 0)`, with contracting homotopy formula
`d ∫ₐᵗ x + ∫ₐᵗ d x = x - x (a)`. -/
noncomputable def linearContraction [CharZero K] (a : K) :
    LinearContraction (derivative' (R := K)).trivSqZeroExtDifferential (0 : Module.End K K) where
  incl := Algebra.linearMap K (PolynomialInterval K)
  proj := (eval a).toGradedAlgHom.toAlgHom.toLinearMap
  homotopy := integralFrom a
  dM_comp_incl := LinearMap.ext_ring (by simp)
  proj_comp_dM := by ext x; simp
  proj_comp_incl := LinearMap.ext_ring (by simp)
  dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun x ↦ by
    simpa using
      trivSqZeroExtDifferential_integralFrom_add_integralFrom_trivSqZeroExtDifferential a x

/-- The inclusion of the contraction of the interval onto a point is the unit `K → Λ(t, dt)`. -/
@[simp]
theorem linearContraction_incl [CharZero K] (a : K) :
    (linearContraction a).incl = Algebra.linearMap K (PolynomialInterval K) := (rfl)

/-- The projection of the contraction of the interval onto `a` is the evaluation at `a`. -/
@[simp]
theorem linearContraction_proj [CharZero K] (a : K) :
    (linearContraction a).proj = (eval a).toGradedAlgHom.toAlgHom.toLinearMap := (rfl)

/-- The homotopy of the contraction of the interval onto `a` is the integral `∫ₐᵗ`. -/
@[simp]
theorem linearContraction_homotopy [CharZero K] (a : K) :
    (linearContraction a).homotopy = integralFrom a := (rfl)

end PolynomialInterval

end TauCeti
